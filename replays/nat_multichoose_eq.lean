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
v n0
+ 1 2
v n6
v n5
+ 4 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n4
+ 5 12
= 3 13
imp 11 14
+ 6 2
= 16 1
imp 17 8
all 18
imp 19 8
= 2 0
imp 20 21
imp 22 8
imp 15 23
imp 24 8
v n1
s 26
+ 27 2
= 28 5
imp 29 8
all 30
imp 31 8
v n3
= 33 0
imp 32 34
+ 5 2
= 36 26
imp 37 8
all 38
imp 39 8
v n8
+ 41 33
= 42 12
s 1
+ 44 2
* 1 26
s 46
= 45 47
imp 48 8
all 49
imp 50 8
v n2
* 2 47
+ 53 1
= 52 54
imp 55 8
all 56
imp 57 8
imp 58 8
imp 51 59
imp 60 8
s 52
+ 62 2
v n9
= 63 64
imp 65 8
all 66
imp 67 8
* 62 33
s 69
= 28 70
imp 71 8
all 72
imp 73 8
* 2 70
+ 75 26
= 12 76
imp 77 8
all 78
imp 79 8
imp 80 8
imp 74 81
imp 82 8
* 62 26
s 84
+ 85 2
s 62
* 87 33
s 88
= 86 89
imp 90 8
all 91
imp 92 8
* 2 89
+ 94 84
= 12 95
imp 96 8
all 97
imp 98 8
imp 99 8
imp 93 100
imp 101 8
imp 83 102
imp 68 103
all 104
all 105
s 5
+ 107 2
v n7
s 109
* 110 26
s 111
= 108 112
imp 113 8
all 114
imp 115 8
* 2 112
+ 117 5
= 52 118
imp 119 8
all 120
imp 121 8
imp 122 8
imp 116 123
imp 124 8
imp 125 8
imp 106 126
imp 127 8
imp 128 8
imp 61 129
imp 130 8
imp 131 8
all 132
imp 133 8
imp 134 8
all 135
imp 136 8
v n13
= 63 138
imp 139 8
all 140
imp 141 8
imp 142 103
all 143
all 144
s 12
+ 146 2
v n11
s 148
* 149 26
s 150
= 147 151
imp 152 8
all 153
imp 154 8
* 2 151
+ 156 12
= 52 157
imp 158 8
all 159
imp 160 8
imp 161 8
imp 155 162
imp 163 8
imp 164 8
imp 145 165
imp 166 8
imp 167 8
imp 61 168
imp 169 8
imp 170 8
all 171
imp 172 8
imp 173 8
all 174
imp 175 8
= 63 41
imp 177 8
all 178
imp 179 8
imp 180 103
all 181
all 182
s 33
+ 184 2
s 4
* 186 26
s 187
= 185 188
imp 189 8
all 190
imp 191 8
* 2 188
+ 193 33
= 52 194
imp 195 8
all 196
imp 197 8
imp 198 8
imp 192 199
imp 200 8
imp 201 8
imp 183 202
imp 203 8
imp 204 8
imp 61 205
imp 206 8
imp 207 8
all 208
imp 209 8
imp 210 8
all 211
imp 212 8
* 26 2
* 214 109
= 215 52
imp 216 8
imp 213 217
imp 218 8
imp 219 8
imp 176 220
imp 221 8
imp 222 8
imp 137 223
imp 224 8
imp 225 8
imp 43 226
imp 227 8
imp 228 8
all 229
imp 230 8
imp 231 8
all 232
imp 233 8
imp 234 8
all 235
imp 236 8
imp 237 8
all 238
imp 239 8
imp 40 240
imp 241 8
imp 35 242
imp 243 8
imp 244 8
imp 25 245
imp 246 8
imp 247 8
all 248
imp 249 8
imp 14 8
all 251
imp 252 8
+ 1 26
+ 12 33
= 254 255
imp 253 256
+ 13 2
= 258 1
imp 259 8
all 260
imp 261 8
= 26 0
imp 262 263
imp 264 8
imp 257 265
imp 266 8
= 63 12
imp 268 8
all 269
imp 270 8
imp 271 21
+ 12 2
= 273 52
imp 274 8
all 275
imp 276 8
+ 109 33
= 278 5
v n10
= 63 280
imp 281 8
all 282
imp 283 8
imp 284 103
all 285
all 286
s 41
* 288 26
s 289
= 108 290
imp 291 8
all 292
imp 293 8
* 2 290
+ 295 5
= 52 296
imp 297 8
all 298
imp 299 8
imp 300 8
imp 294 301
imp 302 8
imp 303 8
imp 287 304
imp 305 8
imp 306 8
imp 61 307
imp 308 8
imp 309 8
all 310
imp 311 8
imp 312 8
all 313
imp 314 8
v n12
= 63 316
imp 317 8
all 318
imp 319 8
imp 320 103
all 321
all 322
s 280
* 324 26
s 325
= 147 326
imp 327 8
all 328
imp 329 8
* 2 326
+ 331 12
= 52 332
imp 333 8
all 334
imp 335 8
imp 336 8
imp 330 337
imp 338 8
imp 339 8
imp 323 340
imp 341 8
imp 342 8
imp 61 343
imp 344 8
imp 345 8
all 346
imp 347 8
imp 348 8
all 349
imp 350 8
* 214 12
= 352 52
imp 353 8
imp 213 354
imp 355 8
imp 356 8
imp 351 357
imp 358 8
imp 359 8
imp 315 360
imp 361 8
imp 362 8
imp 279 363
imp 364 8
imp 365 8
all 366
imp 367 8
imp 368 8
all 369
imp 370 8
imp 371 8
all 372
imp 373 8
imp 374 8
all 375
imp 376 8
imp 277 377
imp 378 8
imp 272 379
imp 380 8
= 52 2
imp 381 382
imp 267 383
imp 250 384
all 385
all 386
all 387
all 388
all 389"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
= 7 17
imp 231 89
all 232
imp 233 89
imp 200 234
all 235
all 236
imp 186 89
imp 238 204
all 239
all 240
s 51
+ 242 1
* 51 5
s 244
= 243 245
imp 246 89
all 247
imp 248 89
* 1 245
+ 250 51
= 17 251
imp 252 89
all 253
imp 254 89
imp 255 89
imp 249 256
imp 257 89
= 169 0
imp 259 89
all 260
imp 261 89
* 168 112
s 263
= 7 264
imp 265 89
all 266
imp 267 89
* 1 264
+ 269 5
= 127 270
imp 271 89
all 272
imp 273 89
imp 274 89
imp 268 275
imp 276 89
* 168 5
s 278
+ 279 1
s 168
* 281 112
s 282
= 280 283
imp 284 89
all 285
imp 286 89
* 1 283
+ 288 278
= 127 289
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 277 296
imp 262 297
all 298
all 299
imp 258 89
imp 300 301
imp 302 89
imp 303 89
imp 258 304
imp 305 89
imp 306 89
all 307
imp 308 89
imp 309 89
all 310
imp 311 89
+ 51 1
= 313 6
imp 314 89
all 315
imp 316 89
all 317
= 313 17
imp 319 89
all 320
imp 321 89
= 313 5
imp 323 89
all 324
imp 325 89
= 313 69
imp 327 89
all 328
imp 329 89
imp 326 330
imp 322 331
all 332
all 333
* 112 1
= 335 17
imp 336 89
all 337
imp 338 89
= 335 69
imp 340 89
all 341
imp 342 89
imp 339 343
all 344
all 345
all 346
imp 173 108
all 348
all 349
= 25 69
imp 351 89
all 352
imp 353 89
imp 326 354
all 355
all 356
= 8 112
imp 358 89
all 359
imp 360 89
= 59 17
imp 362 89
all 363
imp 364 89
imp 361 365
imp 326 366
all 367
imp 121 89
imp 368 369
imp 370 89
imp 371 89
imp 326 372
imp 373 89
imp 374 89
all 375
imp 376 89
all 377
all 378
s 112
= 7 380
imp 381 89
all 382
imp 383 89
* 380 1
+ 385 5
= 386 17
imp 387 89
all 388
imp 389 89
imp 390 89
imp 384 391
imp 392 89
imp 393 89
all 394
imp 395 89
all 396
all 397
* 264 1
+ 399 5
= 400 127
imp 401 89
all 402
imp 403 89
imp 404 89
imp 268 405
imp 406 89
imp 407 277
all 408
all 409
all 410
all 411
imp 277 89
all 413
imp 414 89
all 415
all 416
all 417
imp 326 197
all 419
* 5 5
* 5 421
s 422
= 58 423
imp 424 89
all 425
imp 426 89
imp 326 427
all 428
* 112 17
* 430 59
* 148 70
= 431 432
all 433
all 434
all 435
all 436
= 313 127
imp 438 89
all 439
imp 440 89
= 8 127
imp 442 89
all 443
imp 444 89
v n5
= 59 446
imp 447 89
all 448
imp 449 89
imp 445 450
imp 326 451
all 452
= 25 112
imp 454 89
all 455
imp 456 89
* 168 446
s 458
* 459 5
* 380 446
s 461
* 462 1
s 463
= 460 464
imp 465 89
all 466
imp 467 89
imp 468 89
all 469
imp 470 89
imp 234 471
imp 457 472
imp 453 473
imp 441 474
all 475
all 476
all 477
all 478
s 70
* 5 480
+ 481 1
* 17 482
s 483
s 69
* 485 480
= 484 486
all 487
all 488
all 489
= 59 112
imp 491 89
all 492
imp 493 89
imp 204 494
imp 326 495
all 496
= 7 112
imp 498 89
all 499
imp 500 89
* 6 127
s 502
* 503 1
* 380 127
s 505
* 506 17
s 507
= 504 508
imp 509 89
all 510
imp 511 89
imp 501 512
all 513
imp 514 89
all 515
imp 516 89
imp 497 517
imp 322 518
all 519
all 520
s 385
+ 430 5
* 522 523
+ 17 524
* 1 523
+ 526 17
* 527 380
+ 528 5
= 525 529
all 530
all 531
all 532
all 533
= 169 506
imp 535 89
all 536
imp 537 89
* 1 506
+ 539 17
= 446 540
imp 541 89
all 542
imp 543 89
imp 544 89
imp 538 545
imp 546 89
* 506 1
= 548 5
imp 549 89
all 550
imp 551 89
+ 446 5
= 553 540
imp 554 89
all 555
imp 556 89
imp 557 89
imp 538 558
imp 559 89
imp 552 560
imp 547 561
all 562
all 563
all 564
all 565
all 566
= 313 112
imp 568 89
all 569
imp 570 89
= 59 127
imp 572 89
all 573
imp 574 89
imp 361 575
imp 326 576
all 577
= 5 540
imp 579 89
all 580
imp 581 89
imp 582 89
imp 538 583
imp 584 89
= 169 446
imp 586 89
all 587
imp 588 89
v n6
* 168 590
s 591
= 7 592
imp 593 89
all 594
imp 595 89
v n7
* 1 592
+ 598 5
= 597 599
imp 600 89
all 601
imp 602 89
imp 603 89
imp 596 604
imp 605 89
= 112 599
imp 607 89
all 608
imp 609 89
imp 610 89
imp 596 611
imp 612 89
imp 606 613
imp 589 614
all 615
all 616
imp 617 89
imp 585 618
imp 619 89
imp 620 89
all 621
imp 622 89
imp 361 623
imp 578 624
imp 571 625
all 626
all 627
all 628
all 629
imp 277 445
all 631
all 632
all 633
all 634
s 127
+ 636 1
s 446
= 637 638
imp 639 89
all 640
imp 641 89
* 636 5
+ 643 112
= 644 446
* 636 1
+ 646 17
= 647 446
imp 648 204
imp 645 649
imp 642 650
all 651
all 652
all 653
all 654
all 655
all 656
= 169 380
imp 658 89
all 659
imp 660 89
+ 385 17
= 662 127
imp 663 89
all 664
imp 665 89
imp 666 89
imp 661 667
imp 668 89
= 386 127
imp 670 89
all 671
imp 672 89
imp 673 89
imp 384 674
imp 675 89
imp 676 104
imp 669 677
all 678
all 679
all 680
all 681
imp 277 407
all 683
all 684
all 685
all 686
= 7 506
imp 688 89
all 689
imp 690 89
+ 539 5
= 446 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 691 697
imp 698 89
imp 699 104
imp 547 700
all 701
all 702
all 703
all 704
all 705
= 128 5
imp 707 89
all 708
imp 709 89
* 168 127
s 711
= 7 712
imp 713 89
all 714
imp 715 89
* 1 712
+ 717 5
= 112 718
imp 719 89
all 720
imp 721 89
imp 722 89
imp 716 723
imp 724 89
imp 606 725
imp 589 726
all 727
all 728
imp 729 89
all 730
imp 731 89
imp 710 732
imp 368 733
imp 326 734
all 735
all 736
all 737
all 738
+ 380 1
s 643
= 740 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 112
= 17 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
= 169 590
imp 755 89
all 756
imp 757 89
* 168 597
s 759
= 7 760
imp 761 89
all 762
imp 763 89
v n8
* 1 760
+ 766 5
= 765 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 764 772
imp 773 89
imp 774 277
imp 758 775
all 776
all 777
imp 778 89
imp 754 779
imp 780 89
imp 781 89
all 782
imp 783 89
imp 784 89
all 785
imp 786 89
all 787
all 788
all 789
all 790
* 168 765
s 792
= 7 793
imp 794 89
all 795
imp 796 89
v n9
* 1 793
+ 799 5
= 798 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 797 805
imp 806 89
imp 807 606
imp 589 808
all 809
all 810
= 169 112
imp 812 89
all 813
imp 814 89
= 446 718
imp 816 89
all 817
imp 818 89
imp 819 89
imp 716 820
imp 821 89
imp 822 606
imp 815 823
imp 811 824
all 825
all 826
all 827
all 828
all 829
all 830
all 831
imp 758 297
all 833
all 834
imp 754 89
imp 835 836
imp 837 89
imp 838 89
imp 258 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 844 89
all 845
imp 846 89
s 590
= 169 848
imp 849 89
all 850
imp 851 89
imp 852 297
all 853
all 854
* 636 112
s 856
+ 857 1
s 636
* 859 5
s 860
= 858 861
imp 862 89
all 863
imp 864 89
* 1 861
+ 866 856
= 17 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 865 872
imp 873 89
imp 874 89
imp 855 875
imp 876 89
imp 877 89
imp 258 878
imp 879 89
imp 880 89
all 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 847 886
all 887
all 888
imp 847 89
all 890
imp 891 89
all 892
= 740 245
imp 894 89
all 895
imp 896 89
+ 250 112
= 17 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 897 903
imp 904 89
imp 905 89
imp 300 906
imp 907 89
imp 908 89
imp 258 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 914 89
all 915
imp 916 89
= 1 51
imp 917 918
all 919
= 740 861
imp 921 89
all 922
imp 923 89
+ 866 112
= 17 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 924 930
imp 931 89
imp 932 89
imp 855 933
imp 934 89
imp 935 89
imp 258 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
= 169 597
imp 945 89
all 946
imp 947 89
imp 948 297
all 949
all 950
* 638 5
s 952
= 740 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 112
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 951 967
imp 968 89
imp 969 89
imp 258 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
* 168 1
= 5 979
imp 980 89
imp 978 981
imp 982 89
imp 983 89
all 984
imp 985 89
imp 944 986
all 987
all 988
imp 847 326
all 990
all 991
= 637 953
imp 993 89
all 994
imp 995 89
+ 958 127
= 17 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 996 1002
imp 1003 89
imp 1004 89
imp 951 1005
imp 1006 89
imp 1007 89
imp 258 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 978 104
imp 1016 1017
all 1018
all 1019
all 1020
s 597
+ 1022 1
= 1023 590
imp 1024 89
all 1025
imp 1026 89
= 127 0
imp 1027 1028
+ 590 1
= 1030 597
imp 1031 89
all 1032
imp 1033 89
+ 798 112
v n10
= 1035 1036
v n15
= 169 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 297
all 1043
all 1044
+ 638 1
v n13
s 1047
* 1048 5
s 1049
= 1046 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 446
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1045 1064
imp 1065 89
imp 1066 89
imp 258 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
v n14
= 169 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 297
all 1081
all 1082
v n12
s 1084
* 1085 5
s 1086
= 637 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 127
= 17 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
imp 1100 89
imp 1083 1101
imp 1102 89
imp 1103 89
imp 258 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 169 765
imp 1113 89
all 1114
imp 1115 89
imp 1116 297
all 1117
all 1118
* 848 5
s 1120
= 740 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 112
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
imp 1134 89
imp 1119 1135
imp 1136 89
imp 1137 89
imp 258 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
* 59 765
= 1147 17
imp 1148 89
imp 1146 1149
imp 1150 89
imp 1151 89
imp 1112 1152
imp 1153 89
imp 1154 89
imp 1075 1155
imp 1156 89
imp 1157 89
imp 1037 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1034 1172
imp 1173 89
imp 1029 1174
imp 1175 89
+ 446 112
= 1177 590
v n11
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 297
all 1184
all 1185
s 798
* 1187 5
s 1188
= 1046 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 446
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
imp 1202 89
imp 1186 1203
imp 1204 89
imp 1205 89
imp 258 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
= 169 1036
imp 1215 89
all 1216
imp 1217 89
imp 1218 297
all 1219
all 1220
s 765
* 1222 5
s 1223
= 637 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 127
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1221 1238
imp 1239 89
imp 1240 89
imp 258 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
* 59 127
= 1250 17
imp 1146 1251
imp 1249 1252
imp 1214 1253
imp 1178 1254
imp 1176 1255
all 1256
all 1257
all 1258
all 1259
all 1260
all 1261
all 1262
= 740 17
imp 1264 89
all 1265
imp 1266 89
imp 1267 191
imp 1251 89
imp 1146 1269
imp 1270 89
imp 1271 89
imp 1249 1272
imp 1273 89
imp 1274 89
imp 1214 1275
imp 1276 89
imp 1277 89
imp 1178 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 457 1292
imp 1293 89
imp 1268 1294
imp 1295 89
imp 1296 191
imp 1267 1297
all 1298
all 1299
all 1300
= 637 112
imp 1302 89
all 1303
imp 1304 89
= 5 0
imp 1305 1306
= 113 127
imp 1308 89
all 1309
imp 1310 89
+ 590 112
= 1312 597
= 169 1084
imp 1314 89
all 1315
imp 1316 89
imp 1317 297
all 1318
all 1319
s 1036
* 1321 5
s 1322
= 1046 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 446
= 17 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
imp 1336 89
imp 1320 1337
imp 1338 89
imp 1339 89
imp 258 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 637 1189
imp 1349 89
all 1350
imp 1351 89
+ 1194 127
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1186 1361
imp 1362 89
imp 1363 89
imp 258 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
* 59 446
= 1373 17
imp 1374 89
imp 1146 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 1348 1381
imp 1382 89
imp 1383 89
imp 1313 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1311 1398
imp 1399 89
imp 1307 1400
imp 1401 89
imp 1305 191
imp 1372 1272
imp 1404 89
imp 1405 89
imp 1348 1406
imp 1407 89
imp 1408 89
imp 1313 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1311 1423
imp 1424 89
imp 1403 1425
imp 1426 89
imp 1427 104
imp 1402 1428
all 1429
all 1430
all 1431
all 1432
= 18 112
imp 1311 1434
imp 132 1306
imp 1436 89
imp 1435 1437
imp 1438 89
imp 1311 454
imp 132 191
imp 1441 89
imp 1440 1442
imp 1443 89
imp 1444 104
imp 1439 1445
all 1446
all 1447
all 1448
all 1449
+ 446 127
= 313 1451
imp 1452 89
all 1453
imp 1454 89
+ 127 112
= 313 1456
imp 1455 1457
+ 1451 1
= 1459 51
imp 1460 89
all 1461
imp 1462 89
imp 1463 191
imp 1464 89
imp 1458 1465
imp 1466 89
= 7 127
imp 1468 89
all 1469
imp 1470 89
= 17 0
imp 1471 1472
+ 597 112
= 1474 127
= 169 798
imp 1476 89
all 1477
imp 1478 89
imp 1479 297
all 1480
all 1481
* 1022 5
s 1483
= 1046 1484
imp 1485 89
all 1486
imp 1487 89
* 1 1484
+ 1489 446
= 17 1490
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1488 1495
imp 1496 89
imp 1497 89
imp 1482 1498
imp 1499 89
imp 1500 89
imp 258 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
= 637 1323
imp 1510 89
all 1511
imp 1512 89
+ 1328 127
= 17 1514
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
imp 1513 1519
imp 1520 89
imp 1521 89
imp 1320 1522
imp 1523 89
imp 1524 89
imp 258 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
* 59 590
= 1534 17
imp 1535 89
imp 1146 1536
imp 1537 89
imp 1538 89
imp 1533 1539
imp 1540 89
imp 1541 89
imp 1509 1542
imp 1543 89
imp 1544 89
imp 1475 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 710 1559
imp 1560 89
imp 1473 1561
imp 1562 89
imp 1563 89
imp 1467 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1457 89
all 1570
imp 1571 89
+ 112 17
= 313 1573
imp 1572 1574
+ 1456 1
= 1576 51
imp 1577 89
all 1578
imp 1579 89
imp 1580 191
imp 1581 89
imp 1575 1582
imp 1583 89
imp 501 1306
= 1312 127
imp 1509 1381
imp 1587 89
imp 1588 89
imp 1586 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 121 1603
imp 1604 89
imp 1585 1605
imp 1606 89
imp 1584 1607
imp 1569 1608
all 1609
all 1610
all 1611
all 1612
= 169 127
imp 1614 89
all 1615
imp 1616 89
imp 1617 191
= 128 17
imp 1619 89
all 1620
imp 1621 89
= 1474 446
= 1046 1224
imp 1624 89
all 1625
imp 1626 89
+ 1229 446
= 17 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 1627 1633
imp 1634 89
imp 1635 89
imp 1221 1636
imp 1637 89
imp 1638 89
imp 258 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
imp 1533 1272
imp 1648 89
imp 1649 89
imp 1647 1650
imp 1651 89
imp 1652 89
imp 1623 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
imp 1622 1667
imp 1668 89
imp 1618 1669
imp 1670 89
imp 1617 1472
imp 1647 1542
imp 1673 89
imp 1674 89
imp 1623 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 1622 1689
imp 1690 89
imp 1672 1691
imp 1692 89
= 740 446
imp 1694 89
all 1695
imp 1696 89
= 112 0
imp 1697 1698
+ 446 1
= 1700 112
imp 1701 89
all 1702
imp 1703 89
+ 765 112
= 1705 590
= 169 1047
imp 1707 89
all 1708
imp 1709 89
imp 1710 297
all 1711
all 1712
s 1179
* 1714 5
s 1715
= 637 1716
imp 1717 89
all 1718
imp 1719 89
* 1 1716
+ 1721 127
= 17 1722
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
imp 1720 1727
imp 1728 89
imp 1729 89
imp 1713 1730
imp 1731 89
imp 1732 89
imp 258 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
* 59 597
= 1742 17
imp 1743 89
imp 1146 1744
imp 1745 89
imp 1746 89
imp 1741 1747
imp 1748 89
imp 1749 89
imp 1214 1750
imp 1751 89
imp 1752 89
imp 1706 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1704 1767
imp 1768 89
imp 1699 1769
imp 1770 89
imp 1697 191
imp 1741 1272
imp 1773 89
imp 1774 89
imp 1214 1775
imp 1776 89
imp 1777 89
imp 1706 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1704 1792
imp 1793 89
imp 1772 1794
imp 1795 89
= 112 1
imp 1796 1797
imp 1771 1798
= 637 590
imp 1800 89
all 1801
imp 1802 89
imp 1803 1306
= 1030 127
imp 1805 89
all 1806
imp 1807 89
= 1035 597
imp 1112 1378
imp 1810 89
imp 1811 89
imp 1348 1812
imp 1813 89
imp 1814 89
imp 1809 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
imp 1808 1829
imp 1830 89
imp 1804 1831
imp 1832 89
imp 1803 191
imp 1112 1272
imp 1835 89
imp 1836 89
imp 1348 1837
imp 1838 89
imp 1839 89
imp 1809 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1808 1854
imp 1855 89
imp 1834 1856
imp 1857 89
imp 1858 104
imp 1833 1859
all 1860
= 1046 112
imp 1862 89
all 1863
imp 1864 89
imp 1865 1306
= 113 446
imp 1867 89
all 1868
imp 1869 89
= 1312 765
= 1046 1716
imp 1872 89
all 1873
imp 1874 89
+ 1721 446
= 17 1876
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
imp 1875 1881
imp 1882 89
imp 1883 89
imp 1713 1884
imp 1885 89
imp 1886 89
imp 258 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 1895 1381
imp 1896 89
imp 1897 89
imp 1871 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1870 1912
imp 1913 89
imp 1866 1914
imp 1915 89
imp 1865 191
imp 1895 1406
imp 1918 89
imp 1919 89
imp 1871 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1870 1934
imp 1935 89
imp 1917 1936
imp 1937 89
imp 1938 104
imp 1916 1939
all 1940
all 1941
hyp
spec 1432 5 1943
spec 1942 112 1944
spec 1861 17 1945
spec 1799 1 1946
+ 51 5
= 1948 1456
imp 1455 1949
imp 1463 1306
imp 1951 89
imp 1950 1952
imp 1953 89
+ 590 446
= 313 1955
imp 1956 89
all 1957
imp 1958 89
imp 1959 1452
+ 1955 1
= 1961 51
imp 1962 89
all 1963
imp 1964 89
imp 1965 191
imp 1966 89
imp 1960 1967
imp 1968 89
= 7 446
imp 1970 89
all 1971
imp 1972 89
imp 1973 1698
= 1700 5
imp 1975 89
all 1976
imp 1977 89
= 1705 127
imp 1509 1750
imp 1980 89
imp 1981 89
imp 1979 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1978 1996
imp 1997 89
imp 1974 1998
imp 1999 89
imp 2000 89
imp 1969 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
+ 597 590
= 313 2007
imp 2008 89
all 2009
imp 2010 89
imp 2011 1956
+ 2007 1
= 2013 51
imp 2014 89
all 2015
imp 2016 89
imp 2017 191
imp 2018 89
imp 2012 2019
imp 2020 89
= 7 590
imp 2022 89
all 2023
imp 2024 89
imp 2025 1028
= 1030 5
imp 2027 89
all 2028
imp 2029 89
= 1035 127
imp 1509 1155
imp 2032 89
imp 2033 89
imp 2031 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2030 2048
imp 2049 89
imp 2026 2050
imp 2051 89
imp 2052 89
imp 2021 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 1969 2000
imp 2058 2059
+ 765 597
= 313 2061
imp 2062 89
all 2063
imp 2064 89
imp 2065 2008
+ 2061 1
= 2067 51
imp 2068 89
all 2069
imp 2070 89
imp 2071 191
imp 2072 89
imp 2066 2073
imp 2074 89
= 7 597
imp 2076 89
all 2077
imp 2078 89
imp 2079 1472
+ 597 1
= 2081 5
imp 2082 89
all 2083
imp 2084 89
+ 1036 112
= 2086 127
= 637 1050
imp 2088 89
all 2089
imp 2090 89
+ 1055 127
= 17 2092
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
imp 2091 2097
imp 2098 89
imp 2099 89
imp 1045 2100
imp 2101 89
imp 2102 89
imp 258 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2111 1539
imp 2112 89
imp 2113 89
imp 1509 2114
imp 2115 89
imp 2116 89
imp 2087 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2085 2131
imp 2132 89
imp 2080 2133
imp 2134 89
imp 2135 89
imp 2075 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2025 1306
imp 1509 1812
imp 2143 89
imp 2144 89
imp 2031 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2030 2159
imp 2160 89
imp 2142 2161
imp 2162 89
imp 2021 2163
imp 2141 2164
all 2165
+ 798 127
= 313 2167
imp 2168 89
all 2169
imp 2170 89
= 313 1705
imp 2171 2172
+ 2167 1
= 2174 51
imp 2175 89
all 2176
imp 2177 89
imp 2178 191
imp 2179 89
imp 2173 2180
imp 2181 89
imp 2182 1564
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2172 89
all 2188
imp 2189 89
+ 597 17
= 313 2191
imp 2190 2192
+ 1705 1
= 2194 51
imp 2195 89
all 2196
imp 2197 89
imp 2198 191
imp 2199 89
imp 2193 2200
imp 2201 89
imp 2202 1607
imp 2187 2203
all 2204
all 2205
spec 1612 127 1943
spec 2206 112 2207
spec 2166 17 2208
spec 2060 5 2209
mp 2006 2210 1943
mp 1954 2211 1943
mp 1693 1947 2212
mp 1671 2213 1943
intro 2214
intro 2215
intro 2216
gen 2217
gen 2218
gen 2219
gen 2220
gen 2221
intro 2222
= 1948 1451
imp 1959 2224
imp 1965 1306
imp 2226 89
imp 2225 2227
imp 2228 89
imp 1969 104
imp 2229 2230
= 1948 1955
imp 2011 2232
imp 2017 1306
imp 2234 89
imp 2233 2235
imp 2236 89
imp 2021 104
imp 2237 2238
all 2239
= 113 2061
imp 2241 89
all 2242
imp 2243 89
= 18 2007
imp 2244 2245
= 2067 112
imp 2247 89
all 2248
imp 2249 89
imp 2250 1306
imp 2251 89
imp 2246 2252
imp 2253 89
= 25 2007
imp 2244 2255
imp 2250 191
imp 2257 89
imp 2256 2258
imp 2259 89
imp 2260 104
imp 2254 2261
all 2262
all 2263
spec 1449 1456 1943
spec 2264 51 2265
spec 2240 1 2266
spec 2231 5 2267
mp 1467 2268 1943
mp 1954 2269 1943
subst 2000 1 5 2270 1943
intro 2271
mp 1563 1943 1943
intro 2273
intro 2274
mp 1565 1943 2275
intro 2276
dne 2277
mp 1563 2272 2278
intro 2279
mp 1467 1943 1943
intro 2281
intro 2282
mp 1565 1943 2283
intro 2284
dne 2285
mp 1467 2280 2286
intro 2287
mp 1566 2288 1943
mp 1693 1943 2289
intro 2290
gen 2291
mp 1568 1943 2292
intro 2293
dne 2294
intro 2295
intro 2296
gen 2297
gen 2298
gen 2299
gen 2300
mp 1613 2223 2301
intro 2302
imp 132 89
= 18 25
+ 1 112
= 2306 13
= 112 5
imp 2307 2308
all 2309
spec 46 5 1943
spec 2310 1 2311
spec 44 17 2312
= 1573 1
= 1 135
mp 1440 1943 1943
intro 2316
intro 2317
mp 1443 1943 2318
intro 2319
dne 2320
imp 1978 89
= 8 446
imp 2323 89
all 2324
imp 2325 89
imp 2322 2326
spec 206 112 1943
spec 2327 17 2328
mp 2304 2329 1943
mp 1311 2321 2330
refl 25
law 2332
subst 2315 25 112 2331 2333
mp 1435 1943 1943
intro 2335
intro 2336
mp 1438 1943 2337
intro 2338
dne 2339
mp 1311 2340 2330
subst 2314 112 25 2334 2341
mp 2305 2313 2342
mp 104 1943 2343
intro 2344
= 17 1
= 1 5
mp 1441 1943 1943
intro 2348
intro 2349
mp 1443 1943 2350
intro 2351
dne 2352
mp 132 2353 1943
refl 1
law 2355
subst 2347 1 0 2354 2356
mp 1436 1943 1943
intro 2358
intro 2359
mp 1438 1943 2360
intro 2361
dne 2362
mp 132 2363 1943
subst 2346 0 1 2357 2364
mp 104 1943 2365
intro 2366
mp 2304 2345 2367
intro 2368
dne 2369
intro 2370
intro 2371
gen 2372
gen 2373
gen 2374
gen 2375
mp 1450 2303 2376
intro 2377
imp 1305 89
= 1046 5
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 2384 2326
spec 240 112 1943
spec 2385 17 2386
mp 2379 2387 1943
= 740 1224
imp 2389 89
all 2390
imp 2391 89
+ 1229 112
= 17 2393
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
imp 2392 2398
imp 2399 89
imp 2400 89
imp 1221 2401
imp 2402 89
imp 2403 89
imp 258 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
all 2413
spec 892 127 1943
= 112 17
= 127 112
imp 1146 89
all 2418
spec 892 17 1943
= 446 127
= 69 193
imp 2422 89
all 2423
= 59 0
imp 2425 89
spec 198 59 1943
= 0 59
= 0 1
imp 2429 89
imp 326 2430
spec 189 0 1943
spec 2431 59 2432
= 313 148
imp 2434 89
all 2435
imp 2436 89
imp 326 2437
imp 571 2438
spec 333 5 1943
spec 2439 1 2440
= 740 1323
imp 2442 89
all 2443
imp 2444 89
+ 1328 112
= 17 2446
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
imp 2445 2451
imp 2452 89
imp 2453 89
imp 1320 2454
imp 2455 89
imp 2456 89
imp 258 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2465 326
spec 991 590 1943
spec 2466 5 2467
mp 1372 2468 1943
mp 322 2441 2469
= 740 1484
imp 2471 89
all 2472
imp 2473 89
+ 1489 112
= 17 2475
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
imp 2474 2480
imp 2481 89
imp 2482 89
imp 1482 2483
imp 2484 89
imp 2485 89
imp 258 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 326
spec 991 112 1943
spec 2495 1 2496
mp 1146 2497 1943
mp 326 2470 2498
mp 330 2433 2499
= 1 69
refl 59
law 2502
subst 2501 59 0 1943 2503
mp 2428 2500 2504
intro 2505
mp 2426 2427 2506
= 590 446
* 590 193
* 446 193
= 2509 2510
* 597 193
= 2512 2509
= 597 590
imp 2513 2514
* 765 193
= 2516 221
= 765 5
imp 2517 2518
all 2519
spec 229 590 1943
spec 2520 446 2521
spec 2515 1 2522
* 597 1
* 590 1
= 2524 2525
* 597 430
= 2527 1
* 69 590
* 446 69
* 430 597
= 2531 1
= 127 1
* 69 446
* 430 590
= 2535 1
* 17 446
* 5 2537
* 590 430
= 1 2539
= 2539 1
* 5 17
* 446 2542
* 17 112
* 590 2544
= 2545 1
* 446 17
* 5 2547
* 590 112
* 17 2549
= 2550 70
* 1 590
= 2525 2552
spec 66 446 1943
spec 2553 17 2554
refl 2548
law 2556
subst 2551 2547 2537 2555 2557
* 5 446
* 2559 17
* 17 590
* 2561 1
* 17 2525
= 2562 2563
* 148 1
* 112 59
= 2565 2566
all 2567
spec 86 5 1943
spec 2568 446 2569
spec 2564 17 2570
* 446 5
* 2572 17
* 590 17
* 2574 112
* 1 112
= 2575 2576
spec 2553 5 2554
refl 2573
law 2579
subst 2577 2572 2559 2578 2580
= 1 2575
* 2574 1
* 590 70
= 2583 2584
* 597 5
* 2586 1
* 597 59
= 2587 2588
all 2589
spec 86 446 1943
spec 2590 5 2591
spec 2585 17 2592
subst 2582 2573 2543 2593 2580
subst 2546 2573 2560 2581 2594
subst 2546 2560 2548 2571 2595
subst 2546 2548 2538 2558 2596
= 2539 2525
= 335 2576
spec 66 17 1943
spec 2599 5 2600
refl 2530
law 2602
subst 2598 69 2542 2601 2603
subst 2541 2543 2538 2597 2604
subst 2540 2530 2538 2605 2603
* 2542 446
* 2544 1
* 17 335
= 2608 2609
spec 2568 17 2569
spec 2610 446 2611
= 2535 2552
refl 2534
law 2614
subst 2613 69 2542 2601 2615
subst 2536 2607 2538 2612 2616
subst 2536 2538 2530 2606 2617
= 1 2535
= 637 1484
imp 2620 89
all 2621
imp 2622 89
+ 1489 127
= 17 2624
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
imp 2623 2629
imp 2630 89
imp 2631 89
imp 1482 2632
imp 2633 89
imp 2634 89
imp 258 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
+ 848 1
= 2644 1716
imp 2645 89
all 2646
imp 2647 89
+ 1721 590
= 17 2649
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
imp 2648 2654
imp 2655 89
imp 2656 89
imp 1713 2657
imp 2658 89
imp 2659 89
imp 258 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
+ 597 127
= 2669 765
+ 1187 1
= 2671 765
imp 2672 89
all 2673
imp 2674 89
= 446 0
imp 2675 2676
+ 765 1
= 2678 798
imp 2679 89
all 2680
imp 2681 89
+ 1179 112
= 2683 1084
v n17
= 169 2685
imp 2686 89
all 2687
imp 2688 89
imp 2689 297
all 2690
all 2691
s 1038
* 2693 5
s 2694
= 1046 2695
imp 2696 89
all 2697
imp 2698 89
* 1 2695
+ 2700 446
= 17 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
imp 2699 2706
imp 2707 89
imp 2708 89
imp 2692 2709
imp 2710 89
imp 2711 89
imp 258 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
v n16
= 169 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 297
all 2726
all 2727
s 1076
* 2729 5
s 2730
= 637 2731
imp 2732 89
all 2733
imp 2734 89
* 1 2731
+ 2736 127
= 17 2737
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
imp 2735 2742
imp 2743 89
imp 2744 89
imp 2728 2745
imp 2746 89
imp 2747 89
imp 258 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
* 59 798
= 2757 17
imp 2758 89
imp 1146 2759
imp 2760 89
imp 2761 89
imp 2756 2762
imp 2763 89
imp 2764 89
imp 2720 2765
imp 2766 89
imp 2767 89
imp 2684 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2682 2782
imp 2783 89
imp 2677 2784
imp 2785 89
+ 1321 1
= 2787 798
imp 2788 89
all 2789
imp 2790 89
= 590 0
imp 2791 2792
+ 798 1
= 2794 1036
imp 2795 89
all 2796
imp 2797 89
+ 1084 112
= 2799 1047
v n18
= 169 2801
imp 2802 89
all 2803
imp 2804 89
imp 2805 297
all 2806
all 2807
s 2721
* 2809 5
s 2810
= 1046 2811
imp 2812 89
all 2813
imp 2814 89
* 1 2811
+ 2816 446
= 17 2817
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
imp 2815 2822
imp 2823 89
imp 2824 89
imp 2808 2825
imp 2826 89
imp 2827 89
imp 258 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
= 637 2695
imp 2837 89
all 2838
imp 2839 89
+ 2700 127
= 17 2841
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 2840 2846
imp 2847 89
imp 2848 89
imp 2692 2849
imp 2850 89
imp 2851 89
imp 258 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
* 59 1036
= 2861 17
imp 2862 89
imp 1146 2863
imp 2864 89
imp 2865 89
imp 2860 2866
imp 2867 89
imp 2868 89
imp 2836 2869
imp 2870 89
imp 2871 89
imp 2800 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2798 2886
imp 2887 89
imp 2793 2888
imp 2889 89
+ 765 446
= 2891 798
= 1023 1087
imp 2893 89
all 2894
imp 2895 89
+ 1092 597
= 17 2897
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
imp 2896 2902
imp 2903 89
imp 2904 89
imp 1083 2905
imp 2906 89
imp 2907 89
imp 258 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
* 335 590
= 2917 127
imp 2412 2918
imp 2668 2919
imp 2916 2920
imp 2892 2921
imp 2890 2922
+ 1714 1
= 2924 1036
imp 2925 89
all 2926
imp 2927 89
= 597 0
imp 2928 2929
+ 1036 1
= 2931 1179
imp 2932 89
all 2933
imp 2934 89
+ 1047 112
= 2936 1076
v n19
= 169 2938
imp 2939 89
all 2940
imp 2941 89
imp 2942 297
all 2943
all 2944
s 2685
* 2946 5
s 2947
= 1046 2948
imp 2949 89
all 2950
imp 2951 89
* 1 2948
+ 2953 446
= 17 2954
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
imp 2952 2959
imp 2960 89
imp 2961 89
imp 2945 2962
imp 2963 89
imp 2964 89
imp 258 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
= 637 2811
imp 2974 89
all 2975
imp 2976 89
+ 2816 127
= 17 2978
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 2977 2983
imp 2984 89
imp 2985 89
imp 2808 2986
imp 2987 89
imp 2988 89
imp 258 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
* 59 1179
= 2998 17
imp 2999 89
imp 1146 3000
imp 3001 89
imp 3002 89
imp 2997 3003
imp 3004 89
imp 3005 89
imp 2973 3006
imp 3007 89
imp 3008 89
imp 2937 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 2935 3023
imp 3024 89
imp 2930 3025
imp 3026 89
+ 798 590
= 3028 1036
+ 1222 1
= 3030 1050
imp 3031 89
all 3032
imp 3033 89
+ 1055 765
= 17 3035
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
imp 3034 3040
imp 3041 89
imp 3042 89
imp 1045 3043
imp 3044 89
imp 3045 89
imp 258 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
= 740 1189
imp 3055 89
all 3056
imp 3057 89
+ 1194 112
= 17 3059
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
imp 3058 3064
imp 3065 89
imp 3066 89
imp 1186 3067
imp 3068 89
imp 3069 89
imp 258 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
= 1742 446
imp 3078 3079
imp 1112 3080
imp 3054 3081
imp 3029 3082
imp 3027 3083
all 3084
+ 1085 1
= 3086 1179
imp 3087 89
all 3088
imp 3089 89
= 765 0
imp 3090 3091
+ 1179 1
= 3093 1084
imp 3094 89
all 3095
imp 3096 89
+ 1076 112
= 3098 1038
v n20
= 169 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 297
all 3105
all 3106
s 2801
* 3108 5
s 3109
= 1046 3110
imp 3111 89
all 3112
imp 3113 89
* 1 3110
+ 3115 446
= 17 3116
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
imp 3114 3121
imp 3122 89
imp 3123 89
imp 3107 3124
imp 3125 89
imp 3126 89
imp 258 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
= 637 2948
imp 3136 89
all 3137
imp 3138 89
+ 2953 127
= 17 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
imp 3139 3145
imp 3146 89
imp 3147 89
imp 2945 3148
imp 3149 89
imp 3150 89
imp 258 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
* 59 1084
= 3160 17
imp 3161 89
imp 1146 3162
imp 3163 89
imp 3164 89
imp 3159 3165
imp 3166 89
imp 3167 89
imp 3135 3168
imp 3169 89
imp 3170 89
imp 3099 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3097 3185
imp 3186 89
imp 3092 3187
imp 3188 89
+ 1036 597
= 3190 1179
= 1046 2731
imp 3192 89
all 3193
imp 3194 89
+ 2736 446
= 17 3196
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
imp 3195 3201
imp 3202 89
imp 3203 89
imp 2728 3204
imp 3205 89
imp 3206 89
imp 258 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 2465 1148
imp 2111 3216
imp 3215 3217
imp 3191 3218
imp 3189 3219
all 3220
all 3221
+ 1048 1
= 3223 1084
imp 3224 89
all 3225
imp 3226 89
= 798 0
imp 3227 3228
+ 1084 1
= 3230 1047
imp 3231 89
all 3232
imp 3233 89
+ 1038 112
= 3235 2721
v n21
= 169 3237
imp 3238 89
all 3239
imp 3240 89
imp 3241 297
all 3242
all 3243
s 2938
* 3245 5
s 3246
= 1046 3247
imp 3248 89
all 3249
imp 3250 89
* 1 3247
+ 3252 446
= 17 3253
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
imp 3251 3258
imp 3259 89
imp 3260 89
imp 3244 3261
imp 3262 89
imp 3263 89
imp 258 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
= 637 3110
imp 3273 89
all 3274
imp 3275 89
+ 3115 127
= 17 3277
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
imp 3276 3282
imp 3283 89
imp 3284 89
imp 3107 3285
imp 3286 89
imp 3287 89
imp 258 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
* 59 1047
= 3297 17
imp 3298 89
imp 1146 3299
imp 3300 89
imp 3301 89
imp 3296 3302
imp 3303 89
imp 3304 89
imp 3272 3305
imp 3306 89
imp 3307 89
imp 3236 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3234 3322
imp 3323 89
imp 3229 3324
imp 3325 89
imp 1146 2758
imp 2756 3327
imp 2720 3328
imp 2684 3329
imp 3326 3330
all 3331
all 3332
all 3333
+ 2729 1
= 3335 1047
imp 3336 89
all 3337
imp 3338 89
imp 3339 1028
+ 1047 1
= 3341 1076
imp 3342 89
all 3343
imp 3344 89
+ 2721 112
= 3346 2685
v n22
= 169 3348
imp 3349 89
all 3350
imp 3351 89
imp 3352 297
all 3353
all 3354
s 3100
* 3356 5
s 3357
= 1046 3358
imp 3359 89
all 3360
imp 3361 89
* 1 3358
+ 3363 446
= 17 3364
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
imp 3362 3369
imp 3370 89
imp 3371 89
imp 3355 3372
imp 3373 89
imp 3374 89
imp 258 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
= 637 3247
imp 3384 89
all 3385
imp 3386 89
+ 3252 127
= 17 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 3387 3393
imp 3394 89
imp 3395 89
imp 3244 3396
imp 3397 89
imp 3398 89
imp 258 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 3407 1152
imp 3408 89
imp 3409 89
imp 3383 3410
imp 3411 89
imp 3412 89
imp 3347 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3345 3427
imp 3428 89
imp 3340 3429
imp 3430 89
imp 2860 1252
imp 2836 3432
imp 2800 3433
imp 3431 3434
all 3435
all 3436
all 3437
all 3438
+ 2693 1
= 3440 590
imp 3441 89
all 3442
imp 3443 89
imp 3444 1028
= 1030 1038
imp 3446 89
all 3447
imp 3448 89
= 1035 2801
v n23
= 169 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 297
all 3456
all 3457
s 3237
* 3459 5
s 3460
= 1046 3461
imp 3462 89
all 3463
imp 3464 89
* 1 3461
+ 3466 446
= 17 3467
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
imp 3465 3472
imp 3473 89
imp 3474 89
imp 3458 3475
imp 3476 89
imp 3477 89
imp 258 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 1155
imp 3487 89
imp 3488 89
imp 3450 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3449 3503
imp 3504 89
imp 3445 3505
imp 3506 89
= 1177 1076
imp 2973 1253
imp 3508 3509
imp 3507 3510
all 3511
all 3512
all 3513
all 3514
all 3515
spec 1262 765 1943
spec 3516 597 3517
spec 3439 446 3518
spec 3334 127 3519
spec 3222 112 3520
spec 3085 17 3521
spec 2923 5 3522
mp 2786 3523 1943
mp 2670 3524 1943
mp 2668 3525 1943
mp 1348 3526 1943
mp 2643 3527 1943
subst 2619 2534 112 3528 2615
subst 2533 2534 2530 2618 3529
imp 2675 2792
imp 2756 2866
imp 3532 89
imp 3533 89
imp 2720 3534
imp 3535 89
imp 3536 89
imp 2684 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 2682 3551
imp 3552 89
imp 3531 3553
imp 3554 89
imp 2791 2929
imp 2860 3003
imp 3557 89
imp 3558 89
imp 2836 3559
imp 3560 89
imp 3561 89
imp 2800 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 2798 3576
imp 3577 89
imp 3556 3578
imp 3579 89
* 335 597
= 3581 127
imp 2412 3582
imp 2668 3583
imp 2916 3584
imp 2892 3585
imp 3580 3586
imp 2928 3091
imp 2997 3165
imp 3589 89
imp 3590 89
imp 2973 3591
imp 3592 89
imp 3593 89
imp 2937 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 2935 3608
imp 3609 89
imp 3588 3610
imp 3611 89
= 1147 446
imp 3078 3613
imp 1112 3614
imp 3054 3615
imp 3029 3616
imp 3612 3617
all 3618
imp 3090 3228
imp 3159 3302
imp 3621 89
imp 3622 89
imp 3135 3623
imp 3624 89
imp 3625 89
imp 3099 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 3097 3640
imp 3641 89
imp 3620 3642
imp 3643 89
imp 2465 2758
imp 2111 3645
imp 3215 3646
imp 3191 3647
imp 3644 3648
all 3649
all 3650
= 1036 0
imp 3227 3652
* 59 1076
= 3654 17
imp 3655 89
imp 1146 3656
imp 3657 89
imp 3658 89
imp 3296 3659
imp 3660 89
imp 3661 89
imp 3272 3662
imp 3663 89
imp 3664 89
imp 3236 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3234 3679
imp 3680 89
imp 3653 3681
imp 3682 89
imp 1146 2862
imp 2756 3684
imp 2720 3685
imp 2684 3686
imp 3683 3687
all 3688
all 3689
all 3690
spec 3439 590 3518
spec 3691 127 3692
spec 3651 112 3693
spec 3619 17 3694
spec 3587 5 3695
mp 3555 3696 1943
mp 2670 3697 1943
mp 2668 3698 1943
mp 1348 3699 1943
mp 2643 3700 1943
subst 2532 112 2530 3530 3701
* 5 2561
= 1 2531
* 2542 590
spec 2610 590 2611
* 1 597
= 2531 3707
refl 2529
law 3709
subst 3708 69 2542 2601 3710
subst 2532 3705 3703 3706 3711
subst 3704 2529 3703 3712 3710
* 590 2542
* 597 2544
= 3715 1
* 5 2574
* 597 112
* 17 3718
= 3719 70
= 2524 3707
spec 66 590 1943
spec 3721 17 3722
refl 3717
law 3724
subst 3720 2574 2561 3723 3725
* 5 590
* 3727 17
* 17 597
* 3729 1
* 17 2524
= 3730 3731
spec 2568 590 2569
spec 3732 17 3733
* 590 5
* 3735 17
* 597 17
* 3737 112
= 3738 2576
spec 3721 5 3722
refl 3736
law 3741
subst 3739 3735 3727 3740 3742
= 1 3738
* 3737 1
* 597 70
= 3745 3746
* 765 5
* 3748 1
* 765 59
= 3749 3750
all 3751
spec 86 590 1943
spec 3752 5 3753
spec 3747 17 3754
subst 3744 3736 3714 3755 3742
subst 3716 3736 3728 3743 3756
subst 3716 3728 3717 3734 3757
subst 3716 3717 3703 3726 3758
= 2527 2524
* 590 69
refl 3761
law 3762
subst 3760 69 2542 2601 3763
subst 2528 3714 3703 3759 3764
subst 2528 3703 2529 3713 3765
subst 2528 2529 2530 3702 3766
subst 2526 69 193 1943 3767
mp 2511 2523 3768
mp 2508 1943 3769
intro 3770
gen 3771
mp 2424 2507 3772
intro 3773
dne 3774
mp 2421 1943 3775
intro 3776
gen 3777
mp 2419 2420 3778
intro 3779
dne 3780
mp 2417 1943 3781
intro 3782
gen 3783
mp 2414 2415 3784
intro 3785
dne 3786
mp 2416 1943 3787
intro 3788
gen 3789
mp 2414 2415 3790
intro 3791
dne 3792
mp 37 1943 3793
intro 3794
gen 3795
mp 1310 2388 3796
intro 3797
dne 3798
mp 104 1943 3799
intro 3800
= 1046 127
imp 3802 89
all 3803
imp 3804 89
imp 3805 191
= 128 446
imp 3807 89
all 3808
imp 3809 89
= 1474 765
imp 1895 1650
imp 3812 89
imp 3813 89
imp 3811 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3810 3828
imp 3829 89
imp 3806 3830
imp 3831 89
imp 3832 191
imp 3805 3833
= 2644 17
imp 3835 89
all 3836
imp 3837 89
imp 3838 191
= 25 590
imp 3840 89
all 3841
imp 3842 89
= 1177 798
= 1046 1087
imp 3845 89
all 3846
imp 3847 89
+ 1092 446
= 17 3849
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
imp 3848 3854
imp 3855 89
imp 3856 89
imp 1083 3857
imp 3858 89
imp 3859 89
imp 258 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 1275
imp 3869 89
imp 3870 89
imp 3844 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3843 3885
imp 3886 89
imp 3839 3887
imp 3888 89
imp 3889 191
imp 3838 3890
all 3891
spec 1300 112 1943
spec 3892 17 3893
spec 3834 1 3894
mp 1305 3895 1943
mp 1427 3896 1943
subst 2347 1 0 3897 2356
spec 3834 5 3894
mp 1305 3899 1943
mp 1402 3900 1943
subst 2346 0 1 3898 3901
mp 104 1943 3902
intro 3903
mp 2379 3801 3904
intro 3905
dne 3906
intro 3907
intro 3908
gen 3909
gen 3910
gen 3911
gen 3912
mp 1433 2378 3913
intro 3914
mp 1268 1943 1943
intro 3916
intro 3917
mp 1295 1943 3918
intro 3919
dne 3920
mp 1267 3921 1943
intro 3922
intro 3923
gen 3924
gen 3925
gen 3926
mp 1301 3915 3927
intro 3928
mp 1173 1943 1943
intro 3930
intro 3931
mp 1175 1943 3932
intro 3933
dne 3934
spec 1032 112 1943
mp 1178 3936 1943
intro 3937
mp 1034 3935 3938
= 2534 112
= 2535 127
* 127 112
* 3942 597
= 3943 446
* 446 127
* 3945 765
= 3946 590
* 590 446
* 3948 798
= 3949 1
= 1 597
= 2671 1050
imp 3952 89
all 3953
imp 3954 89
+ 1055 798
= 17 3956
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
imp 3955 3961
imp 3962 89
imp 3963 89
imp 1045 3964
imp 3965 89
imp 3966 89
imp 258 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
= 2787 2731
imp 3976 89
all 3977
imp 3978 89
+ 2736 1036
= 17 3980
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
imp 3979 3985
imp 3986 89
imp 3987 89
imp 2728 3988
imp 3989 89
imp 3990 89
imp 258 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
= 740 2731
imp 4000 89
all 4001
imp 4002 89
+ 2736 112
= 17 4004
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
imp 4003 4009
imp 4010 89
imp 4011 89
imp 2728 4012
imp 4013 89
imp 4014 89
imp 258 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
= 597 1
imp 4023 4024
imp 3999 4025
= 740 2695
imp 4027 89
all 4028
imp 4029 89
+ 2700 112
= 17 4031
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
imp 4030 4036
imp 4037 89
imp 4038 89
imp 2692 4039
imp 4040 89
imp 4041 89
imp 258 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 4050 104
imp 2860 4051
all 4052
spec 1020 1036 1943
spec 4053 590 4054
spec 4026 17 4055
mp 3975 4056 1943
mp 1075 4057 1943
refl 590
law 4059
subst 3951 590 17 4058 4060
* 1 446
* 4062 798
= 4063 112
= 1 590
= 3030 1087
imp 4066 89
all 4067
imp 4068 89
+ 1092 765
= 17 4070
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
imp 4069 4075
imp 4076 89
imp 4077 89
imp 1083 4078
imp 4079 89
imp 4080 89
imp 258 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
= 740 1050
imp 4090 89
all 4091
imp 4092 89
+ 1055 112
= 17 4094
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 4093 4099
imp 4100 89
imp 4101 89
imp 1045 4102
imp 4103 89
imp 4104 89
imp 258 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
= 590 1
imp 4113 4114
imp 3975 4115
imp 4023 104
imp 2756 4117
all 4118
spec 1020 798 1943
spec 4119 446 4120
spec 4116 5 4121
mp 4089 4122 1943
mp 1112 4123 1943
refl 446
law 4125
subst 4065 446 5 4124 4126
* 70 798
= 4128 112
= 1 446
= 1023 1323
imp 4131 89
all 4132
imp 4133 89
+ 1328 597
= 17 4135
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
imp 4134 4140
imp 4141 89
imp 4142 89
imp 1320 4143
imp 4144 89
imp 4145 89
imp 258 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
= 3030 1716
imp 4155 89
all 4156
imp 4157 89
+ 1721 765
= 17 4159
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
imp 4158 4164
imp 4165 89
imp 4166 89
imp 1713 4167
imp 4168 89
imp 4169 89
imp 258 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
= 740 1716
imp 4179 89
all 4180
imp 4181 89
+ 1721 112
= 17 4183
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
imp 4182 4188
imp 4189 89
imp 4190 89
imp 1713 4191
imp 4192 89
imp 4193 89
imp 258 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
= 446 1
imp 4202 4203
imp 4178 4204
= 740 1087
imp 4206 89
all 4207
imp 4208 89
+ 1092 112
= 17 4210
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
imp 4209 4215
imp 4216 89
imp 4217 89
imp 1083 4218
imp 4219 89
imp 4220 89
imp 258 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 104
imp 1112 4230
all 4231
spec 1020 597 1943
spec 4232 127 4233
spec 4205 1 4234
mp 4154 4235 1943
imp 589 297
all 4237
all 4238
* 380 5
s 4240
= 637 4241
imp 4242 89
all 4243
imp 4244 89
* 1 4241
+ 4246 127
= 17 4247
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 4245 4252
imp 4253 89
imp 4254 89
imp 4239 4255
imp 4256 89
imp 4257 89
imp 258 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
+ 798 597
= 1035 4267
+ 1 127
+ 1 765
= 4269 4270
= 127 765
imp 4271 4272
+ 1 446
= 4274 13
= 446 5
imp 4275 4276
all 4277
spec 46 112 1943
spec 4278 597 4279
spec 4273 798 4280
+ 1036 127
= 4282 1
+ 1036 765
= 1 4284
refl 4267
law 4286
subst 4285 4267 1036 1943 4287
subst 4283 1036 4267 4288 1943
mp 4268 4281 4289
subst 4266 112 597 4290 1943
mp 2465 4236 4291
refl 127
law 4293
subst 4130 127 1 4292 4294
subst 4129 1 127 4295 1943
subst 4064 5 446 4127 4296
subst 3950 17 590 4061 4297
intro 4298
mp 1148 1943 1943
intro 4300
intro 4301
mp 1150 1943 4302
intro 4303
dne 4304
mp 1148 4299 4305
intro 4306
mp 1146 1943 1943
intro 4308
intro 4309
mp 1150 1943 4310
intro 4311
dne 4312
mp 1146 4307 4313
intro 4314
mp 1151 1943 1943
intro 4316
intro 4317
mp 1153 1943 4318
intro 4319
dne 4320
mp 1151 4315 4321
intro 4322
mp 1112 1943 1943
intro 4324
intro 4325
mp 1153 1943 4326
intro 4327
dne 4328
mp 1112 4323 4329
intro 4330
mp 1154 1943 1943
intro 4332
intro 4333
mp 1156 1943 4334
intro 4335
dne 4336
mp 1154 4331 4337
intro 4338
mp 1075 1943 1943
intro 4340
intro 4341
mp 1156 1943 4342
intro 4343
dne 4344
mp 1075 4339 4345
intro 4346
mp 1157 1943 1943
intro 4348
intro 4349
mp 1159 1943 4350
intro 4351
dne 4352
mp 1157 4347 4353
intro 4354
mp 1037 1943 1943
intro 4356
intro 4357
mp 1159 1943 4358
intro 4359
dne 4360
mp 1037 4355 4361
intro 4362
mp 1160 4363 1943
mp 3947 1943 4364
intro 4365
gen 4366
mp 1162 1943 4367
intro 4368
dne 4369
mp 3944 1943 4370
intro 4371
gen 4372
mp 1165 1943 4373
intro 4374
dne 4375
mp 3941 1943 4376
intro 4377
gen 4378
mp 1168 1943 4379
intro 4380
dne 4381
mp 3940 1943 4382
intro 4383
gen 4384
mp 1171 3939 4385
intro 4386
dne 4387
intro 4388
intro 4389
intro 4390
intro 4391
intro 4392
gen 4393
gen 4394
gen 4395
gen 4396
gen 4397
gen 4398
gen 4399
mp 1263 3929 4400
intro 4401
= 169 1022
imp 4403 89
all 4404
imp 4405 89
imp 4406 297
all 4407
all 4408
s 638
* 4410 5
s 4411
= 637 4412
imp 4413 89
all 4414
imp 4415 89
* 1 4412
+ 4417 127
= 17 4418
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
imp 4416 4423
imp 4424 89
imp 4425 89
imp 4409 4426
imp 4427 89
imp 4428 89
imp 258 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
= 740 4412
imp 4438 89
all 4439
imp 4440 89
+ 4417 112
= 17 4442
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
imp 4441 4447
imp 4448 89
imp 4449 89
imp 4409 4450
imp 4451 89
imp 4452 89
imp 258 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 4461 104
imp 4437 4462
all 4463
all 4464
imp 1020 4465
all 4466
= 637 245
imp 4468 89
all 4469
imp 4470 89
+ 250 127
= 17 4472
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
imp 4471 4477
imp 4478 89
imp 4479 89
imp 300 4480
imp 4481 89
imp 4482 89
imp 258 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
imp 917 104
imp 4491 4492
all 4493
all 4494
ind 1020
spec 919 1 1943
mp 917 4497 1943
subst 2347 1 51 4498 2356
spec 919 5 1943
mp 4491 4500 1943
subst 2346 51 1 4499 4501
intro 4502
intro 4503
gen 4504
gen 4505
mp 4495 4496 4506
= 17 385
imp 4508 89
imp 1146 4509
imp 4510 89
imp 4511 89
all 4512
= 169 1222
imp 4514 89
all 4515
imp 4516 89
imp 4517 297
all 4518
all 4519
s 848
* 4521 5
s 4522
= 740 4523
imp 4524 89
all 4525
imp 4526 89
* 1 4523
+ 4528 112
= 17 4529
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
imp 4527 4534
imp 4535 89
imp 4536 89
imp 4520 4537
imp 4538 89
imp 4539 89
imp 258 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
= 5 646
imp 4549 89
imp 2494 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
imp 4548 4555
spec 988 17 1943
spec 4556 5 4557
mp 4437 4558 1943
= 17 646
imp 4560 89
imp 2494 4561
imp 4562 89
imp 4563 89
all 4564
= 637 4523
imp 4566 89
all 4567
imp 4568 89
+ 4528 127
= 17 4570
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
imp 4569 4575
imp 4576 89
imp 4577 89
imp 4520 4578
imp 4579 89
imp 4580 89
imp 258 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
= 169 1187
imp 4590 89
all 4591
imp 4592 89
imp 4593 297
all 4594
all 4595
s 1022
* 4597 5
s 4598
= 740 4599
imp 4600 89
all 4601
imp 4602 89
* 1 4599
+ 4604 112
= 17 4605
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
imp 4603 4610
imp 4611 89
imp 4612 89
imp 4596 4613
imp 4614 89
imp 4615 89
imp 258 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
* 638 1
= 5 4625
imp 4626 89
imp 2412 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4624 4632
spec 988 112 1943
spec 4633 5 4634
mp 4589 4635 1943
* 638 17
= 4637 1
= 1 112
mp 4560 1943 1943
intro 4640
intro 4641
mp 4562 1943 4642
intro 4643
dne 4644
refl 17
law 4646
subst 4639 17 646 4645 4647
= 4637 4625
imp 2412 2346
imp 1647 4650
imp 3078 104
imp 1372 4652
all 4653
spec 4654 5 1943
spec 4651 1 4655
= 112 643
imp 4657 89
imp 2643 4658
mp 2643 1943 1943
intro 4660
intro 4661
mp 4659 1943 4662
intro 4663
dne 4664
mp 2643 4656 4665
mp 2494 1943 1943
intro 4667
intro 4668
mp 4562 1943 4669
intro 4670
dne 4671
mp 2494 4666 4672
refl 643
law 4674
subst 4649 5 1 4673 4675
subst 4638 646 17 4648 4676
mp 4657 1943 1943
intro 4678
intro 4679
mp 4659 1943 4680
intro 4681
dne 4682
subst 2533 643 17 4677 4683
mp 2416 1943 4684
intro 4685
gen 4686
mp 4565 4636 4687
intro 4688
dne 4689
mp 37 1943 4690
intro 4691
gen 4692
mp 4513 4559 4693
intro 4694
dne 4695
intro 4696
intro 4697
gen 4698
gen 4699
intro 4700
gen 4701
mp 4467 4507 4702
mp 1021 4402 4703
intro 4704
imp 944 326
all 4706
imp 991 4707
all 4708
imp 917 326
all 4710
ind 991
spec 317 0 1943
subst 326 51 1 4499 4713
intro 4714
gen 4715
mp 4711 4712 4716
= 5 385
imp 4718 89
imp 1146 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4461 4724
spec 988 5 1943
spec 4725 1 4726
mp 944 4727 1943
= 1 17
refl 5
law 4730
subst 4729 5 979 1943 4731
= 313 380
imp 4733 89
all 4734
imp 4735 89
= 313 636
imp 4737 89
all 4738
imp 4739 89
= 313 643
imp 4741 89
all 4742
imp 4743 89
imp 326 4744
imp 4740 4745
spec 333 168 1943
spec 4746 1 4747
spec 317 17 1943
mp 4736 4748 4749
imp 1146 326
spec 4751 1 1943
mp 978 4752 1943
mp 326 4750 4753
subst 326 979 5 4732 4754
intro 4755
mp 980 1943 1943
intro 4757
intro 4758
mp 982 1943 4759
intro 4760
dne 4761
mp 980 4756 4762
intro 4763
mp 978 1943 1943
intro 4765
intro 4766
mp 982 1943 4767
intro 4768
dne 4769
mp 978 4764 4770
intro 4771
mp 983 4772 1943
mp 322 1943 4773
intro 4774
gen 4775
mp 985 4728 4776
intro 4777
dne 4778
intro 4779
gen 4780
intro 4781
gen 4782
mp 4709 4717 4783
mp 992 4705 4784
intro 4785
imp 4513 89
= 112 646
imp 4788 89
imp 2494 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
s 4637
= 7 4795
imp 4796 89
all 4797
imp 4798 89
* 1 4795
+ 4800 5
= 112 4801
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 4799 4806
imp 4807 89
imp 4808 89
all 4809
= 446 270
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
imp 268 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
all 4820
spec 417 5 1943
spec 4821 1 4822
spec 415 112 4823
= 127 4625
imp 4825 89
imp 2412 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
spec 4829 1 1943
= 127 251
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 249 4837
imp 4838 89
= 590 270
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
imp 268 4844
imp 4845 89
= 590 289
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
imp 287 4851
imp 4852 89
imp 4846 4853
imp 1116 4854
all 4855
all 4856
= 169 1121
imp 4858 89
all 4859
imp 4860 89
+ 1126 17
= 127 4862
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
imp 4861 4867
imp 4868 89
imp 4869 89
imp 4857 4870
imp 4871 89
imp 4872 89
imp 4839 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
spec 2492 17 1943
* 51 17
s 4880
= 243 4881
imp 4882 89
all 4883
imp 4884 89
* 1 4881
+ 4886 51
= 112 4887
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
imp 4885 4892
imp 4893 89
* 281 127
s 4895
= 280 4896
imp 4897 89
all 4898
imp 4899 89
* 1 4896
+ 4901 278
= 446 4902
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
imp 4900 4907
imp 4908 89
imp 822 4909
imp 948 4910
all 4911
all 4912
imp 4913 4809
imp 4914 89
imp 4915 89
imp 4894 4916
imp 4917 89
spec 4876 5 1943
mp 4894 1943 1943
= 740 1222
imp 4921 89
all 4922
imp 4923 89
= 7 462
imp 4925 89
all 4926
imp 4927 89
* 1 462
+ 4929 5
= 590 4930
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
imp 4928 4935
imp 4936 89
+ 4241 1
s 380
* 4939 446
s 4940
= 4938 4941
imp 4942 89
all 4943
imp 4944 89
* 1 4941
+ 4946 4240
= 590 4947
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
imp 4945 4952
imp 4953 89
imp 4937 4954
imp 4924 4955
* 281 590
s 4957
= 280 4958
imp 4959 89
all 4960
imp 4961 89
* 1 4958
+ 4963 278
= 597 4964
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
imp 4962 4969
imp 4970 89
imp 606 4971
imp 4593 4972
all 4973
spec 4974 5 1943
spec 4956 1 4975
= 2081 1022
imp 4977 89
all 4978
imp 4979 89
= 740 765
imp 4981 89
all 4982
imp 4983 89
= 2678 5
imp 4985 89
all 4986
imp 4987 89
= 740 5
imp 4989 89
all 4990
imp 4991 89
imp 4988 4992
imp 4984 4993
= 637 17
imp 4995 89
all 4996
imp 4997 89
= 637 5
imp 4999 89
all 5000
imp 5001 89
imp 108 5002
imp 4998 5003
all 5004
spec 125 6 1943
spec 5005 590 5006
spec 4994 848 5007
mp 948 5008 1943
spec 102 590 1943
mp 4980 5009 5010
mp 4406 4976 5011
mp 822 5012 1943
intro 5013
intro 5014
gen 5015
gen 5016
mp 4913 1943 5017
mp 4808 5018 1943
intro 5019
mp 4915 4920 5020
intro 5021
mp 4918 4919 5022
intro 5023
mp 4878 4879 5024
intro 5025
mp 2494 1943 5026
+ 953 1
* 4410 17
s 5029
= 5028 5030
imp 5031 89
all 5032
imp 5033 89
* 1 5030
+ 5035 952
= 112 5036
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
imp 5034 5041
imp 5042 89
= 637 5030
imp 5044 89
all 5045
imp 5046 89
+ 5035 127
= 112 5048
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
imp 5047 5053
imp 5054 89
* 4521 112
s 5056
= 1046 5057
imp 5058 89
all 5059
imp 5060 89
* 1 5057
+ 5062 446
= 127 5063
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
imp 5061 5068
imp 5069 89
= 7 5057
imp 5071 89
all 5072
imp 5073 89
+ 5062 5
= 127 5075
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
imp 5074 5080
imp 5081 89
imp 5082 2533
imp 5070 5083
* 4597 127
s 5085
= 169 5086
imp 5087 89
all 5088
imp 5089 89
* 1 5086
+ 5091 17
= 446 5092
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
imp 5090 5097
imp 5098 89
= 7 5086
imp 5100 89
all 5101
imp 5102 89
+ 5091 5
= 446 5104
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 5103 5109
imp 5110 89
imp 5111 104
imp 5099 5112
all 5113
= 169 462
imp 5115 89
all 5116
imp 5117 89
+ 4929 17
= 590 5119
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
imp 5118 5124
imp 5125 89
imp 4937 104
imp 5126 5127
all 5128
all 5129
= 597 540
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
imp 538 5135
imp 5136 89
= 597 692
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
imp 691 5142
imp 5143 89
imp 5144 104
imp 5137 5145
all 5146
all 5147
all 5148
spec 705 17 1943
spec 5149 5 5150
spec 5130 636 5151
spec 5114 112 5152
spec 5084 646 5153
mp 5055 5154 1943
= 1046 638
imp 5156 89
all 5157
imp 5158 89
= 2644 848
imp 5160 89
all 5161
imp 5162 89
* 848 112
s 5164
= 7 5165
imp 5166 89
all 5167
imp 5168 89
* 1 5165
+ 5170 5
= 127 5171
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
imp 5169 5176
imp 5177 89
+ 1121 1
= 5179 5057
imp 5180 89
all 5181
imp 5182 89
+ 5062 1120
= 127 5184
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
imp 5183 5189
imp 5190 89
imp 5178 5191
imp 5163 5192
imp 4406 4910
all 5194
spec 5195 127 1943
spec 5193 1 5196
spec 92 636 1943
mp 5159 5197 5198
mp 4808 5199 1943
mp 5043 5155 5200
mp 4788 5027 5201
intro 5202
mp 4791 4832 5203
intro 5204
mp 4831 1943 5205
intro 5206
gen 5207
mp 4810 4824 5208
intro 5209
dne 5210
intro 5211
mp 932 1943 1943
intro 5213
intro 5214
mp 934 1943 5215
intro 5216
dne 5217
mp 932 5212 5218
intro 5219
mp 855 1943 1943
intro 5221
intro 5222
mp 934 1943 5223
intro 5224
dne 5225
mp 855 5220 5226
intro 5227
mp 935 1943 1943
intro 5229
intro 5230
mp 937 1943 5231
intro 5232
dne 5233
mp 935 5228 5234
intro 5235
mp 258 1943 1943
intro 5237
intro 5238
mp 937 1943 5239
intro 5240
dne 5241
mp 258 5236 5242
intro 5243
mp 938 5244 1943
mp 4794 1943 5245
intro 5246
gen 5247
mp 940 1943 5248
intro 5249
dne 5250
mp 4787 1943 5251
intro 5252
gen 5253
mp 943 1943 5254
intro 5255
dne 5256
intro 5257
gen 5258
gen 5259
mp 989 4786 5260
intro 5261
= 5 51
= 17 51
= 637 4881
imp 5265 89
all 5266
imp 5267 89
+ 4886 127
= 112 5269
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
imp 5268 5274
imp 5275 89
= 7 4881
imp 5277 89
all 5278
imp 5279 89
+ 4886 5
= 112 5281
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
imp 5280 5286
imp 5287 89
imp 5288 1797
imp 5276 5289
* 51 112
s 5291
= 169 5292
imp 5293 89
all 5294
imp 5295 89
* 1 5292
+ 5297 17
= 127 5298
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
imp 5296 5303
imp 5304 89
= 7 5292
imp 5306 89
all 5307
imp 5308 89
+ 5297 5
= 127 5310
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
imp 5309 5315
imp 5316 89
imp 5317 104
imp 5305 5318
all 5319
= 590 540
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 538 5325
imp 5326 89
= 590 692
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
imp 691 5332
imp 5333 89
imp 5334 104
imp 5327 5335
all 5336
all 5337
all 5338
spec 705 5 1943
spec 5339 1 5340
spec 703 0 5341
spec 5320 17 5342
spec 5290 51 5343
mp 905 5344 1943
mp 258 5345 1943
intro 5346
mp 905 1943 1943
intro 5348
intro 5349
mp 907 1943 5350
intro 5351
dne 5352
mp 905 5347 5353
intro 5354
mp 300 1943 1943
intro 5356
intro 5357
mp 907 1943 5358
intro 5359
dne 5360
mp 300 5355 5361
intro 5362
mp 908 1943 1943
intro 5364
intro 5365
mp 910 1943 5366
intro 5367
dne 5368
mp 908 5363 5369
intro 5370
mp 910 1943 5239
intro 5372
dne 5373
mp 258 5371 5374
intro 5375
mp 911 5376 1943
mp 5264 1943 5377
intro 5378
gen 5379
mp 913 1943 5380
intro 5381
dne 5382
mp 5263 1943 5383
intro 5384
gen 5385
mp 916 1943 5386
intro 5387
dne 5388
intro 5389
gen 5390
mp 920 5262 5391
intro 5392
imp 944 89
all 5394
imp 5395 89
imp 892 5396
all 5397
imp 917 89
all 5399
imp 5400 89
ind 892
spec 5399 51 1943
mp 312 5403 1943
intro 5404
mp 5401 5402 5405
imp 4461 89
all 5407
imp 5408 89
spec 5407 58 1943
* 638 112
s 5411
+ 5412 1
= 5413 4412
imp 5414 89
all 5415
imp 5416 89
+ 4417 5411
= 17 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 5417 5423
imp 5424 89
imp 5425 89
imp 4409 5426
imp 5427 89
imp 5428 89
imp 258 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
imp 978 5437
spec 888 5 1943
spec 5438 1 5439
mp 847 5440 1943
mp 886 5410 5441
intro 5442
mp 5409 1943 5443
intro 5444
gen 5445
mp 891 1943 5446
intro 5447
dne 5448
intro 5449
gen 5450
mp 5398 5406 5451
mp 893 5393 5452
intro 5453
* 638 127
s 5455
+ 5456 1
= 5457 4412
imp 5458 89
all 5459
imp 5460 89
+ 4417 5455
= 17 5462
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
imp 5461 5467
imp 5468 89
imp 5469 89
imp 4409 5470
imp 5471 89
imp 5472 89
imp 258 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
* 848 446
s 5482
+ 5483 1
= 5484 4523
imp 5485 89
all 5486
imp 5487 89
+ 4528 5482
= 17 5489
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
imp 5488 5494
imp 5495 89
imp 5496 89
imp 4520 5497
imp 5498 89
imp 5499 89
imp 258 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
= 7 459
imp 5509 89
all 5510
imp 5511 89
* 1 459
+ 5513 5
= 590 5514
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 5512 5519
imp 5520 89
imp 5521 277
imp 4517 5522
all 5523
all 5524
imp 5525 89
imp 5496 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
all 5532
imp 606 277
imp 4593 5534
all 5535
all 5536
imp 5537 89
imp 4612 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
* 380 17
= 798 767
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
imp 764 5552
imp 5553 89
imp 5554 277
imp 758 5555
all 5556
all 5557
imp 5558 89
imp 754 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
all 5567
all 5568
spec 790 5 1943
spec 5569 1 5570
spec 788 380 5571
spec 5546 5547 5572
* 1022 590
s 5574
+ 5575 1
= 5576 4599
imp 5577 89
all 5578
imp 5579 89
+ 4604 5574
= 17 5581
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
imp 5580 5586
imp 5587 89
imp 5588 89
imp 4596 5589
imp 5590 89
imp 5591 89
imp 258 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
= 169 1321
imp 5601 89
all 5602
imp 5603 89
imp 5604 297
all 5605
all 5606
* 1222 597
s 5608
+ 5609 1
s 1222
* 5611 5
s 5612
= 5610 5613
imp 5614 89
all 5615
imp 5616 89
* 1 5613
+ 5618 5608
= 17 5619
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
imp 5617 5624
imp 5625 89
imp 5626 89
imp 5607 5627
imp 5628 89
imp 5629 89
imp 258 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
= 112 251
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
imp 249 5643
imp 5644 89
= 446 289
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
imp 287 5650
imp 5651 89
imp 4817 5652
imp 4593 5653
all 5654
all 5655
= 112 5581
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
imp 5580 5661
imp 5662 89
imp 5663 89
imp 5656 5664
imp 5665 89
imp 5666 89
imp 5645 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
spec 5636 5 1943
spec 5670 1 1943
= 243 5292
imp 5675 89
all 5676
imp 5677 89
+ 5297 51
= 127 5679
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
imp 5678 5684
imp 5685 89
= 313 848
imp 5687 89
all 5688
imp 5689 89
= 313 1022
imp 5691 89
all 5692
imp 5693 89
* 51 127
s 5695
= 7 5696
imp 5697 89
all 5698
imp 5699 89
* 1 5696
+ 5701 5
= 446 5702
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
imp 5700 5707
imp 5708 89
imp 5709 5288
imp 5694 5710
spec 5524 0 1943
spec 5711 51 5712
spec 317 446 1943
mp 5690 5713 5714
mp 5686 5715 1943
mp 258 1943 5716
= 5 597
imp 5718 89
* 281 446
s 5720
= 280 5721
imp 5722 89
all 5723
imp 5724 89
* 1 5721
+ 5726 278
= 590 5727
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
imp 5725 5732
imp 5733 89
+ 281 1
= 5735 1222
imp 5736 89
all 5737
imp 5738 89
+ 4939 1
= 5740 1187
imp 5741 89
all 5742
imp 5743 89
* 4939 590
s 5745
= 7 5746
imp 5747 89
all 5748
imp 5749 89
* 1 5746
+ 5751 5
= 597 5752
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
imp 5750 5757
imp 5758 89
* 4939 127
s 5760
= 7 5761
imp 5762 89
all 5763
imp 5764 89
* 1 5761
+ 5766 5
= 446 5767
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
imp 5765 5772
imp 5773 89
imp 5759 5774
imp 5744 5775
imp 774 5521
imp 5604 5777
all 5778
spec 5779 6 1943
spec 5776 58 5780
= 5740 6
imp 5782 89
all 5783
imp 5784 89
imp 4992 5785
spec 175 6 1943
spec 5786 597 5787
mp 1116 5788 1943
mp 5739 5781 5789
= 740 798
imp 5791 89
all 5792
imp 5793 89
* 380 590
s 5795
= 7 5796
imp 5797 89
all 5798
imp 5799 89
* 1 5796
+ 5801 5
= 597 5802
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
imp 5800 5807
imp 5808 89
= 4938 5746
imp 5810 89
all 5811
imp 5812 89
+ 5751 4240
= 597 5814
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
imp 5813 5819
imp 5820 89
imp 5809 5821
imp 5794 5822
* 281 597
s 5824
= 280 5825
imp 5826 89
all 5827
imp 5828 89
* 1 5825
+ 5830 278
= 765 5831
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
imp 5829 5836
imp 5837 89
imp 774 5838
imp 1218 5839
all 5840
spec 5841 5 1943
spec 5823 1 5842
mp 1116 5843 1943
all 5779
= 169 1714
imp 5846 89
all 5847
imp 5848 89
imp 5849 808
all 5850
all 5851
= 740 1187
imp 5853 89
all 5854
imp 5855 89
imp 699 5809
imp 5856 5857
imp 5852 5858
= 169 1085
imp 5860 89
all 5861
imp 5862 89
* 168 798
s 5864
= 7 5865
imp 5866 89
all 5867
imp 5868 89
* 1 5865
+ 5870 5
= 1036 5871
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
imp 5869 5876
imp 5877 89
imp 5878 774
imp 5863 5879
all 5880
all 5881
imp 5521 774
imp 5604 5883
imp 5882 5884
all 5885
* 168 1036
s 5887
= 7 5888
imp 5889 89
all 5890
imp 5891 89
* 1 5888
+ 5893 5
= 1179 5894
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
imp 5892 5899
imp 5900 89
imp 5901 807
imp 589 5902
all 5903
all 5904
imp 606 807
imp 815 5906
imp 5905 5907
all 5908
all 5909
* 168 1179
s 5911
= 7 5912
imp 5913 89
all 5914
imp 5915 89
* 1 5912
+ 5917 5
= 1084 5918
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 5916 5923
imp 5924 89
= 1036 599
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 596 5930
imp 5931 89
imp 5925 5932
imp 589 5933
all 5934
all 5935
= 765 718
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
imp 716 5941
imp 5942 89
imp 5943 5878
imp 815 5944
imp 5936 5945
all 5946
all 5947
all 5948
* 168 1084
s 5950
= 7 5951
imp 5952 89
all 5953
imp 5954 89
* 1 5951
+ 5956 5
= 1047 5957
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
imp 5955 5962
imp 5963 89
imp 5964 606
imp 589 5965
all 5966
all 5967
imp 822 5901
imp 815 5969
imp 5968 5970
all 5971
all 5972
all 5973
all 5974
= 1076 800
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
imp 797 5980
imp 5981 89
imp 5982 606
imp 589 5983
all 5984
all 5985
= 1084 599
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
imp 596 5991
imp 5992 89
imp 822 5993
imp 815 5994
imp 5986 5995
all 5996
all 5997
all 5998
all 5999
all 6000
spec 831 446 1943
spec 6001 127 6002
spec 5975 112 6003
spec 5949 17 6004
spec 5910 1022 6005
spec 5886 5 6006
spec 5859 1 6007
mp 5845 6008 1943
mp 4517 6009 1943
mp 277 6010 1943
mp 5521 5844 6011
mp 5734 5790 6012
intro 6013
= 25 765
imp 6015 89
all 6016
imp 6017 89
imp 2346 89
imp 6019 4992
imp 121 6020
spec 210 5 1943
spec 6021 597 6022
= 740 6
imp 6024 89
all 6025
imp 6026 89
imp 6027 121
spec 349 5 1943
spec 6028 597 6029
mp 4517 6030 1943
mp 6018 6023 6031
mp 5719 6032 1943
mp 1116 6014 6033
mp 296 1943 6034
intro 6035
* 6 17
s 6037
+ 6038 1
s 6
* 6040 127
s 6041
= 6039 6042
imp 6043 89
all 6044
imp 6045 89
* 1 6042
+ 6047 6037
= 446 6048
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
imp 6046 6053
imp 6054 89
subst 4729 5 597 1943 4731
+ 1189 1
s 1187
* 6058 127
s 6059
= 6057 6060
imp 6061 89
all 6062
imp 6063 89
* 1 6060
+ 6065 1188
= 446 6066
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
imp 6064 6071
imp 6072 89
* 1222 112
s 6074
= 7 6075
imp 6076 89
all 6077
imp 6078 89
* 1 6075
+ 6080 5
= 127 6081
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
imp 6079 6086
imp 6087 89
= 1023 6075
imp 6089 89
all 6090
imp 6091 89
+ 6080 597
= 127 6093
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
imp 6092 6098
imp 6099 89
* 1187 127
s 6101
= 3030 6102
imp 6103 89
all 6104
imp 6105 89
* 1 6102
+ 6107 765
= 446 6108
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
imp 6106 6113
imp 6114 89
= 7 6102
imp 6116 89
all 6117
imp 6118 89
+ 6107 5
= 446 6120
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
imp 6119 6125
imp 6126 89
imp 6127 4024
imp 6115 6128
* 1321 446
s 6130
= 169 6131
imp 6132 89
all 6133
imp 6134 89
* 1 6131
+ 6136 17
= 590 6137
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
imp 6135 6142
imp 6143 89
= 7 6131
imp 6145 89
all 6146
imp 6147 89
+ 6136 5
= 590 6149
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
imp 6148 6154
imp 6155 89
imp 6156 104
imp 6144 6157
all 6158
= 169 5796
imp 6160 89
all 6161
imp 6162 89
+ 5801 17
= 597 6164
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
imp 6163 6169
imp 6170 89
imp 5809 104
imp 6171 6172
all 6173
all 6174
= 765 540
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 538 6180
imp 6181 89
= 765 692
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
imp 691 6187
imp 6188 89
imp 6189 104
imp 6182 6190
all 6191
all 6192
all 6193
spec 705 112 1943
spec 6194 17 6195
spec 6175 597 6196
spec 6159 590 6197
spec 6129 1 6198
* 1222 446
s 6200
= 1023 6201
imp 6202 89
all 6203
imp 6204 89
* 1 6201
+ 6206 597
= 590 6207
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
imp 6205 6212
imp 6213 89
= 3030 1222
imp 6215 89
all 6216
imp 6217 89
= 2671 1187
imp 6219 89
all 6220
imp 6221 89
* 1187 590
s 6223
= 7 6224
imp 6225 89
all 6226
imp 6227 89
* 1 6224
+ 6229 5
= 597 6230
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
imp 6228 6235
imp 6236 89
imp 6237 6127
imp 6222 6238
spec 5779 597 1943
spec 6239 590 6240
spec 92 1022 1943
mp 6218 6241 6242
mp 6214 6243 1943
mp 6100 6199 6244
= 169 503
imp 6246 89
all 6247
imp 6248 89
* 1 503
+ 6250 17
= 446 6251
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
imp 6249 6256
imp 6257 89
subst 6258 5 597 1943 1943
mp 6088 6245 6259
subst 6073 590 1 6260 1943
subst 6055 597 5 6056 6261
mp 296 1943 6262
intro 6263
mp 5719 6036 6264
intro 6265
dne 6266
intro 6267
intro 6268
gen 6269
gen 6270
mp 4520 1943 6271
mp 5496 6272 1943
intro 6273
mp 5499 5717 6274
intro 6275
mp 5502 5674 6276
intro 6277
mp 5672 5673 6278
intro 6279
intro 6280
mp 5525 1943 1943
intro 6282
intro 6283
mp 5527 1943 6284
intro 6285
dne 6286
mp 5525 6281 6287
intro 6288
mp 5496 1943 1943
intro 6290
intro 6291
mp 5527 1943 6292
intro 6293
dne 6294
mp 5496 6289 6295
intro 6296
mp 5528 6297 1943
mp 5638 1943 6298
intro 6299
gen 6300
mp 5530 1943 6301
intro 6302
dne 6303
mp 5600 1943 6304
intro 6305
gen 6306
mp 5533 5573 6307
intro 6308
dne 6309
intro 6310
mp 754 1943 1943
intro 6312
intro 6313
mp 837 1943 6314
intro 6315
dne 6316
mp 754 6311 6317
intro 6318
mp 835 1943 1943
intro 6320
intro 6321
mp 837 1943 6322
intro 6323
dne 6324
mp 835 6319 6325
intro 6326
mp 838 1943 1943
intro 6328
intro 6329
mp 840 1943 6330
intro 6331
dne 6332
mp 838 6327 6333
intro 6334
mp 840 1943 5239
intro 6336
dne 6337
mp 258 6335 6338
intro 6339
mp 841 6340 1943
mp 5508 1943 6341
intro 6342
gen 6343
mp 843 1943 6344
intro 6345
dne 6346
mp 5481 1943 6347
intro 6348
gen 6349
mp 846 1943 6350
intro 6351
dne 6352
intro 6353
gen 6354
gen 6355
mp 889 5454 6356
intro 6357
* 380 597
s 6359
= 7 6360
imp 6361 89
all 6362
imp 6363 89
* 1 6360
+ 6365 5
= 765 6366
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
imp 6364 6371
imp 6372 89
imp 6373 89
all 6374
imp 807 89
all 6376
imp 6377 89
= 1036 270
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
imp 268 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
all 6388
spec 417 590 1943
spec 6389 446 6390
spec 6378 5 6391
= 169 6360
imp 6393 89
all 6394
imp 6395 89
+ 6365 17
= 765 6397
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
imp 6396 6402
imp 6403 89
* 636 765
s 6405
= 7 6406
imp 6407 89
all 6408
imp 6409 89
* 1 6406
+ 6411 5
= 798 6412
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
imp 6410 6417
imp 6418 89
* 636 590
s 6420
= 169 6421
imp 6422 89
all 6423
imp 6424 89
* 1 6421
+ 6426 17
= 597 6427
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
imp 6425 6432
imp 6433 89
= 7 6421
imp 6435 89
all 6436
imp 6437 89
+ 6426 5
= 597 6439
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
imp 6438 6444
imp 6445 89
imp 6446 104
imp 6434 6447
* 638 597
s 6449
= 169 6450
imp 6451 89
all 6452
imp 6453 89
* 1 6450
+ 6455 17
= 765 6456
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
imp 6454 6461
imp 6462 89
= 7 6450
imp 6464 89
all 6465
imp 6466 89
+ 6455 5
= 765 6468
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
imp 6467 6473
imp 6474 89
imp 6475 104
imp 6463 6476
all 6477
* 380 765
s 6479
= 169 6480
imp 6481 89
all 6482
imp 6483 89
* 1 6480
+ 6485 17
= 798 6486
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
imp 6484 6491
imp 6492 89
= 7 6480
imp 6494 89
all 6495
imp 6496 89
+ 6485 5
= 798 6498
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
imp 6497 6503
imp 6504 89
imp 6505 104
imp 6493 6506
all 6507
all 6508
= 1036 540
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
imp 538 6514
imp 6515 89
= 1036 692
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
imp 691 6521
imp 6522 89
imp 6523 104
imp 6516 6524
all 6525
all 6526
all 6527
spec 705 446 1943
spec 6528 127 6529
spec 6509 17 6530
spec 6478 1 6531
spec 6448 5 6532
= 740 127
imp 6534 89
all 6535
imp 6536 89
= 637 446
imp 6538 89
all 6539
imp 6540 89
imp 6419 6446
imp 6541 6542
imp 758 5879
all 6544
spec 6545 17 1943
spec 6543 1 6546
mp 6537 6547 1943
mp 6373 6548 1943
mp 4937 6533 6549
mp 5126 6550 1943
subst 6419 1 5 6551 1943
mp 6404 1943 6552
intro 6553
gen 6554
mp 6375 6392 6555
intro 6556
dne 6557
intro 6558
intro 6559
intro 6560
gen 6561
gen 6562
gen 6563
gen 6564
gen 6565
gen 6566
gen 6567
mp 832 6358 6568
intro 6569
imp 445 365
imp 326 6571
all 6572
+ 446 17
+ 6574 1
= 6575 5
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
imp 6573 6580
imp 6581 89
imp 6582 89
imp 326 6583
imp 6584 89
imp 6585 89
all 6586
+ 1312 1
= 6588 5
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
imp 368 6593
imp 6594 89
imp 6595 89
imp 326 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
spec 378 113 1943
spec 6601 5 6602
imp 807 277
imp 948 6604
all 6605
all 6606
imp 6607 89
imp 1004 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 774 725
imp 758 6617
all 6618
all 6619
imp 6620 89
all 6621
imp 2326 365
imp 326 6623
all 6624
imp 807 725
imp 948 6626
all 6627
all 6628
imp 6629 89
all 6630
imp 6631 89
imp 2030 6632
imp 6625 6633
imp 326 6634
imp 5878 725
imp 589 6636
all 6637
all 6638
imp 6639 89
all 6640
imp 6641 89
imp 2085 6642
imp 368 6643
imp 326 6644
all 6645
= 1179 599
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
imp 596 6651
imp 6652 89
imp 6653 725
imp 589 6654
all 6655
all 6656
imp 6657 89
all 6658
imp 6659 89
imp 4988 6660
imp 368 6661
imp 326 6662
all 6663
all 6664
spec 738 127 1943
spec 6665 112 6666
spec 6646 17 6667
spec 6635 1 6668
mp 326 6669 1943
mp 6573 6670 1943
= 1700 6574
imp 6672 89
all 6673
imp 6674 89
= 1030 1312
imp 6676 89
all 6677
imp 6678 89
imp 6592 2030
imp 6679 6680
= 2081 17
imp 6682 89
all 6683
imp 6684 89
imp 108 2085
imp 6685 6686
all 6687
+ 127 5
spec 125 127 1943
spec 6688 6689 6690
spec 6681 1 6691
= 6689 6689
spec 6673 5 1943
refl 6689
law 6695
mp 6693 6694 6696
intro 6697
mp 6675 6692 6698
mp 6579 6699 1943
mp 1978 6671 6700
= 1046 1121
imp 6702 89
all 6703
imp 6704 89
+ 1126 446
= 17 6706
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
imp 6705 6711
imp 6712 89
imp 5878 277
imp 1116 6714
all 6715
all 6716
imp 6717 89
imp 6713 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
= 637 5412
imp 6727 89
all 6728
imp 6729 89
* 1 5412
+ 6731 127
= 5 6732
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
imp 6730 6737
imp 6738 89
= 127 5514
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
imp 5512 6744
imp 6745 89
= 112 5514
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
imp 5512 6751
imp 6752 89
imp 6746 6753
imp 948 6754
all 6755
all 6756
imp 6757 89
imp 6739 6758
imp 6759 89
imp 6760 89
all 6761
imp 2326 494
imp 326 6763
all 6764
= 8 590
imp 6766 89
all 6767
imp 6768 89
imp 6769 575
imp 326 6770
all 6771
* 848 127
s 6773
= 169 6774
imp 6775 89
all 6776
imp 6777 89
* 1 6774
+ 6779 17
= 5 6780
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
imp 6778 6785
imp 6786 89
= 446 599
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
imp 596 6792
imp 6793 89
imp 6794 613
imp 1116 6795
all 6796
all 6797
imp 6798 89
imp 6787 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 361 6804
imp 6772 6805
imp 571 6806
imp 361 450
imp 326 6808
all 6809
= 5 5119
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
imp 5118 6815
imp 6816 89
= 590 767
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
imp 764 6822
imp 6823 89
= 112 767
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
imp 764 6829
imp 6830 89
imp 6824 6831
imp 589 6832
all 6833
all 6834
imp 6835 89
imp 6817 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
imp 445 6841
imp 6810 6842
imp 441 6843
all 6844
spec 629 1 1943
spec 628 5 6846
spec 6845 112 6847
spec 6807 17 6848
mp 322 6849 1943
mp 6765 6850 1943
= 6588 17
imp 6852 89
all 6853
imp 6854 89
= 113 1312
imp 6856 89
all 6857
imp 6858 89
= 128 2669
imp 6860 89
all 6861
imp 6862 89
+ 2669 1
= 6864 5
imp 6865 89
all 6866
imp 6867 89
imp 6868 710
imp 6863 6869
= 1700 17
imp 6871 89
all 6872
imp 6873 89
imp 108 1978
imp 6874 6875
all 6876
spec 125 17 1943
spec 6877 6574 6878
spec 6870 5 6879
+ 17 446
= 6881 6574
spec 6857 446 1943
= 113 2306
spec 15 17 1943
spec 6884 446 6885
mp 6882 6883 6886
intro 6887
mp 6859 6880 6888
mp 6855 6889 1943
mp 117 6851 6890
= 2644 1484
imp 6892 89
all 6893
imp 6894 89
+ 1489 590
= 17 6896
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
imp 6895 6901
imp 6902 89
imp 5901 277
imp 1479 6904
all 6905
all 6906
imp 6907 89
imp 6903 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
spec 6914 1 1943
imp 807 6753
imp 948 6918
all 6919
all 6920
imp 6921 89
imp 6739 6922
imp 6923 89
spec 6721 17 1943
mp 6739 1943 1943
= 446 5802
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 5800 6931
imp 6932 89
= 127 5802
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
imp 5800 6938
imp 6939 89
imp 6933 6940
imp 4984 6941
= 446 767
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
imp 764 6947
imp 6948 89
imp 6824 6949
imp 1479 6950
all 6951
spec 6952 5 1943
spec 6942 1 6953
mp 948 6954 1943
* 380 798
s 6956
= 7 6957
imp 6958 89
all 6959
imp 6960 89
* 1 6957
+ 6962 5
= 1036 6963
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
imp 6961 6968
imp 6969 89
imp 6970 6933
imp 4984 6971
imp 5901 6824
imp 1479 6973
all 6974
spec 6975 5 1943
spec 6972 1 6976
mp 948 6977 1943
mp 807 6978 1943
mp 6746 6955 6979
intro 6980
intro 6981
gen 6982
gen 6983
mp 6921 6926 6984
intro 6985
mp 6924 6925 6986
intro 6987
mp 6723 6917 6988
intro 6989
intro 6990
mp 6757 1943 1943
intro 6992
intro 6993
mp 6759 1943 6994
intro 6995
dne 6996
mp 6757 6991 6997
intro 6998
intro 6926
intro 7000
mp 6759 1943 7001
intro 7002
dne 7003
mp 6739 6999 7004
intro 7005
mp 6760 7006 1943
mp 6916 1943 7007
intro 7008
gen 7009
mp 6762 6891 7010
intro 7011
dne 7012
mp 6726 1943 7013
intro 7014
gen 7015
mp 6622 6701 7016
intro 7017
dne 7018
intro 7019
mp 6579 1943 1943
intro 7021
intro 7022
mp 6581 1943 7023
intro 7024
dne 7025
mp 6579 7020 7026
intro 7027
mp 6573 1943 1943
intro 7029
intro 7030
mp 6581 1943 7031
intro 7032
dne 7033
mp 6573 7028 7034
intro 7035
mp 6582 1943 1943
intro 7037
intro 7038
mp 6584 1943 7039
intro 7040
dne 7041
mp 6582 7036 7042
intro 7043
mp 326 1943 1943
intro 7045
intro 7046
mp 6584 1943 7047
intro 7048
dne 7049
mp 326 7044 7050
intro 7051
mp 6585 7052 1943
mp 6616 1943 7053
intro 7054
gen 7055
mp 6587 6603 7056
intro 7057
dne 7058
gen 7059
gen 7060
gen 7061
gen 7062
mp 791 6570 7063
intro 7064
imp 774 6753
imp 1617 7066
all 7067
all 7068
imp 7069 89
all 7070
imp 7071 89
imp 361 7072
all 7073
= 25 17
imp 7075 89
all 7076
imp 7077 89
spec 7073 5 1943
spec 92 5 1943
mp 7078 7079 7080
intro 7081
= 169 636
imp 7083 89
all 7084
imp 7085 89
imp 7086 7066
all 7087
all 7088
imp 7089 89
all 7090
imp 7091 89
imp 501 7092
imp 7073 7093
all 7094
= 2 17
imp 7096 89
all 7097
imp 7098 89
imp 262 726
all 7100
all 7101
imp 7102 89
all 7103
imp 7104 89
imp 7099 7105
ind 7073
= 0 270
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
imp 268 7112
imp 7113 89
imp 5521 7114
imp 262 7115
all 7116
all 7117
spec 7103 0 1943
= 169 17
imp 7120 89
all 7121
imp 7122 89
spec 181 5 1943
= 740 0
imp 7125 89
all 7126
imp 7127 89
imp 97 4992
imp 7128 7129
spec 5005 0 5006
spec 7130 5 7131
mp 262 7132 1943
spec 97 5 1943
mp 7099 7133 7134
mp 7123 7124 7135
intro 7136
dne 7137
intro 7138
intro 7139
gen 7140
gen 7141
mp 7118 7119 7142
intro 7143
intro 7144
mp 7106 7107 7145
mp 361 1943 1943
= 169 638
imp 7148 89
all 7149
imp 7150 89
imp 807 613
imp 7151 7152
all 7153
all 7154
imp 7155 89
all 7156
imp 7157 89
imp 5809 89
all 7159
imp 774 89
all 7161
imp 7162 89
= 798 270
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
imp 268 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
all 7173
spec 417 446 1943
spec 7174 127 7175
spec 7163 5 7176
imp 5878 6831
imp 852 7178
all 7179
all 7180
imp 7181 89
all 7182
imp 7183 89
* 636 446
s 7185
= 169 7186
imp 7187 89
all 7188
imp 7189 89
* 1 7186
+ 7191 17
= 5 7192
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
imp 7190 7197
imp 7198 89
imp 6949 6831
imp 758 7200
all 7201
all 7202
imp 7203 89
imp 7199 7204
imp 7205 89
imp 7206 89
all 7207
= 313 446
imp 7209 89
all 7210
imp 7211 89
= 59 590
imp 7213 89
all 7214
imp 7215 89
imp 2326 7216
imp 326 7217
all 7218
* 638 590
s 7220
= 169 7221
imp 7222 89
all 7223
imp 7224 89
* 1 7221
+ 7226 17
= 5 7227
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
imp 7225 7232
imp 7233 89
= 590 800
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
imp 797 7239
imp 7240 89
= 112 800
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
imp 797 7246
imp 7247 89
imp 7241 7248
imp 948 7249
all 7250
all 7251
imp 7252 89
imp 7234 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
imp 2326 7258
imp 7219 7259
imp 7212 7260
= 313 590
imp 7262 89
all 7263
imp 7264 89
= 59 597
imp 7266 89
all 7267
imp 7268 89
imp 361 7269
imp 326 7270
all 7271
= 5 6397
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
imp 6396 7277
imp 7278 89
= 597 5871
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
imp 5869 7284
imp 7285 89
= 112 5871
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
imp 5869 7291
imp 7292 89
imp 7286 7293
imp 589 7294
all 7295
all 7296
imp 7297 89
imp 7279 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 6769 7303
imp 7272 7304
imp 7265 7305
all 7306
= 765 599
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
imp 596 7312
imp 7313 89
imp 7314 613
imp 589 7315
all 7316
all 7317
imp 7318 89
imp 585 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
imp 361 7324
imp 578 7325
imp 571 7326
all 7327
all 7328
spec 629 5 1943
spec 7329 112 7330
spec 7307 17 7331
spec 7261 1 7332
mp 441 7333 1943
= 8 597
imp 7335 89
all 7336
imp 7337 89
imp 7338 7216
imp 326 7339
spec 7340 1 1943
mp 326 7341 1943
= 128 590
imp 7343 89
all 7344
imp 7345 89
= 25 446
imp 7347 89
all 7348
imp 7349 89
imp 1978 108
imp 7350 7351
spec 125 1 1943
spec 124 112 7353
spec 7352 446 7354
mp 445 7355 1943
mp 7346 7356 1943
mp 6769 7342 7357
intro 7358
intro 7359
gen 7360
mp 453 7334 7361
= 2081 127
imp 7363 89
all 7364
imp 7365 89
imp 4988 108
imp 6018 7367
spec 124 590 7353
spec 7368 112 7369
* 636 597
s 7371
= 7 7372
imp 7373 89
all 7374
imp 7375 89
* 1 7372
+ 7377 5
= 765 7378
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
imp 7376 7383
imp 7384 89
= 8 765
imp 7386 89
all 7387
imp 7388 89
imp 7385 7389
= 8 798
imp 7391 89
all 7392
imp 7393 89
imp 807 7394
all 7395
= 8 1036
imp 7397 89
all 7398
imp 7399 89
imp 6385 7400
all 7401
all 7402
spec 634 590 1943
spec 7403 446 7404
spec 7396 17 7405
spec 7390 1 7406
mp 5809 7407 1943
mp 7338 7370 7408
mp 7366 7409 1943
mp 445 7362 7410
imp 5901 7248
imp 4406 7412
all 7413
all 7414
imp 7415 89
all 7416
imp 7417 89
spec 7416 1 1943
= 5 446
imp 7420 89
= 740 597
imp 7422 89
all 7423
imp 7424 89
= 590 6498
imp 7426 89
all 7427
imp 7428 89
imp 7429 89
imp 6497 7430
imp 7431 89
= 127 6498
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
imp 6497 7437
imp 7438 89
imp 7432 7439
imp 7425 7440
= 446 5871
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
imp 5869 7446
imp 7447 89
imp 7286 7448
imp 1116 7449
all 7450
spec 7451 5 1943
spec 7441 1 7452
mp 758 7453 1943
* 380 1036
s 7455
= 7 7456
imp 7457 89
all 7458
imp 7459 89
* 1 7456
+ 7461 5
= 1179 7462
imp 7463 89
all 7464
imp 7465 89
imp 7466 89
imp 7460 7467
imp 7468 89
imp 7469 7432
imp 7425 7470
imp 5925 7286
imp 1116 7472
all 7473
spec 7474 5 1943
spec 7471 1 7475
mp 758 7476 1943
mp 5878 7477 1943
mp 6949 7454 7478
intro 7479
spec 6021 446 6022
spec 6028 446 6029
mp 852 7482 1943
mp 3843 7481 7483
mp 7421 7484 1943
mp 758 7480 7485
mp 6831 1943 7486
intro 7487
* 6 765
s 7489
= 169 7490
imp 7491 89
all 7492
imp 7493 89
* 1 7490
+ 7495 17
= 127 7496
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
imp 7494 7501
imp 7502 89
subst 4729 5 446 1943 4731
* 848 798
s 7505
= 7 7506
imp 7507 89
all 7508
imp 7509 89
* 1 7506
+ 7511 5
= 1036 7512
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
imp 7510 7517
imp 7518 89
* 1022 765
s 7520
= 7 7521
imp 7522 89
all 7523
imp 7524 89
* 1 7521
+ 7526 5
= 127 7527
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
imp 7525 7532
imp 7533 89
= 637 7506
imp 7535 89
all 7536
imp 7537 89
+ 7511 127
= 1036 7539
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
imp 7538 7544
imp 7545 89
* 1022 1036
s 7547
= 1046 7548
imp 7549 89
all 7550
imp 7551 89
* 1 7548
+ 7553 446
= 1179 7554
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
imp 7552 7559
imp 7560 89
= 7 7548
imp 7562 89
all 7563
imp 7564 89
+ 7553 5
= 1179 7566
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
imp 7565 7571
imp 7572 89
imp 7573 2533
imp 7561 7574
* 1222 1179
s 7576
= 169 7577
imp 7578 89
all 7579
imp 7580 89
* 1 7577
+ 7582 17
= 1084 7583
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
imp 7581 7588
imp 7589 89
= 7 7577
imp 7591 89
all 7592
imp 7593 89
+ 7582 5
= 1084 7595
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
imp 7594 7600
imp 7601 89
imp 7602 104
imp 7590 7603
all 7604
* 380 1084
s 7606
= 169 7607
imp 7608 89
all 7609
imp 7610 89
* 1 7607
+ 7612 17
= 1047 7613
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
imp 7611 7618
imp 7619 89
= 7 7607
imp 7621 89
all 7622
imp 7623 89
+ 7612 5
= 1047 7625
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
imp 7624 7630
imp 7631 89
imp 7632 104
imp 7620 7633
all 7634
all 7635
= 1076 540
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
imp 538 7641
imp 7642 89
= 1076 692
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
imp 691 7648
imp 7649 89
imp 7650 104
imp 7643 7651
all 7652
all 7653
all 7654
spec 705 798 1943
spec 7655 765 7656
spec 7636 446 7657
spec 7605 112 7658
spec 7575 1 7659
mp 7546 7660 1943
mp 7519 7661 1943
subst 7534 112 1 7662 1943
intro 7663
* 6 1036
s 7665
= 169 7666
imp 7667 89
all 7668
imp 7669 89
* 1 7666
+ 7671 17
= 1179 7672
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
imp 7670 7677
imp 7678 89
subst 4065 446 5 7504 4126
subst 7679 5 446 7680 1943
mp 7519 7664 7681
subst 7503 446 5 7504 7682
mp 6831 1943 7683
intro 7684
mp 7421 7488 7685
intro 7686
dne 7687
intro 7688
intro 7689
gen 7690
gen 7691
mp 7181 7419 7692
intro 7693
intro 7694
mp 7203 1943 1943
intro 7696
intro 7697
mp 7205 1943 7698
intro 7699
dne 7700
mp 7203 7695 7701
intro 7702
mp 7199 1943 1943
intro 7704
intro 7705
mp 7205 1943 7706
intro 7707
dne 7708
mp 7199 7703 7709
intro 7710
mp 7206 7711 1943
mp 7418 1943 7712
intro 7713
gen 7714
mp 7208 7411 7715
intro 7716
dne 7717
mp 7184 1943 7718
intro 7719
gen 7720
mp 7160 7177 7721
intro 7722
dne 7723
mp 7158 1943 7724
intro 7725
gen 7726
mp 7071 7147 7727
intro 7728
dne 7729
intro 7730
= 25 168
imp 7732 89
all 7733
imp 7734 89
imp 186 108
imp 7735 7736
spec 124 193 7353
spec 7737 17 7738
spec 102 1 1943
mp 102 7739 7740
mp 501 7741 1943
mp 361 7731 7742
intro 7743
intro 7744
gen 7745
mp 7095 7146 7746
mp 7074 7082 7747
intro 7748
intro 7749
intro 7750
gen 7751
gen 7752
gen 7753
gen 7754
mp 739 7065 7755
intro 7756
+ 548 5
= 7758 446
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
imp 691 7763
imp 7764 89
+ 548 17
= 7766 446
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
imp 538 7771
imp 7772 89
= 740 7186
imp 7774 89
all 7775
imp 7776 89
* 7186 1
+ 7778 112
= 7779 590
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
imp 7777 7784
imp 7785 89
= 7 7186
imp 7787 89
all 7788
imp 7789 89
+ 7778 5
= 7791 590
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
imp 7790 7796
imp 7797 89
imp 7798 2346
imp 7786 7799
* 7221 1
+ 7801 17
= 7802 597
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
imp 7225 7807
imp 7808 89
= 7 7221
imp 7810 89
all 7811
imp 7812 89
+ 7801 5
= 7814 597
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
imp 7813 7819
imp 7820 89
imp 7821 104
imp 7809 7822
all 7823
= 662 765
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
imp 661 7829
imp 7830 89
= 386 765
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 384 7836
imp 7837 89
imp 7838 104
imp 7831 7839
all 7840
all 7841
spec 681 127 1943
spec 7842 263 7843
spec 7824 5 7844
spec 7800 1 7845
+ 7191 5
= 590 7847
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
imp 7790 7852
imp 7853 89
imp 7854 7798
* 592 1
+ 7856 5
= 7857 597
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
imp 596 7862
imp 7863 89
imp 606 7864
all 7865
= 765 270
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
imp 268 7871
imp 7872 89
= 400 765
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
imp 268 7878
imp 7879 89
imp 7873 7880
all 7881
all 7882
spec 686 127 1943
spec 7883 112 7884
spec 7866 17 7885
spec 7855 5 7886
mp 547 7887 1943
mp 7773 7846 7888
spec 7855 1 7886
mp 699 7890 1943
mp 7765 7889 7891
intro 7892
intro 7893
gen 7894
gen 7895
gen 7896
gen 7897
gen 7898
mp 706 7757 7899
intro 7900
mp 268 1943 1943
intro 7902
intro 7903
mp 276 1943 7904
intro 7905
dne 7906
mp 268 1943 7907
mp 274 1943 1943
intro 7909
intro 7910
mp 276 1943 7911
intro 7912
dne 7913
spec 7768 1 1943
* 506 5
+ 7916 17
= 7917 1
subst 4130 127 270 1943 4294
= 7917 42
= 548 539
spec 66 264 1943
spec 7921 1 7922
refl 400
law 7924
subst 7920 399 269 7923 7925
subst 7918 270 127 7919 7926
mp 401 7915 7927
intro 7928
mp 7770 1943 7929
intro 7930
gen 7931
mp 273 7914 7932
intro 7933
dne 7934
mp 404 7908 7935
intro 7936
intro 7937
gen 7938
gen 7939
gen 7940
gen 7941
mp 687 7901 7942
intro 7943
imp 648 89
all 7945
+ 643 17
= 644 7947
= 4269 2306
imp 7949 2417
spec 4278 17 4279
spec 7950 643 7951
+ 4637 127
= 7953 1
+ 4625 112
+ 4637 112
= 7955 7956
imp 361 2346
imp 121 7958
spec 214 5 1943
spec 7959 1 7960
= 740 638
imp 7962 89
all 7963
imp 7964 89
= 637 848
imp 7966 89
all 7967
imp 7968 89
+ 952 112
= 7970 590
+ 4625 127
= 7972 590
imp 7973 204
imp 7971 7974
imp 7969 7975
= 1046 1022
imp 7977 89
all 7978
imp 7979 89
+ 1120 127
= 7981 597
* 848 1
+ 7983 446
= 7984 597
imp 7985 204
imp 7982 7986
imp 7980 7987
all 7988
= 2644 1222
imp 7990 89
all 7991
imp 7992 89
+ 1483 446
= 7994 765
* 1022 1
+ 7996 17
= 7997 765
imp 7998 204
imp 7995 7999
imp 7993 8000
all 8001
all 8002
= 637 1187
imp 8004 89
all 8005
imp 8006 89
+ 1223 112
= 8008 798
* 1222 1
+ 8010 17
= 8011 798
imp 8012 204
imp 8009 8013
imp 8007 8014
all 8015
all 8016
all 8017
= 644 1036
= 647 1036
imp 8020 204
imp 8019 8021
imp 642 8022
all 8023
all 8024
all 8025
all 8026
spec 656 446 1943
spec 8027 127 8028
spec 8018 17 8029
spec 8003 112 8030
spec 7989 1 8031
spec 7976 5 8032
mp 7965 8033 1943
mp 648 8034 1943
mp 645 8035 1943
mp 108 7961 8036
= 1046 848
imp 8038 89
all 8039
imp 8040 89
= 7953 590
= 7955 590
imp 8043 361
imp 8042 8044
imp 8041 8045
= 2644 1022
imp 8047 89
all 8048
imp 8049 89
+ 1120 446
= 8051 597
+ 7983 127
= 8053 597
imp 8054 204
imp 8052 8055
imp 8050 8056
all 8057
= 1023 1222
imp 8059 89
all 8060
imp 8061 89
+ 1483 590
= 8063 765
imp 8064 7999
imp 8062 8065
all 8066
all 8067
spec 8018 112 8029
spec 8068 17 8069
spec 8058 5 8070
spec 8046 1 8071
mp 642 8072 1943
mp 645 8073 1943
mp 648 8074 1943
mp 204 8037 8075
subst 4729 5 1 8076 4731
subst 2347 1 5 8077 2356
refl 7947
law 8079
subst 7957 5 1 8078 8080
= 1 7970
refl 647
law 8083
subst 8082 647 446 1943 8084
subst 4114 647 7947 8081 8085
subst 7954 446 7947 8086 1943
mp 7948 7952 8087
mp 2416 1943 8088
intro 8089
gen 8090
mp 7946 1943 8091
intro 8092
dne 8093
mp 37 1943 8094
intro 8095
gen 8096
mp 665 1943 8097
intro 8098
dne 8099
intro 8100
mp 673 1943 1943
intro 8102
intro 8103
mp 675 1943 8104
intro 8105
dne 8106
mp 673 8101 8107
intro 8108
mp 384 1943 1943
intro 8110
intro 8111
mp 675 1943 8112
intro 8113
dne 8114
mp 384 8109 8115
intro 8116
mp 676 8117 1943
intro 8118
mp 666 1943 1943
intro 8120
intro 8121
mp 668 1943 8122
intro 8123
dne 8124
mp 666 8119 8125
intro 8126
mp 661 1943 1943
intro 8128
intro 8129
mp 668 1943 8130
intro 8131
dne 8132
mp 661 8127 8133
intro 8134
mp 669 8135 1943
intro 8136
intro 8137
gen 8138
gen 8139
gen 8140
gen 8141
mp 682 7944 8142
intro 8143
s 7953
+ 8145 1
= 8146 7953
imp 8147 89
all 8148
imp 8149 89
spec 181 644 1943
+ 7970 1
= 8152 7953
imp 8153 89
all 8154
imp 8155 89
= 8146 7970
imp 8157 89
all 8158
imp 8159 89
+ 5164 446
s 8161
+ 8162 1
* 848 17
+ 8164 127
= 8163 8165
imp 8166 89
all 8167
imp 8168 89
+ 8165 1
= 8170 5
imp 8171 89
all 8172
imp 8173 89
= 8163 5
imp 8175 89
all 8176
imp 8177 89
imp 8174 8178
imp 8169 8179
* 1022 127
+ 8181 590
s 8182
+ 8183 1
= 8184 17
imp 8185 89
all 8186
imp 8187 89
= 8184 5
imp 8189 89
all 8190
imp 8191 89
imp 108 8192
imp 8188 8193
all 8194
s 644
spec 125 8196 1943
spec 8195 647 8197
spec 8180 644 8198
+ 4637 638
+ 8200 1
= 8201 7970
imp 8202 89
all 8203
imp 8204 89
= 8146 8200
imp 8206 89
all 8207
imp 8208 89
+ 5164 848
= 8163 8210
imp 8211 89
all 8212
imp 8213 89
+ 8210 1
= 8215 5
imp 8216 89
all 8217
imp 8218 89
imp 8219 8178
imp 8214 8220
+ 643 636
spec 8195 8222 8197
spec 8221 647 8223
+ 4637 636
+ 8225 1
= 8226 8200
imp 8227 89
all 8228
imp 8229 89
= 8146 8225
imp 8231 89
all 8232
imp 8233 89
+ 5164 638
= 8163 8235
imp 8236 89
all 8237
imp 8238 89
+ 8235 1
= 8240 5
imp 8241 89
all 8242
imp 8243 89
imp 8244 8178
imp 8239 8245
+ 643 380
spec 8195 8247 8197
spec 8246 8222 8248
= 8196 8247
= 8145 1
imp 8251 8178
spec 110 8196 1943
spec 8252 8247 8253
= 1 8225
addS 643 112
law 8256
refl 8247
law 8258
subst 8255 8247 8196 8257 8259
mp 8250 8254 8260
mp 8234 8249 8261
+ 4637 1
= 8263 4637
imp 8264 89
all 8265
imp 8266 89
+ 5164 1
= 8268 5164
imp 8269 89
all 8270
imp 8271 89
+ 5164 5
= 8240 8273
imp 8274 89
all 8275
imp 8276 89
imp 2383 8277
imp 8272 8278
+ 8181 1
= 8280 8181
imp 8281 89
all 8282
imp 8283 89
+ 8181 17
+ 8285 1
+ 8181 5
= 8286 8287
imp 8288 89
all 8289
imp 8290 89
imp 108 8291
imp 8284 8292
all 8293
+ 6200 1
= 8295 112
imp 8296 89
all 8297
imp 8298 89
+ 6200 17
+ 8300 1
= 8301 135
imp 8302 89
all 8303
imp 8304 89
imp 108 8305
imp 8299 8306
all 8307
all 8308
spec 144 643 1943
spec 8309 643 8310
spec 8294 380 8311
spec 8279 636 8312
spec 92 643 1943
mp 8267 8313 8314
mp 642 8315 1943
mp 8230 8262 8316
mp 8209 8224 8317
+ 952 1
= 8319 7970
imp 8320 89
all 8321
imp 8322 89
= 8201 952
imp 8324 89
all 8325
imp 8326 89
= 8215 8164
imp 8328 89
all 8329
imp 8330 89
+ 8164 1
= 8332 5
imp 8333 89
all 8334
imp 8335 89
imp 8336 8219
imp 8331 8337
+ 8181 1022
+ 8339 1
= 8340 17
imp 8341 89
all 8342
imp 8343 89
= 8340 5
imp 8345 89
all 8346
imp 8347 89
imp 108 8348
imp 8344 8349
all 8350
spec 125 8222 1943
spec 8351 646 8352
spec 8338 647 8353
* 638 168
+ 8355 1
= 8356 952
imp 8357 89
all 8358
imp 8359 89
= 8201 8355
imp 8361 89
all 8362
imp 8363 89
* 848 380
= 8215 8365
imp 8366 89
all 8367
imp 8368 89
+ 8365 1
= 8370 5
imp 8371 89
all 8372
imp 8373 89
imp 8374 8219
imp 8369 8375
* 636 6
spec 8351 8377 8352
spec 8376 646 8378
= 8222 8377
= 8200 1
imp 8381 8219
spec 110 8222 1943
spec 8382 8377 8383
= 1 8355
mulS 636 5
law 8386
refl 8377
law 8388
subst 8385 8377 8222 8387 8389
mp 8380 8384 8390
mp 8364 8379 8391
= 8370 1120
imp 8393 89
all 8394
imp 8395 89
imp 4992 8396
imp 5163 8397
= 1023 1022
imp 8399 89
all 8400
imp 8401 89
* 1022 17
+ 8403 1
= 8404 1483
imp 8405 89
all 8406
imp 8407 89
imp 108 8408
imp 8402 8409
all 8410
= 3030 112
imp 8412 89
all 8413
imp 8414 89
* 1222 17
+ 8416 1
= 8417 148
imp 8418 89
all 8419
imp 8420 89
imp 108 8421
imp 8415 8422
all 8423
all 8424
spec 157 636 1943
spec 8425 636 8426
spec 8411 6 8427
spec 8398 1 8428
mp 5159 8429 5198
mp 186 8430 1943
mp 8360 8392 8431
mp 8327 8354 8432
= 647 647
spec 8321 17 1943
mp 8434 8435 8084
intro 8436
mp 8323 8433 8437
mp 8205 8318 8438
mp 8160 8199 8439
= 647 644
= 7970 1
imp 8442 8174
spec 110 647 1943
spec 8443 644 8444
= 1 7953
refl 644
law 8447
subst 8446 644 446 1943 8448
subst 8442 446 644 8449 1943
mp 8441 8445 8450
mp 8156 8440 8451
mp 8150 8151 8452
intro 8453
imp 204 89
spec 236 1 1943
spec 235 5 8456
mp 8455 8457 1943
mp 186 8454 8458
intro 8459
dne 8460
intro 8461
intro 8462
intro 8463
gen 8464
gen 8465
gen 8466
gen 8467
gen 8468
gen 8469
mp 657 8144 8470
intro 8471
+ 5 269
= 8473 127
spec 7348 269 1943
* 5 506
+ 17 8476
= 8477 1
= 25 42
spec 15 5 1943
spec 8479 269 8480
subst 8478 270 127 7919 8481
mp 8474 8475 8482
intro 8483
mp 7350 1943 8484
intro 8485
gen 8486
mp 273 7914 8487
intro 8488
dne 8489
intro 8490
gen 8491
gen 8492
gen 8493
gen 8494
mp 635 8472 8495
intro 8496
* 6 446
s 8498
* 8499 1
* 7186 17
s 8501
= 8500 8502
imp 8503 89
all 8504
imp 8505 89
imp 1471 8506
all 8507
imp 8508 89
all 8509
imp 204 450
imp 326 8511
all 8512
* 6 590
s 8514
* 8515 1
* 5796 17
s 8517
= 8516 8518
imp 8519 89
all 8520
imp 8521 89
imp 501 8522
all 8523
imp 8524 89
all 8525
imp 8526 89
imp 8513 8527
imp 441 8528
spec 520 17 1943
spec 8529 5 8530
mp 571 8531 1943
mp 578 8532 1943
+ 7191 112
= 5 8534
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
imp 7777 8539
imp 8540 89
imp 774 6831
imp 758 8542
all 8543
all 8544
imp 8545 89
imp 8541 8546
imp 8547 89
imp 8548 89
all 8549
imp 8550 89
s 7916
* 505 446
+ 8553 17
* 8552 8554
+ 446 8555
= 8556 540
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
imp 538 8561
imp 8562 89
* 7221 112
s 8564
* 7220 597
+ 8566 127
* 8565 8567
+ 597 8568
= 8569 599
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
imp 596 8574
imp 8575 89
imp 606 8576
imp 589 8577
all 8578
all 8579
imp 8580 89
imp 8563 8581
imp 8582 89
s 399
* 263 127
+ 8585 5
* 8584 8586
+ 127 8587
spec 8549 8588 1943
= 25 505
imp 8590 89
all 8591
imp 8592 89
imp 121 6027
spec 175 5 1943
spec 8594 263 8595
= 128 505
imp 8597 89
all 8598
imp 8599 89
= 25 127
imp 8601 89
all 8602
imp 8603 89
imp 1978 121
imp 1870 8605
imp 108 710
imp 1622 8607
all 8608
spec 125 5 1943
spec 8609 112 8610
spec 8606 263 8611
mp 8604 8612 1943
+ 5695 1
= 8614 505
imp 8615 89
all 8616
imp 8617 89
= 128 5695
imp 8619 89
all 8620
imp 8621 89
* 51 446
= 1700 8623
imp 8624 89
all 8625
imp 8626 89
+ 8623 1
= 8628 5
imp 8629 89
all 8630
imp 8631 89
imp 8632 1978
imp 8627 8633
= 1030 17
imp 8635 89
all 8636
imp 8637 89
imp 108 2030
imp 8638 8639
all 8640
spec 125 112 1943
spec 8641 5291 8642
spec 8634 263 8643
= 112 5291
imp 2533 1978
spec 110 112 1943
spec 8646 5291 8647
= 1 5695
spec 56 112 1943
refl 5291
law 8651
subst 8649 5291 112 8650 8652
mp 8645 8648 8653
mp 8622 8644 8654
= 128 127
imp 8656 89
all 8657
imp 8658 89
= 8628 643
imp 8660 89
all 8661
imp 8662 89
imp 1978 8663
imp 4740 8664
= 313 638
imp 8666 89
all 8667
imp 8668 89
+ 4880 1
= 8670 952
imp 8671 89
all 8672
imp 8673 89
imp 108 8674
imp 8669 8675
all 8676
= 8670 148
imp 8678 89
all 8679
imp 8680 89
imp 108 8681
imp 571 8682
all 8683
all 8684
spec 157 51 1943
spec 8685 168 8686
spec 8677 112 8687
spec 8665 112 8688
mp 4736 8689 4749
spec 92 112 1943
mp 8659 8690 8691
mp 8618 8655 8692
mp 8600 8613 8693
mp 8593 8596 8694
mp 538 1943 8695
* 1 8586
+ 8697 127
* 8698 264
+ 8699 5
= 8588 8700
spec 8558 8698 1943
s 548
* 8703 8554
+ 446 8704
* 1 8554
+ 8706 446
* 8707 506
+ 8708 17
= 8705 8709
s 7778
* 7185 590
+ 8712 5
* 8711 8713
+ 590 8714
* 1 8713
+ 8716 590
* 8717 7186
+ 8718 5
= 8715 8719
all 8720
s 7801
* 7220 17
+ 8723 5
* 8722 8724
+ 17 8725
* 1 8724
+ 8727 17
* 8728 7221
+ 8729 5
= 8726 8730
all 8731
all 8732
spec 533 263 1943
spec 8733 127 8734
spec 8721 5 8735
spec 8710 1 8736
mp 8701 8702 8737
intro 8738
mp 8560 8696 8739
intro 8740
mp 8563 1943 8741
= 7856 8568
imp 8743 89
all 8744
imp 8745 89
* 6360 1
= 8747 5
imp 8748 89
all 8749
imp 8750 89
+ 765 5
= 8752 6397
imp 8753 89
all 8754
imp 8755 89
imp 8756 89
imp 6396 8757
imp 8758 89
imp 8751 8759
imp 6404 8760
+ 8712 112
* 8502 8762
= 169 6406
imp 8764 89
all 8765
imp 8766 89
+ 6411 17
= 798 8768
imp 8769 89
all 8770
imp 8771 89
imp 8772 89
imp 8767 8773
imp 8774 89
* 6406 1
= 8776 5
imp 8777 89
all 8778
imp 8779 89
+ 798 5
= 8781 8768
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
imp 8767 8786
imp 8787 89
imp 8780 8788
imp 8775 8789
all 8790
= 169 6957
imp 8792 89
all 8793
imp 8794 89
+ 6962 17
= 1036 8796
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
imp 8795 8801
imp 8802 89
* 6957 1
= 8804 5
imp 8805 89
all 8806
imp 8807 89
+ 1036 5
= 8809 8796
imp 8810 89
all 8811
imp 8812 89
imp 8813 89
imp 8795 8814
imp 8815 89
imp 8808 8816
imp 8803 8817
all 8818
all 8819
= 1179 540
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
imp 538 8825
imp 8826 89
+ 1179 5
= 8828 540
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
imp 538 8833
imp 8834 89
imp 552 8835
imp 8827 8836
all 8837
all 8838
all 8839
spec 566 590 1943
spec 8840 446 8841
spec 8820 5 8842
spec 8791 1 8843
spec 8761 8763 8844
mp 606 8845 1943
= 7856 8565
imp 8847 89
all 8848
imp 8849 89
* 848 597
s 8851
* 8852 127
s 8853
= 8747 8854
imp 8855 89
all 8856
imp 8857 89
* 8854 5
= 8747 8859
imp 8860 89
all 8861
imp 8862 89
imp 8858 8863
= 8776 17
imp 8865 89
all 8866
imp 8867 89
= 8776 69
imp 8869 89
all 8870
imp 8871 89
imp 8868 8872
all 8873
spec 346 8499 1943
spec 8874 8502 8875
spec 8864 8762 8876
* 6 597
s 8878
* 8879 1
= 8880 8854
imp 8881 89
all 8882
imp 8883 89
imp 2025 8884
spec 8885 5 1943
mp 589 8886 1943
mp 8850 8877 8887
mp 8746 8846 8888
intro 8889
intro 8890
gen 8891
gen 8892
mp 8580 8742 8893
intro 8894
mp 8583 8589 8895
intro 8896
mp 8551 1943 8897
intro 8898
gen 8899
mp 8510 8533 8900
intro 8901
dne 8902
intro 8903
intro 8904
intro 8905
gen 8906
gen 8907
gen 8908
gen 8909
mp 630 8497 8910
intro 8911
mp 538 1943 1943
intro 8913
intro 8914
mp 546 1943 8915
intro 8916
dne 8917
mp 538 1943 8918
mp 544 1943 1943
intro 8920
intro 8921
mp 546 1943 8922
intro 8923
dne 8924
+ 590 17
= 8926 8534
imp 8927 89
all 8928
imp 8929 89
= 7778 17
imp 8931 89
all 8932
+ 7226 127
= 1474 8934
imp 8935 89
all 8936
imp 8937 89
* 8 7186
+ 8939 112
= 8926 8940
spec 8936 8 1943
* 18 7221
+ 8943 127
= 2306 8944
* 5 7186
+ 8946 112
subst 3951 590 8947 1943 4060
* 17 7221
+ 8949 127
+ 8950 1
= 8951 8944
* 7221 5
= 1 8953
refl 7778
law 8955
subst 8954 7778 17 1943 8956
subst 4639 17 7778 8957 4647
+ 8950 8953
= 8959 1
* 127 446
* 1 8961
* 5 8961
+ 2559 112
+ 8963 8964
+ 5 8965
+ 4062 8966
+ 8962 8967
+ 1 8968
= 1 8944
= 8944 1
+ 8963 2559
+ 5 8972
+ 4062 8973
+ 8962 8974
+ 1 8975
+ 8976 112
* 446 590
* 5 8978
* 17 8978
+ 8980 2561
+ 17 8981
+ 3727 8982
+ 8979 8983
+ 5 8984
+ 8985 127
= 8986 1
+ 8975 112
+ 1 8988
+ 8984 127
+ 5 8990
= 8991 8
= 8990 1
+ 8974 112
+ 8962 8994
+ 8983 127
+ 8979 8996
+ 8979 1
= 8997 8998
= 8996 1
+ 8973 112
+ 4062 9001
+ 8982 127
+ 3727 9003
+ 3727 1
= 9004 9005
= 9003 1
+ 8972 112
+ 5 9008
+ 8981 127
+ 17 9010
= 9011 25
+ 8981 1
+ 2561 1
+ 8980 9014
= 9013 9015
* 590 597
* 112 9017
+ 9018 5
+ 9019 1
+ 9018 8
= 9020 9021
all 9022
spec 23 8963 1943
spec 9023 2559 9024
spec 9016 112 9025
refl 9009
law 9027
subst 9012 9008 8965 9026 9028
+ 8982 1
+ 17 9013
= 9030 9031
+ 112 8
= 159 9033
all 9034
spec 23 5 1943
spec 9035 8972 9036
spec 9032 112 9037
subst 9007 9009 8966 9029 9038
refl 9002
law 9040
subst 9006 9001 8966 9039 9041
+ 8983 1
+ 3727 9030
= 9043 9044
+ 3729 5
+ 9046 1
+ 3729 8
= 9047 9048
all 9049
spec 23 4062 1943
spec 9050 8973 9051
spec 9045 112 9052
subst 9000 9002 8967 9042 9053
refl 8995
law 9055
subst 8999 8994 8967 9054 9056
+ 8984 1
+ 8979 9043
= 9058 9059
* 17 9017
+ 9061 5
+ 9062 1
+ 9061 8
= 9063 9064
all 9065
spec 23 8962 1943
spec 9066 8974 9067
spec 9060 112 9068
subst 8993 8995 8968 9057 9069
refl 8989
law 9071
subst 8992 8988 8968 9070 9072
+ 8985 1
+ 5 9058
= 9074 9075
spec 23 1 1943
spec 22 8975 9077
spec 9076 112 9078
subst 8987 8989 8969 9073 9079
= 8944 4269
= 8943 1
+ 8961 446
+ 51 9083
* 13 9084
+ 5 17
+ 8978 590
+ 51 9087
* 9086 9088
= 9089 1
+ 8962 4062
+ 1 9091
+ 9092 8973
+ 8979 3727
+ 5 9094
+ 9095 8982
= 9096 1
+ 9091 8973
+ 1 9098
+ 9094 8982
+ 5 9100
= 9101 8
+ 9094 1
+ 8979 9005
= 9103 9104
spec 9066 4062 9067
spec 9105 8973 9106
refl 9099
law 9108
subst 9102 9098 8975 9107 9109
+ 9095 1
+ 5 9103
= 9111 9112
spec 22 9091 9077
spec 9113 8973 9114
subst 9097 9099 8976 9110 9115
* 1 9084
* 5 9084
+ 9117 9118
* 5 9088
* 17 9088
+ 9120 9121
= 9122 1
+ 9092 9118
+ 9095 9121
= 9125 9111
= 9121 1
* 5 51
* 5 9083
+ 9128 9129
* 17 51
* 17 9087
+ 9131 9132
= 9133 1
+ 5 9129
+ 17 9132
= 9136 25
+ 8978 1
* 17 9138
+ 8980 70
= 9139 9140
* 112 8
+ 148 335
= 9142 9143
all 9144
spec 74 5 1943
spec 9145 8961 9146
spec 9141 446 9147
refl 9135
law 9149
subst 9137 9129 8972 9148 9150
+ 1 9132
= 9133 9152
spec 53 5 1943
refl 9130
law 9155
subst 9153 9128 5 9154 9156
subst 9134 9135 8973 9151 9157
* 17 313
+ 9131 70
= 9159 9160
spec 9145 51 9146
spec 9161 9083 9162
subst 9127 9130 8973 9158 9163
refl 9124
law 9165
subst 9126 9118 8973 9164 9166
+ 1 9121
= 9122 9168
= 9120 1
* 1 9083
+ 52 9171
* 5 9087
+ 9128 9173
= 9174 1
+ 1 9171
+ 5 9173
= 9177 8
* 5 9138
+ 8979 59
= 9179 9180
spec 74 1 1943
spec 73 8961 9182
spec 9181 446 9183
refl 9176
law 9185
subst 9178 9171 9091 9184 9186
+ 1 9173
= 9174 9188
spec 53 1 1943
refl 9172
law 9191
subst 9189 52 1 9190 9192
subst 9175 9176 9092 9187 9193
* 5 313
+ 9128 59
= 9195 9196
spec 73 51 9182
spec 9197 9083 9198
subst 9170 9172 9092 9194 9199
refl 9119
law 9201
subst 9169 9117 9092 9200 9202
subst 9123 9124 9093 9167 9203
* 9086 1
+ 59 70
= 9205 9206
spec 80 1 1943
spec 79 5 9208
spec 9207 9084 9209
subst 9090 9119 9093 9204 9210
subst 9090 9093 8976 9116 9211
* 13 7186
* 9086 7221
= 9214 9205
= 7221 1
+ 9083 51
+ 9087 51
= 9218 1
+ 51 446
+ 8961 9220
+ 8978 313
+ 51 9138
= 9222 9223
+ 9017 8
+ 9017 1
+ 5 9226
= 9225 9227
all 9228
spec 34 8961 1943
spec 9229 51 9230
spec 9224 446 9231
+ 446 51
+ 8961 9233
+ 590 51
+ 8978 9235
= 9236 9138
+ 1 590
= 1030 9238
spec 15 446 1943
spec 9239 51 9240
refl 9234
law 9242
subst 9237 9233 9220 9241 9243
+ 9087 1
+ 8978 1030
= 9245 9246
+ 9017 5
+ 9248 1
= 9249 9225
all 9250
spec 23 8961 1943
spec 9251 446 9252
spec 9247 51 9253
subst 9219 9234 9221 9244 9254
subst 9219 9221 9084 9232 9255
s 9083
= 1 9218
+ 9083 0
s 9259
+ 9087 0
s 9261
= 9262 193
add0 9083
law 9264
refl 9260
law 9266
subst 9263 9259 9083 9265 9267
addS 9083 0
law 9269
subst 9219 9260 9257 9268 9270
refl 9217
law 9272
subst 9258 9217 9257 9271 9273
= 7221 193
= 7220 1
+ 51 127
* 9277 446
* 9220 590
= 9279 1
+ 446 8961
spec 9239 8961 9240
+ 8623 8961
* 51 590
+ 9284 8978
+ 1 8978
= 9285 9286
spec 56 446 1943
refl 9283
law 9289
subst 9287 8623 446 9288 9290
* 9220 1
* 446 1
+ 55 9293
= 9292 9294
* 1948 1
+ 55 59
= 9296 9297
all 9298
spec 80 51 1943
spec 9299 127 9300
spec 9295 446 9301
subst 9280 9283 9281 9291 9302
subst 9280 9281 9083 9282 9303
= 7220 2552
= 638 1
+ 127 51
= 1700 4274
spec 15 127 1943
spec 9308 51 9309
= 1 9233
= 9233 1
+ 127 0
s 9313
+ 446 0
s 9315
= 9316 193
add0 127
law 9318
refl 9314
law 9320
subst 9317 9313 127 9319 9321
addS 127 0
law 9323
subst 9312 9314 636 9322 9324
refl 9307
law 9326
subst 9311 9307 636 9325 9327
subst 9306 9307 9277 9310 9328
refl 7185
law 9330
subst 9305 636 9277 9329 9331
subst 9276 9278 9083 9304 9332
refl 7186
law 9334
subst 9275 7185 9083 9333 9335
subst 9216 9257 9217 9274 9336
subst 9216 9217 9084 9256 9337
refl 9213
law 9339
subst 9215 7186 9084 9338 9340
= 8943 7226
spec 8479 1 8480
refl 8939
law 9344
subst 9342 8 13 9343 9345
subst 9082 9213 9085 9341 9346
subst 9082 9085 8976 9212 9347
refl 8940
law 9349
subst 9081 8939 8976 9348 9350
subst 8971 8977 8969 9080 9351
subst 8970 8940 8969 9352 9350
+ 8966 9092
+ 2561 127
+ 8980 9355
+ 17 9356
+ 9357 9095
= 9358 1
+ 4062 8965
+ 8962 9360
+ 1 9361
+ 5 9362
+ 3727 9356
+ 8979 9364
+ 5 9365
+ 17 9366
= 9367 1
+ 5 9361
+ 1 9369
+ 17 9365
+ 5 9371
= 9372 8
= 9371 1
+ 5 9360
+ 8962 9375
+ 17 9364
+ 8979 9377
= 9378 8998
+ 17 9005
+ 3727 25
= 9380 9381
+ 5 113
= 9033 9383
all 9384
spec 34 5 1943
spec 9385 4062 9386
spec 9382 8965 9387
refl 9376
law 9389
subst 9379 9375 8967 9388 9390
+ 17 8998
+ 8979 25
= 9392 9393
spec 9385 8962 9386
spec 9394 9360 9395
subst 9374 9376 8968 9391 9396
refl 9370
law 9398
subst 9373 9369 8968 9397 9399
spec 9385 1 9386
spec 32 9361 9401
subst 9368 9370 8969 9400 9402
+ 8965 9092
+ 5 9404
+ 9356 9095
+ 17 9406
= 9407 25
= 9406 1
+ 4062 8964
+ 8962 9410
+ 1 9411
+ 8963 9412
+ 3727 9355
+ 8979 9414
+ 5 9415
+ 8980 9416
= 9417 1
+ 8963 9411
+ 1 9419
+ 8980 9415
+ 5 9421
= 9422 8
= 9421 1
+ 8963 9410
+ 8962 9425
+ 8980 9414
+ 8979 9427
= 9428 8998
+ 8980 9005
+ 8980 1
+ 3727 9431
= 9430 9432
+ 9018 1
+ 5 9434
= 9021 9435
all 9436
spec 34 8963 1943
spec 9437 4062 9438
spec 9433 8964 9439
refl 9426
law 9441
subst 9429 9425 9360 9440 9442
+ 8980 8998
+ 8979 9431
= 9444 9445
spec 9437 8962 9438
spec 9446 9410 9447
subst 9424 9426 9361 9443 9448
refl 9420
law 9450
subst 9423 9419 9361 9449 9451
+ 8980 8
+ 5 9431
= 9453 9454
spec 9437 1 9438
spec 9455 9411 9456
subst 9418 9420 9362 9452 9457
+ 8964 9092
+ 8963 9459
+ 9355 9095
+ 8980 9461
= 9462 9431
= 9461 1
+ 4062 112
+ 8962 9465
+ 1 9466
+ 2559 9467
+ 3727 127
+ 8979 9469
+ 5 9470
+ 2561 9471
= 9472 1
+ 2559 9466
+ 1 9474
+ 2561 9470
+ 5 9476
= 9477 8
= 9476 1
+ 2559 9465
+ 8962 9480
+ 2561 9469
+ 8979 9482
= 9483 8998
+ 2561 9005
+ 3727 9014
= 9485 9486
* 112 597
+ 9488 8
+ 9488 1
+ 5 9490
= 9489 9491
all 9492
spec 34 2559 1943
spec 9493 4062 9494
spec 9487 112 9495
refl 9481
law 9497
subst 9484 9480 9410 9496 9498
+ 2561 8998
+ 8979 9014
= 9500 9501
spec 9493 8962 9494
spec 9502 9465 9503
subst 9479 9481 9411 9499 9504
refl 9475
law 9506
subst 9478 9474 9411 9505 9507
+ 2561 8
+ 5 9014
= 9509 9510
spec 9493 1 9494
spec 9511 9466 9512
subst 9473 9475 9412 9508 9513
+ 112 9092
+ 2559 9515
+ 127 9095
+ 2561 9517
= 9518 9014
= 9517 1
+ 112 9091
+ 1 9521
+ 127 9094
+ 5 9523
= 9524 8
= 9523 1
+ 112 4062
+ 8962 9527
+ 127 3727
+ 8979 9529
= 9530 8998
= 128 4269
spec 15 112 1943
spec 9532 4062 9533
refl 9528
law 9535
subst 9531 9527 9465 9534 9536
+ 127 8998
+ 8979 128
= 9538 9539
+ 446 8
+ 5 1700
= 9541 9542
all 9543
spec 34 112 1943
spec 9544 8962 9545
spec 9540 4062 9546
subst 9526 9528 9466 9537 9547
refl 9522
law 9549
subst 9525 9521 9466 9548 9550
+ 127 8
+ 5 128
= 9552 9553
spec 9544 1 9545
spec 9554 9091 9555
subst 9520 9522 9467 9551 9556
refl 9516
law 9558
subst 9519 9515 9467 9557 9559
+ 9355 1
+ 2561 128
= 9561 9562
+ 9488 5
+ 9564 1
= 9565 9489
all 9566
spec 23 2559 1943
spec 9567 112 9568
spec 9563 9092 9569
subst 9464 9516 9468 9560 9570
subst 9464 9468 9412 9514 9571
refl 9460
law 9573
subst 9463 9459 9412 9572 9574
+ 9356 1
+ 8980 9561
= 9576 9577
spec 9023 8964 9024
spec 9578 9092 9579
subst 9409 9460 9413 9575 9580
subst 9409 9413 9362 9458 9581
refl 9405
law 9583
subst 9408 9404 9362 9582 9584
+ 9357 1
+ 17 9576
= 9586 9587
spec 9035 8965 9036
spec 9588 9092 9589
subst 9359 9405 9363 9585 9590
subst 9359 9363 8969 9403 9591
+ 8966 7778
+ 9357 8953
= 9594 9586
= 8953 1
* 9084 1
* 9088 5
= 9598 1
* 9083 1
+ 55 9600
* 9087 5
+ 244 9602
= 9603 1
+ 1 9600
+ 5 9602
= 9606 8
= 9602 1
* 8961 1
+ 9609 9293
* 8978 5
+ 9611 3735
= 9612 1
+ 8962 9293
+ 8979 3735
= 9615 8998
spec 2553 1 2554
refl 9614
law 9618
subst 9616 9293 4062 9617 9619
+ 1 3735
= 9612 9621
= 9611 1
* 127 4062
* 446 3727
= 9625 1
* 1 127
* 9627 446
* 2559 1
* 5 9293
= 9629 9630
spec 86 1 1943
spec 85 127 9632
spec 9631 446 9633
* 127 1
* 9635 446
* 2572 590
= 9637 2552
= 9293 4062
spec 66 127 1943
spec 9639 1 9640
refl 9636
law 9642
subst 9638 9635 9627 9641 9643
= 1 9637
* 2572 1
* 446 59
= 9646 9647
* 3735 1
* 590 59
= 9649 9650
all 9651
spec 86 127 1943
spec 9652 1 9653
spec 9648 446 9654
subst 9645 9636 9624 9655 9643
subst 9626 9636 9628 9644 9656
subst 9626 9628 8962 9634 9657
* 127 9293
* 446 3735
= 9660 9293
refl 9659
law 9662
subst 9661 9293 4062 9617 9663
* 8978 1
* 446 2525
= 9665 9666
spec 9652 446 9653
spec 9667 1 9668
subst 9623 9659 9624 9664 9669
subst 9623 9624 8962 9658 9670
refl 9610
law 9672
subst 9622 9609 8962 9671 9673
subst 9613 9614 9091 9620 9674
* 9087 1
+ 9665 2525
= 9676 9677
* 9248 1
* 9017 1
+ 9680 59
= 9679 9681
all 9682
spec 80 8961 1943
spec 9683 446 9684
spec 9678 1 9685
subst 9608 9610 9091 9675 9686
refl 9605
law 9688
subst 9607 9600 9091 9687 9689
+ 1 9602
= 9603 9691
spec 56 1 1943
refl 9601
law 9694
subst 9692 55 1 9693 9695
subst 9604 9605 9092 9690 9696
* 9088 1
+ 55 9676
= 9698 9699
spec 9299 9083 9300
spec 9700 1 9701
subst 9599 9601 9092 9697 9702
= 8953 64
subst 9704 7186 9084 9338 8956
subst 9596 9597 9092 9703 9705
refl 9593
law 9707
subst 9595 7778 9092 9706 9708
+ 1 8953
= 8959 9710
= 8950 1
= 8950 4269
= 8949 1
= 8949 70
refl 8946
law 9716
subst 9715 7186 9084 9338 9717
subst 9714 9118 8973 9164 9718
refl 8947
law 9720
subst 9713 8946 8973 9719 9721
subst 9712 9001 8966 9039 9722
+ 8947 7778
refl 9724
law 9725
subst 9711 8947 8966 9723 9726
subst 8960 9593 9354 9709 9727
subst 8960 9354 8969 9592 9728
subst 8960 8969 8940 9353 9729
subst 8952 7778 17 8958 9730
subst 8945 8947 590 8948 9731
mp 8941 8942 9732
intro 9733
mp 8938 1943 9734
intro 9735
gen 9736
mp 8933 1943 9737
intro 9738
dne 9739
mp 8930 1943 9740
intro 9741
gen 9742
mp 543 8925 9743
intro 9744
dne 9745
mp 557 8919 9746
intro 9747
intro 9748
intro 9749
gen 9750
gen 9751
gen 9752
gen 9753
gen 9754
mp 567 8912 9755
intro 9756
+ 3942 17
* 741 9758
+ 112 9759
= 9760 1
* 5 112
* 1 9762
* 1 2544
* 112 112
* 17 9765
* 1 9766
+ 17 2544
+ 5 9768
+ 9767 9769
+ 9764 9770
+ 9763 9771
+ 64 9772
* 5 9758
+ 9774 112
* 9775 636
+ 9776 17
= 1 9777
= 9777 1
+ 9767 9768
+ 9764 9780
+ 9763 9781
+ 64 9782
+ 9783 5
* 17 127
* 5 9785
* 112 127
* 5 9787
* 127 127
* 112 9789
* 5 9790
+ 112 9787
+ 9791 9792
+ 9788 9793
+ 9786 9794
+ 2542 9795
+ 9796 17
= 9797 1
+ 9782 5
+ 64 9799
+ 9795 17
+ 2542 9801
+ 2542 1
= 9802 9803
= 9801 1
+ 9781 5
+ 9763 9806
+ 9794 17
+ 9786 9808
+ 9786 1
= 9809 9810
= 9808 1
+ 9780 5
+ 9764 9813
+ 9793 17
+ 9788 9815
+ 9788 1
= 9816 9817
= 9815 1
+ 9768 5
+ 9767 9820
+ 9792 17
+ 9791 9822
+ 9791 1
= 9823 9824
= 9822 1
+ 5 2544
+ 17 9827
+ 112 25
+ 17 113
= 9829 9830
all 9554
spec 34 17 1943
spec 9832 5 9833
spec 9831 2544 9834
+ 2544 5
+ 17 9836
+ 9787 17
+ 112 9838
= 9839 113
+ 9787 1
+ 1 9787
= 9841 9842
spec 15 2544 1943
spec 9843 5 9844
refl 9837
law 9846
subst 9840 9836 9827 9845 9847
+ 9792 1
+ 112 9841
= 9849 9850
+ 6689 1
= 9852 9552
all 9853
spec 23 17 1943
spec 9854 2544 9855
spec 9851 5 9856
subst 9826 9837 9828 9848 9857
subst 9826 9828 9769 9835 9858
refl 9821
law 9860
subst 9825 9820 9769 9859 9861
+ 9793 1
+ 9791 9849
= 9863 9864
* 446 446
* 127 9866
* 17 9867
+ 9868 5
+ 9869 1
+ 9868 8
= 9870 9871
all 9872
spec 23 9767 1943
spec 9873 9768 9874
spec 9865 5 9875
subst 9819 9821 9770 9862 9876
refl 9814
law 9878
subst 9818 9813 9770 9877 9879
+ 9794 1
+ 9788 9863
= 9881 9882
* 17 8961
+ 9884 5
+ 9885 1
+ 9884 8
= 9886 9887
all 9888
spec 23 9764 1943
spec 9889 9780 9890
spec 9883 5 9891
subst 9812 9814 9771 9880 9892
refl 9807
law 9894
subst 9811 9806 9771 9893 9895
+ 9795 1
+ 9786 9881
= 9897 9898
* 112 446
* 17 9900
+ 9901 5
+ 9902 1
+ 9901 8
= 9903 9904
all 9905
spec 23 9763 1943
spec 9906 9781 9907
spec 9899 5 9908
subst 9805 9807 9772 9896 9909
refl 9800
law 9911
subst 9804 9799 9772 9910 9912
+ 9796 1
+ 2542 9897
= 9914 9915
+ 9836 1
+ 2544 8
= 9917 9918
all 9919
spec 23 64 1943
spec 9920 9782 9921
spec 9916 5 9922
subst 9798 9800 9773 9913 9923
= 9777 42
= 9776 1
+ 9764 17
+ 64 9927
+ 51 112
* 9928 9929
+ 9788 112
+ 2542 9931
* 9932 9277
= 9933 1
+ 64 9763
+ 9935 9781
+ 2542 9786
+ 9937 1
+ 2542 9810
= 9938 9939
spec 9920 9763 9921
spec 9940 9781 9941
* 64 9929
* 9927 9929
+ 9943 9944
* 2542 9277
* 9931 9277
+ 9946 9947
= 9948 1
+ 9935 9944
+ 9937 9947
= 9951 9938
= 9947 1
+ 9764 9767
+ 9954 9768
+ 9788 9791
+ 9956 1
+ 9788 9824
= 9957 9958
spec 9889 9767 9890
spec 9959 9768 9960
* 9764 9929
* 17 9929
+ 9962 9963
* 9788 9277
* 112 9277
+ 9965 9966
= 9967 1
+ 9954 9963
+ 9956 9966
= 9970 9957
= 9966 1
+ 9131 2544
* 112 51
+ 9974 9787
= 9975 9842
spec 53 17 1943
refl 9973
law 9978
subst 9976 9131 17 9977 9979
* 112 313
+ 9974 335
= 9981 9982
* 127 8
* 127 5
+ 9985 9635
= 9984 9986
all 9987
spec 74 17 1943
spec 9988 51 9989
spec 9983 112 9990
subst 9972 9973 9768 9980 9991
refl 9969
law 9993
subst 9971 9963 9768 9992 9994
+ 1 9966
= 9967 9996
= 9965 1
* 9764 51
* 9764 112
+ 9999 10000
* 9788 51
* 9788 127
+ 10002 10003
= 10004 1
+ 9764 10000
+ 9788 10003
= 10007 9817
= 10003 1
* 2544 112
* 1 10010
* 9787 127
* 5 10012
= 10013 59
* 9787 1
* 112 9635
= 10015 10016
* 9985 1
* 127 59
= 10018 10019
all 10020
spec 86 17 1943
spec 10021 112 10022
spec 10017 112 10023
refl 10011
law 10025
subst 10014 10010 9766 10024 10026
* 9788 1
* 5 10015
= 10028 10029
spec 85 2544 9632
spec 10030 112 10031
subst 10009 10011 9767 10027 10032
refl 10006
law 10034
subst 10008 10000 9767 10033 10035
+ 1 10003
= 10004 10037
spec 53 9764 1943
refl 10001
law 10040
subst 10038 9999 9764 10039 10041
subst 10005 10006 9954 10036 10042
* 9788 313
+ 10002 10028
= 10044 10045
* 9884 8
* 9884 5
* 9884 1
+ 10048 10049
= 10047 10050
all 10051
spec 74 9764 1943
spec 10052 51 10053
spec 10046 112 10054
subst 9998 10001 9954 10043 10055
refl 9964
law 10057
subst 9997 9962 9954 10056 10058
subst 9968 9969 9955 9995 10059
* 9931 1
+ 10028 335
= 10061 10062
* 9885 1
+ 10049 59
= 10064 10065
all 10066
spec 80 9764 1943
spec 10067 17 10068
spec 10063 9929 10069
subst 9953 9964 9955 10060 10070
subst 9953 9955 9781 9961 10071
refl 9950
law 10073
subst 9952 9944 9781 10072 10074
+ 1 9947
= 9948 10076
= 9946 1
* 64 51
* 64 112
+ 10079 10080
* 2542 51
* 2542 127
+ 10082 10083
= 10084 1
+ 64 10080
+ 2542 10083
= 10087 9803
* 2542 1
* 5 70
= 10089 10090
spec 85 5 9632
spec 10091 112 10092
refl 10086
law 10094
subst 10088 10080 9763 10093 10095
+ 1 10083
= 10084 10097
spec 53 64 1943
refl 10081
law 10100
subst 10098 10079 64 10099 10101
subst 10085 10086 9935 10096 10102
* 2542 313
+ 10082 10089
= 10104 10105
* 2544 8
* 2544 5
+ 10108 2608
= 10107 10109
all 10110
spec 74 64 1943
spec 10111 51 10112
spec 10106 112 10113
subst 10078 10081 9935 10103 10114
refl 9945
law 10116
subst 10077 9943 9935 10115 10117
subst 9949 9950 9936 10075 10118
* 9932 1
+ 10089 10061
= 10120 10121
* 9836 1
+ 2608 59
= 10123 10124
all 10125
spec 80 64 1943
spec 10126 9927 10127
spec 10122 9929 10128
subst 9934 9945 9936 10119 10129
subst 9934 9936 9783 9942 10130
* 9928 380
* 9932 636
= 10133 10120
= 636 1
+ 112 51
spec 9532 51 9533
= 1 9307
= 9307 1
+ 112 0
s 10140
= 9314 193
add0 112
law 10143
refl 10141
law 10145
subst 10142 10140 112 10144 10146
addS 112 0
law 10148
subst 10139 10141 380 10147 10149
refl 10136
law 10151
subst 10138 10136 380 10150 10152
subst 10135 10136 9929 10137 10153
refl 10132
law 10155
subst 10134 380 9929 10154 10156
* 1 636
= 9776 10158
= 9775 1
+ 64 9764
+ 10161 17
+ 2542 9788
+ 10163 1
+ 2542 9817
= 10164 10165
spec 9920 9764 9921
spec 10166 17 10167
= 9775 2306
= 9774 1
* 1 9827
* 5 25
+ 2542 59
= 10172 10173
spec 73 5 9182
spec 10174 2544 10175
= 9774 59
= 9758 1
= 9758 42
= 9635 9627
spec 66 112 1943
spec 10180 17 10181
refl 523
law 10183
subst 10179 430 2544 10182 10184
subst 10178 9836 9827 9845 10185
refl 526
law 10187
subst 10177 523 9827 10186 10188
subst 10170 10171 10161 10176 10189
refl 527
law 10191
subst 10169 526 10161 10190 10192
subst 10160 10162 9928 10168 10193
refl 528
law 10195
subst 10159 527 9928 10194 10196
subst 9926 10132 9930 10157 10197
subst 9926 9930 9783 10131 10198
refl 529
law 10200
subst 9925 528 9783 10199 10201
subst 9779 9784 9773 9924 10202
subst 9778 529 9773 10203 10201
+ 9767 9827
+ 9764 10205
+ 9763 10206
+ 64 10207
+ 17 10208
+ 17 9787
+ 9791 10210
+ 9788 10211
+ 9786 10212
+ 2542 10213
+ 112 10214
= 10215 1
+ 17 10207
+ 64 10217
+ 112 10213
+ 2542 10219
= 10220 9803
= 10219 1
+ 17 10206
+ 9763 10223
+ 112 10212
+ 9786 10225
= 10226 9810
= 10225 1
+ 17 10205
+ 9764 10229
+ 112 10211
+ 9788 10231
= 10232 9817
= 10231 1
+ 9767 9828
+ 112 10210
+ 9791 10236
= 10237 9824
refl 10235
law 10239
subst 10238 9828 9769 9835 10240
+ 112 9824
+ 9791 113
= 10242 10243
spec 9832 9767 9833
spec 10244 9827 10245
subst 10234 10235 9770 10241 10246
refl 10230
law 10248
subst 10233 10229 9770 10247 10249
+ 112 9817
+ 9788 113
= 10251 10252
spec 9832 9764 9833
spec 10253 10205 10254
subst 10228 10230 9771 10250 10255
refl 10224
law 10257
subst 10227 10223 9771 10256 10258
+ 112 9810
+ 9786 113
= 10260 10261
spec 9832 9763 9833
spec 10262 10206 10263
subst 10222 10224 9772 10259 10264
refl 10218
law 10266
subst 10221 10217 9772 10265 10267
+ 112 9803
+ 2542 113
= 10269 10270
spec 9832 64 9833
spec 10271 10207 10272
subst 10216 10218 9773 10268 10273
= 9760 113
= 9759 1
+ 1 2576
+ 51 10277
* 10278 9827
* 5 127
+ 5 10280
+ 51 10281
* 10282 10210
= 10283 1
+ 9763 9954
+ 64 10285
+ 9827 10286
+ 9786 9956
+ 2542 10288
+ 10210 10289
= 10290 1
+ 9767 2544
+ 9764 10292
+ 9763 10293
+ 64 10294
+ 5 10295
+ 9791 9787
+ 9788 10297
+ 9786 10298
+ 2542 10299
+ 17 10300
= 10301 1
+ 5 10294
+ 64 10303
+ 17 10299
+ 2542 10305
= 10306 9803
= 10305 1
+ 5 10293
+ 9763 10309
+ 17 10298
+ 9786 10311
= 10312 9810
= 10311 1
+ 5 10292
+ 9764 10315
+ 17 10297
+ 9788 10317
= 10318 9817
+ 17 9824
+ 9791 25
= 10320 10321
spec 9385 9767 9386
spec 10322 2544 10323
refl 10316
law 10325
subst 10319 10315 10205 10324 10326
+ 17 9817
+ 9788 25
= 10328 10329
spec 9385 9764 9386
spec 10330 10292 10331
subst 10314 10316 10206 10327 10332
refl 10310
law 10334
subst 10313 10309 10206 10333 10335
+ 17 9810
+ 9786 25
= 10337 10338
spec 9385 9763 9386
spec 10339 10293 10340
subst 10308 10310 10207 10336 10341
refl 10304
law 10343
subst 10307 10303 10207 10342 10344
+ 17 9803
+ 2542 25
= 10346 10347
spec 9385 64 9386
spec 10348 10294 10349
subst 10302 10304 10208 10345 10350
+ 2544 10286
+ 5 10352
+ 9787 10289
+ 17 10354
= 10355 25
= 10354 1
+ 2544 10285
+ 64 10358
+ 9787 10288
+ 2542 10360
= 10361 9803
= 10360 1
+ 2544 9954
+ 9763 10364
+ 9787 9956
+ 9786 10366
= 10367 9810
= 10366 1
+ 2544 9767
+ 9764 10370
+ 9787 9791
+ 9788 10372
= 10373 9817
spec 9843 9767 9844
refl 10371
law 10376
subst 10374 10370 10292 10375 10377
+ 9787 9817
+ 9788 9841
= 10379 10380
+ 8961 8
+ 8961 1
+ 5 10383
= 10382 10384
all 10385
spec 34 2544 1943
spec 10386 9764 10387
spec 10381 9767 10388
subst 10369 10371 10293 10378 10389
refl 10365
law 10391
subst 10368 10364 10293 10390 10392
+ 9787 9810
+ 9786 9841
= 10394 10395
spec 10386 9763 10387
spec 10396 9954 10397
subst 10363 10365 10294 10393 10398
refl 10359
law 10400
subst 10362 10358 10294 10399 10401
+ 9787 9803
+ 2542 9841
= 10403 10404
spec 10386 64 10387
spec 10405 10285 10406
subst 10357 10359 10295 10402 10407
refl 10353
law 10409
subst 10356 10352 10295 10408 10410
+ 10210 1
+ 17 9841
= 10412 10413
spec 9035 2544 9036
spec 10414 10286 10415
subst 10291 10353 10296 10411 10416
subst 10291 10296 10208 10351 10417
* 51 9827
* 10277 9827
+ 10419 10420
* 51 10210
* 10281 10210
+ 10422 10423
= 10424 1
+ 9827 10420
+ 10210 10423
= 10427 10412
= 10423 1
+ 9763 9767
+ 10161 10430
+ 9786 9791
+ 10163 10432
= 10433 1
+ 9764 10430
+ 64 10435
+ 9788 10432
+ 2542 10437
= 10438 9803
+ 9788 9810
+ 9786 9817
= 10440 10441
+ 9884 1
+ 5 10443
= 9887 10444
all 10445
spec 34 9764 1943
spec 10446 9763 10447
spec 10442 9767 10448
refl 10436
law 10450
subst 10439 10435 10285 10449 10451
spec 10166 10430 10167
subst 10434 10436 10286 10452 10453
* 2576 9827
+ 10171 10455
* 5 10210
* 10280 10210
+ 10457 10458
= 10459 1
+ 10161 10455
+ 10163 10458
= 10462 10164
= 10458 1
* 2576 5
* 2576 2544
+ 10465 10466
* 10280 17
* 10280 9787
+ 10468 10469
= 10470 1
+ 9763 10466
+ 9786 10469
= 10473 9810
= 10469 1
* 112 2544
* 1 10476
* 127 9787
* 5 10478
= 10479 59
= 10478 1
* 430 112
* 3942 127
= 10483 9627
refl 10482
law 10485
subst 10484 430 2544 10182 10486
= 1 10483
* 3942 1
* 127 335
= 10489 10490
all 9648
spec 86 112 1943
spec 10492 17 10493
spec 10491 112 10494
subst 10488 10482 10476 10495 10486
subst 10481 10482 10010 10487 10496
subst 10481 10010 9766 10024 10497
refl 10477
law 10499
subst 10480 10476 9766 10498 10500
* 10280 1
* 5 9635
= 10502 10503
spec 85 112 9632
spec 10504 2544 10505
subst 10475 10477 9767 10501 10506
refl 10472
law 10508
subst 10474 10466 9767 10507 10509
+ 1 10469
= 10470 10511
= 10468 1
* 1 148
* 5 146
= 10515 59
spec 10180 5 10181
refl 10514
law 10518
subst 10516 148 9762 10517 10519
spec 10504 5 10505
subst 10513 10514 9763 10520 10521
refl 10467
law 10523
subst 10512 10465 9763 10522 10524
subst 10471 10472 10430 10510 10525
* 10280 25
+ 10468 10502
= 10527 10528
* 2537 8
* 2537 5
* 2537 1
+ 10531 10532
= 10530 10533
all 10534
spec 74 2576 1943
spec 10535 5 10536
spec 10529 2544 10537
subst 10464 10467 10430 10526 10538
refl 10461
law 10540
subst 10463 10455 10430 10539 10541
+ 1 10458
= 10459 10543
refl 10456
law 10545
subst 10544 10171 10161 10176 10546
subst 10460 10461 10431 10542 10547
* 10281 1
+ 59 10502
= 10549 10550
spec 79 2576 9208
spec 10551 9827 10552
subst 10429 10456 10431 10548 10553
subst 10429 10431 10286 10454 10554
refl 10426
law 10556
subst 10428 10420 10286 10555 10557
+ 1 10423
= 10424 10559
= 10422 1
* 51 2544
+ 244 10562
* 51 9787
+ 4880 10564
= 10565 1
+ 5 10562
+ 17 10564
= 10568 25
spec 56 2544 1943
refl 10567
law 10571
subst 10569 10562 2544 10570 10572
+ 1 10564
= 10565 10574
spec 56 5 1943
refl 10563
law 10577
subst 10575 244 5 10576 10578
subst 10566 10567 9827 10573 10579
* 51 25
+ 4880 55
= 10581 10582
* 51 8
+ 244 55
= 10584 10585
all 10586
spec 74 51 1943
spec 10587 5 10588
spec 10583 2544 10589
subst 10561 10563 9827 10580 10590
refl 10421
law 10592
subst 10560 10419 9827 10591 10593
subst 10425 10426 10287 10558 10594
* 10282 1
+ 55 10549
= 10596 10597
spec 9299 10277 9300
spec 10598 9827 10599
subst 10284 10421 10287 10595 10600
subst 10284 10287 10208 10418 10601
* 10278 523
* 10282 9758
= 10604 10596
refl 10603
law 10606
subst 10605 523 9827 10186 10607
* 1 9758
= 9759 10609
= 741 1
+ 10277 51
+ 10281 51
= 10613 1
+ 51 2576
+ 1 10615
+ 5 313
+ 51 8
= 10617 10618
spec 34 1 1943
spec 33 51 10620
spec 10619 2576 10621
+ 2576 51
+ 1 10623
+ 10280 51
+ 5 10625
= 10626 8
+ 10280 1
+ 1 10280
= 10628 10629
spec 15 2576 1943
spec 10630 51 10631
refl 10624
law 10633
subst 10627 10623 10615 10632 10634
+ 10281 1
+ 5 10628
= 10636 10637
spec 22 2576 9077
spec 10638 51 10639
subst 10614 10624 10616 10635 10640
subst 10614 10616 10278 10622 10641
s 10277
= 1 10613
+ 10277 0
s 10645
+ 10281 0
s 10647
= 10648 193
add0 10277
law 10650
refl 10646
law 10652
subst 10649 10645 10277 10651 10653
addS 10277 0
law 10655
subst 10614 10646 10643 10654 10656
refl 10612
law 10658
subst 10644 10612 10643 10657 10659
= 741 193
= 643 1
* 9929 1
* 9277 5
= 10664 1
+ 55 335
+ 244 9985
= 10667 1
+ 1 335
+ 5 9985
= 10670 8
spec 10180 1 10181
refl 10669
law 10673
subst 10671 335 2576 10672 10674
+ 1 9985
= 10667 10676
refl 10666
law 10678
subst 10677 55 1 9693 10679
subst 10668 10669 10277 10675 10680
* 9277 1
+ 55 9635
= 10682 10683
spec 9299 112 9300
spec 10684 1 10685
subst 10665 10666 10277 10681 10686
= 643 64
refl 385
law 10689
subst 10688 380 9929 10154 10690
subst 10662 10663 10277 10687 10691
refl 522
law 10693
subst 10661 385 10277 10692 10694
subst 10611 10643 10612 10660 10695
subst 10611 10612 10278 10642 10696
refl 524
law 10698
subst 10610 522 10278 10697 10699
subst 10276 10603 10279 10608 10700
subst 10276 10279 10208 10602 10701
refl 525
law 10703
subst 10275 524 10208 10702 10704
subst 9761 10209 9773 10274 10705
subst 9761 9773 529 10204 10706
gen 10707
gen 10708
gen 10709
gen 10710
mp 534 9757 10711
intro 10712
imp 501 8506
all 10714
imp 10715 89
all 10716
imp 10717 89
imp 204 10718
all 10719
spec 10719 1 1943
spec 92 1 1943
mp 92 10721 10722
intro 10723
imp 384 8506
all 10725
imp 10726 89
all 10727
imp 10728 89
imp 234 10729
imp 10719 10730
all 10731
= 7 0
imp 10733 89
all 10734
imp 10735 89
imp 10736 512
all 10737
imp 10738 89
all 10739
imp 10740 89
imp 97 10741
ind 10719
* 6 112
s 10744
* 10745 1
* 264 0
s 10747
= 10746 10748
imp 10749 89
all 10750
imp 10751 89
imp 10736 10752
all 10753
spec 10739 0 1943
spec 181 1 1943
imp 97 186
imp 262 10757
imp 108 4992
imp 1267 10759
all 10760
spec 125 193 1943
spec 10761 0 10762
spec 10758 1 10763
mp 10736 10764 1943
spec 97 1 1943
mp 97 10765 10766
mp 180 10756 10767
intro 10768
dne 10769
intro 10770
gen 10771
mp 10754 10755 10772
intro 10773
intro 10774
mp 10742 10743 10775
spec 7737 5 7738
mp 102 10777 7740
mp 234 10778 1943
mp 204 1943 10779
= 7 636
imp 10781 89
all 10782
imp 10783 89
* 7221 17
s 10785
= 8516 10786
imp 10787 89
all 10788
imp 10789 89
imp 10784 10790
all 10791
imp 10792 89
all 10793
imp 10794 89
* 462 5
= 10796 8711
imp 10797 89
all 10798
imp 10799 89
imp 10800 89
all 10801
= 113 112
imp 10803 89
all 10804
imp 10805 89
* 592 5
= 10807 8722
imp 10808 89
all 10809
imp 10810 89
imp 10811 89
all 10812
imp 10813 89
imp 1471 10814
imp 8659 10815
imp 7219 10816
imp 7212 10817
imp 6769 7269
imp 326 10819
all 10820
* 760 5
s 8747
= 10822 10823
imp 10824 89
all 10825
imp 10826 89
imp 10827 89
all 10828
imp 10829 89
imp 234 10830
imp 7350 10831
imp 10821 10832
imp 7265 10833
all 10834
= 313 597
imp 10836 89
all 10837
imp 10838 89
= 59 765
imp 10840 89
all 10841
imp 10842 89
imp 445 10843
imp 326 10844
all 10845
* 793 5
* 6480 1
s 10848
= 10847 10849
imp 10850 89
all 10851
imp 10852 89
imp 10853 89
all 10854
imp 10855 89
imp 234 10856
imp 457 10857
imp 10846 10858
imp 10839 10859
all 10860
all 10861
spec 478 112 1943
spec 10862 17 10863
spec 10835 17 10864
spec 10818 5 10865
mp 441 10866 1943
mp 453 10867 1943
spec 92 17 1943
mp 10806 10868 10869
mp 815 10870 1943
= 7 638
imp 10872 89
all 10873
imp 10874 89
* 8852 17
s 10876
= 8880 10877
imp 10878 89
all 10879
imp 10880 89
imp 10875 10881
all 10882
imp 10883 89
all 10884
imp 10885 89
= 7 848
imp 10887 89
all 10888
imp 10889 89
* 7490 1
* 7521 17
s 10892
= 10891 10893
imp 10894 89
all 10895
imp 10896 89
imp 10890 10897
all 10898
imp 10899 89
all 10900
imp 10901 89
* 127 10877
+ 10903 17
* 8852 10904
s 10905
= 8880 10906
imp 10907 89
all 10908
imp 10909 89
imp 10875 10910
all 10911
* 17 8711
+ 10913 1
spec 10900 10914 1943
* 793 1
= 10916 5
imp 10917 89
all 10918
imp 10919 89
s 8953
* 8565 10921
* 112 10921
+ 10923 5
* 7221 10924
s 10925
= 1 10906
* 8852 1
s 10928
* 127 10929
+ 10930 1
* 8852 10931
s 10932
* 8854 10929
= 10933 10934
* 7521 1
s 10936
* 5 10937
+ 10938 1
* 7521 10939
s 10940
* 7521 5
s 10942
* 10943 10937
= 10941 10944
all 10945
spec 489 7221 1943
spec 10946 112 10947
spec 10935 5 10948
refl 10926
law 10950
subst 10927 10926 10922 10949 10951
= 1 127
imp 10953 89
* 8854 10877
= 8880 10955
imp 10956 89
all 10957
imp 10958 89
* 7521 446
s 10960
= 10916 10961
imp 10962 89
all 10963
imp 10964 89
* 10961 5
= 10916 10966
imp 10967 89
all 10968
imp 10969 89
imp 10965 10970
= 8804 17
imp 10972 89
all 10973
imp 10974 89
= 8804 69
imp 10976 89
all 10977
imp 10978 89
imp 10975 10979
all 10980
* 193 590
s 10982
spec 346 10983 1943
spec 10981 8565 10984
spec 10971 10921 10985
= 10891 10961
imp 10987 89
all 10988
imp 10989 89
imp 2025 10990
spec 10991 1 1943
spec 210 1 1943
spec 209 127 10993
spec 349 1 1943
spec 348 127 10995
mp 10875 10996 1943
mp 2326 10994 10997
mp 10954 10998 1943
mp 1973 10992 10999
mp 8884 10986 11000
mp 10959 1943 11001
intro 11002
* 7521 112
s 11004
* 10961 11005
= 10891 11006
imp 11007 89
all 11008
imp 11009 89
subst 2347 1 127 1943 2356
* 848 765
s 11012
* 11013 1
= 11014 5
imp 11015 89
all 11016
imp 11017 89
* 10921 8565
= 1 10955
* 8854 1
* 1 8854
= 11021 11022
spec 66 8565 1943
spec 11023 10921 11024
refl 10922
law 11026
subst 11020 10922 11019 11025 11027
* 6450 1
= 11029 10877
imp 11030 89
all 11031
imp 11032 89
= 11014 11005
imp 11034 89
all 11035
imp 11036 89
* 11005 5
= 11014 11038
imp 11039 89
all 11040
imp 11041 89
imp 11037 11042
* 1022 798
s 11044
* 11045 1
= 11046 17
imp 11047 89
all 11048
imp 11049 89
= 11046 69
imp 11051 89
all 11052
imp 11053 89
imp 11050 11054
all 11055
spec 346 6421 1943
spec 11056 10921 11057
spec 11043 8565 11058
* 6421 17
= 11060 10921
spec 11031 17 1943
mp 11061 11062 1943
intro 11063
mp 11033 11059 11064
subst 11018 11019 10922 11028 11065
subst 11010 127 1 11011 11066
mp 10959 1943 11067
intro 11068
mp 10954 11003 11069
intro 11070
dne 11071
subst 10920 10922 10926 10952 11072
intro 11073
gen 11074
mp 10912 10915 11075
intro 11076
mp 10902 1943 11077
intro 11078
gen 11079
mp 10799 1943 11080
intro 11081
dne 11082
mp 10886 1943 11083
intro 11084
gen 11085
mp 10802 10871 11086
intro 11087
dne 11088
mp 10795 1943 11089
intro 11090
gen 11091
mp 10717 10780 11092
intro 11093
dne 11094
intro 11095
intro 11096
gen 11097
mp 10732 10776 11098
mp 10720 10724 11099
intro 11100
intro 11101
gen 11102
gen 11103
mp 521 10713 11104
intro 11105
s 148
* 17 11107
+ 11108 5
* 112 11109
s 11110
= 11111 1
* 17 17
* 5 11113
* 1 11114
* 1 17
+ 11116 2542
+ 11115 11117
+ 51 11118
s 430
* 11120 11107
= 1 11121
= 11121 1
+ 51 2542
+ 51 11116
* 11124 11125
+ 51 2544
+ 51 9762
* 11127 11128
= 11129 1
+ 11115 2542
+ 11125 11131
* 5 9766
+ 11133 2544
+ 11128 11134
= 11135 1
+ 11116 11131
+ 51 11137
+ 9762 11134
+ 51 11139
= 11140 313
+ 11133 1
+ 9762 11142
+ 9762 1
+ 11133 11144
= 11143 11145
+ 9785 8
+ 9785 1
+ 5 11148
= 11147 11149
all 11150
spec 34 11116 1943
spec 11151 11115 11152
spec 11146 2542 11153
refl 11138
law 11155
subst 11141 11137 11118 11154 11156
+ 11128 1
+ 51 11144
= 11158 11159
+ 1948 1
= 11161 10618
all 11162
spec 23 51 1943
spec 11163 11116 11164
spec 11160 11131 11165
subst 11136 11138 11119 11157 11166
* 51 11125
* 2542 11125
+ 11168 11169
* 51 11128
* 2544 11128
+ 11171 11172
= 11173 1
+ 11125 11169
+ 11128 11172
= 11176 11158
= 11172 1
+ 2542 11115
+ 2544 1
+ 1 2544
= 11180 11181
spec 15 2542 1943
spec 11182 11115 11183
* 2542 11116
+ 10082 11185
* 2544 51
* 2544 9762
+ 11187 11188
= 11189 1
+ 2542 11185
+ 2544 11188
= 11192 11180
= 11188 1
* 1 11113
* 5 11195
* 5 9765
* 17 11197
= 11198 1
* 64 11113
spec 10091 11113 10092
* 59 11113
* 69 9765
* 1 9765
= 11203 11204
= 70 11116
spec 66 5 1943
spec 11206 1 11207
refl 11202
law 11209
subst 11205 59 64 11208 11210
= 1 11203
spec 2568 1 2569
spec 84 11113 11213
subst 11212 11202 11196 11214 11210
subst 11199 11202 11200 11211 11215
subst 11199 11200 11115 11201 11216
* 17 11116
* 5 11218
* 112 9762
* 17 11220
= 11221 70
= 11220 1
* 11116 17
* 9762 1
* 5 335
= 11225 11226
spec 85 17 9632
spec 11227 17 11228
* 70 17
* 148 112
= 11231 2576
spec 2599 1 2600
refl 11230
law 11234
subst 11232 70 11116 11233 11235
= 1 11231
spec 10021 1 10022
spec 2567 17 11238
subst 11237 11230 11218 11239 11235
subst 11223 11230 11224 11236 11240
subst 11223 11224 11195 11229 11241
refl 11219
law 11243
subst 11222 11218 11195 11242 11244
spec 2610 11116 2611
subst 11194 11219 11196 11245 11246
subst 11194 11196 11115 11217 11247
refl 11191
law 11249
subst 11193 11185 11115 11248 11250
+ 1 11188
= 11189 11252
spec 53 2542 1943
refl 11186
law 11255
subst 11253 10082 2542 11254 11256
subst 11190 11191 11179 11251 11257
* 2544 313
+ 11187 2608
= 11259 11260
* 9787 8
* 9787 5
+ 11263 10015
= 11262 11264
all 11265
spec 74 2542 1943
spec 11266 51 11267
spec 11261 11116 11268
subst 11178 11186 11179 11258 11269
subst 11178 11179 11131 11184 11270
refl 11175
law 11272
subst 11177 11169 11131 11271 11273
+ 1 11172
= 11173 11275
= 11171 1
* 51 51
* 51 11116
+ 11278 11279
* 51 9762
+ 11278 11281
= 11282 1
+ 51 11279
+ 51 11281
= 11285 313
spec 56 11116 1943
refl 11284
law 11288
subst 11286 11279 11116 11287 11289
+ 1 11281
= 11282 11291
spec 56 51 1943
refl 11280
law 11294
subst 11292 11278 51 11293 11295
subst 11283 11284 11125 11290 11296
* 51 313
+ 11278 55
= 11298 11299
spec 10587 51 10588
spec 11300 11116 11301
subst 11277 11280 11125 11297 11302
refl 11170
law 11304
subst 11276 11168 11125 11303 11305
subst 11174 11175 11132 11274 11306
* 11127 1
+ 55 2608
= 11308 11309
spec 9299 2542 9300
spec 11310 11125 11311
subst 11130 11170 11132 11307 11312
subst 11130 11132 11119 11167 11313
* 11124 480
* 11127 11107
= 11316 11308
= 11107 1
+ 11116 51
+ 1 9762
= 11144 11320
spec 15 11116 1943
spec 11321 51 11322
s 11116
+ 9762 51
= 1 11325
= 11325 1
+ 11116 0
s 11328
+ 9762 0
s 11330
= 11331 193
add0 11116
law 11333
refl 11329
law 11335
subst 11332 11328 11116 11334 11336
addS 11116 0
law 11338
subst 11327 11329 11324 11337 11339
refl 11319
law 11341
subst 11326 11319 11324 11340 11342
= 11107 193
refl 480
law 11345
subst 11344 70 11116 11233 11346
subst 11318 11324 11319 11343 11347
subst 11318 11319 11125 11323 11348
refl 11315
law 11350
subst 11317 480 11125 11349 11351
* 1 11107
= 11121 11353
= 11120 1
+ 2542 51
spec 11182 51 11183
s 2542
+ 2544 51
= 1 11359
= 11359 1
+ 2542 0
s 11362
+ 2544 0
s 11364
= 11365 193
add0 2542
law 11367
refl 11363
law 11369
subst 11366 11362 2542 11368 11370
addS 2542 0
law 11372
subst 11361 11363 11358 11371 11373
refl 11356
law 11375
subst 11360 11356 11358 11374 11376
= 11120 193
refl 485
law 11379
subst 11378 69 2542 2601 11380
subst 11355 11358 11356 11377 11381
subst 11355 11356 11124 11357 11382
refl 486
law 11384
subst 11354 485 11124 11383 11385
subst 11123 11315 11126 11352 11386
subst 11123 11126 11119 11314 11387
subst 11122 486 11119 11388 11385
+ 11118 51
+ 9762 2544
+ 11133 11391
+ 11392 51
= 11393 1
+ 51 11117
+ 11115 11395
+ 11133 313
+ 51 11142
= 11397 11398
* 17 9790
+ 11400 8
+ 11400 1
+ 5 11402
= 11401 11403
all 11404
spec 34 11115 1943
spec 11405 51 11406
spec 11399 11117 11407
+ 11117 51
+ 11115 11409
+ 11391 51
+ 11133 11411
= 11412 11142
= 11411 1
+ 11116 11124
+ 9762 313
= 11416 11159
spec 11151 51 11152
spec 11417 2542 11418
+ 11116 11356
+ 9762 11359
= 11421 11144
refl 11420
law 11423
subst 11422 11356 11124 11357 11424
+ 11391 1
+ 9762 11180
= 11426 11427
+ 9785 5
+ 11429 1
= 11430 11147
all 11431
spec 23 11116 1943
spec 11432 2542 11433
spec 11428 51 11434
subst 11414 11420 11415 11425 11435
subst 11414 11415 11395 11419 11436
refl 11410
law 11438
subst 11413 11409 11395 11437 11439
+ 11392 1
+ 11133 11426
= 11441 11442
+ 11400 5
+ 11444 1
= 11445 11401
all 11446
spec 23 11115 1943
spec 11447 11117 11448
spec 11443 51 11449
subst 11394 11410 11396 11440 11450
subst 11394 11396 11119 11408 11451
s 11118
= 1 11393
+ 11118 0
s 11455
+ 11392 0
s 11457
= 11458 193
add0 11118
law 11460
refl 11456
law 11462
subst 11459 11455 11118 11461 11463
addS 11118 0
law 11465
subst 11394 11456 11453 11464 11466
refl 11390
law 11468
subst 11454 11390 11453 11467 11469
= 11111 193
= 11110 1
* 1 2542
+ 11473 5
+ 1 11474
* 17 11475
* 5 2544
+ 11477 17
+ 5 11478
* 112 11479
= 11480 1
* 17 11474
+ 70 11482
* 112 11478
+ 148 11484
= 11485 1
+ 11116 11482
+ 9762 11484
= 11488 11144
= 11484 1
* 17 11473
+ 11491 69
* 112 11477
+ 11493 430
= 11494 1
+ 11115 69
+ 11133 430
= 11497 11142
refl 11496
law 11499
subst 11498 69 2542 2601 11500
+ 1 430
= 11494 11502
= 11493 1
* 17 2542
* 1 11505
* 5 10476
= 11507 59
= 10476 1
* 2542 17
spec 2610 17 2611
* 69 17
= 10482 2576
refl 11512
law 11514
subst 11513 69 2542 2601 11515
= 1 10482
* 430 1
* 112 70
= 11518 11519
spec 10021 5 10022
spec 11520 17 11521
subst 11517 11512 11505 11522 11515
subst 11509 11512 11510 11516 11523
subst 11509 11510 11114 11511 11524
refl 11506
law 11526
subst 11508 11505 11114 11525 11527
* 11116 2542
spec 11227 2542 11228
* 70 2542
* 148 2544
= 11532 9764
refl 11531
law 11534
subst 11533 70 11116 11233 11535
= 1 11532
spec 2567 2542 11238
subst 11537 11531 11491 11538 11535
subst 11504 11531 11529 11536 11539
subst 11504 11529 11506 11530 11540
subst 11504 11506 11115 11528 11541
refl 11492
law 11543
subst 11503 11491 11115 11542 11544
subst 11495 11496 11131 11501 11545
+ 11477 1
* 112 11547
+ 11493 335
= 11548 11549
spec 9988 11473 9989
spec 11550 5 11551
subst 11490 11492 11131 11546 11552
refl 11487
law 11554
subst 11489 11482 11131 11553 11555
+ 1 11484
= 11485 11557
refl 11483
law 11559
subst 11558 70 11116 11233 11560
subst 11486 11487 11137 11556 11561
spec 9988 1 9989
spec 9144 11474 11563
subst 11481 11483 11137 11562 11564
subst 11481 11137 11118 11154 11565
= 11110 335
= 11109 1
+ 11474 1
+ 11478 5
= 11570 1
+ 11473 13
+ 11477 8
+ 5 11547
= 11573 11574
* 17 9787
+ 11576 8
+ 11576 1
+ 5 11578
= 11577 11579
all 11580
spec 34 11473 1943
spec 11581 1 11582
spec 11575 5 11583
+ 11473 8
+ 11477 18
= 11586 11547
refl 11585
law 11588
subst 11587 8 13 9343 11589
+ 11478 1
+ 11477 25
= 11591 11592
+ 11576 5
+ 11594 1
= 11595 11577
all 11596
spec 23 11473 1943
spec 11597 5 11598
spec 11593 1 11599
subst 11571 11585 11572 11590 11600
subst 11571 11572 11475 11584 11601
= 11109 13
= 11108 1
* 5 11125
* 17 11128
= 11606 1
+ 5 11473
spec 8479 11473 8480
* 5 11116
+ 9128 11610
* 17 9762
+ 9131 11612
= 11613 1
+ 5 11610
+ 17 11612
= 11616 25
= 11612 1
* 64 17
spec 10091 17 10092
* 59 17
* 69 112
= 11622 2576
refl 11621
law 11624
subst 11623 59 64 11208 11625
= 1 11622
spec 84 17 11213
subst 11627 11621 11610 11628 11625
subst 11618 11621 11619 11626 11629
subst 11618 11619 11473 11620 11630
refl 11615
law 11632
subst 11617 11610 11473 11631 11633
+ 1 11612
= 11613 11635
refl 11611
law 11637
subst 11636 9128 5 9154 11638
subst 11614 11615 11608 11634 11639
spec 9161 11116 9162
subst 11607 11611 11608 11640 11641
subst 11607 11608 11474 11609 11642
= 11108 70
refl 481
law 11645
subst 11644 480 11125 11349 11646
subst 11604 11605 11474 11643 11647
refl 482
law 11649
subst 11603 481 11474 11648 11650
subst 11568 11569 11475 11602 11651
refl 483
law 11653
subst 11567 482 11475 11652 11654
subst 11472 11476 11118 11566 11655
refl 484
law 11657
subst 11471 483 11118 11656 11658
subst 11112 11453 11390 11470 11659
subst 11112 11390 11119 11452 11660
subst 11112 11119 486 11389 11661
gen 11662
gen 11663
gen 11664
mp 490 11106 11665
intro 11666
* 5796 5
* 6421 1
s 11669
= 11668 11670
imp 11671 89
all 11672
imp 11673 89
imp 11674 89
all 11675
imp 11676 89
= 58 446
imp 11678 89
all 11679
spec 7218 193 1943
spec 317 1 1943
mp 317 11681 11682
imp 710 186
imp 1617 11684
spec 10761 17 10762
spec 11685 112 11686
+ 193 5
= 11688 17
spec 499 5 1943
+ 6 17
= 11691 1
+ 51 13
+ 168 5
= 1 11694
= 11694 1
+ 51 17
+ 11697 5
= 11698 1
+ 51 18
= 11700 313
refl 10618
law 11702
subst 11701 8 13 9343 11703
+ 11697 1
+ 51 25
= 11705 11706
spec 11163 5 11164
spec 11707 1 11708
subst 11699 10618 11693 11704 11709
= 11694 13
= 168 1
+ 5 51
spec 8479 51 8480
+ 17 51
= 1 11715
= 11715 1
+ 5 0
s 11718
+ 17 0
s 11720
= 11721 193
add0 5
law 11723
refl 11719
law 11725
subst 11722 11718 5 11724 11726
addS 5 0
law 11728
subst 11717 11719 6 11727 11729
refl 11713
law 11731
subst 11716 11713 6 11730 11732
subst 11712 11713 1948 11714 11733
refl 7
law 11735
subst 11711 6 1948 11734 11736
subst 11696 11161 11693 11710 11737
subst 11695 7 11693 11738 11736
+ 313 5
spec 11163 1 11164
spec 11162 5 11741
= 11691 42
= 6 1
+ 1 51
spec 15 1 1943
spec 14 51 11746
= 1 11713
= 11713 1
+ 1 0
s 11750
= 11719 193
add0 1
law 11753
refl 11751
law 11755
subst 11752 11750 1 11754 11756
addS 1 0
law 11758
subst 11749 11751 193 11757 11759
refl 11745
law 11761
subst 11748 11745 193 11760 11762
subst 11744 11745 313 11747 11763
refl 11688
law 11765
subst 11743 193 313 11764 11766
subst 11692 11740 11693 11742 11767
subst 11692 11693 7 11739 11768
subst 11692 7 17 1943 11769
mp 11689 11690 11770
intro 11771
mp 501 11687 11772
mp 1311 11773 1943
mp 1471 11683 11774
* 7372 5
s 11029
= 11776 11777
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
all 11782
imp 11783 89
* 5796 1
* 5795 5795
* 5795 11786
s 11787
= 11785 11788
imp 11789 89
all 11790
= 313 5795
imp 11792 89
all 11793
imp 11794 89
spec 428 458 1943
spec 4746 446 4747
mp 4736 11797 4749
mp 7265 11798 1943
mp 11795 11796 11799
* 638 765
s 11801
* 11802 5
s 11014
= 11803 11804
imp 11805 89
all 11806
imp 11807 89
imp 11808 89
all 11809
imp 11810 89
* 636 17
* 636 7371
* 11812 11813
+ 11814 5
* 7372 11815
= 11816 11777
imp 11817 89
all 11818
imp 11819 89
* 380 5795
* 4240 11821
+ 11822 1
spec 11809 11823 1943
* 5796 11823
* 6421 11822
s 11826
= 11825 11827
spec 11818 11822 1943
= 11816 1
* 5796 11822
+ 11831 11785
* 7372 11814
+ 11833 11776
= 11834 1
+ 11831 11788
* 7371 7371
* 7371 11837
s 11838
+ 11833 11839
= 11840 1
* 591 11822
s 11842
+ 11831 11843
* 6359 11814
s 11845
+ 11833 11846
= 11847 1
+ 5796 591
* 11849 11822
s 11850
+ 7372 6359
* 11852 11814
s 11853
* 1 11814
s 11855
= 11854 11856
= 1 6450
= 6450 1
+ 380 168
* 11860 590
s 11861
+ 636 380
* 11863 597
s 11864
= 11865 1
+ 5795 591
s 11867
= 1 11852
+ 7372 1
+ 7371 1
s 11871
= 11870 11872
spec 11 5795 1943
spec 11873 591 11874
refl 11849
law 11876
subst 11869 11849 11868 11875 11877
= 11865 193
* 11863 1
+ 646 385
= 11880 11881
+ 638 5
* 11883 1
+ 4625 59
= 11884 11885
all 11886
spec 80 380 1943
spec 11887 168 11888
spec 11882 590 11889
refl 11862
law 11891
subst 11879 11861 11867 11890 11892
subst 11866 11868 11849 11878 11893
s 3707
= 6450 11895
+ 380 17
s 11897
= 1 11863
addS 380 17
law 11900
refl 11860
law 11902
subst 11899 11860 11898 11901 11903
= 638 193
+ 636 112
= 1 11906
refl 11897
law 11908
subst 11907 11897 127 1943 11909
refl 636
law 11911
subst 11905 127 11897 11910 11912
subst 9306 11898 11860 11904 11913
refl 6421
law 11915
subst 11896 636 11860 11914 11916
subst 11859 11862 11849 11894 11917
subst 11858 6421 11849 11918 11916
refl 11851
law 11920
subst 11857 11849 6421 11919 11921
+ 11831 11842
s 11923
+ 11833 11845
s 11925
= 11926 193
= 1 11853
* 11852 1
* 7372 1
* 6359 1
+ 11930 11931
= 11929 11932
+ 11802 5
* 11934 1
* 11802 1
+ 11936 59
= 11935 11937
all 11938
spec 80 5796 1943
spec 11939 591 11940
spec 11933 11822 11941
refl 11850
law 11943
subst 11928 11850 11923 11942 11944
refl 11924
law 11946
subst 11927 11923 11850 11945 11947
addS 11831 11842
law 11949
subst 11848 11924 11851 11948 11950
subst 11848 11851 11827 11922 11951
+ 11833 193
= 11840 11953
= 1 11845
= 11845 1
* 168 4240
* 590 11821
* 11957 11958
* 597 11813
* 1 11960
= 11961 11838
* 380 11812
= 1 11963
= 11963 1
* 380 278
* 636 5547
= 11967 646
refl 11966
law 11969
subst 11968 278 590 1943 11970
+ 11477 9762
+ 2542 11972
+ 5 11973
= 1 11967
= 11967 1
+ 5 2542
* 9929 11977
* 9277 9768
= 11979 1
+ 11977 11972
+ 9768 1
+ 17 11180
= 11982 11983
spec 9035 2542 9036
spec 11984 11972 11985
* 51 11977
* 112 11977
+ 11987 11988
* 51 9768
* 127 9768
+ 11990 11991
= 11992 1
+ 11977 11988
+ 9768 11991
= 11995 11982
= 11991 1
+ 9762 11477
+ 1 9785
= 11148 11999
spec 15 9762 1943
spec 12000 11477 12001
* 112 2542
+ 148 12003
* 127 2544
+ 146 12005
= 12006 1
+ 9762 12003
+ 9785 12005
= 12009 11148
= 12005 1
* 5 430
* 17 3942
= 12013 70
refl 12012
law 12015
subst 12014 430 2544 10182 12016
* 9762 17
* 9785 1
* 17 9635
= 12019 12020
spec 2568 112 2569
spec 12021 17 12022
* 148 17
* 146 112
= 12025 2576
refl 12024
law 12027
subst 12026 148 9762 10517 12028
= 1 12025
* 146 1
* 127 70
= 12031 12032
spec 10492 5 10493
spec 12033 17 12034
subst 12030 12024 12003 12035 12028
subst 12011 12024 12018 12029 12036
subst 12011 12018 12012 12023 12037
subst 12011 12012 11477 12017 12038
refl 12008
law 12040
subst 12010 12003 11477 12039 12041
+ 1 12005
= 12006 12043
refl 12004
law 12045
subst 12044 148 9762 10517 12046
subst 12007 12008 11998 12042 12047
* 127 25
+ 146 9635
= 12049 12050
* 446 8
+ 2572 9293
= 12052 12053
all 12054
spec 74 112 1943
spec 12055 5 12056
spec 12051 2542 12057
subst 11997 12004 11998 12048 12058
subst 11997 11998 11972 12002 12059
refl 11994
law 12061
subst 11996 11988 11972 12060 12062
+ 1 11991
= 11992 12064
= 11990 1
* 51 2542
+ 244 12067
+ 4880 10562
= 12069 1
+ 5 12067
+ 17 10562
= 12072 25
spec 56 2542 1943
refl 12071
law 12075
subst 12073 12067 2542 12074 12076
+ 1 10562
= 12069 12078
refl 12068
law 12080
subst 12079 244 5 10576 12081
subst 12070 12071 11977 12077 12082
spec 10583 2542 10589
subst 12066 12068 11977 12083 12084
refl 11989
law 12086
subst 12065 11987 11977 12085 12087
subst 11993 11994 11981 12063 12088
spec 10684 11977 10685
subst 11980 11989 11981 12089 12090
subst 11980 11981 11974 11986 12091
* 9929 278
* 9277 5547
= 12094 10682
= 5547 1
* 11697 5
* 9929 17
= 12098 1
+ 244 69
+ 4880 430
= 12101 1
+ 5 69
+ 17 430
= 12104 25
refl 12103
law 12106
subst 12105 69 2542 2601 12107
= 12101 11502
refl 12100
law 12110
subst 12109 244 5 10576 12111
subst 12102 12103 11977 12108 12112
= 10663 10666
spec 9299 17 9300
spec 12114 5 12115
subst 12099 12100 11977 12113 12116
= 5547 11116
= 380 1
spec 6884 51 6885
= 1 10136
= 10136 1
= 10141 193
add0 17
law 12124
refl 11721
law 12126
subst 12123 11720 17 12125 12127
addS 17 0
law 12129
subst 12122 11721 168 12128 12130
refl 11715
law 12132
subst 12121 11715 168 12131 12133
subst 12119 11715 11697 12120 12134
refl 278
law 12136
subst 12118 168 11697 12135 12137
subst 12096 12097 11977 12117 12138
refl 12093
law 12140
subst 12095 278 11977 12139 12141
* 1 5547
= 11967 12143
subst 12144 380 9929 10154 11970
subst 11976 12093 11978 12142 12145
subst 11976 11978 11974 12092 12146
subst 11975 11966 11974 12147 11970
+ 5 9762
* 11697 12149
+ 17 9785
* 9929 12151
= 12152 1
+ 2542 11477
+ 12149 12154
+ 2544 11576
+ 12151 12156
= 12157 1
+ 9762 12154
+ 5 12159
+ 9785 12156
+ 17 12161
= 12162 25
= 12161 1
+ 2542 11998
+ 9785 11576
+ 2544 12166
= 12167 11180
refl 12165
law 12169
subst 12168 11998 11972 12002 12170
+ 9785 11180
+ 2544 11148
= 12172 12173
+ 9900 8
+ 9900 1
+ 5 12176
= 12175 12177
all 12178
spec 34 9762 1943
spec 12179 2542 12180
spec 12174 11477 12181
subst 12164 12165 11973 12171 12182
refl 12160
law 12184
subst 12163 12159 11973 12183 12185
+ 12151 1
+ 17 11148
= 12187 12188
spec 9035 9762 9036
spec 12189 12154 12190
subst 12158 12160 11974 12186 12191
* 51 12149
* 17 12149
+ 12193 12194
* 51 12151
* 112 12151
+ 12196 12197
= 12198 1
+ 12149 12194
+ 12151 12197
= 12201 12187
= 12197 1
+ 69 11612
* 112 9785
+ 430 12205
= 12206 1
+ 2542 11612
+ 2544 12205
= 12209 11180
= 12205 1
* 2542 112
spec 2610 112 2611
* 430 127
= 12214 9627
refl 11622
law 12216
subst 12215 69 2542 2601 12217
= 1 12214
spec 11520 112 11521
subst 12219 11622 11612 12220 12217
subst 12211 11622 12212 12218 12221
subst 12211 12212 11477 12213 12222
refl 12208
law 12224
subst 12210 11612 11477 12223 12225
+ 1 12205
= 12206 12227
refl 12204
law 12229
subst 12228 69 2542 2601 12230
subst 12207 12208 12154 12226 12231
* 112 25
+ 430 335
= 12233 12234
spec 9988 5 9989
spec 12235 9762 12236
subst 12203 12204 12154 12232 12237
refl 12200
law 12239
subst 12202 12194 12154 12238 12240
+ 1 12197
= 12198 12242
= 12196 1
+ 244 11281
* 51 9785
+ 4880 12246
= 12247 1
+ 5 11281
+ 17 12246
= 12250 25
spec 56 9762 1943
refl 12249
law 12253
subst 12251 11281 9762 12252 12254
+ 1 12246
= 12247 12256
refl 12245
law 12258
subst 12257 244 5 10576 12259
subst 12248 12249 12149 12255 12260
spec 10583 9762 10589
subst 12244 12245 12149 12261 12262
refl 12195
law 12264
subst 12243 12193 12149 12263 12265
subst 12199 12200 12155 12241 12266
spec 12114 12149 12115
subst 12153 12195 12155 12267 12268
subst 12153 12155 11974 12192 12269
* 11697 4240
* 9929 11812
= 12272 10663
= 11812 1
* 9929 5
* 9277 17
= 12276 1
+ 244 148
+ 4880 146
= 12279 1
+ 5 148
+ 17 146
= 12282 25
refl 12281
law 12284
subst 12283 148 9762 10517 12285
+ 1 146
= 12279 12287
refl 12278
law 12289
subst 12288 244 5 10576 12290
subst 12280 12281 12149 12286 12291
spec 10684 5 10685
subst 12277 12278 12149 12292 12293
= 11812 11116
refl 4240
law 12296
subst 12295 380 9929 10154 12297
subst 12274 12275 12149 12294 12298
refl 12271
law 12300
subst 12273 4240 12149 12299 12301
* 1 11812
= 11963 12303
refl 11957
law 12305
subst 12304 168 11697 12135 12306
subst 11965 12271 12150 12302 12307
subst 11965 12150 11974 12270 12308
subst 11965 11974 11966 12148 12309
subst 11965 11966 5795 11971 12310
subst 11964 11957 5795 12311 12306
* 7371 1
= 12313 11838
= 1 11960
= 11960 1
* 590 380
* 12317 5795
* 597 636
* 12319 7371
* 1 7371
= 12320 12321
spec 3721 380 3722
refl 12318
law 12324
subst 12322 12317 5795 12323 12325
= 1 12320
* 12319 1
* 597 646
= 12328 12329
spec 3752 380 3753
spec 12330 5795 12331
subst 12327 12318 11958 12332 12325
subst 12316 12318 11786 12326 12333
refl 11958
law 12335
subst 12315 11958 11786 12334 12336
refl 11787
law 12338
subst 12314 11786 11958 12337 12339
subst 11962 5795 11957 12312 12340
* 11812 1
* 6359 12342
* 11963 2524
= 12343 12344
* 6405 59
* 765 1
* 643 12347
= 12346 12348
all 12349
* 4637 59
* 952 70
= 12351 12352
all 12353
all 12354
spec 436 168 1943
spec 12355 590 12356
spec 12350 4240 12357
spec 12345 11821 12358
subst 11956 11959 11787 12341 12359
refl 11842
law 12361
subst 11955 11842 11787 12360 12362
refl 11836
law 12364
subst 11954 11787 11842 12363 12365
subst 11841 11844 11827 11952 12366
+ 11833 1
= 11834 12368
refl 11832
law 12370
subst 12369 11785 11788 1943 12371
subst 11835 11836 11827 12367 12372
+ 11814 1
* 7372 12374
+ 11833 11930
= 12375 12376
* 11802 8
+ 11803 11936
= 12378 12379
all 12380
spec 74 5796 1943
spec 12381 11822 12382
spec 12377 1 12383
subst 11830 11832 11827 12373 12384
mp 11828 11829 12385
intro 12386
mp 11820 11824 12387
intro 12388
mp 11811 1943 12389
intro 12390
gen 12391
mp 11791 11800 12392
intro 12393
dne 12394
mp 11784 1943 12395
intro 12396
gen 12397
mp 11680 11775 12398
intro 12399
dne 12400
mp 11677 1943 12401
intro 12402
gen 12403
mp 233 1943 12404
intro 12405
dne 12406
intro 12407
intro 12408
intro 12409
intro 12410
gen 12411
gen 12412
gen 12413
gen 12414
mp 479 11667 12415
intro 12416
* 3942 69
= 12418 1
* 112 83
* 112 69
* 127 12421
= 12422 1
* 112 10090
* 146 148
= 1 12425
spec 12033 70 12034
refl 432
law 12428
subst 12426 432 12424 12427 12429
= 12422 9635
= 12421 1
* 17 148
= 1 12433
= 12433 1
= 12433 70
refl 10090
law 12437
subst 12436 70 11116 11233 12438
subst 12435 11610 11473 11631 12439
subst 12434 10090 11473 12440 12438
* 17 64
= 12003 1
* 1 69
= 12012 59
refl 12444
law 12446
subst 12445 69 2542 2601 12447
* 11116 5
spec 11227 5 11228
* 70 5
= 12024 11116
refl 12451
law 12453
subst 12452 70 11116 11233 12454
= 1 12024
spec 2567 5 11238
subst 12456 12451 12442 12457 12454
subst 12443 12451 12449 12455 12458
subst 12443 12449 12444 12450 12459
subst 12443 12444 11473 12448 12460
= 12421 335
refl 83
law 12463
subst 12462 59 64 11208 12464
subst 12432 12442 11473 12461 12465
subst 12432 11473 10090 12441 12466
refl 12420
law 12468
subst 12431 83 10090 12467 12469
subst 12423 12424 432 12430 12470
spec 10491 59 10494
subst 12419 12420 432 12471 12472
gen 12473
gen 12474
gen 12475
gen 12476
mp 437 12417 12477
intro 12478
spec 419 1 1943
mp 326 12480 1943
* 17 11113
s 12482
= 979 12483
imp 12484 89
all 12485
imp 12486 89
s 59
* 6 12488
= 12489 423
spec 12485 12488 1943
s 64
* 193 12492
* 1 1
* 1 12494
s 12495
= 12493 12496
subst 4729 5 193 1943 4731
* 6 5
s 12499
* 6040 12500
= 12501 1
+ 12494 12495
+ 12494 12503
+ 12494 12504
+ 1 12505
+ 1 12506
+ 1 12507
+ 51 12508
+ 51 12509
* 193 193
* 193 12511
s 12512
* 6 6
* 6 12514
s 12515
= 1 12516
= 12516 1
+ 12509 51
+ 421 422
+ 421 12520
+ 421 12521
+ 5 12522
+ 5 12523
+ 5 12524
+ 51 12525
+ 12526 51
= 12527 1
+ 12508 51
+ 51 12529
+ 12525 51
+ 51 12531
= 12532 313
= 12531 1
+ 51 12507
+ 1 12535
spec 10619 12507 10621
+ 12507 51
+ 1 12538
+ 12524 51
+ 5 12540
= 12541 8
= 12540 1
+ 51 12506
+ 1 12544
spec 10619 12506 10621
+ 12506 51
+ 1 12547
+ 12523 51
+ 5 12549
= 12550 8
= 12549 1
+ 51 12505
+ 1 12553
spec 10619 12505 10621
+ 12505 51
+ 1 12556
+ 12522 51
+ 5 12558
= 12559 8
= 12558 1
+ 51 12504
+ 12494 12562
+ 421 313
+ 421 1
+ 51 12565
= 12564 12566
+ 11113 8
+ 11113 1
+ 5 12569
= 12568 12570
all 12571
spec 34 12494 1943
spec 12572 51 12573
spec 12567 12504 12574
+ 12504 51
+ 12494 12576
+ 12521 51
+ 421 12578
= 12579 12565
= 12578 1
+ 51 12503
+ 12494 12582
spec 12567 12503 12574
+ 12503 51
+ 12494 12585
+ 12520 51
+ 421 12587
= 12588 12565
= 12587 1
+ 51 12495
+ 12494 12591
spec 12567 12495 12574
+ 12495 51
+ 12494 12594
+ 422 51
+ 421 12596
= 12597 12565
+ 422 1
+ 1 422
= 12599 12600
spec 15 12495 1943
spec 12601 51 12602
refl 12595
law 12604
subst 12598 12594 12591 12603 12605
+ 12520 1
+ 421 12599
= 12607 12608
+ 11113 5
+ 12610 1
= 12611 12568
all 12612
spec 23 12494 1943
spec 12613 12495 12614
spec 12609 51 12615
subst 12590 12595 12592 12606 12616
subst 12590 12592 12582 12593 12617
refl 12586
law 12619
subst 12589 12585 12582 12618 12620
+ 12521 1
+ 421 12607
= 12622 12623
spec 12613 12503 12614
spec 12624 51 12625
subst 12581 12586 12583 12621 12626
subst 12581 12583 12562 12584 12627
refl 12577
law 12629
subst 12580 12576 12562 12628 12630
+ 12522 1
+ 421 12622
= 12632 12633
spec 12613 12504 12614
spec 12634 51 12635
subst 12561 12577 12563 12631 12636
subst 12561 12563 12553 12575 12637
refl 12557
law 12639
subst 12560 12556 12553 12638 12640
+ 12523 1
+ 5 12632
= 12642 12643
spec 22 12505 9077
spec 12644 51 12645
subst 12552 12557 12554 12641 12646
subst 12552 12554 12544 12555 12647
refl 12548
law 12649
subst 12551 12547 12544 12648 12650
+ 12524 1
+ 5 12642
= 12652 12653
spec 22 12506 9077
spec 12654 51 12655
subst 12543 12548 12545 12651 12656
subst 12543 12545 12535 12546 12657
refl 12539
law 12659
subst 12542 12538 12535 12658 12660
+ 12525 1
+ 5 12652
= 12662 12663
spec 22 12507 9077
spec 12664 51 12665
subst 12534 12539 12536 12661 12666
subst 12534 12536 12509 12537 12667
refl 12530
law 12669
subst 12533 12529 12509 12668 12670
+ 12526 1
+ 51 12662
= 12672 12673
spec 11163 12508 11164
spec 12674 51 12675
subst 12528 12530 12510 12671 12676
s 12509
= 1 12527
+ 12509 0
s 12680
+ 12526 0
s 12682
= 12683 193
add0 12509
law 12685
refl 12681
law 12687
subst 12684 12680 12509 12686 12688
addS 12509 0
law 12690
subst 12528 12681 12678 12689 12691
refl 12519
law 12693
subst 12679 12519 12678 12692 12694
= 12516 193
= 12515 1
+ 1 12494
+ 1 12698
+ 51 12699
* 313 12700
+ 5 421
+ 5 12702
+ 51 12703
* 1948 12704
= 12705 1
+ 1 12504
+ 12700 12707
+ 5 12521
+ 12704 12709
= 12710 1
+ 12699 12707
+ 51 12712
+ 12703 12709
+ 51 12714
= 12715 313
= 12714 1
+ 12698 12707
+ 1 12718
+ 12702 12709
+ 5 12720
= 12721 8
= 12720 1
+ 12494 12707
+ 1 12724
+ 421 12709
+ 5 12726
= 12727 8
+ 421 8
+ 5 12565
= 12729 12730
spec 12572 1 12573
spec 12731 12504 12732
refl 12725
law 12734
subst 12728 12724 12506 12733 12735
+ 12702 1
= 12737 12730
spec 22 12494 9077
spec 12738 12707 12739
subst 12723 12725 12507 12736 12740
refl 12719
law 12742
subst 12722 12718 12507 12741 12743
+ 12703 1
+ 5 12737
= 12745 12746
spec 22 12698 9077
spec 12747 12707 12748
subst 12717 12719 12508 12744 12749
refl 12713
law 12751
subst 12716 12712 12508 12750 12752
+ 12704 1
+ 51 12745
= 12754 12755
spec 11163 12699 11164
spec 12756 12707 12757
subst 12711 12713 12509 12753 12758
* 51 12700
* 1 12700
+ 12760 12761
* 51 12704
* 5 12704
+ 12763 12764
= 12765 1
+ 12700 12761
+ 12704 12764
= 12768 12754
= 12764 1
* 1 12699
+ 52 12771
* 5 12703
+ 9128 12773
= 12774 1
+ 1 12771
+ 5 12773
= 12777 8
= 12773 1
* 1 12698
+ 12494 12780
* 5 12702
+ 421 12782
= 12783 12565
* 5 8
+ 421 59
= 12785 12786
spec 73 1 9182
spec 12787 12494 12788
refl 12781
law 12790
subst 12784 12780 12503 12789 12791
spec 12787 12698 12788
subst 12779 12781 12504 12792 12793
refl 12776
law 12795
subst 12778 12771 12504 12794 12796
+ 1 12773
= 12774 12798
refl 12772
law 12800
subst 12799 52 1 9190 12801
subst 12775 12776 12707 12797 12802
spec 9197 12699 9198
subst 12770 12772 12707 12803 12804
refl 12767
law 12806
subst 12769 12761 12707 12805 12807
+ 1 12764
= 12765 12809
= 12763 1
* 51 12699
+ 11278 12812
* 51 12703
+ 11278 12814
= 12815 1
+ 51 12812
+ 51 12814
= 12818 313
= 12814 1
* 51 12698
+ 55 12821
* 51 12702
+ 244 12823
= 12824 1
+ 1 12821
+ 5 12823
= 12827 8
= 12823 1
* 51 12494
+ 55 12830
* 51 421
+ 244 12832
= 12833 1
+ 1 12830
+ 5 12832
= 12836 8
spec 56 12494 1943
refl 12835
law 12839
subst 12837 12830 12494 12838 12840
+ 1 12832
= 12833 12842
refl 12831
law 12844
subst 12843 55 1 9693 12845
subst 12834 12835 12698 12841 12846
spec 10587 1 10588
spec 10586 12494 12848
subst 12829 12831 12698 12847 12849
refl 12826
law 12851
subst 12828 12821 12698 12850 12852
+ 1 12823
= 12824 12854
refl 12822
law 12856
subst 12855 55 1 9693 12857
subst 12825 12826 12699 12853 12858
spec 10586 12698 12848
subst 12820 12822 12699 12859 12860
refl 12817
law 12862
subst 12819 12812 12699 12861 12863
+ 1 12814
= 12815 12865
refl 12813
law 12867
subst 12866 11278 51 11293 12868
subst 12816 12817 12700 12864 12869
spec 11300 12699 11301
subst 12811 12813 12700 12870 12871
refl 12762
law 12873
subst 12810 12760 12700 12872 12874
subst 12766 12767 12708 12808 12875
spec 9299 1 9300
spec 9298 12700 12877
subst 12706 12762 12708 12876 12878
subst 12706 12708 12509 12759 12879
* 313 12511
* 1948 12514
= 12882 9296
= 12514 1
* 313 313
* 1948 1948
= 12886 1
+ 313 12698
spec 11162 12698 11741
* 1 313
+ 11298 12890
* 51 1948
* 5 1948
+ 12892 12893
= 12894 1
+ 313 12890
+ 1948 12893
= 12897 11161
= 12893 1
+ 52 12494
+ 9128 421
+ 1 421
= 12901 12902
refl 12900
law 12904
subst 12903 52 1 9190 12905
spec 9197 1 9198
subst 12899 12900 12698 12906 12907
refl 12896
law 12909
subst 12898 12890 12698 12908 12910
+ 1 12893
= 12894 12912
= 12892 1
+ 11278 244
= 12915 1
+ 51 55
+ 51 244
= 12918 313
refl 12917
law 12920
subst 12919 55 1 9693 12921
+ 1 244
= 12915 12923
refl 11299
law 12925
subst 12924 11278 51 11293 12926
subst 12916 12917 313 12922 12927
spec 11300 1 11301
subst 12914 11299 313 12928 12929
refl 12891
law 12931
subst 12913 11298 313 12930 12932
subst 12895 12896 12888 12911 12933
spec 9298 313 12877
subst 12887 12891 12888 12934 12935
subst 12887 12888 12700 12889 12936
* 313 193
* 1948 6
= 12939 9296
refl 12938
law 12941
subst 12940 193 313 11764 12942
* 1 6
= 12514 12944
refl 12511
law 12946
subst 12945 193 313 11764 12947
subst 12884 12938 12885 12943 12948
subst 12884 12885 12700 12937 12949
refl 12881
law 12951
subst 12883 12511 12700 12950 12952
* 1 12514
= 12515 12954
refl 12512
law 12956
subst 12955 193 313 11764 12957
subst 12697 12881 12701 12953 12958
subst 12697 12701 12509 12880 12959
refl 12513
law 12961
subst 12696 12512 12509 12960 12962
subst 12518 12678 12519 12695 12963
subst 12518 12519 12510 12677 12964
subst 12517 12513 12510 12965 12962
+ 51 313
+ 51 12698
* 12967 12968
+ 51 1948
+ 51 12702
* 12970 12971
= 12972 1
+ 1 12707
+ 51 12974
+ 12968 12975
+ 5 12709
+ 51 12977
+ 12971 12978
= 12979 1
+ 12698 12975
+ 51 12981
+ 12702 12978
+ 51 12983
= 12984 313
= 12983 1
+ 12494 12975
+ 1 12987
+ 421 12978
+ 5 12989
= 12990 8
= 12989 1
+ 12494 12974
+ 51 12993
+ 421 12977
+ 51 12995
= 12996 313
= 12995 1
spec 12731 12707 12732
subst 12998 12725 12507 12736 12999
refl 12994
law 13001
subst 12997 12993 12507 13000 13002
spec 12567 12974 12574
subst 12992 12994 12535 13003 13004
refl 12988
law 13006
subst 12991 12987 12535 13005 13007
spec 12738 12975 12739
subst 12986 12988 12536 13008 13009
subst 12986 12536 12509 12537 13010
refl 12982
law 13012
subst 12985 12981 12509 13011 13013
+ 12971 1
+ 51 12737
= 13015 13016
spec 11163 12698 11164
spec 13017 12975 13018
subst 12980 12982 12510 13014 13019
* 51 12968
* 313 12968
+ 13021 13022
* 51 12971
* 1948 12971
+ 13024 13025
= 13026 1
+ 12968 13022
+ 12971 13025
= 13029 13015
= 13025 1
+ 1 12503
+ 12968 13032
+ 5 12520
+ 12971 13034
= 13035 1
+ 12698 13032
+ 51 13037
+ 12702 13034
+ 51 13039
= 13040 313
= 13039 1
+ 12494 13032
+ 1 13043
+ 421 13034
+ 5 13045
= 13046 8
spec 12731 12503 12732
refl 13044
law 13049
subst 13047 13043 12707 13048 13050
spec 12738 13032 12739
subst 13042 13044 12974 13051 13052
refl 13038
law 13054
subst 13041 13037 12974 13053 13055
spec 13017 13032 13018
subst 13036 13038 12975 13056 13057
* 1 12968
+ 13021 13059
* 5 12971
+ 13024 13061
= 13062 1
+ 12968 13059
+ 12971 13061
= 13065 13015
= 13061 1
+ 52 12780
+ 9128 12782
= 13069 1
+ 1 12780
+ 5 12782
= 13072 8
refl 13071
law 13074
subst 13073 12780 12503 12789 13075
+ 1 12782
= 13069 13077
refl 13068
law 13079
subst 13078 52 1 9190 13080
subst 13070 13071 13032 13076 13081
spec 9197 12698 9198
subst 13067 13068 13032 13082 13083
refl 13064
law 13085
subst 13066 13059 13032 13084 13086
+ 1 13061
= 13062 13088
= 13024 1
+ 11278 12821
+ 11278 12823
= 13092 1
+ 51 12821
+ 51 12823
= 13095 313
refl 13094
law 13097
subst 13096 12821 12698 12850 13098
= 13092 12854
refl 13091
law 13101
subst 13100 11278 51 11293 13102
subst 13093 13094 12968 13099 13103
spec 11300 12698 11301
subst 13090 13091 12968 13104 13105
refl 13060
law 13107
subst 13089 13021 12968 13106 13108
subst 13063 13064 13033 13087 13109
spec 9298 12968 12877
subst 13031 13060 13033 13110 13111
subst 13031 13033 12975 13058 13112
refl 13028
law 13114
subst 13030 13022 12975 13113 13115
+ 1 13025
= 13026 13117
refl 13023
law 13119
subst 13118 13021 12968 13106 13120
subst 13027 13028 12976 13116 13121
* 12970 1
+ 55 9296
= 13123 13124
spec 9299 313 9300
spec 13125 12968 13126
subst 12973 13023 12976 13122 13127
subst 12973 12976 12510 13020 13128
* 193 1
s 13130
* 12967 13131
* 12970 12500
= 13133 13123
= 12500 1
+ 12698 51
+ 12702 51
= 13137 1
+ 51 12494
+ 1 13139
spec 10619 12494 10621
+ 12494 51
+ 1 13142
+ 421 51
+ 5 13144
= 13145 8
= 12565 12902
spec 15 12494 1943
spec 13147 51 13148
refl 13143
law 13150
subst 13146 13142 13139 13149 13151
spec 12738 51 12739
subst 13138 13143 13140 13152 13153
subst 13138 13140 12968 13141 13154
s 12698
= 1 13137
+ 12698 0
s 13158
+ 12702 0
s 13160
= 13161 193
add0 12698
law 13163
refl 13159
law 13165
subst 13162 13158 12698 13164 13166
addS 12698 0
law 13168
subst 13138 13159 13156 13167 13169
refl 13136
law 13171
subst 13157 13136 13156 13170 13172
= 12500 193
= 12499 1
* 313 1
* 1948 5
= 13177 1
+ 55 12494
+ 244 421
= 13180 12902
refl 13179
law 13182
subst 13181 55 1 9693 13183
spec 9298 1 12877
subst 13178 13179 12698 13184 13185
= 12499 64
refl 13130
law 13188
subst 13187 193 313 11764 13189
subst 13175 13176 12698 13186 13190
refl 13131
law 13192
subst 13174 13130 12698 13191 13193
subst 13135 13156 13136 13173 13194
subst 13135 13136 12968 13155 13195
refl 13132
law 13197
subst 13134 13131 12968 13196 13198
* 1 12500
= 12501 13200
s 193
= 6040 1
+ 313 51
+ 1948 51
= 13205 1
+ 51 11745
+ 51 11713
= 13208 313
refl 13207
law 13210
subst 13209 11745 313 11747 13211
spec 11162 51 11741
subst 13206 13207 12967 13212 13213
s 313
= 1 13205
+ 313 0
s 13217
+ 1948 0
s 13219
= 13220 193
add0 313
law 13222
refl 13218
law 13224
subst 13221 13217 313 13223 13225
addS 313 0
law 13227
subst 13206 13218 13215 13226 13228
refl 13204
law 13230
subst 13216 13204 13215 13229 13231
= 6040 193
refl 13202
law 13234
subst 13233 193 313 11764 13235
subst 13203 13215 13204 13232 13236
subst 13203 13204 12967 13214 13237
* 13202 13131
refl 13239
law 13240
subst 13201 13202 12967 13238 13241
subst 12502 13132 12969 13199 13242
subst 12502 12969 12510 13129 13243
subst 12502 12510 12513 12966 13244
subst 12497 193 5 12498 13245
mp 12490 12491 13246
intro 13247
mp 12487 1943 13248
intro 13249
gen 13250
mp 196 12481 13251
intro 13252
dne 13253
intro 13254
gen 13255
mp 429 12479 13256
intro 13257
spec 198 1 1943
spec 2431 1 2432
mp 326 13260 1943
subst 2347 1 0 1943 2356
mp 2429 13261 13262
intro 13263
mp 192 13259 13264
intro 13265
gen 13266
mp 420 13258 13267
intro 13268
imp 407 89
all 13270
= 7758 17
imp 13272 89
all 13273
imp 13274 89
imp 13275 89
imp 691 13276
imp 13277 89
imp 13278 89
all 13279
imp 13280 89
* 193 5
spec 397 13282 1943
spec 13281 17 13283
imp 699 89
all 13285
imp 13286 89
spec 13285 1 1943
imp 7765 699
* 459 1
+ 13290 5
= 13291 590
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
imp 5512 13296
imp 13297 89
imp 13298 5521
all 13299
= 400 597
imp 13301 89
all 13302
imp 13303 89
imp 13304 89
imp 268 13305
imp 13306 89
= 597 270
imp 13308 89
all 13309
imp 13310 89
imp 13311 89
imp 268 13312
imp 13313 89
imp 13307 13314
all 13315
all 13316
spec 411 112 1943
spec 13317 17 13318
spec 13300 5 13319
spec 13289 1 13320
mp 407 13321 1943
mp 277 13288 13322
intro 13323
mp 13287 1943 13324
intro 13325
gen 13326
mp 13271 13284 13327
intro 13328
dne 13329
gen 13330
gen 13331
gen 13332
mp 418 13269 13333
intro 13334
mp 406 1943 7904
intro 13336
dne 13337
mp 268 1943 13338
mp 404 1943 1943
intro 13340
intro 13341
mp 406 1943 13342
intro 13343
dne 13344
spec 542 1 1943
= 1 7917
subst 13347 400 127 1943 7925
subst 4203 400 270 7926 13348
mp 271 13346 13349
intro 13350
mp 544 1943 13351
intro 13352
gen 13353
mp 403 13345 13354
intro 13355
dne 13356
mp 274 13339 13357
intro 13358
intro 13359
gen 13360
gen 13361
gen 13362
gen 13363
mp 412 13335 13364
intro 13365
= 386 168
imp 13367 89
all 13368
imp 13369 89
imp 13370 89
imp 384 13371
imp 13372 89
imp 13373 89
all 13374
imp 13375 89
imp 396 13376
all 13377
= 7 168
imp 13379 89
all 13380
imp 13381 89
+ 979 5
= 13383 0
imp 13384 89
all 13385
imp 13386 89
imp 13387 89
imp 13382 13388
imp 13389 89
imp 13390 89
all 13391
imp 13392 89
ind 396
+ 58 0
= 13395 0
imp 13396 89
all 13397
imp 13398 89
imp 13399 89
imp 317 13400
imp 13401 89
spec 13391 0 1943
mp 317 1943 11682
* 193 0
+ 13405 0
= 13406 0
spec 13397 0 1943
* 6 0
+ 13409 0
= 13410 1
mul0 193
law 13412
add0 13405
law 13414
subst 13411 13405 0 13413 13415
mp 13407 13408 13416
intro 13417
mp 13399 13404 13418
intro 13419
mp 13402 13403 13420
intro 13421
mp 13393 13394 13422
+ 646 5
= 13424 380
imp 13425 89
all 13426
imp 13427 89
imp 13428 89
imp 10784 13429
imp 13430 89
imp 13431 89
all 13432
imp 13433 89
mp 390 1943 1943
intro 13435
intro 13436
mp 392 1943 13437
intro 13438
dne 13439
+ 4625 5
= 13441 636
imp 13442 89
all 13443
imp 13444 89
imp 13445 89
imp 10875 13446
imp 13447 89
imp 13448 89
all 13449
imp 13450 89
= 6 380
imp 13452 89
= 5735 636
imp 13454 89
all 13455
imp 13456 89
+ 646 168
= 13458 380
imp 13459 89
all 13460
imp 13461 89
imp 13462 89
imp 13457 13463
imp 13464 89
spec 13449 6 1943
imp 11712 89
= 5740 5
imp 13468 89
all 13469
imp 13470 89
imp 13467 13471
imp 4992 13472
spec 210 6 1943
spec 13473 380 13474
mp 7086 13475 1943
mp 13453 13476 1943
mp 13457 1943 13477
+ 385 6
= 13479 168
spec 13460 1 1943
+ 643 168
= 13482 1
s 386
s 7947
= 13485 193
refl 13484
law 13487
subst 13486 386 17 1943 13488
addS 385 5
law 13490
subst 13483 13484 168 13489 13491
mp 13480 13481 13492
intro 13493
mp 13462 13478 13494
intro 13495
mp 13465 13466 13496
intro 13497
mp 13451 1943 13498
intro 13499
+ 646 0
= 13501 380
imp 13502 89
all 13503
imp 13504 89
imp 13505 89
imp 4740 13506
imp 13507 89
spec 13449 0 1943
spec 317 112 1943
mp 4740 1943 13510
* 380 193
+ 13512 0
= 13513 168
spec 13503 193 1943
+ 8377 0
= 13516 1
+ 385 380
= 8222 1
+ 64 1
+ 64 168
= 13520 13521
= 1 636
= 1 168
refl 6
law 13525
subst 13524 6 380 1943 13526
refl 380
law 13528
subst 13523 380 6 13527 13529
+ 58 6
refl 13531
law 13532
subst 13522 6 380 13530 13533
subst 13519 13479 168 13492 13534
mulS 380 1
law 13536
add0 13512
law 13538
subst 13517 13512 13518 13537 13539
subst 13517 13518 168 13535 13540
mp 13514 13515 13541
intro 13542
mp 13505 13511 13543
intro 13544
mp 13508 13509 13545
intro 13546
mp 13451 1943 13547
intro 13548
mp 13453 13500 13549
intro 13550
dne 13551
mp 13451 1943 13552
intro 13553
gen 13554
mp 389 13440 13555
intro 13556
dne 13557
intro 13558
mp 392 1943 8112
intro 13560
dne 13561
mp 384 13559 13562
mp 13434 1943 13563
intro 13564
gen 13565
mp 395 1943 13566
intro 13567
dne 13568
intro 13569
gen 13570
mp 13378 13423 13571
gen 13572
mp 398 13366 13573
intro 13574
= 8 380
imp 13576 89
all 13577
imp 13578 89
imp 13579 365
imp 326 13580
all 13581
imp 13582 369
imp 13583 89
imp 13584 89
imp 326 13585
imp 13586 89
imp 13587 89
all 13588
imp 13589 89
imp 377 13590
all 13591
imp 216 89
all 13593
imp 13594 89
imp 13595 365
imp 326 13596
all 13597
imp 13598 200
imp 13599 89
imp 13600 89
imp 326 13601
imp 13602 89
imp 13603 89
all 13604
imp 13605 89
ind 377
= 59 168
imp 13608 89
all 13609
imp 13610 89
imp 13595 13611
imp 326 13612
all 13613
imp 102 89
imp 13614 13615
imp 13616 89
imp 13617 89
imp 317 13618
imp 13619 89
spec 13604 193 1943
= 313 0
imp 13622 89
all 13623
imp 13624 89
spec 181 0 1943
imp 108 326
imp 322 13627
all 13628
spec 125 51 1943
spec 13629 1 13630
spec 13628 0 13631
mp 326 13632 1943
mp 13595 13633 1943
mp 13625 13626 13634
intro 13635
dne 13636
intro 13637
intro 13638
gen 13639
mp 13614 1943 13640
mp 102 13641 7740
intro 13642
mp 13617 13404 13643
intro 13644
mp 13620 13621 13645
intro 13646
mp 13606 13607 13647
= 8 636
imp 13649 89
all 13650
imp 13651 89
imp 13652 365
imp 326 13653
all 13654
imp 710 89
imp 13655 13656
imp 13657 89
imp 13658 89
imp 326 13659
imp 13660 89
imp 13661 89
all 13662
imp 13663 89
* 5 168
= 313 13665
imp 13666 89
all 13667
imp 13668 89
* 17 380
= 59 13670
imp 13671 89
all 13672
imp 13673 89
imp 13579 13674
imp 326 13675
all 13676
= 113 13665
imp 13678 89
all 13679
imp 13680 89
imp 13681 89
imp 13677 13682
imp 13683 89
imp 13684 89
imp 13669 13685
imp 13686 89
spec 13662 12944 1943
= 313 168
imp 13689 89
all 13690
imp 13691 89
spec 333 1 1943
spec 332 6 13693
mp 326 13694 1943
spec 317 5 1943
mp 13692 13695 13696
mp 13669 1943 13697
imp 13524 89
= 70 112
imp 13700 89
all 13701
imp 13702 89
= 70 148
imp 13704 89
all 13705
imp 13706 89
imp 13703 13707
spec 346 1 1943
spec 345 5 13709
spec 13708 168 13710
imp 445 494
imp 326 13712
spec 13713 1 1943
mp 326 13714 1943
spec 348 17 10995
spec 209 168 10993
mp 13579 13717 1943
mp 13699 13718 1943
mp 384 13716 13719
mp 361 13715 13720
mp 365 13711 13721
mp 13674 1943 13722
intro 13723
= 64 13665
spec 13672 5 1943
= 11116 13670
subst 2347 1 168 1943 2356
* 1 380
= 385 13729
spec 66 168 1943
spec 13730 5 13731
subst 13727 168 1 13728 13732
mp 13725 13726 13733
intro 13734
mp 13674 1943 13735
intro 13736
mp 13699 13724 13737
intro 13738
dne 13739
intro 13740
intro 13741
gen 13742
mp 13677 1943 13743
= 8 13665
imp 13745 89
all 13746
imp 13747 89
spec 6877 1 6878
spec 8608 12944 13749
mp 121 13750 1943
spec 356 1 1943
spec 355 6 13752
mp 13692 13753 13696
mp 13748 13751 13754
mp 13681 13744 13755
intro 13756
mp 13684 13698 13757
intro 13758
mp 13687 13688 13759
intro 13760
intro 13761
mp 121 1943 1943
intro 13763
intro 13764
mp 370 1943 13765
intro 13766
dne 13767
mp 121 13762 13768
intro 13769
mp 368 1943 1943
intro 13771
intro 13772
mp 370 1943 13773
intro 13774
dne 13775
mp 368 13770 13776
intro 13777
mp 371 1943 1943
intro 13779
intro 13780
mp 373 1943 13781
intro 13782
dne 13783
mp 371 13778 13784
intro 13785
mp 373 1943 7047
intro 13787
dne 13788
mp 326 13786 13789
intro 13790
mp 374 13791 1943
mp 13664 1943 13792
intro 13793
gen 13794
mp 376 1943 13795
intro 13796
dne 13797
intro 13798
gen 13799
mp 13592 13648 13800
gen 13801
mp 379 13575 13802
intro 13803
+ 9131 1
= 13805 69
imp 13806 89
all 13807
imp 13808 89
= 25 9131
imp 13810 89
all 13811
imp 13812 89
= 113 9974
imp 13814 89
all 13815
imp 13816 89
+ 9974 1
= 13818 5
imp 13819 89
all 13820
imp 13821 89
imp 13822 121
imp 13817 13823
spec 8609 9128 8610
spec 13824 59 13825
= 5 9128
imp 2346 121
spec 110 5 1943
spec 13828 9128 13829
= 1 9131
refl 9128
law 13832
subst 13831 9128 5 9154 13833
mp 13827 13830 13834
mp 13813 13826 13835
= 13818 148
imp 13837 89
all 13838
imp 13839 89
imp 326 13840
imp 10806 13841
= 147 9985
imp 13843 89
all 13844
imp 13845 89
imp 108 13846
imp 8659 13847
all 13848
+ 2547 1
= 13850 148
imp 13851 89
all 13852
imp 13853 89
imp 108 13854
imp 1704 13855
all 13856
all 13857
spec 157 5 1943
spec 13858 5 13859
spec 13849 51 13860
spec 13842 1 13861
mp 7078 13862 7080
mp 326 13863 1943
mp 13809 13836 13864
intro 13865
gen 13866
gen 13867
mp 357 13804 13868
intro 13869
+ 11715 1
= 13871 11713
imp 13872 89
all 13873
imp 13874 89
= 9852 18
imp 13876 89
all 13877
imp 13878 89
imp 13879 1622
all 13880
spec 166 5 1943
spec 13881 1 13882
spec 164 51 13883
= 169 11713
imp 13885 89
all 13886
imp 13887 89
= 13871 168
imp 13889 89
all 13890
imp 13891 89
+ 10136 1
= 13893 380
imp 13894 89
all 13895
imp 13896 89
= 13893 5
imp 13898 89
all 13899
imp 13900 89
imp 4992 13901
imp 13897 13902
+ 9307 1
= 13904 17
imp 13905 89
all 13906
imp 13907 89
= 13904 5
imp 13909 89
all 13910
imp 13911 89
imp 108 13912
imp 13908 13913
all 13914
spec 125 11713 1943
spec 13915 6 13916
spec 13903 11745 13917
= 11713 6
imp 11717 13901
spec 110 11713 1943
spec 13920 6 13921
subst 13524 6 1948 11734 13526
subst 11717 1948 6 13923 11714
mp 13919 13922 13924
mp 13892 13918 13925
= 7 11713
imp 13927 89
all 13928
imp 13929 89
= 740 168
imp 13931 89
all 13932
imp 13933 89
imp 186 4992
imp 13934 13935
spec 5005 193 5006
spec 13936 11745 13937
mp 173 13938 1943
= 193 11745
imp 11744 186
spec 110 193 1943
spec 13941 11745 13942
subst 11748 11745 313 11747 11762
subst 11744 313 11745 13944 11764
mp 13940 13943 13945
mp 13930 13939 13946
mp 13888 13926 13947
mp 13875 13884 13948
intro 13949
gen 13950
gen 13951
mp 350 13870 13952
intro 13953
= 9635 430
imp 13955 89
all 13956
imp 13957 89
* 112 64
= 13959 69
spec 13956 64 1943
* 127 2542
= 13962 1
* 335 5
* 9985 17
= 13965 11116
refl 13964
law 13967
subst 13966 335 17 1943 13968
= 1 13965
spec 10492 1 10493
spec 10020 5 13971
subst 13970 13964 13959 13972 13968
subst 13963 13964 69 13969 13973
mp 13960 13961 13974
intro 13975
mp 13958 1943 13976
intro 13977
gen 13978
mp 338 1943 13979
intro 13980
dne 13981
intro 13982
gen 13983
gen 13984
gen 13985
mp 347 13954 13986
intro 13987
+ 11278 1
= 13989 69
imp 13990 89
all 13991
imp 13992 89
= 313 11278
imp 13994 89
all 13995
imp 13996 89
= 13989 5
imp 13998 89
all 13999
imp 14000 89
imp 14001 326
imp 13997 14002
spec 13629 11278 13630
spec 14003 59 14004
= 51 11278
= 51 1
imp 14007 326
spec 110 51 1943
spec 14008 11278 14009
= 1 11278
refl 11278
law 14012
subst 14011 11278 51 11293 14013
mp 14006 14010 14014
mp 13997 14005 14015
= 13989 148
imp 14017 89
all 14018
imp 14019 89
imp 326 14020
imp 571 14021
= 8670 9985
imp 14023 89
all 14024
imp 14025 89
imp 108 14026
imp 441 14027
all 14028
spec 8685 5 8686
spec 14029 51 14030
spec 14022 1 14031
mp 322 14032 1943
mp 326 14033 1943
mp 13993 14016 14034
intro 14035
intro 14036
gen 14037
gen 14038
mp 334 13988 14039
intro 14040
imp 97 317
spec 175 0 1943
spec 14042 1 14043
mp 97 14044 10766
gen 14045
mp 318 14041 14046
intro 14047
= 51 251
imp 14049 89
all 14050
imp 14051 89
imp 14052 89
imp 249 14053
imp 14054 89
= 51 270
imp 14056 89
all 14057
imp 14058 89
imp 14059 89
imp 268 14060
imp 14061 89
= 51 289
imp 14063 89
all 14064
imp 14065 89
imp 14066 89
imp 287 14067
imp 14068 89
imp 14062 14069
imp 262 14070
all 14071
all 14072
imp 14055 89
imp 14073 14074
imp 14075 89
imp 14076 89
imp 14055 14077
imp 14078 89
imp 14079 89
all 14080
imp 14081 89
spec 310 51 1943
s 11278
= 243 14084
imp 14085 89
all 14086
imp 14087 89
* 1 14084
+ 14089 51
= 51 14090
imp 14091 89
all 14092
imp 14093 89
imp 14094 89
imp 14088 14095
imp 14096 89
* 168 51
s 14098
= 7 14099
imp 14100 89
all 14101
imp 14102 89
* 1 14099
+ 14104 5
= 51 14105
imp 14106 89
all 14107
imp 14108 89
imp 14109 89
imp 14103 14110
imp 14111 89
* 281 51
s 14113
= 280 14114
imp 14115 89
all 14116
imp 14117 89
* 1 14114
+ 14119 278
= 51 14120
imp 14121 89
all 14122
imp 14123 89
imp 14124 89
imp 14118 14125
imp 14126 89
imp 14112 14127
imp 262 14128
all 14129
all 14130
imp 14097 89
imp 14131 14132
imp 14133 89
imp 14134 89
imp 14097 14135
imp 14136 89
spec 14080 51 1943
+ 242 0
= 14139 14084
spec 14086 0 1943
= 14139 1
+ 51 51
= 1 14084
= 14084 1
= 1 14143
= 14143 1
+ 51 0
s 14148
= 14149 193
add0 51
law 14151
refl 14149
law 14153
subst 14150 14148 51 14152 14154
addS 51 0
law 14156
subst 14147 14149 242 14155 14157
refl 14143
law 14159
subst 14146 14143 242 14158 14160
= 14084 193
refl 14084
law 14163
subst 14162 11278 51 11293 14164
subst 14145 242 14143 14161 14165
subst 14144 14084 14143 14166 14164
+ 14143 0
add0 14143
law 14169
= 14139 11750
refl 14139
law 14172
subst 14171 242 14143 14161 14173
subst 14142 14168 14143 14170 14174
subst 14142 14143 14084 14167 14175
mp 14140 14141 14176
intro 14177
mp 14088 1943 14178
* 0 14084
+ 14180 51
= 51 14181
spec 14092 0 1943
= 1 14181
= 14181 1
+ 0 51
spec 3 51 1943
= 14181 11745
= 14180 1
* 0 14143
spec 49 14143 1943
= 14180 48
refl 14180
law 14193
subst 14192 14084 14143 14166 14194
subst 14189 14190 0 14191 14195
refl 14181
law 14197
subst 14188 14180 0 14196 14198
subst 14185 14186 51 14187 14199
subst 14184 14181 51 14200 14198
mp 14182 14183 14201
intro 14202
mp 14094 14179 14203
intro 14204
mp 14097 1943 14205
mp 14131 1943 7142
mp 14097 14207 14205
intro 14208
mp 14134 14206 14209
intro 14210
mp 14137 14138 14211
intro 14212
mp 14082 14083 14213
intro 14214
mp 312 14048 14215
intro 14216
mp 186 1943 8458
intro 14218
dne 14219
intro 14220
gen 14221
gen 14222
mp 241 14217 14223
intro 14224
imp 2347 89
spec 209 5 10993
imp 369 361
spec 206 5 1943
spec 14228 1 14229
mp 200 14230 1943
mp 204 14227 14231
spec 13828 1 13829
subst 2347 1 5 1943 2356
mp 104 14233 14234
mp 108 1943 14235
intro 14236
mp 14226 14232 14237
intro 14238
gen 14239
gen 14240
mp 237 14225 14241
intro 14242
imp 117 89
= 221 220
* 112 193
= 220 14246
= 17 112
imp 14247 14248
imp 1311 14249
= 14246 221
imp 14251 2308
imp 1622 14252
all 14253
spec 226 5 1943
spec 14254 17 14255
spec 14250 1 14256
imp 13656 445
spec 206 17 1943
spec 14258 5 14259
mp 14244 14260 1943
mp 457 14257 14261
* 112 6
= 1 14263
refl 220
law 14265
subst 14264 220 221 1943 14266
mp 14245 14262 14267
subst 4729 5 17 14268 4731
mp 37 1943 14269
intro 14270
= 14246 220
imp 14272 2416
imp 132 14273
* 127 193
= 14275 221
= 127 5
imp 14276 14277
imp 6874 14278
all 14279
spec 226 17 1943
spec 14280 5 14281
spec 14274 1 14282
mp 117 14283 1943
mp 222 14284 1943
mp 37 1943 14285
intro 14286
mp 14244 14271 14287
intro 14288
dne 14289
intro 14290
gen 14291
gen 14292
gen 14293
mp 230 14243 14294
intro 14295
= 12944 0
= 127 128
= 1 9313
refl 10140
law 14300
subst 14299 10140 112 10144 14301
subst 14298 0 1 13262 14302
subst 2533 113 17 1943 14303
intro 14304
= 13520 0
= 9803 0
imp 14307 191
spec 218 64 1943
spec 14308 1 14309
+ 2542 5
= 14311 1
= 1 13665
mulS 1 5
law 14314
refl 12944
law 14316
subst 14313 12944 13520 14315 14317
subst 14312 12944 0 1943 14318
mp 14306 14310 14319
mp 191 14305 14320
intro 14321
+ 14263 12944
+ 14263 0
= 14323 14324
+ 1 13665
= 14326 11750
= 13665 0
imp 14327 14328
+ 1 13670
= 14330 13
= 13670 5
imp 14331 14332
all 14333
spec 46 12944 1943
spec 14334 0 14335
spec 14329 14263 14336
* 127 168
+ 14338 13665
= 14339 1
* 113 6
* 6689 168
= 14342 1
* 17 6
* 112 168
= 14345 1
+ 14338 0
= 1 14347
add0 14263
law 14349
refl 14324
law 14351
subst 14348 14324 14263 14350 14352
= 1 14338
refl 14263
law 14355
subst 14354 14263 14344 1943 14356
subst 14346 14263 14324 14353 14357
* 1 168
= 14342 14359
refl 14341
law 14361
subst 14360 113 17 1943 14362
subst 14343 14344 14324 14358 14363
+ 9762 112
+ 64 14365
+ 1 14366
= 1 14342
* 2306 1948
+ 5 127
* 14370 11697
= 14371 1
+ 1 64
+ 14373 14365
+ 11977 1
+ 5 9803
= 14375 14376
spec 22 64 9077
spec 14377 14365 14378
* 1 1948
* 112 1948
+ 14380 14381
* 5 11697
* 127 11697
+ 14383 14384
= 14385 1
+ 14373 14381
+ 11977 14384
= 14388 14375
= 14384 1
+ 112 9762
spec 9532 9762 9533
+ 9974 148
* 127 51
+ 14394 146
= 14395 1
+ 112 148
+ 127 146
= 14398 128
refl 14397
law 14400
subst 14399 148 9762 10517 14401
= 14395 12287
spec 53 112 1943
refl 14393
law 14405
subst 14403 9974 112 14404 14406
subst 14396 14397 14391 14402 14407
* 127 313
+ 14394 9635
= 14409 14410
spec 12055 51 12056
spec 14411 5 14412
subst 14390 14393 14391 14408 14413
subst 14390 14391 14365 14392 14414
refl 14387
law 14416
subst 14389 14381 14365 14415 14417
+ 1 14384
= 14385 14419
= 14383 1
+ 52 64
+ 9128 2542
+ 1 2542
= 14423 14424
refl 14422
law 14426
subst 14425 52 1 9190 14427
spec 9197 5 9198
subst 14421 14422 14373 14428 14429
refl 14382
law 14431
subst 14420 14380 14373 14430 14432
subst 14386 14387 14374 14418 14433
* 14370 1
+ 59 9635
= 14435 14436
spec 79 112 9208
spec 14437 1948 14438
subst 14372 14382 14374 14434 14439
subst 14372 14374 14367 14379 14440
* 2306 6
* 14370 168
= 14443 14435
refl 14442
law 14445
subst 14444 6 1948 11734 14446
spec 9532 1 9533
subst 14360 113 2306 14448 14362
subst 14343 14442 14369 14447 14449
subst 14343 14369 14367 14441 14450
subst 14368 14341 14367 14451 14362
+ 14365 14373
+ 9785 127
+ 14454 11977
= 14455 1
+ 64 112
+ 1 14457
+ 9762 14458
+ 2542 127
+ 5 14460
+ 9785 14461
= 14462 1
+ 9762 14457
+ 1 14464
+ 9785 14460
+ 5 14466
= 14467 8
+ 9785 9803
+ 2542 11148
= 14469 14470
spec 12179 64 12180
spec 14471 112 14472
refl 14465
law 14474
subst 14468 14464 14366 14473 14475
spec 12179 1 12180
spec 11150 14457 14477
subst 14463 14465 14367 14476 14478
+ 112 14373
+ 9762 14480
+ 127 11977
+ 9785 14482
= 14483 11148
= 14482 1
+ 112 64
+ 1 14486
+ 127 2542
+ 5 14488
= 14489 8
spec 9532 64 9533
refl 14487
law 14492
subst 14490 14486 14457 14491 14493
spec 9554 64 9555
subst 14485 14487 14458 14494 14495
refl 14481
law 14497
subst 14484 14480 14458 14496 14498
+ 14454 1
+ 9785 128
= 14500 14501
+ 9900 5
+ 14503 1
= 14504 12175
all 14505
spec 23 9762 1943
spec 14506 112 14507
spec 14502 14373 14508
subst 14456 14481 14459 14499 14509
subst 14456 14459 14367 14479 14510
+ 14365 12944
+ 14454 13665
= 14513 14500
= 13665 1
= 13665 59
subst 14516 6 1948 11734 14317
subst 14515 14380 14373 14430 14517
refl 14512
law 14519
subst 14514 12944 14373 14518 14520
= 14339 14326
= 14338 1
= 14338 9635
subst 14524 6 1948 11734 14356
subst 14523 14381 14365 14415 14525
refl 14323
law 14527
subst 14522 14263 14365 14526 14528
subst 14340 14512 14453 14521 14529
subst 14340 14453 14367 14511 14530
subst 14340 14367 14341 14452 14531
subst 14340 14341 14324 14364 14532
mp 14325 14337 14533
mp 14297 14322 14534
mp 2416 1943 14535
intro 14536
gen 14537
mp 116 1943 14538
intro 14539
dne 14540
intro 14541
intro 14542
gen 14543
gen 14544
gen 14545
mp 227 14296 14546
intro 14547
+ 5 193
= 14549 0
= 193 0
imp 14550 14551
imp 217 14552
all 14553
= 11750 0
= 0 0
imp 14555 14556
ind 217
refl 0
law 14559
intro 14560
mp 14557 14558 14561
= 9 0
nz 8
law 14564
s 18
= 14566 1
+ 17 6
= 1 14568
addS 5 1
law 14570
refl 14549
law 14572
subst 14569 14549 9 14571 14573
subst 14567 14549 0 1943 14574
mp 14563 14565 14575
intro 14576
dne 14577
intro 14578
intro 14579
gen 14580
mp 14554 14562 14581
gen 14582
mp 219 14548 14583
intro 14584
spec 5005 1 5006
spec 10760 5 14586
spec 6021 1 6022
mp 108 14588 1943
mp 187 14589 1943
mp 186 14587 14590
mp 204 14591 1943
mp 7123 7124 14592
intro 14593
dne 14594
intro 14595
intro 14596
gen 14597
gen 14598
mp 215 14585 14599
intro 14600
mp 192 13259 1943
spec 1303 1 1943
+ 636 5
= 14604 1
= 1 133
refl 135
law 14607
subst 14606 135 17 1943 14608
subst 4639 17 135 14609 4647
= 14604 128
+ 51 2306
+ 112 193
+ 127 6
= 1 14614
= 14614 1
+ 112 313
+ 127 1948
= 14618 1
+ 51 113
+ 51 6689
= 14621 313
refl 14620
law 14623
subst 14622 113 2306 14448 14624
+ 127 313
+ 51 128
= 14626 14627
spec 9544 51 9545
spec 14628 1 14629
subst 14619 14620 14612 14625 14630
= 14614 128
refl 14613
law 14633
subst 14632 193 313 11764 14634
subst 14616 14617 14612 14631 14635
subst 14615 14613 14612 14636 14634
+ 9929 1
+ 9277 5
= 14639 1
+ 9277 1
= 14641 14627
spec 11163 112 11164
spec 14642 1 14643
subst 14640 14620 14612 14625 14644
= 14604 13
refl 740
law 14647
subst 14646 380 9929 10154 14648
subst 14605 14638 14612 14645 14649
subst 14605 14612 14613 14637 14650
subst 14611 193 5 12498 14651
subst 14605 135 17 14610 14652
mp 1264 14603 14653
intro 14654
mp 1305 1943 14655
intro 14656
gen 14657
mp 196 14602 14658
intro 14659
dne 14660
mp 1267 1943 14661
intro 14662
= 112 113
= 1 10140
refl 11720
law 14666
subst 14665 11720 17 12125 14667
subst 14664 0 1 13262 14668
subst 1797 25 5 1943 14669
mp 37 1943 14670
intro 14671
dne 14672
mp 1267 1943 14673
intro 14674
mp 192 14663 14675
intro 14676
dne 14677
mp 1267 1943 14678
intro 14679
gen 14680
mp 107 1943 14681
intro 14682
dne 14683
intro 14684
intro 14685
gen 14686
gen 14687
mp 211 14601 14688
intro 14689
= 8 168
imp 14691 89
all 14692
imp 14693 89
imp 238 14694
all 14695
imp 206 14696
all 14697
imp 97 89
imp 14699 13595
all 14700
ind 206
mp 97 1943 10766
intro 14703
dne 14704
intro 14705
gen 14706
mp 14701 14702 14707
= 25 380
imp 14709 89
all 14710
imp 14711 89
spec 175 1 1943
spec 174 17 14713
spec 14258 1 1943
= 637 6
imp 14716 89
all 14717
imp 14718 89
imp 710 14719
spec 175 17 1943
spec 14720 1 14721
mp 121 14722 1943
subst 5002 193 5 12498 14723
mp 1267 1943 14724
intro 14725
mp 369 14715 14726
mp 361 14714 14727
subst 13652 193 5 12498 14728
mp 14712 1943 14729
intro 14730
gen 14731
mp 196 14602 14732
intro 14733
dne 14734
mp 14694 1943 14735
intro 14736
spec 97 6 1943
subst 13579 0 1 13262 14738
mp 14694 1943 14739
intro 14740
mp 192 14737 14741
intro 14742
dne 14743
intro 14744
gen 14745
intro 14746
gen 14747
mp 14698 14708 14748
mp 207 14690 14749
intro 14750
imp 14551 89
= 6 193
imp 14753 89
all 14754
imp 14755 89
imp 14752 14756
imp 198 14757
all 14758
imp 14556 89
= 0 193
imp 14761 89
all 14762
imp 14763 89
imp 14760 14764
ind 198
mp 14556 1943 14560
intro 14767
dne 14768
intro 14769
mp 14765 14766 14770
= 193 193
spec 14754 1 1943
refl 193
law 14774
mp 14772 14773 14775
intro 14776
intro 14777
intro 14778
gen 14779
mp 14759 14771 14780
mp 199 14751 14781
intro 14782
mp 186 14587 1943
spec 110 1 1943
spec 109 5 14785
subst 4729 5 1 1943 4731
mp 2347 14786 14787
mp 204 14784 14788
mp 7123 7124 14789
intro 14790
intro 14791
gen 14792
gen 14793
mp 190 14783 14794
intro 14795
nz 1
law 14797
= 14549 11718
+ 1 6
= 14800 11750
= 6 0
imp 14801 14802
+ 1 168
= 14804 13
= 168 5
imp 14805 14806
all 14807
spec 46 193 1943
spec 14808 0 14809
spec 14803 5 14810
= 14568 1
= 1 11720
refl 11718
law 14814
subst 14813 11718 5 11724 14815
subst 11696 5 11718 14816 1943
+ 17 1948
= 14818 1
+ 17 313
= 14820 11706
spec 9385 51 9386
spec 14821 1 14822
subst 14819 10618 11693 11704 14823
= 14568 25
subst 14825 193 313 11764 14573
subst 14812 10617 11693 14824 14826
subst 14812 11693 7 11739 14827
subst 14812 7 11718 14817 14828
mp 14799 14811 14829
mp 14551 14798 14830
mp 89 1943 14831
intro 14832
gen 14833
mp 179 1943 14834
intro 14835
dne 14836
intro 14837
gen 14838
mp 182 14796 14839
intro 14840
spec 13932 1 1943
+ 380 5
= 14843 193
subst 2315 25 5 1943 2333
subst 4729 5 25 14845 4731
= 14843 1
+ 51 42
s 25
s 135
= 1 14850
= 14850 1
+ 42 51
+ 5 112
+ 14854 51
= 14855 1
+ 1 11697
spec 10619 17 10621
+ 1 11715
+ 5 10136
= 14860 8
refl 14859
law 14862
subst 14861 11715 11697 12120 14863
+ 14854 1
= 14865 9383
spec 22 17 9077
spec 14866 51 14867
subst 14856 14859 14857 14864 14868
subst 14856 14857 14848 14858 14869
s 42
= 1 14855
+ 42 0
s 14873
+ 14854 0
s 14875
= 14876 193
add0 42
law 14878
refl 14874
law 14880
subst 14877 14873 42 14879 14881
addS 42 0
law 14883
subst 14856 14874 14871 14882 14884
refl 14853
law 14886
subst 14872 14853 14871 14885 14887
= 14850 193
spec 6884 1 6885
refl 14849
law 14891
subst 14889 25 42 14890 14892
subst 14852 14871 14853 14888 14893
subst 14852 14853 14848 14870 14894
subst 14851 14849 14848 14895 14892
+ 9929 5
= 14897 1
+ 51 135
= 14899 313
refl 11706
law 14901
subst 14900 25 42 14890 14902
= 14638 14620
spec 11163 17 11164
spec 14904 1 14905
subst 14898 11706 14848 14903 14906
= 14843 13
refl 169
law 14909
subst 14908 168 11697 12135 14910
subst 14847 11705 14848 14907 14911
subst 14847 14848 14849 14896 14912
subst 14844 25 5 14846 14913
mp 170 14842 14914
intro 14915
mp 13934 1943 14916
intro 14917
gen 14918
mp 107 1943 14919
intro 14920
dne 14921
intro 14922
gen 14923
gen 14924
mp 176 14841 14925
intro 14926
spec 130 1 1943
+ 113 5
= 14929 18
= 9852 113
= 6689 112
imp 14931 14932
= 6575 8
= 6574 5
imp 14934 14935
all 14936
spec 40 113 1943
spec 14937 17 14938
spec 14933 5 14939
+ 6689 17
= 14941 1
+ 1 14854
+ 133 5
= 1 14944
= 14944 1
+ 17 127
+ 14947 5
= 14948 1
+ 5 2306
spec 32 112 9401
+ 17 6689
= 14952 25
refl 9383
law 14954
subst 14953 113 2306 14448 14955
+ 14947 1
+ 17 128
= 14957 14958
spec 9035 112 9036
spec 14959 1 14960
subst 14949 9383 14950 14956 14961
subst 14949 14950 14943 14951 14962
= 14944 13
spec 9532 5 9533
refl 159
law 14966
subst 14964 135 14854 14965 14967
subst 14946 14865 14943 14963 14968
subst 14945 159 14943 14969 14967
+ 2306 5
+ 14370 17
= 14972 1
+ 1 135
+ 5 133
= 14975 8
refl 14974
law 14977
subst 14976 135 14854 14965 14978
+ 14370 1
= 14980 9553
spec 22 112 9077
spec 14981 5 14982
subst 14973 14974 14943 14979 14983
= 14941 42
refl 14929
law 14986
subst 14985 113 2306 14448 14987
subst 14942 14971 14943 14984 14988
subst 14942 14943 159 14970 14989
subst 14942 159 18 1943 14990
mp 14930 14940 14991
mp 114 14928 14992
intro 14993
mp 132 1943 14994
intro 14995
gen 14996
mp 162 1943 14997
intro 14998
dne 14999
intro 15000
gen 15001
gen 15002
gen 15003
mp 167 14927 15004
intro 15005
* 446 112
+ 15007 1
= 15008 146
imp 15009 89
all 15010
imp 15011 89
* 590 127
+ 15013 1
= 15014 15007
imp 15015 89
all 15016
imp 15017 89
+ 9762 9635
+ 15007 15019
= 15020 146
spec 15016 15019 1943
+ 9785 64
+ 15013 15023
= 15024 2576
= 1 8926
refl 553
law 15027
subst 15026 553 127 1943 15028
subst 4130 127 553 15029 4294
* 8926 5
+ 9785 15031
+ 15013 15032
* 8926 1
= 15033 15034
= 1 6689
refl 113
law 15037
subst 15036 113 17 1943 15038
subst 4639 17 113 15039 4647
= 15033 1
+ 9762 9900
+ 4062 15042
+ 64 15043
* 553 113
* 8926 6689
= 1 15046
= 15046 1
+ 5 446
* 15049 2306
+ 17 590
* 15051 14370
= 15052 1
+ 64 9762
+ 4062 9900
+ 15054 15055
+ 2542 9785
* 127 590
+ 3727 15058
+ 15057 15059
= 15060 1
+ 9762 15055
+ 64 15062
+ 9785 15059
+ 2542 15064
= 15065 9803
+ 9785 9005
+ 3727 11148
= 15067 15068
spec 12179 4062 12180
spec 15069 9900 15070
refl 15063
law 15072
subst 15066 15062 15043 15071 15073
+ 15057 1
= 15075 14470
spec 9920 9762 9921
spec 15076 15055 15077
subst 15061 15063 15044 15074 15078
* 5 2306
* 446 2306
+ 15080 15081
* 17 14370
* 590 14370
+ 15083 15084
= 15085 1
+ 15054 15081
+ 15057 15084
= 15088 15075
= 15084 1
+ 9293 15007
+ 3735 15013
= 15092 1
+ 4062 15007
+ 3727 15013
= 15095 9005
spec 2553 112 2554
refl 15094
law 15098
subst 15096 15007 9900 15097 15099
+ 1 15013
= 15092 15101
refl 15091
law 15103
subst 15102 9293 4062 9617 15104
subst 15093 15094 15055 15100 15105
* 590 8
+ 3735 2525
= 15107 15108
* 597 8
+ 2586 2524
= 15110 15111
all 15112
spec 74 446 1943
spec 15113 1 15114
spec 15109 112 15115
subst 15090 15091 15055 15106 15116
refl 15087
law 15118
subst 15089 15081 15055 15117 15119
+ 1 15084
= 15085 15121
= 15083 1
+ 59 9762
+ 69 9785
= 15125 11999
refl 15124
law 15127
subst 15126 59 64 11208 15128
spec 9145 1 9146
spec 72 112 15130
subst 15123 15124 15054 15129 15131
refl 15082
law 15133
subst 15122 15080 15054 15132 15134
subst 15086 15087 15056 15120 15135
* 15051 1
+ 70 2525
= 15137 15138
* 135 1
+ 335 59
= 15140 15141
all 15142
spec 80 5 1943
spec 15143 446 15144
spec 15139 2306 15145
subst 15053 15082 15056 15136 15146
subst 15053 15056 15044 15079 15147
* 15049 113
* 15051 6689
= 15150 15137
refl 15149
law 15152
subst 15151 113 2306 14448 15153
* 1 6689
= 15046 15155
spec 9239 5 9240
refl 15045
law 15158
subst 15156 553 15049 15157 15159
subst 15048 15149 15050 15154 15160
subst 15048 15050 15044 15148 15161
subst 15047 15045 15044 15162 15159
+ 4062 9762
+ 64 15164
+ 9900 15165
+ 3727 9785
+ 2542 15167
+ 15058 15168
= 15169 1
+ 9900 15164
+ 64 15171
+ 15058 15167
+ 2542 15173
= 15174 9803
= 15173 1
+ 9900 9762
+ 4062 15177
+ 15058 9785
+ 3727 15179
= 15180 9005
+ 15058 1
+ 1 15058
= 15182 15183
spec 15 9900 1943
spec 15184 9762 15185
refl 15178
law 15187
subst 15181 15177 15042 15186 15188
+ 15058 9005
+ 3727 15182
= 15190 15191
* 446 597
+ 15193 8
+ 15193 1
+ 5 15195
= 15194 15196
all 15197
spec 34 9900 1943
spec 15198 4062 15199
spec 15192 9762 15200
subst 15176 15178 15043 15189 15201
refl 15172
law 15203
subst 15175 15171 15043 15202 15204
+ 15058 9803
+ 2542 15182
= 15206 15207
spec 15198 64 15199
spec 15208 15164 15209
subst 15170 15172 15044 15205 15210
* 553 1
+ 9762 15212
+ 9900 15213
+ 15058 15032
= 15215 15182
= 15032 1
+ 64 4062
+ 9762 15218
+ 2542 3727
+ 9785 15220
= 15221 1
+ 9762 4062
+ 64 15223
+ 9785 3727
+ 2542 15225
= 15226 9803
spec 12000 4062 12001
refl 15224
law 15229
subst 15227 15223 15164 15228 15230
spec 14471 4062 14472
subst 15222 15224 15165 15231 15232
= 15032 11148
= 15031 1
* 15049 1
* 15051 5
= 15237 1
+ 59 9293
+ 69 3735
= 15240 1
+ 64 9293
+ 2542 3735
= 15243 9803
refl 15242
law 15245
subst 15244 9293 4062 9617 15246
= 15240 9621
refl 15239
law 15249
subst 15248 59 64 11208 15250
subst 15241 15242 15218 15247 15251
spec 15139 1 15145
subst 15238 15239 15218 15252 15253
= 15031 64
refl 15212
law 15256
subst 15255 553 15049 15157 15257
subst 15235 15236 15218 15254 15258
refl 15213
law 15260
subst 15234 15212 15218 15259 15261
subst 15217 15219 15165 15233 15262
refl 15214
law 15264
subst 15216 15213 15165 15263 15265
+ 1 15032
= 15033 15267
+ 15007 15213
refl 15269
law 15270
subst 15268 15007 9900 15097 15271
subst 15041 15214 15166 15266 15272
subst 15041 15166 15044 15211 15273
subst 15041 15044 15045 15163 15274
subst 15035 113 17 15040 15275
subst 15025 553 127 15030 15276
mp 15021 15022 15277
intro 15278
mp 15018 1943 15279
intro 15280
gen 15281
mp 116 1943 15282
intro 15283
dne 15284
mp 15012 1943 15285
intro 15286
gen 15287
mp 131 1943 15288
intro 15289
dne 15290
intro 15291
intro 15292
gen 15293
gen 15294
gen 15295
gen 15296
mp 158 15006 15297
intro 15298
+ 1177 1
= 15300 133
imp 15301 89
all 15302
imp 15303 89
+ 590 127
+ 15305 1
= 15306 1177
imp 15307 89
all 15308
imp 15309 89
+ 1177 8
= 15311 133
spec 15308 8 1943
+ 15305 18
= 15314 2306
+ 8926 1
= 15314 15316
= 15314 1
+ 112 446
+ 5 15319
+ 1 15320
+ 553 113
+ 8926 6689
= 1 15323
= 15323 1
+ 15049 2306
+ 15051 14370
= 15327 1
+ 1 15319
+ 5 15329
spec 32 15319 9401
+ 446 2306
+ 5 15332
+ 590 14370
+ 17 15334
= 15335 25
= 15334 1
+ 1 1177
+ 5 15305
= 15339 8
spec 9239 112 9240
refl 15338
law 15342
subst 15340 1177 15319 15341 15343
+ 590 8
+ 5 1030
= 15345 15346
+ 597 8
+ 5 2081
= 15348 15349
all 15350
spec 34 446 1943
spec 15351 1 15352
spec 15347 112 15353
subst 15337 15338 15329 15344 15354
refl 15333
law 15356
subst 15336 15332 15329 15355 15357
+ 15051 1
+ 17 1030
= 15359 15360
spec 9035 446 9036
spec 15361 2306 15362
subst 15328 15333 15330 15358 15363
subst 15328 15330 15321 15331 15364
+ 15049 113
+ 15051 6689
= 15367 15359
refl 15366
law 15369
subst 15368 113 2306 14448 15370
+ 1 6689
= 15323 15372
refl 15322
law 15374
subst 15373 553 15049 15157 15375
subst 15325 15366 15326 15371 15376
subst 15325 15326 15321 15365 15377
subst 15324 15322 15321 15378 15375
+ 15319 13
+ 127 590
+ 15381 9086
= 15382 1
+ 1 15049
+ 112 15384
+ 5 15051
+ 127 15386
= 15387 1
+ 112 15049
+ 1 15389
+ 127 15051
+ 5 15391
= 15392 8
+ 127 25
= 15394 14958
spec 9544 5 9545
spec 15395 446 15396
refl 15390
law 15398
subst 15393 15389 15320 15397 15399
spec 9554 15049 9555
subst 15388 15390 15321 15400 15401
+ 446 13
+ 112 15403
+ 590 9086
+ 127 15405
= 15406 128
= 15405 1
+ 1 553
+ 5 8926
= 15410 8
refl 15409
law 15412
subst 15411 553 15049 15157 15413
spec 15347 5 15353
subst 15408 15409 15384 15414 15415
refl 15404
law 15417
subst 15407 15403 15384 15416 15418
+ 15381 1
+ 127 1030
= 15420 15421
+ 553 1
= 15423 9541
all 15424
spec 23 112 1943
spec 15425 446 15426
spec 15422 13 15427
subst 15383 15404 15385 15419 15428
subst 15383 15385 15321 15402 15429
+ 15319 8
+ 15381 18
= 15432 15420
refl 15431
law 15434
subst 15433 8 13 9343 15435
+ 1 18
= 15314 15437
refl 15311
law 15439
subst 15438 1177 15319 15341 15440
subst 15318 15431 15380 15436 15441
subst 15318 15380 15321 15430 15442
subst 15318 15321 15322 15379 15443
subst 15317 113 17 15040 15444
subst 15315 553 127 15030 15445
mp 15312 15313 15446
intro 15447
mp 15310 1943 15448
intro 15449
gen 15450
mp 116 1943 15451
intro 15452
dne 15453
mp 15304 1943 15454
intro 15455
gen 15456
mp 131 1943 15457
intro 15458
dne 15459
intro 15460
intro 15461
gen 15462
gen 15463
gen 15464
gen 15465
mp 145 15299 15466
intro 15467
= 9552 17
spec 1702 8 1943
+ 446 18
= 15471 1
= 15471 13
= 1 6574
subst 15474 6689 112 1943 6696
refl 112
law 15476
subst 10953 112 6689 15475 15477
+ 1 14370
+ 6574 5
= 1 15480
= 15480 1
+ 6881 5
= 15483 1
+ 5 4269
spec 32 127 9401
+ 17 553
= 15487 25
spec 9308 1 9309
refl 9553
law 15490
subst 15488 128 4269 15489 15491
+ 6881 1
+ 17 1700
= 15493 15494
spec 9035 127 9036
spec 15495 1 15496
subst 15484 9553 15485 15492 15497
subst 15484 15485 15479 15486 15498
= 15480 13
spec 9308 5 9309
refl 9852
law 15502
subst 15500 6689 14370 15501 15503
subst 15482 14980 15479 15499 15504
subst 15481 9852 15479 15505 15503
+ 127 13
+ 446 9086
= 15508 1
+ 5 6574
= 15510 8
refl 15372
law 15512
subst 15511 6689 14370 15501 15513
all 15347
spec 34 127 1943
spec 15515 1 15516
spec 9543 5 15517
subst 15509 15372 15479 15514 15518
= 15471 1700
refl 9552
law 15521
subst 15520 8 13 9343 15522
subst 15472 15507 15479 15519 15523
subst 15472 15479 9852 15506 15524
subst 15473 6689 112 15478 15525
subst 15472 113 17 15040 15526
mp 15469 15470 15527
intro 15528
mp 1704 1943 15529
intro 15530
gen 15531
mp 116 1943 15532
intro 15533
dne 15534
mp 1622 1943 15535
intro 15536
gen 15537
mp 116 1943 15538
intro 15539
dne 15540
intro 15541
intro 15542
gen 15543
gen 15544
gen 15545
mp 126 15468 15546
intro 15547
= 11718 1
spec 106 0 1943
= 11720 1
subst 15551 5 1 1943 11724
mp 15549 15550 15552
intro 15553
intro 15554
gen 15555
gen 15556
mp 111 15548 15557
intro 15558
= 11745 193
spec 100 51 1943
= 1 6
subst 15562 193 313 11764 14775
subst 11749 313 193 15563 11747
mp 15560 15561 15564
intro 15565
gen 15566
mp 103 15559 15567
intro 15568
spec 95 1 1943
spec 3 1 1943
mp 3 15570 15571
intro 15572
gen 15573
mp 98 15569 15574
intro 15575
= 11750 1
spec 90 0 1943
mp 15577 15578 11754
intro 15579
gen 15580
mp 93 15576 15581
intro 15582
* 69 193
* 17 221
= 15584 15585
imp 84 15586
all 15587
* 59 0
* 1 0
* 5 15590
= 15589 15591
ind 84
* 69 0
= 15594 1
* 5 0
* 17 0
= 15597 70
= 1 15596
mul0 1
law 15600
refl 15590
law 15602
subst 15599 15590 0 15601 15603
refl 15596
law 15605
subst 15598 0 15590 15604 15606
= 1 15597
mul0 5
law 15609
subst 15608 15596 0 15610 15606
subst 2429 15596 15591 15607 15611
mul0 59
law 15613
subst 15595 0 15591 15612 15614
mp 15592 15593 15615
* 430 6
= 15617 1
+ 82 69
* 430 5
+ 15620 430
= 15621 1
+ 83 69
+ 12421 430
= 15624 1
+ 59 5
* 17 15626
+ 69 17
* 112 15628
= 15629 335
= 1 14344
mulS 5 1
law 15632
refl 221
law 15634
subst 15631 221 15626 15633 15635
refl 15627
law 15637
subst 15630 15626 221 15636 15638
= 1 15629
+ 69 1
* 112 15641
+ 12421 335
= 15642 15643
spec 9988 59 9989
spec 15644 5 15645
subst 15640 15627 15623 15646 15638
subst 15625 15627 15585 15639 15647
= 15621 11502
refl 15619
law 15650
subst 15649 82 83 1943 15651
subst 15622 15623 15585 15648 15652
mulS 69 1
law 15654
subst 15618 15619 15585 15653 15655
intro 15656
gen 15657
mp 15588 15616 15658
gen 15659
gen 15660
mp 87 15583 15661
intro 15662
* 1573 5
= 15664 1
* 1 18
* 5 1573
= 15667 1
+ 11116 64
+ 9762 2542
= 15670 1
+ 70 64
+ 148 2542
+ 148 1
= 15673 15674
spec 66 1 1943
spec 65 5 15676
refl 15672
law 15678
subst 15675 64 59 15677 15679
= 15670 14424
spec 65 17 15676
refl 15669
law 15683
subst 15681 11116 70 15682 15684
subst 15671 15672 77 15680 15685
* 5 113
+ 9762 59
= 15687 15688
spec 73 17 9182
spec 15689 5 15690
subst 15668 15669 77 15686 15691
* 1573 1
* 1 1573
= 15693 15694
spec 66 18 1943
spec 15695 1 15696
subst 15665 15666 77 15692 15697
gen 15698
gen 15699
gen 15700
mp 81 15663 15701
intro 15702
* 17 14549
+ 69 220
= 15704 15705
imp 72 15706
all 15707
* 5 11750
+ 59 15596
= 15709 15710
ind 72
* 17 11718
= 15713 1
= 69 1
+ 59 0
+ 69 0
= 15717 15641
refl 15716
law 15719
subst 15718 0 15596 15611 15720
= 1 15717
add0 59
law 15723
subst 15722 15716 59 15724 15720
subst 15715 15716 15710 15721 15725
= 15713 70
refl 15709
law 15728
subst 15727 11750 1 11754 15729
subst 15714 59 15710 15726 15730
mp 15711 15712 15731
* 112 14568
= 15733 1
* 17 9
* 112 14566
= 15736 1
+ 68 17
* 112 18
+ 15739 112
= 15740 1
+ 71 17
+ 430 148
+ 15743 112
= 15744 1
+ 70 17
+ 69 15746
+ 148 112
+ 430 15748
+ 430 1
= 15749 15750
mulS 17 1
law 15752
subst 14264 220 15746 15753 14266
refl 15747
law 15755
subst 15751 15746 220 15754 15756
+ 15743 1
+ 430 15674
= 15758 15759
+ 3942 5
+ 15761 1
+ 3942 8
= 15762 15763
all 15764
spec 23 69 1943
spec 15765 70 15766
spec 15760 17 15767
subst 15745 15747 15705 15757 15768
= 15740 2306
refl 15738
law 15771
subst 15770 68 71 1943 15772
subst 15741 15742 15705 15769 15773
mulS 17 8
law 15775
subst 15737 15738 15705 15774 15776
= 15733 335
refl 15704
law 15779
subst 15778 14549 9 14571 15780
subst 15734 15735 15705 15777 15781
intro 15782
gen 15783
mp 15708 15732 15784
gen 15785
gen 15786
mp 75 15703 15787
intro 15788
= 221 13282
imp 65 15790
all 15791
= 15590 48
ind 65
= 15596 1
* 0 5
= 1 15796
spec 49 1 1943
refl 48
law 15799
subst 15797 48 0 15798 15800
subst 15795 0 48 15801 15601
mp 15793 15794 15802
= 14344 1
= 15628 1
+ 64 5
= 1 6037
spec 62 1 1943
spec 61 5 15808
refl 13282
law 15810
subst 15807 13282 15806 15809 15811
= 15628 42
refl 15626
law 15814
subst 15813 59 64 1943 15815
subst 15805 15806 13282 15812 15816
subst 15804 15626 13282 15817 15633
intro 15818
gen 15819
mp 15792 15803 15820
gen 15821
mp 67 15789 15822
intro 15823
* 6 193
+ 221 193
= 15825 15826
imp 61 15827
all 15828
+ 15590 0
= 13405 15830
ind 61
= 13409 1
+ 15596 0
= 1 15834
add0 15590
law 15836
refl 15830
law 15838
subst 15835 15830 15590 15837 15839
subst 2429 15590 15830 15840 15604
subst 15833 0 15830 15841 13413
mp 15831 15832 15842
* 168 6
= 15844 1
+ 278 168
= 15846 1
+ 60 6
+ 69 5
+ 15849 168
= 15850 1
+ 60 5
s 15852
+ 15849 17
s 15854
= 15855 1
+ 15626 1
s 15857
+ 15628 5
s 15859
= 15860 1
+ 15626 193
+ 15628 6
= 15863 14800
refl 15862
law 15865
subst 15864 15626 221 15636 15866
= 1 15863
addS 15626 1
law 15869
subst 15868 15862 15858 15870 15866
subst 15861 15862 15826 15867 15871
= 15855 193
+ 15849 1
+ 15641 5
= 15874 15875
+ 523 1
+ 15750 5
= 15877 15878
all 15879
spec 29 59 1943
spec 15880 1 15881
spec 15876 5 15882
refl 15853
law 15884
subst 15873 15852 15857 15883 15885
subst 15856 15858 15826 15872 15886
addS 60 5
law 15888
subst 15851 15853 15826 15887 15889
= 15846 14804
subst 15891 58 60 1943 13533
subst 15847 15848 15826 15890 15892
mulS 6 1
law 15894
subst 15845 13531 15826 15893 15895
intro 15896
gen 15897
mp 15829 15843 15898
gen 15899
mp 63 15824 15900
intro 15901
* 51 193
= 15903 193
imp 56 15904
all 15905
* 51 0
= 15907 0
ind 56
mul0 51
law 15910
mp 15908 15909 15911
* 51 6
= 15913 1
+ 55 51
+ 244 51
= 15916 1
+ 55 0
s 15918
+ 244 0
s 15920
= 15921 1
s 55
= 245 193
refl 15923
law 15925
subst 15924 55 1 1943 15926
= 15921 193
add0 55
law 15929
refl 15919
law 15931
subst 15928 15918 55 15930 15932
subst 15922 15923 193 15927 15933
addS 55 0
law 15935
subst 15917 15919 193 15934 15936
mulS 51 1
law 15938
subst 15914 15915 193 15937 15939
intro 15940
gen 15941
mp 15906 15912 15942
mp 57 15902 15943
intro 15944
= 9128 1
+ 15590 1
+ 15596 5
= 15948 1
= 15948 13
refl 15947
law 15951
subst 15950 15590 0 15601 15952
subst 15949 2 1 15571 15953
mulS 1 0
law 15955
subst 15946 15947 1 15954 15956
gen 15957
mp 54 15945 15958
intro 15959
* 0 193
= 15961 0
imp 49 15962
all 15963
* 0 0
= 15965 0
ind 49
mul0 0
law 15968
mp 15966 15967 15969
* 0 6
= 15971 1
+ 48 0
+ 15796 0
= 15974 1
add0 48
law 15976
subst 15975 48 0 1943 15977
mulS 0 1
law 15979
subst 15972 15973 0 15978 15980
intro 15981
gen 15982
mp 15964 15970 15983
mp 50 15960 15984
intro 15985
= 113 25
imp 15987 2416
= 128 8
imp 15989 14277
all 15990
spec 40 17 1943
spec 15991 5 15992
spec 15988 1 15993
= 135 1
= 14854 1
spec 14 5 11746
subst 15996 13 8 15997 1943
subst 15995 42 8 15998 14890
mp 36 15994 15999
intro 16000
gen 16001
gen 16002
gen 16003
mp 47 15986 16004
intro 16005
+ 17 193
= 16007 14549
imp 16008 37
imp 38 16009
all 16010
= 11718 11750
imp 16012 104
ind 38
subst 15551 11750 1 11754 1943
subst 2346 11718 1 16015 14816
intro 16016
mp 16013 16014 16017
= 14849 9
inj 25 8
law 16020
+ 112 6
= 16022 1
subst 16023 14549 9 14571 1943
= 1 16022
addS 17 1
law 16026
refl 16007
law 16028
subst 16025 16007 14849 16027 16029
subst 14852 16007 9 16024 16030
mp 16019 16021 16031
mp 36 1943 16032
intro 16033
intro 16034
gen 16035
mp 16011 16018 16036
gen 16037
gen 16038
mp 41 16006 16039
intro 16040
+ 112 18
= 16042 1
+ 1573 5
= 16044 1
+ 9086 1
+ 17 112
+ 16047 1
= 16048 9830
spec 9035 17 9036
spec 16049 1 16050
= 16044 13
spec 6884 5 6885
refl 19
law 16054
subst 16052 18 9086 16053 16055
subst 16045 16046 31 16051 16056
= 1 16044
+ 1573 1
= 16059 9829
spec 9854 5 9855
spec 16060 1 16061
subst 16058 19 20 16062 16055
subst 16043 19 31 16057 16063
gen 16064
gen 16065
gen 16066
mp 35 16041 16067
intro 16068
+ 17 13
+ 135 17
= 1 16071
spec 9854 1 9855
spec 9034 5 16073
refl 26
law 16075
subst 16072 26 16070 16074 16076
= 16042 113
refl 20
law 16079
subst 16078 8 13 9343 16080
subst 16043 16070 26 16077 16081
subst 16045 20 26 16082 16062
gen 16083
gen 16084
gen 16085
mp 30 16069 16086
intro 16087
+ 18 193
+ 17 14549
= 16089 16090
imp 21 16091
all 16092
+ 8 0
+ 5 11750
= 16094 16095
ind 21
+ 18 0
= 16098 1
= 1 11718
refl 11750
law 16101
subst 16100 11750 1 11754 16102
refl 8
law 16104
subst 2305 1 11750 16103 16105
add0 8
law 16107
subst 16099 8 16095 16106 16108
mp 16096 16097 16109
+ 1573 6
= 16111 1
s 19
s 16044
= 16114 1
s 20
s 16042
= 16117 1
+ 17 9
+ 112 14566
= 16120 113
refl 16119
law 16122
subst 16121 9 14549 14574 16123
= 1 16120
addS 17 8
law 16126
subst 16125 16119 16116 16127 16123
subst 16118 16119 16090 16124 16128
= 16114 193
refl 16113
law 16131
subst 16130 19 20 1943 16132
subst 16115 16116 16090 16129 16133
addS 18 1
law 16135
subst 16112 16113 16090 16134 16136
intro 16137
gen 16138
mp 16093 16110 16139
gen 16140
gen 16141
mp 24 16088 16142
intro 16143
= 14549 11688
imp 14 16145
all 16146
= 11750 2
ind 14
+ 0 5
= 1 16150
refl 2
law 16152
subst 16151 2 1 15571 16153
subst 15549 1 2 16154 11754
mp 16148 16149 16155
s 13
= 1 11691
spec 11 1 1943
spec 10 5 16159
subst 16158 11688 16157 16160 11766
= 14566 193
refl 9
law 16163
subst 16162 8 13 1943 16164
subst 14567 16157 11688 16161 16165
subst 14812 9 11688 16166 14571
intro 16167
gen 16168
mp 16147 16156 16169
gen 16170
mp 16 16144 16171
intro 16172
+ 6 193
s 14549
= 16174 16175
imp 10 16176
all 16177
+ 193 0
= 16179 11751
ind 10
+ 6 0
= 16182 1
subst 14753 1 11750 16103 14775
add0 193
law 16185
subst 16183 193 11751 16184 16186
mp 16180 16181 16187
+ 168 6
= 16189 1
s 7
s 11694
= 16192 1
s 9
s 14566
= 16195 193
refl 16194
law 16197
subst 16196 9 14549 14574 16198
= 16192 193
refl 16191
law 16201
subst 16200 7 9 1943 16202
subst 16193 16194 16175 16199 16203
addS 6 1
law 16205
subst 16190 16191 16175 16204 16206
intro 16207
gen 16208
mp 16178 16188 16209
gen 16210
mp 12 16173 16211
intro 16212
+ 0 193
= 16214 193
imp 3 16215
all 16216
+ 0 0
= 16218 0
ind 3
add0 0
law 16221
mp 16219 16220 16222
+ 0 6
= 16224 1
s 2
s 16150
= 16227 193
refl 16226
law 16229
subst 16228 2 1 1943 16230
addS 0 1
law 16232
subst 16225 16226 193 16231 16233
intro 16234
gen 16235
mp 16217 16223 16236
mp 4 16213 16237"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 5 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n5) = (n0 + n1))) → ((((∀ n6 : Nat, ((((n0 + n1) + n6) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n5) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n2) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n3) = (n0 + n1))) → ((((∀ n5 : Nat, ((((n0 + n1) + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n1) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n3) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n3) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n3) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n4))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = (n0 + n1))) → (((Nat.succ 0) + n5) = (n0 + n1))) ∧ ((∃ n6 : Nat, (((n0 + n1) + n6) = (Nat.succ 0))) → (n5 = 0))) ∧ (((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n5)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n5) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n5)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n2) = n7))))))))))))) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n0 + n1))) → (((Nat.succ 0) + n3) = (n0 + n1))) ∧ ((∃ n5 : Nat, (((n0 + n1) + n5) = (Nat.succ 0))) → (n3 = 0))) → ((((∃ n5 : Nat, (((Nat.succ n3) + n5) = n1)) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n3)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n3) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n3)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n3) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) → (n2 = n4))))))))) :=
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
