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
+ 4 1
v n5
+ 6 1
+ 5 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n4
+ 14 1
+ 7 15
= 3 16
imp 13 17
+ 8 2
= 19 1
imp 20 10
all 21
imp 22 10
= 2 0
imp 23 24
imp 25 10
imp 18 26
imp 27 10
v n1
s 29
+ 30 2
= 31 7
imp 32 10
all 33
imp 34 10
v n3
= 36 0
imp 35 37
+ 7 2
= 39 29
imp 40 10
all 41
imp 42 10
v n8
+ 44 1
+ 45 36
= 46 14
s 1
+ 48 2
* 1 29
s 50
= 49 51
imp 52 10
all 53
imp 54 10
v n2
* 2 51
+ 57 1
= 56 58
imp 59 10
all 60
imp 61 10
imp 62 10
imp 55 63
imp 64 10
s 56
+ 66 2
v n9
= 67 68
imp 69 10
all 70
imp 71 10
* 66 36
s 73
= 31 74
imp 75 10
all 76
imp 77 10
* 2 74
+ 79 29
= 14 80
imp 81 10
all 82
imp 83 10
imp 84 10
imp 78 85
imp 86 10
* 66 29
s 88
+ 89 2
s 66
* 91 36
s 92
= 90 93
imp 94 10
all 95
imp 96 10
* 2 93
+ 98 88
= 14 99
imp 100 10
all 101
imp 102 10
imp 103 10
imp 97 104
imp 105 10
imp 87 106
imp 72 107
all 108
all 109
s 6
+ 111 2
v n7
s 113
* 114 29
s 115
= 112 116
imp 117 10
all 118
imp 119 10
* 2 116
+ 121 6
= 56 122
imp 123 10
all 124
imp 125 10
imp 126 10
imp 120 127
imp 128 10
imp 129 10
imp 110 130
imp 131 10
imp 132 10
imp 65 133
imp 134 10
imp 135 10
all 136
imp 137 10
imp 138 10
all 139
imp 140 10
v n13
+ 142 1
= 67 143
imp 144 10
all 145
imp 146 10
imp 147 107
all 148
all 149
s 14
+ 151 2
v n11
+ 153 1
s 154
* 155 29
s 156
= 152 157
imp 158 10
all 159
imp 160 10
* 2 157
+ 162 14
= 56 163
imp 164 10
all 165
imp 166 10
imp 167 10
imp 161 168
imp 169 10
imp 170 10
imp 150 171
imp 172 10
imp 173 10
imp 65 174
imp 175 10
imp 176 10
all 177
imp 178 10
imp 179 10
all 180
imp 181 10
= 67 44
imp 183 10
all 184
imp 185 10
imp 186 107
all 187
all 188
s 36
+ 190 2
s 4
* 192 29
s 193
= 191 194
imp 195 10
all 196
imp 197 10
* 2 194
+ 199 36
= 56 200
imp 201 10
all 202
imp 203 10
imp 204 10
imp 198 205
imp 206 10
imp 207 10
imp 189 208
imp 209 10
imp 210 10
imp 65 211
imp 212 10
imp 213 10
all 214
imp 215 10
imp 216 10
all 217
imp 218 10
* 29 2
* 220 113
= 221 56
imp 222 10
imp 219 223
imp 224 10
imp 225 10
imp 182 226
imp 227 10
imp 228 10
imp 141 229
imp 230 10
imp 231 10
imp 47 232
imp 233 10
imp 234 10
all 235
imp 236 10
imp 237 10
all 238
imp 239 10
imp 240 10
all 241
imp 242 10
imp 243 10
all 244
imp 245 10
imp 43 246
imp 247 10
imp 38 248
imp 249 10
imp 250 10
imp 28 251
imp 252 10
imp 253 10
all 254
imp 255 10
+ 4 7
= 3 257
imp 258 10
all 259
imp 260 10
+ 6 15
= 3 262
imp 261 263
+ 257 2
= 265 1
imp 266 10
all 267
imp 268 10
imp 269 24
imp 270 10
imp 264 271
imp 272 10
= 56 0
imp 35 274
* 220 4
= 276 56
imp 277 10
imp 219 278
imp 279 10
imp 280 10
imp 182 281
imp 282 10
imp 283 10
imp 141 284
imp 285 10
imp 286 10
imp 47 287
imp 288 10
imp 289 10
all 290
imp 291 10
imp 292 10
all 293
imp 294 10
imp 295 10
all 296
imp 297 10
imp 298 10
all 299
imp 300 10
imp 43 301
imp 302 10
imp 275 303
imp 304 10
imp 305 10
imp 273 306
imp 307 10
imp 308 10
all 309
imp 310 10
+ 5 6
= 3 312
imp 313 10
all 314
imp 315 10
+ 7 14
= 3 317
imp 316 318
+ 312 2
= 320 1
imp 321 10
all 322
imp 323 10
imp 324 24
imp 325 10
imp 319 326
imp 327 10
= 31 6
imp 329 10
all 330
imp 331 10
= 29 0
imp 332 333
+ 6 2
= 335 29
imp 336 10
all 337
imp 338 10
+ 44 36
= 340 14
= 67 142
imp 342 10
all 343
imp 344 10
imp 345 107
all 346
all 347
s 153
* 349 29
s 350
= 152 351
imp 352 10
all 353
imp 354 10
* 2 351
+ 356 14
= 56 357
imp 358 10
all 359
imp 360 10
imp 361 10
imp 355 362
imp 363 10
imp 364 10
imp 348 365
imp 366 10
imp 367 10
imp 65 368
imp 369 10
imp 370 10
all 371
imp 372 10
imp 373 10
all 374
imp 375 10
* 220 6
= 377 56
imp 378 10
imp 219 379
imp 380 10
imp 381 10
imp 376 382
imp 383 10
imp 384 10
imp 141 385
imp 386 10
imp 387 10
imp 341 388
imp 389 10
imp 390 10
all 391
imp 392 10
imp 393 10
all 394
imp 395 10
imp 396 10
all 397
imp 398 10
imp 399 10
all 400
imp 401 10
imp 339 402
imp 403 10
imp 334 404
imp 405 10
imp 406 10
imp 328 407
imp 408 10
imp 409 10
all 410
imp 411 10
+ 29 2
= 56 413
imp 412 414
imp 311 415
imp 256 416
all 417
all 418
all 419
all 420
all 421"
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
imp 1251 1176
imp 1146 1434
imp 1249 1435
imp 1214 1436
imp 1178 1437
all 1438
all 1439
all 1440
all 1441
all 1442
all 1443
all 1444
+ 380 17
= 1446 127
= 1046 127
imp 1448 89
all 1449
imp 1450 89
imp 1451 1306
= 128 446
imp 1453 89
all 1454
imp 1455 89
+ 597 112
= 1457 765
= 169 1047
imp 1459 89
all 1460
imp 1461 89
imp 1462 297
all 1463
all 1464
s 1179
* 1466 5
s 1467
= 1046 1468
imp 1469 89
all 1470
imp 1471 89
* 1 1468
+ 1473 446
= 17 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
imp 1472 1479
imp 1480 89
imp 1481 89
imp 1465 1482
imp 1483 89
imp 1484 89
imp 258 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
= 637 1323
imp 1494 89
all 1495
imp 1496 89
+ 1328 127
= 17 1498
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
imp 1497 1503
imp 1504 89
imp 1505 89
imp 1320 1506
imp 1507 89
imp 1508 89
imp 258 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 1517 1378
imp 1518 89
imp 1519 89
imp 1493 1520
imp 1521 89
imp 1522 89
imp 1458 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1456 1537
imp 1538 89
imp 1452 1539
imp 1540 89
= 1046 636
imp 1542 89
all 1543
imp 1544 89
imp 1545 191
= 637 446
imp 1547 89
all 1548
imp 1549 89
+ 1022 112
= 1551 765
= 169 1085
imp 1553 89
all 1554
imp 1555 89
imp 1556 297
all 1557
all 1558
s 1321
* 1560 5
s 1561
= 637 1562
imp 1563 89
all 1564
imp 1565 89
* 1 1562
+ 1567 127
= 17 1568
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
imp 1566 1573
imp 1574 89
imp 1575 89
imp 1559 1576
imp 1577 89
imp 1578 89
imp 258 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 1587 1272
imp 1588 89
imp 1589 89
imp 1493 1590
imp 1591 89
imp 1592 89
imp 1552 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 1550 1607
imp 1608 89
imp 1546 1609
imp 1610 89
s 638
+ 1612 1
= 1613 636
imp 1614 89
all 1615
imp 1616 89
imp 1617 216
= 1551 1222
= 169 1048
imp 1620 89
all 1621
imp 1622 89
imp 1623 297
all 1624
all 1625
s 1466
* 1627 5
s 1628
= 1046 1629
imp 1630 89
all 1631
imp 1632 89
* 1 1629
+ 1634 446
= 17 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1633 1640
imp 1641 89
imp 1642 89
imp 1626 1643
imp 1644 89
imp 1645 89
imp 258 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
+ 446 127
* 59 1655
= 1656 17
imp 1657 89
imp 1146 1658
imp 1659 89
imp 1660 89
imp 1587 1661
imp 1662 89
imp 1663 89
imp 1654 1664
imp 1665 89
imp 1666 89
imp 1619 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 642 1681
imp 1682 89
imp 1618 1683
imp 1684 89
imp 1611 1685
imp 1541 1686
imp 1447 1687
all 1688
all 1689
all 1690
all 1691
all 1692
= 51 0
imp 180 1694
+ 127 112
= 1696 127
= 169 798
imp 1698 89
all 1699
imp 1700 89
imp 1701 297
all 1702
all 1703
* 1022 5
s 1705
= 1046 1706
imp 1707 89
all 1708
imp 1709 89
* 1 1706
+ 1711 446
= 17 1712
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
imp 1710 1717
imp 1718 89
imp 1719 89
imp 1704 1720
imp 1721 89
imp 1722 89
imp 258 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
= 637 1706
imp 1732 89
all 1733
imp 1734 89
+ 1711 127
= 17 1736
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 1735 1741
imp 1742 89
imp 1743 89
imp 1704 1744
imp 1745 89
imp 1746 89
imp 258 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
* 59 51
= 1756 17
imp 1757 89
imp 1146 1758
imp 1759 89
imp 1760 89
imp 1755 1761
imp 1762 89
imp 1763 89
imp 1731 1764
imp 1765 89
imp 1766 89
imp 1697 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 92 1781
imp 1782 89
imp 1695 1783
imp 1784 89
all 1785
= 0 0
imp 186 1787
= 1696 446
= 1046 1224
imp 1790 89
all 1791
imp 1792 89
+ 1229 446
= 17 1794
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
imp 1793 1799
imp 1800 89
imp 1801 89
imp 1221 1802
imp 1803 89
imp 1804 89
imp 258 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
* 59 0
= 1814 17
imp 1815 89
imp 1146 1816
imp 1817 89
imp 1818 89
imp 1755 1819
imp 1820 89
imp 1821 89
imp 1813 1822
imp 1823 89
imp 1824 89
imp 1789 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 204 1839
imp 1840 89
imp 1788 1841
imp 1842 89
imp 186 1843
all 1844
all 1845
= 637 380
imp 1847 89
all 1848
imp 1849 89
imp 1850 191
= 740 127
imp 1852 89
all 1853
imp 1854 89
+ 848 112
= 1856 597
= 169 1466
imp 1858 89
all 1859
imp 1860 89
imp 1861 297
all 1862
all 1863
s 1187
* 1865 5
s 1866
= 637 1867
imp 1868 89
all 1869
imp 1870 89
* 1 1867
+ 1872 127
= 17 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 1871 1878
imp 1879 89
imp 1880 89
imp 1864 1881
imp 1882 89
imp 1883 89
imp 258 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1892 1272
imp 1893 89
imp 1894 89
imp 1348 1895
imp 1896 89
imp 1897 89
imp 1857 1898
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
imp 1855 1912
imp 1913 89
imp 1851 1914
imp 1915 89
+ 859 1
= 1917 380
imp 1918 89
all 1919
imp 1920 89
imp 1921 216
= 740 636
imp 1923 89
all 1924
imp 1925 89
= 1856 1022
= 1046 1562
imp 1928 89
all 1929
imp 1930 89
+ 1567 446
= 17 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1931 1937
imp 1938 89
imp 1939 89
imp 1559 1940
imp 1941 89
imp 1942 89
imp 258 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1892 1661
imp 1952 89
imp 1953 89
imp 1951 1954
imp 1955 89
imp 1956 89
imp 1927 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1926 1971
imp 1972 89
imp 1922 1973
imp 1974 89
imp 1916 1975
imp 1402 1976
all 1977
all 1978
all 1979
all 1980
= 17 0
imp 1617 1982
* 59 590
= 1984 17
imp 1985 89
imp 1146 1986
imp 1987 89
imp 1988 89
imp 1587 1989
imp 1990 89
imp 1991 89
imp 1654 1992
imp 1993 89
imp 1994 89
imp 1619 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 642 2009
imp 2010 89
imp 1983 2011
imp 2012 89
= 17 8
imp 1611 2014
imp 1541 2015
imp 2013 2016
all 2017
all 2018
all 2019
all 2020
all 2021
+ 446 51
s 2023
+ 2024 1
+ 127 51
= 2025 2026
imp 2027 89
all 2028
imp 2029 89
imp 2030 1982
+ 2026 1
= 2032 2023
imp 2033 89
all 2034
imp 2035 89
+ 597 51
+ 2037 112
+ 765 51
= 2038 2039
+ 1047 51
= 169 2041
imp 2042 89
all 2043
imp 2044 89
imp 2045 297
all 2046
all 2047
+ 1179 51
s 2049
* 2050 5
s 2051
= 1046 2052
imp 2053 89
all 2054
imp 2055 89
* 1 2052
+ 2057 446
= 17 2058
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
imp 2056 2063
imp 2064 89
imp 2065 89
imp 2048 2066
imp 2067 89
imp 2068 89
imp 258 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
+ 1084 51
= 169 2078
imp 2079 89
all 2080
imp 2081 89
imp 2082 297
all 2083
all 2084
+ 1036 51
s 2086
* 2087 5
s 2088
= 637 2089
imp 2090 89
all 2091
imp 2092 89
* 1 2089
+ 2094 127
= 17 2095
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
imp 2093 2100
imp 2101 89
imp 2102 89
imp 2085 2103
imp 2104 89
imp 2105 89
imp 258 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 1989
imp 2115 89
imp 2116 89
imp 2077 2117
imp 2118 89
imp 2119 89
imp 2040 2120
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
imp 2131 89
all 2132
imp 2133 89
imp 2036 2134
imp 2135 89
imp 2031 2136
imp 2137 89
= 1046 2026
imp 2139 89
all 2140
imp 2141 89
imp 2142 191
= 2032 446
imp 2144 89
all 2145
imp 2146 89
= 2038 765
imp 2114 1272
imp 2149 89
imp 2150 89
imp 1493 2151
imp 2152 89
imp 2153 89
imp 2148 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2147 2168
imp 2169 89
imp 2143 2170
imp 2171 89
imp 2172 2014
imp 1541 2173
imp 2138 2174
all 2175
all 2176
all 2177
all 2178
all 2179
= 18 112
imp 1311 2181
imp 132 1306
imp 2183 89
imp 2182 2184
imp 2185 89
imp 1311 454
imp 132 191
imp 2188 89
imp 2187 2189
imp 2190 89
imp 2191 104
imp 2186 2192
all 2193
all 2194
all 2195
all 2196
= 313 1655
imp 2198 89
all 2199
imp 2200 89
= 313 1696
imp 2201 2202
+ 1655 1
= 2204 51
imp 2205 89
all 2206
imp 2207 89
imp 2208 191
imp 2209 89
imp 2203 2210
imp 2211 89
= 7 127
imp 2213 89
all 2214
imp 2215 89
imp 2216 1982
= 1457 127
imp 1517 1989
imp 2219 89
imp 2220 89
imp 1731 2221
imp 2222 89
imp 2223 89
imp 2218 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 710 2238
imp 2239 89
imp 2217 2240
imp 2241 89
imp 2242 89
imp 2212 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2202 89
all 2249
imp 2250 89
+ 112 17
= 313 2252
imp 2251 2253
+ 1696 1
= 2255 51
imp 2256 89
all 2257
imp 2258 89
imp 2259 191
imp 2260 89
imp 2254 2261
imp 2262 89
imp 501 1306
= 1312 127
imp 1731 1381
imp 2266 89
imp 2267 89
imp 2265 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 121 2282
imp 2283 89
imp 2264 2284
imp 2285 89
imp 2263 2286
imp 2248 2287
all 2288
all 2289
all 2290
all 2291
imp 457 201
imp 117 191
imp 2294 89
imp 2293 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
all 2300
all 2301
imp 201 2297
all 2303
all 2304
all 2305
= 112 1
= 1 18
= 25 42
hyp
spec 15 5 2310
spec 2309 1 2311
refl 8
law 2313
subst 2308 8 13 2312 2314
s 1655
+ 2316 1
= 2317 2026
imp 2318 89
all 2319
imp 2320 89
imp 2321 1306
= 2032 1655
imp 2323 89
all 2324
imp 2325 89
+ 765 597
= 2038 2327
+ 1047 1084
= 169 2329
imp 2330 89
all 2331
imp 2332 89
imp 2333 297
all 2334
all 2335
+ 1179 1036
s 2337
* 2338 5
s 2339
= 1046 2340
imp 2341 89
all 2342
imp 2343 89
* 1 2340
+ 2345 446
= 17 2346
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
imp 2344 2351
imp 2352 89
imp 2353 89
imp 2336 2354
imp 2355 89
imp 2356 89
imp 258 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2114 1378
imp 2366 89
imp 2367 89
imp 2365 2368
imp 2369 89
imp 2370 89
imp 2328 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2326 2385
imp 2386 89
imp 2322 2387
imp 2388 89
= 2317 127
imp 2390 89
all 2391
imp 2392 89
imp 2393 191
= 128 1655
imp 2395 89
all 2396
imp 2397 89
= 1457 2327
imp 1517 1272
imp 2400 89
imp 2401 89
imp 2365 2402
imp 2403 89
imp 2404 89
imp 2399 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2398 2419
imp 2420 89
imp 2394 2421
imp 2422 89
+ 1655 51
s 2424
+ 2425 1
= 2426 2026
imp 2427 89
all 2428
imp 2429 89
imp 2430 1982
= 2032 2424
imp 2432 89
all 2433
imp 2434 89
+ 2327 51
= 2038 2436
+ 2329 51
= 169 2438
imp 2439 89
all 2440
imp 2441 89
imp 2442 297
all 2443
all 2444
+ 2337 51
s 2446
* 2447 5
s 2448
= 1046 2449
imp 2450 89
all 2451
imp 2452 89
* 1 2449
+ 2454 446
= 17 2455
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
imp 2453 2460
imp 2461 89
imp 2462 89
imp 2445 2463
imp 2464 89
imp 2465 89
imp 258 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 2117
imp 2475 89
imp 2476 89
imp 2437 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2435 2491
imp 2492 89
imp 2431 2493
imp 2494 89
+ 590 446
+ 2496 51
s 2497
+ 2498 1
= 2499 2023
imp 2500 89
all 2501
imp 2502 89
= 112 0
imp 2503 2504
+ 2023 1
= 2506 2497
imp 2507 89
all 2508
imp 2509 89
+ 2039 112
+ 798 765
+ 2512 51
= 2511 2513
+ 1076 1047
+ 2515 51
= 169 2516
imp 2517 89
all 2518
imp 2519 89
imp 2520 297
all 2521
all 2522
+ 1084 1179
+ 2524 51
s 2525
* 2526 5
s 2527
= 1046 2528
imp 2529 89
all 2530
imp 2531 89
* 1 2528
+ 2533 446
= 17 2534
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
imp 2532 2539
imp 2540 89
imp 2541 89
imp 2523 2542
imp 2543 89
imp 2544 89
imp 258 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
= 637 2052
imp 2554 89
all 2555
imp 2556 89
+ 2057 127
= 17 2558
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
imp 2557 2563
imp 2564 89
imp 2565 89
imp 2048 2566
imp 2567 89
imp 2568 89
imp 258 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
* 59 597
= 2578 17
imp 2579 89
imp 1146 2580
imp 2581 89
imp 2582 89
imp 2577 2583
imp 2584 89
imp 2585 89
imp 2553 2586
imp 2587 89
imp 2588 89
imp 2514 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2510 2603
imp 2604 89
imp 2505 2605
imp 2606 89
s 2496
+ 2608 1
= 2609 446
imp 2610 89
all 2611
imp 2612 89
imp 2613 1306
+ 446 1
= 2615 2496
imp 2616 89
all 2617
imp 2618 89
+ 765 112
= 2620 2512
= 169 2515
imp 2622 89
all 2623
imp 2624 89
imp 2625 297
all 2626
all 2627
s 2524
* 2629 5
s 2630
= 1046 2631
imp 2632 89
all 2633
imp 2634 89
* 1 2631
+ 2636 446
= 17 2637
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 2635 2642
imp 2643 89
imp 2644 89
imp 2628 2645
imp 2646 89
imp 2647 89
imp 258 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
= 637 1468
imp 2657 89
all 2658
imp 2659 89
+ 1473 127
= 17 2661
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
imp 2660 2666
imp 2667 89
imp 2668 89
imp 1465 2669
imp 2670 89
imp 2671 89
imp 258 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 1378
imp 2681 89
imp 2682 89
imp 2656 2683
imp 2684 89
imp 2685 89
imp 2621 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2619 2700
imp 2701 89
imp 2614 2702
imp 2703 89
= 2609 2023
imp 2705 89
all 2706
imp 2707 89
imp 2708 191
= 2506 2496
imp 2710 89
all 2711
imp 2712 89
= 2511 2512
imp 2577 1272
imp 2715 89
imp 2716 89
imp 2656 2717
imp 2718 89
imp 2719 89
imp 2714 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2713 2734
imp 2735 89
imp 2709 2736
imp 2737 89
= 112 8
imp 2738 2739
imp 2704 2740
imp 2607 2741
+ 597 590
+ 2743 51
s 2744
+ 2745 1
+ 590 51
= 2746 2747
imp 2748 89
all 2749
imp 2750 89
imp 2751 1028
+ 2747 1
= 2753 2744
imp 2754 89
all 2755
imp 2756 89
+ 798 51
+ 2758 112
+ 1036 798
+ 2760 51
= 2759 2761
+ 1038 1076
+ 2763 51
= 169 2764
imp 2765 89
all 2766
imp 2767 89
imp 2768 297
all 2769
all 2770
s 2438
* 2772 5
s 2773
= 1046 2774
imp 2775 89
all 2776
imp 2777 89
* 1 2774
+ 2779 446
= 17 2780
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 2778 2785
imp 2786 89
imp 2787 89
imp 2771 2788
imp 2789 89
imp 2790 89
imp 258 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
+ 1076 51
= 169 2800
imp 2801 89
all 2802
imp 2803 89
imp 2804 297
all 2805
all 2806
s 2078
* 2808 5
s 2809
= 637 2810
imp 2811 89
all 2812
imp 2813 89
* 1 2810
+ 2815 127
= 17 2816
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
imp 2814 2821
imp 2822 89
imp 2823 89
imp 2807 2824
imp 2825 89
imp 2826 89
imp 258 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2835 1152
imp 2836 89
imp 2837 89
imp 2799 2838
imp 2839 89
imp 2840 89
imp 2762 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2757 2855
imp 2856 89
imp 2752 2857
imp 2858 89
s 2743
+ 2860 1
= 2861 590
imp 2862 89
all 2863
imp 2864 89
imp 2865 1306
= 1030 2743
imp 2867 89
all 2868
imp 2869 89
= 1035 2760
= 169 2763
imp 2872 89
all 2873
imp 2874 89
imp 2875 297
all 2876
all 2877
s 2329
* 2879 5
s 2880
= 1046 2881
imp 2882 89
all 2883
imp 2884 89
* 1 2881
+ 2886 446
= 17 2887
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
imp 2885 2892
imp 2893 89
imp 2894 89
imp 2878 2895
imp 2896 89
imp 2897 89
imp 258 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 1112 1378
imp 2907 89
imp 2908 89
imp 2906 2909
imp 2910 89
imp 2911 89
imp 2871 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2870 2926
imp 2927 89
imp 2866 2928
imp 2929 89
= 2861 2747
imp 2931 89
all 2932
imp 2933 89
imp 2934 191
= 2753 2743
imp 2936 89
all 2937
imp 2938 89
= 2759 2760
imp 2835 1272
imp 2941 89
imp 2942 89
imp 2906 2943
imp 2944 89
imp 2945 89
imp 2940 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2939 2960
imp 2961 89
imp 2935 2962
imp 2963 89
= 127 8
imp 2964 2965
imp 2930 2966
imp 2859 2967
all 2968
s 2436
+ 2970 1
= 2971 2037
imp 2972 89
all 2973
imp 2974 89
imp 2975 1982
+ 2037 1
= 2977 2436
imp 2978 89
all 2979
imp 2980 89
+ 2086 112
= 2982 2446
v n16
+ 2984 1038
+ 2985 51
= 169 2986
imp 2987 89
all 2988
imp 2989 89
imp 2990 297
all 2991
all 2992
s 2516
* 2994 5
s 2995
= 1046 2996
imp 2997 89
all 2998
imp 2999 89
* 1 2996
+ 3001 446
= 17 3002
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
imp 3000 3007
imp 3008 89
imp 3009 89
imp 2993 3010
imp 3011 89
imp 3012 89
imp 258 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
+ 1038 51
= 169 3022
imp 3023 89
all 3024
imp 3025 89
imp 3026 297
all 3027
all 3028
s 2041
* 3030 5
s 3031
= 637 3032
imp 3033 89
all 3034
imp 3035 89
* 1 3032
+ 3037 127
= 17 3038
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
imp 3036 3043
imp 3044 89
imp 3045 89
imp 3029 3046
imp 3047 89
imp 3048 89
imp 258 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 1989
imp 3058 89
imp 3059 89
imp 3021 3060
imp 3061 89
imp 3062 89
imp 2983 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 2981 3077
imp 3078 89
imp 2976 3079
imp 3080 89
s 2327
+ 3082 1
= 3083 597
imp 3084 89
all 3085
imp 3086 89
imp 3087 1306
+ 597 1
= 3089 2327
imp 3090 89
all 3091
imp 3092 89
+ 1036 112
= 3094 2337
= 169 2985
imp 3096 89
all 3097
imp 3098 89
imp 3099 297
all 3100
all 3101
s 2515
* 3103 5
s 3104
= 1046 3105
imp 3106 89
all 3107
imp 3108 89
* 1 3105
+ 3110 446
= 17 3111
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
imp 3109 3116
imp 3117 89
imp 3118 89
imp 3102 3119
imp 3120 89
imp 3121 89
imp 258 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
= 637 1050
imp 3131 89
all 3132
imp 3133 89
+ 1055 127
= 17 3135
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
imp 3134 3140
imp 3141 89
imp 3142 89
imp 1045 3143
imp 3144 89
imp 3145 89
imp 258 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 1378
imp 3155 89
imp 3156 89
imp 3130 3157
imp 3158 89
imp 3159 89
imp 3095 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3093 3174
imp 3175 89
imp 3088 3176
imp 3177 89
= 3083 2037
imp 3179 89
all 3180
imp 3181 89
imp 3182 191
= 2977 2327
imp 3184 89
all 3185
imp 3186 89
= 2982 2337
imp 3057 1272
imp 3189 89
imp 3190 89
imp 3130 3191
imp 3192 89
imp 3193 89
imp 3188 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 3187 3208
imp 3209 89
imp 3183 3210
imp 3211 89
imp 3212 2014
imp 3178 3213
imp 3081 3214
all 3215
all 3216
s 2513
+ 3218 1
= 3219 2026
imp 3220 89
all 3221
imp 3222 89
imp 3223 1982
= 2032 2513
imp 3225 89
all 3226
imp 3227 89
= 2038 2525
v n17
+ 3230 2984
+ 3231 51
= 169 3232
imp 3233 89
all 3234
imp 3235 89
imp 3236 297
all 3237
all 3238
s 2764
* 3240 5
s 3241
= 1046 3242
imp 3243 89
all 3244
imp 3245 89
* 1 3242
+ 3247 446
= 17 3248
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
imp 3246 3253
imp 3254 89
imp 3255 89
imp 3239 3256
imp 3257 89
imp 3258 89
imp 258 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 2117
imp 3268 89
imp 3269 89
imp 3229 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3228 3284
imp 3285 89
imp 3224 3286
imp 3287 89
s 2512
+ 3289 1
= 3290 127
imp 3291 89
all 3292
imp 3293 89
imp 3294 1306
= 128 2512
imp 3296 89
all 3297
imp 3298 89
= 1457 2524
= 169 3231
imp 3301 89
all 3302
imp 3303 89
imp 3304 297
all 3305
all 3306
s 2763
* 3308 5
s 3309
= 1046 3310
imp 3311 89
all 3312
imp 3313 89
* 1 3310
+ 3315 446
= 17 3316
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
imp 3314 3321
imp 3322 89
imp 3323 89
imp 3307 3324
imp 3325 89
imp 3326 89
imp 258 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 1520
imp 3336 89
imp 3337 89
imp 3300 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 3299 3352
imp 3353 89
imp 3295 3354
imp 3355 89
= 3290 2026
imp 3357 89
all 3358
imp 3359 89
imp 3360 191
= 2032 2512
imp 3362 89
all 3363
imp 3364 89
= 2038 2524
imp 3335 2151
imp 3367 89
imp 3368 89
imp 3366 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 3365 3383
imp 3384 89
imp 3361 3385
imp 3386 89
imp 3387 2014
imp 3356 3388
imp 3288 3389
all 3390
all 3391
all 3392
spec 2179 1696 2310
spec 3393 112 3394
spec 3217 17 3395
spec 2969 1 3396
spec 2742 5 3397
+ 2023 2026
= 313 3399
imp 3400 89
all 3401
imp 3402 89
+ 1696 51
+ 51 3404
+ 112 51
+ 2026 3406
= 3405 3407
imp 3403 3408
+ 3399 1
= 3410 51
imp 3411 89
all 3412
imp 3413 89
= 3404 0
imp 3414 3415
imp 3416 89
imp 3409 3417
imp 3418 89
+ 2747 2023
= 313 3420
imp 3421 89
all 3422
imp 3423 89
imp 3424 3400
+ 3420 1
= 3426 51
imp 3427 89
all 3428
imp 3429 89
imp 3430 191
imp 3431 89
imp 3425 3432
imp 3433 89
= 7 2023
imp 3435 89
all 3436
imp 3437 89
imp 3438 2504
= 2506 5
imp 3440 89
all 3441
imp 3442 89
= 2511 127
imp 1731 2586
imp 3445 89
imp 3446 89
imp 3444 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3443 3461
imp 3462 89
imp 3439 3463
imp 3464 89
imp 3465 89
imp 3434 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
+ 2037 2747
= 313 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 3421
+ 3472 1
= 3478 51
imp 3479 89
all 3480
imp 3481 89
imp 3482 191
imp 3483 89
imp 3477 3484
imp 3485 89
= 7 2747
imp 3487 89
all 3488
imp 3489 89
imp 3490 1028
= 2753 5
imp 3492 89
all 3493
imp 3494 89
= 2759 127
imp 1731 2838
imp 3497 89
imp 3498 89
imp 3496 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3495 3513
imp 3514 89
imp 3491 3515
imp 3516 89
imp 3517 89
imp 3486 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3434 3465
imp 3523 3524
+ 2039 2037
= 313 3526
imp 3527 89
all 3528
imp 3529 89
imp 3530 3473
+ 3526 1
= 3532 51
imp 3533 89
all 3534
imp 3535 89
imp 3536 191
imp 3537 89
imp 3531 3538
imp 3539 89
= 7 2037
imp 3541 89
all 3542
imp 3543 89
imp 3544 1982
= 2977 5
imp 3546 89
all 3547
imp 3548 89
= 2982 127
imp 1731 3060
imp 3551 89
imp 3552 89
imp 3550 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3549 3567
imp 3568 89
imp 3545 3569
imp 3570 89
imp 3571 89
imp 3540 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3490 1306
imp 2835 1378
imp 3579 89
imp 3580 89
imp 1731 3581
imp 3582 89
imp 3583 89
imp 3496 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3495 3598
imp 3599 89
imp 3578 3600
imp 3601 89
imp 3486 3602
imp 3577 3603
all 3604
+ 2758 127
= 313 3606
imp 3607 89
all 3608
imp 3609 89
= 313 2511
imp 3610 3611
+ 3606 1
= 3613 51
imp 3614 89
all 3615
imp 3616 89
imp 3617 191
imp 3618 89
imp 3612 3619
imp 3620 89
imp 3621 2243
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3611 89
all 3627
imp 3628 89
+ 2037 17
= 313 3630
imp 3629 3631
+ 2511 1
= 3633 51
imp 3634 89
all 3635
imp 3636 89
imp 3637 191
imp 3638 89
imp 3632 3639
imp 3640 89
imp 3641 2286
imp 3626 3642
all 3643
all 3644
spec 2291 2026 2310
spec 3645 3406 3646
spec 3605 17 3647
spec 3525 3404 3648
mp 3471 3649 2310
imp 3400 3434
= 8 3420
= 25 3472
imp 3653 89
all 3654
imp 3655 89
imp 3656 3652
= 3478 17
imp 3658 89
all 3659
imp 3660 89
imp 3661 191
imp 3662 89
imp 3657 3663
imp 3664 89
imp 3652 3665
all 3666
spec 2305 3407 2310
spec 3667 51 3668
spec 3651 3404 3669
+ 51 2424
= 3671 1
+ 112 127
+ 51 3673
+ 51 3674
= 1 3399
= 3399 1
+ 51 127
+ 51 112
+ 3678 3679
+ 51 446
+ 3681 3678
= 3682 1
+ 127 3679
+ 51 3684
+ 446 3678
+ 51 3686
= 3687 313
= 3686 1
+ 51 1696
+ 51 1655
= 3691 313
+ 1 446
= 2615 3693
spec 15 127 2310
spec 3694 112 3695
refl 3690
law 3697
subst 3692 1696 3673 3696 3698
+ 446 313
+ 51 2615
= 3700 3701
+ 590 8
+ 5 1030
= 3703 3704
all 3705
spec 34 127 2310
spec 3706 51 3707
spec 3702 112 3708
subst 3689 3690 3674 3699 3709
refl 3685
law 3711
subst 3688 3684 3674 3710 3712
+ 3681 1
= 3714 3701
+ 51 5
+ 3716 1
+ 51 8
= 3717 3718
all 3719
spec 23 51 2310
spec 3720 127 3721
spec 3715 3679 3722
subst 3683 3685 3675 3713 3723
+ 3678 3406
+ 3681 2026
= 3726 3714
+ 1 127
= 128 3728
spec 15 112 2310
spec 3729 51 3730
refl 3725
law 3732
subst 3727 3406 3679 3731 3733
+ 1 2026
= 3399 3735
spec 3694 51 3695
refl 3407
law 3738
subst 3736 2026 3678 3737 3739
subst 3677 3725 3680 3734 3740
subst 3677 3680 3675 3724 3741
subst 3676 3407 3675 3742 3739
= 3671 313
= 2424 1
+ 3673 51
+ 127 446
+ 3747 51
= 3748 1
+ 112 3678
+ 127 313
+ 51 128
= 3751 3752
+ 446 8
+ 5 2615
= 3754 3755
all 3756
spec 34 112 2310
spec 3757 51 3758
spec 3753 127 3759
+ 112 2026
+ 127 2023
= 3762 128
refl 3761
law 3764
subst 3763 2026 3678 3737 3765
+ 3747 1
+ 127 2615
= 3767 3768
+ 553 1
= 3770 3754
all 3771
spec 23 112 2310
spec 3772 127 3773
spec 3769 51 3774
subst 3749 3761 3750 3766 3775
subst 3749 3750 3674 3760 3776
+ 1 51
= 2424 3778
refl 3404
law 3780
subst 3779 1696 3673 3696 3781
subst 3745 3746 3674 3777 3782
refl 3405
law 3784
subst 3744 3404 3674 3783 3785
subst 3672 3675 3407 3743 3786
mp 3408 3670 3787
mp 3419 3650 3788
mp 2495 3398 3789
+ 2023 127
= 313 3791
imp 3792 89
all 3793
imp 3794 89
+ 2026 112
= 3690 3796
imp 3795 3797
+ 3791 1
= 3799 51
imp 3800 89
all 3801
imp 3802 89
= 1696 0
imp 3803 3804
imp 3805 89
imp 3798 3806
imp 3807 89
+ 2747 446
= 313 3809
imp 3810 89
all 3811
imp 3812 89
imp 3813 3792
+ 3809 1
= 3815 51
imp 3816 89
all 3817
imp 3818 89
imp 3819 191
imp 3820 89
imp 3814 3821
imp 3822 89
= 7 446
imp 3824 89
all 3825
imp 3826 89
imp 3827 1306
= 2615 5
imp 3829 89
all 3830
imp 3831 89
= 2620 127
imp 1731 2683
imp 3834 89
imp 3835 89
imp 3833 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3832 3850
imp 3851 89
imp 3828 3852
imp 3853 89
imp 3854 89
imp 3823 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
+ 2037 590
= 313 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 3810
+ 3861 1
= 3867 51
imp 3868 89
all 3869
imp 3870 89
imp 3871 191
imp 3872 89
imp 3866 3873
imp 3874 89
= 7 590
imp 3876 89
all 3877
imp 3878 89
imp 3879 1982
= 1030 5
imp 3881 89
all 3882
imp 3883 89
= 1035 127
imp 1112 1989
imp 3886 89
imp 3887 89
imp 1731 3888
imp 3889 89
imp 3890 89
imp 3885 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 3884 3905
imp 3906 89
imp 3880 3907
imp 3908 89
imp 3909 89
imp 3875 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3823 3854
imp 3915 3916
+ 2039 597
= 313 3918
imp 3919 89
all 3920
imp 3921 89
imp 3922 3862
+ 3918 1
= 3924 51
imp 3925 89
all 3926
imp 3927 89
imp 3928 191
imp 3929 89
imp 3923 3930
imp 3931 89
= 7 597
imp 3933 89
all 3934
imp 3935 89
imp 3936 1982
= 3089 5
imp 3938 89
all 3939
imp 3940 89
= 3094 127
imp 3154 1989
imp 3943 89
imp 3944 89
imp 1731 3945
imp 3946 89
imp 3947 89
imp 3942 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3941 3962
imp 3963 89
imp 3937 3964
imp 3965 89
imp 3966 89
imp 3932 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 3879 1306
imp 1731 2909
imp 3974 89
imp 3975 89
imp 3885 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 3884 3990
imp 3991 89
imp 3973 3992
imp 3993 89
imp 3875 3994
imp 3972 3995
all 3996
spec 3645 112 3646
spec 3997 1 3998
spec 3917 1696 3999
mp 3860 4000 2310
imp 3792 3823
= 8 3809
= 25 3861
imp 4004 89
all 4005
imp 4006 89
imp 4007 4003
= 3867 17
imp 4009 89
all 4010
imp 4011 89
imp 4012 191
imp 4013 89
imp 4008 4014
imp 4015 89
imp 4003 4016
all 4017
spec 2305 3796 2310
spec 4018 51 4019
spec 4002 1696 4020
= 3691 1
= 1 3791
= 3791 1
+ 3678 112
+ 3681 127
= 4026 1
spec 3715 112 3722
subst 4027 3690 3674 3699 4028
= 3791 3728
refl 3796
law 4031
subst 4030 2026 3678 3737 4032
subst 4024 4025 3674 4029 4033
subst 4023 3796 3674 4034 4032
subst 4022 3674 3796 4035 3699
mp 3797 4021 4036
mp 3808 4001 4037
mp 2423 3790 4038
+ 446 2026
= 313 4040
imp 4041 89
all 4042
imp 4043 89
+ 127 3406
= 3690 4045
imp 4044 4046
+ 4040 1
= 4048 51
imp 4049 89
all 4050
imp 4051 89
imp 4052 3804
imp 4053 89
imp 4047 4054
imp 4055 89
+ 590 2023
= 313 4057
imp 4058 89
all 4059
imp 4060 89
imp 4061 4041
+ 4057 1
= 4063 51
imp 4064 89
all 4065
imp 4066 89
imp 4067 191
imp 4068 89
imp 4062 4069
imp 4070 89
imp 3438 1982
imp 2577 1989
imp 4073 89
imp 4074 89
imp 1731 4075
imp 4076 89
imp 4077 89
imp 3444 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 3443 4092
imp 4093 89
imp 4072 4094
imp 4095 89
imp 4096 89
imp 4071 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
+ 597 2747
= 313 4103
imp 4104 89
all 4105
imp 4106 89
imp 4107 4058
+ 4103 1
= 4109 51
imp 4110 89
all 4111
imp 4112 89
imp 4113 191
imp 4114 89
imp 4108 4115
imp 4116 89
imp 3490 2504
imp 2835 2583
imp 4119 89
imp 4120 89
imp 1731 4121
imp 4122 89
imp 4123 89
imp 3496 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 3495 4138
imp 4139 89
imp 4118 4140
imp 4141 89
imp 4142 89
imp 4117 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4071 4096
imp 4148 4149
+ 765 2037
= 313 4151
imp 4152 89
all 4153
imp 4154 89
imp 4155 4104
+ 4151 1
= 4157 51
imp 4158 89
all 4159
imp 4160 89
imp 4161 191
imp 4162 89
imp 4156 4163
imp 4164 89
imp 4165 3572
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4117 3602
imp 4170 4171
all 4172
+ 798 127
= 313 4174
imp 4175 89
all 4176
imp 4177 89
= 313 2620
imp 4178 4179
+ 4174 1
= 4181 51
imp 4182 89
all 4183
imp 4184 89
imp 4185 191
imp 4186 89
imp 4180 4187
imp 4188 89
imp 4189 2243
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4179 89
all 4195
imp 4196 89
+ 597 17
= 313 4198
imp 4197 4199
+ 2620 1
= 4201 51
imp 4202 89
all 4203
imp 4204 89
imp 4205 191
imp 4206 89
imp 4200 4207
imp 4208 89
imp 4209 2286
imp 4194 4210
all 4211
all 4212
spec 2291 127 2310
spec 4213 3406 4214
spec 4173 5 4215
spec 4150 1696 4216
mp 4102 4217 2310
imp 4041 4071
= 8 4057
= 25 4103
imp 4221 89
all 4222
imp 4223 89
imp 4224 4220
= 4109 17
imp 4226 89
all 4227
imp 4228 89
imp 4229 191
imp 4230 89
imp 4225 4231
imp 4232 89
imp 4220 4233
all 4234
spec 2305 4045 2310
spec 4235 51 4236
spec 4219 1696 4237
= 1 4040
= 4040 1
= 4040 2615
refl 4045
law 4242
subst 4241 3406 3679 3731 4243
subst 4240 3684 3674 3710 4244
subst 4239 4045 3674 4245 4243
subst 4022 3674 4045 4246 3699
mp 4046 4238 4247
mp 4056 4218 4248
mp 2389 4039 4249
subst 2307 13 8 2315 4250
intro 4251
intro 4252
intro 4253
gen 4254
gen 4255
gen 4256
gen 4257
gen 4258
intro 4259
imp 2191 89
all 4261
= 25 446
imp 4263 89
all 4264
imp 4265 89
imp 4266 442
= 2615 17
imp 4268 89
all 4269
imp 4270 89
imp 4271 191
imp 4272 89
imp 4267 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
spec 2301 17 2310
spec 4278 5 4279
imp 1456 1308
= 2615 127
imp 4282 89
all 4283
imp 4284 89
imp 4285 191
imp 4286 89
imp 4281 4287
imp 4288 89
= 25 18
= 13 42
= 5 17
imp 4291 4292
spec 46 1 2310
spec 45 5 4294
spec 4293 17 4295
= 135 1
= 1 2252
refl 18
law 4299
subst 4298 18 112 2310 4300
mp 2187 2310 2310
intro 4302
intro 4303
mp 2190 2310 4304
intro 4305
dne 4306
spec 1309 5 2310
mp 2181 4308 2310
intro 4309
mp 1311 4307 4310
subst 4297 112 18 4301 4311
mp 4290 4296 4312
subst 4289 1 5 4313 2310
mp 2186 2310 4314
intro 4315
gen 4316
mp 4262 4280 4317
intro 4318
dne 4319
intro 4320
gen 4321
gen 4322
gen 4323
mp 2306 4260 4324
intro 4325
imp 369 361
spec 206 5 2310
spec 4327 1 4328
mp 200 4329 2310
imp 4262 89
spec 4261 1 2310
intro 2310
mp 2293 2310 4333
mp 117 2310 2310
intro 4335
dne 4336
intro 4337
mp 2294 4334 4338
intro 4339
mp 2297 4332 4340
intro 4341
mp 4331 2310 4342
intro 4343
gen 4344
mp 203 4330 4345
intro 4346
dne 4347
mp 2300 2310 4348
intro 4349
+ 1 0
= 4351 5
imp 204 4352
imp 108 1787
imp 4354 89
imp 4353 4355
imp 4356 89
spec 2298 0 2310
+ 5 0
= 4359 1
spec 214 1 2310
spec 213 5 4361
mp 204 4362 2310
mp 108 4363 2310
add0 1
law 4365
subst 4360 1 5 4364 4366
intro 4367
mp 4353 2310 4368
refl 0
law 4370
intro 4371
mp 4354 4369 4372
intro 4373
mp 4357 4358 4374
intro 4375
mp 2300 2310 4376
intro 4377
mp 200 4350 4378
intro 4379
dne 4380
gen 4381
gen 4382
mp 2302 4326 4383
intro 4384
= 169 127
imp 4386 89
all 4387
imp 4388 89
imp 4389 1982
= 128 17
imp 4391 89
all 4392
imp 4393 89
= 1457 446
imp 1813 2221
imp 4396 89
imp 4397 89
imp 4395 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4394 4412
imp 4413 89
imp 4390 4414
imp 4415 89
imp 3827 2504
imp 2680 2583
imp 4418 89
imp 4419 89
imp 1731 4420
imp 4421 89
imp 4422 89
imp 3833 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
imp 3832 4437
imp 4438 89
imp 4417 4439
imp 4440 89
= 3716 1696
imp 2201 4442
imp 2208 1306
imp 4444 89
imp 4443 4445
imp 4446 89
= 313 2496
imp 4448 89
all 4449
imp 4450 89
= 3716 1655
imp 4451 4452
+ 2496 1
= 4454 51
imp 4455 89
all 4456
imp 4457 89
imp 4458 1306
imp 4459 89
imp 4453 4460
imp 4461 89
imp 4451 2198
imp 4458 191
imp 4464 89
imp 4463 4465
imp 4466 89
imp 4467 104
imp 4462 4468
= 313 2743
imp 4470 89
all 4471
imp 4472 89
= 3716 2496
imp 4473 4474
+ 2743 1
= 4476 51
imp 4477 89
all 4478
imp 4479 89
imp 4480 1306
imp 4481 89
imp 4475 4482
imp 4483 89
imp 4473 4448
imp 4480 191
imp 4486 89
imp 4485 4487
imp 4488 89
imp 4489 104
imp 4484 4490
all 4491
= 113 2327
imp 4493 89
all 4494
imp 4495 89
= 18 2743
imp 4496 4497
+ 2327 1
= 4499 112
imp 4500 89
all 4501
imp 4502 89
imp 4503 1306
imp 4504 89
imp 4498 4505
imp 4506 89
= 25 2743
imp 4496 4508
imp 4503 191
imp 4510 89
imp 4509 4511
imp 4512 89
imp 4513 104
imp 4507 4514
all 4515
all 4516
spec 2196 1696 2310
spec 4517 51 4518
spec 4492 1 4519
spec 4469 5 4520
mp 2212 4521 2310
mp 4447 4522 2310
subst 4441 1 5 4523 2310
intro 4524
mp 2242 2310 2310
intro 4526
intro 4527
mp 2244 2310 4528
intro 4529
dne 4530
mp 2242 4525 4531
intro 4532
mp 2212 2310 2310
intro 4534
intro 4535
mp 2244 2310 4536
intro 4537
dne 4538
mp 2212 4533 4539
intro 4540
mp 2245 4541 2310
mp 4416 2310 4542
intro 4543
gen 4544
mp 2247 2310 4545
intro 4546
dne 4547
intro 4548
intro 4549
gen 4550
gen 4551
gen 4552
gen 4553
mp 2292 4385 4554
intro 4555
imp 132 89
= 18 25
+ 1 112
= 4559 13
= 112 5
imp 4560 4561
all 4562
spec 46 5 2310
spec 4563 1 4564
spec 44 17 4565
= 2252 1
= 1 135
imp 3832 89
= 8 446
imp 4570 89
all 4571
imp 4572 89
imp 4569 4573
spec 206 112 2310
spec 4574 17 4575
mp 4557 4576 2310
mp 1311 4307 4577
refl 25
law 4579
subst 4568 25 112 4578 4580
mp 2182 2310 2310
intro 4582
intro 4583
mp 2185 2310 4584
intro 4585
dne 4586
mp 1311 4587 4577
subst 4567 112 25 4581 4588
mp 4558 4566 4589
mp 104 2310 4590
intro 4591
= 17 1
= 1 5
mp 2188 2310 2310
intro 4595
intro 4596
mp 2190 2310 4597
intro 4598
dne 4599
mp 132 4600 2310
refl 1
law 4602
subst 4594 1 0 4601 4603
mp 2183 2310 2310
intro 4605
intro 4606
mp 2185 2310 4607
intro 4608
dne 4609
mp 132 4610 2310
subst 4593 0 1 4604 4611
mp 104 2310 4612
intro 4613
mp 4557 4592 4614
intro 4615
dne 4616
intro 4617
intro 4618
gen 4619
gen 4620
gen 4621
gen 4622
mp 2197 4556 4623
intro 4624
s 848
+ 4626 1
= 4627 638
imp 4628 89
all 4629
imp 4630 89
imp 4631 2504
= 1046 848
imp 4633 89
all 4634
imp 4635 89
+ 1222 112
= 4637 1187
s 1076
= 169 4639
imp 4640 89
all 4641
imp 4642 89
imp 4643 297
all 4644
all 4645
s 1085
* 4647 5
s 4648
= 1046 4649
imp 4650 89
all 4651
imp 4652 89
* 1 4649
+ 4654 446
= 17 4655
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
imp 4653 4660
imp 4661 89
imp 4662 89
imp 4646 4663
imp 4664 89
imp 4665 89
imp 258 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
= 637 1629
imp 4675 89
all 4676
imp 4677 89
+ 1634 127
= 17 4679
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
imp 4678 4684
imp 4685 89
imp 4686 89
imp 1626 4687
imp 4688 89
imp 4689 89
imp 258 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 2583
imp 4699 89
imp 4700 89
imp 4674 4701
imp 4702 89
imp 4703 89
imp 4638 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4636 4718
imp 4719 89
imp 4632 4720
imp 4721 89
+ 848 1
= 4723 446
imp 4724 89
all 4725
imp 4726 89
imp 4727 1982
= 2615 590
imp 4729 89
all 4730
imp 4731 89
= 2620 798
= 1046 1087
imp 4734 89
all 4735
imp 4736 89
+ 1092 446
= 17 4738
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
imp 4737 4743
imp 4744 89
imp 4745 89
imp 1083 4746
imp 4747 89
imp 4748 89
imp 258 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 2680 1989
imp 4758 89
imp 4759 89
imp 4757 4760
imp 4761 89
imp 4762 89
imp 4733 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4732 4777
imp 4778 89
imp 4728 4779
imp 4780 89
= 4723 638
imp 4782 89
all 4783
imp 4784 89
imp 4785 191
= 1046 590
imp 4787 89
all 4788
imp 4789 89
= 4637 798
imp 4698 1272
imp 4792 89
imp 4793 89
imp 4757 4794
imp 4795 89
imp 4796 89
imp 4791 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4790 4811
imp 4812 89
imp 4786 4813
imp 4814 89
= 112 25
imp 4815 4816
imp 4781 4817
imp 4722 4818
s 1022
+ 4820 1
= 4821 848
imp 4822 89
all 4823
imp 4824 89
imp 4825 1028
= 4723 1022
imp 4827 89
all 4828
imp 4829 89
+ 1187 112
= 4831 1321
s 1038
= 169 4833
imp 4834 89
all 4835
imp 4836 89
imp 4837 297
all 4838
all 4839
s 1048
* 4841 5
s 4842
= 1046 4843
imp 4844 89
all 4845
imp 4846 89
* 1 4843
+ 4848 446
= 17 4849
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
imp 4847 4854
imp 4855 89
imp 4856 89
imp 4840 4857
imp 4858 89
imp 4859 89
imp 258 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
= 637 4649
imp 4869 89
all 4870
imp 4871 89
+ 4654 127
= 17 4873
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 4872 4878
imp 4879 89
imp 4880 89
imp 4646 4881
imp 4882 89
imp 4883 89
imp 258 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 4892 1152
imp 4893 89
imp 4894 89
imp 4868 4895
imp 4896 89
imp 4897 89
imp 4832 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4830 4912
imp 4913 89
imp 4826 4914
imp 4915 89
imp 1027 1306
imp 1075 2909
imp 4918 89
imp 4919 89
imp 1037 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 1034 4934
imp 4935 89
imp 4917 4936
imp 4937 89
= 1023 848
imp 4939 89
all 4940
imp 4941 89
imp 4942 191
= 4723 597
imp 4944 89
all 4945
imp 4946 89
= 4831 1036
imp 4892 1272
imp 4949 89
imp 4950 89
imp 1075 4951
imp 4952 89
imp 4953 89
imp 4948 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
imp 4947 4968
imp 4969 89
imp 4943 4970
imp 4971 89
imp 4972 2965
imp 4938 4973
imp 4916 4974
all 4975
s 1222
+ 4977 1
= 4978 1022
imp 4979 89
all 4980
imp 4981 89
imp 4982 1982
= 1023 1222
imp 4984 89
all 4985
imp 4986 89
+ 1321 112
= 4988 1466
s 2984
= 169 4990
imp 4991 89
all 4992
imp 4993 89
imp 4994 297
all 4995
all 4996
s 4639
* 4998 5
s 4999
= 1046 5000
imp 5001 89
all 5002
imp 5003 89
* 1 5000
+ 5005 446
= 17 5006
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
imp 5004 5011
imp 5012 89
imp 5013 89
imp 4997 5014
imp 5015 89
imp 5016 89
imp 258 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
= 637 4843
imp 5026 89
all 5027
imp 5028 89
+ 4848 127
= 17 5030
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
imp 5029 5035
imp 5036 89
imp 5037 89
imp 4840 5038
imp 5039 89
imp 5040 89
imp 258 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 5049 1989
imp 5050 89
imp 5051 89
imp 5025 5052
imp 5053 89
imp 5054 89
imp 4989 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 4987 5069
imp 5070 89
imp 4983 5071
imp 5072 89
+ 1222 1
= 5074 597
imp 5075 89
all 5076
imp 5077 89
imp 5078 1306
= 3089 765
imp 5080 89
all 5081
imp 5082 89
= 3094 1179
= 169 2984
imp 5085 89
all 5086
imp 5087 89
imp 5088 297
all 5089
all 5090
* 4639 5
s 5092
= 1046 5093
imp 5094 89
all 5095
imp 5096 89
* 1 5093
+ 5098 446
= 17 5099
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 5097 5104
imp 5105 89
imp 5106 89
imp 5091 5107
imp 5108 89
imp 5109 89
imp 258 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 5118 3157
imp 5119 89
imp 5120 89
imp 5084 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 5083 5135
imp 5136 89
imp 5079 5137
imp 5138 89
= 5074 1022
imp 5140 89
all 5141
imp 5142 89
imp 5143 191
= 1023 765
imp 5145 89
all 5146
imp 5147 89
= 4988 1179
imp 5049 1272
imp 5150 89
imp 5151 89
imp 5118 5152
imp 5153 89
imp 5154 89
imp 5149 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 5148 5169
imp 5170 89
imp 5144 5171
imp 5172 89
imp 5173 2014
imp 5139 5174
imp 5073 5175
all 5176
all 5177
+ 1865 1
= 5179 636
imp 5180 89
all 5181
imp 5182 89
imp 5183 1982
= 637 1187
imp 5185 89
all 5186
imp 5187 89
= 1551 1085
s 3230
= 169 5190
imp 5191 89
all 5192
imp 5193 89
imp 5194 297
all 5195
all 5196
s 4833
* 5198 5
s 5199
= 1046 5200
imp 5201 89
all 5202
imp 5203 89
* 1 5200
+ 5205 446
= 17 5206
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
imp 5204 5211
imp 5212 89
imp 5213 89
imp 5197 5214
imp 5215 89
imp 5216 89
imp 258 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5225 1992
imp 5226 89
imp 5227 89
imp 5189 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5188 5242
imp 5243 89
imp 5184 5244
imp 5245 89
+ 1187 1
= 5247 127
imp 5248 89
all 5249
imp 5250 89
imp 5251 1306
= 128 798
imp 5253 89
all 5254
imp 5255 89
= 1457 1084
= 169 3230
imp 5258 89
all 5259
imp 5260 89
imp 5261 297
all 5262
all 5263
* 4833 5
s 5265
= 1046 5266
imp 5267 89
all 5268
imp 5269 89
* 1 5266
+ 5271 446
= 17 5272
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
imp 5270 5277
imp 5278 89
imp 5279 89
imp 5264 5280
imp 5281 89
imp 5282 89
imp 258 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5291 1520
imp 5292 89
imp 5293 89
imp 5257 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5256 5308
imp 5309 89
imp 5252 5310
imp 5311 89
= 5247 636
imp 5313 89
all 5314
imp 5315 89
imp 5316 191
= 637 798
imp 5318 89
all 5319
imp 5320 89
= 1551 1084
imp 5291 1590
imp 5323 89
imp 5324 89
imp 5322 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
imp 5321 5339
imp 5340 89
imp 5317 5341
imp 5342 89
imp 5343 2014
imp 5312 5344
imp 5246 5345
all 5346
all 5347
all 5348
spec 2021 127 2310
spec 5349 112 5350
spec 5178 17 5351
spec 4976 5 5352
spec 4819 1 5353
= 4627 5
imp 5355 89
all 5356
imp 5357 89
imp 5358 2504
= 8 848
imp 5360 89
all 5361
imp 5362 89
= 1696 1187
imp 1755 2583
imp 5365 89
imp 5366 89
imp 4674 5367
imp 5368 89
imp 5369 89
imp 5364 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5363 5384
imp 5385 89
imp 5359 5386
imp 5387 89
= 2026 1
= 1 636
= 636 1
= 1 2026
+ 112 0
s 5393
+ 127 0
s 5395
= 5396 193
add0 112
law 5398
refl 5394
law 5400
subst 5397 5393 112 5399 5401
addS 112 0
law 5403
subst 5389 5394 380 5402 5404
refl 3406
law 5406
subst 5392 3406 380 5405 5407
subst 5391 3406 3679 3731 5408
refl 380
law 5410
subst 5390 380 3679 5409 5411
subst 5389 3679 380 5412 3731
= 2023 1
= 1 638
= 638 1
= 1 2023
+ 446 0
s 5418
= 5419 193
add0 127
law 5421
refl 5396
law 5423
subst 5420 5395 127 5422 5424
addS 127 0
law 5426
subst 5414 5396 636 5425 5427
refl 2026
law 5429
subst 5417 2026 636 5428 5430
subst 5416 2026 3678 3737 5431
refl 636
law 5433
subst 5415 636 3678 5432 5434
subst 5414 3678 636 5435 3737
subst 3465 2026 636 5436 2310
subst 5388 3406 380 5413 5437
mp 2013 5354 5438
mp 1541 5439 2310
= 4723 5
imp 5441 89
all 5442
imp 5443 89
imp 5444 1306
= 8 590
imp 5446 89
all 5447
imp 5448 89
= 1696 798
imp 1755 1378
imp 5451 89
imp 5452 89
imp 4757 5453
imp 5454 89
imp 5455 89
imp 5450 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5449 5470
imp 5471 89
imp 5445 5472
imp 5473 89
subst 5474 3406 380 5413 2310
mp 1611 5440 5475
intro 5476
intro 5477
intro 5478
gen 5479
gen 5480
gen 5481
gen 5482
gen 5483
mp 2180 4625 5484
intro 5485
imp 4631 191
imp 4674 4794
imp 5488 89
imp 5489 89
imp 4638 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 4636 5504
imp 5505 89
imp 5487 5506
imp 5507 89
imp 5508 2307
imp 4722 5509
imp 4825 1306
imp 4892 1378
imp 5512 89
imp 5513 89
imp 4868 5514
imp 5515 89
imp 5516 89
imp 4832 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 4830 5531
imp 5532 89
imp 5511 5533
imp 5534 89
imp 4825 191
imp 4868 4951
imp 5537 89
imp 5538 89
imp 4832 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 4830 5553
imp 5554 89
imp 5536 5555
imp 5556 89
imp 5557 104
imp 5535 5558
all 5559
= 4978 112
imp 5561 89
all 5562
imp 5563 89
imp 5564 1306
= 113 1222
imp 5566 89
all 5567
imp 5568 89
= 1312 1466
imp 5025 1381
imp 5571 89
imp 5572 89
imp 5570 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5569 5587
imp 5588 89
imp 5565 5589
imp 5590 89
imp 5564 191
imp 5025 1406
imp 5593 89
imp 5594 89
imp 5570 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
all 5607
imp 5608 89
imp 5569 5609
imp 5610 89
imp 5592 5611
imp 5612 89
imp 5613 104
imp 5591 5614
all 5615
all 5616
spec 1432 636 2310
spec 5617 380 5618
spec 5560 17 5619
spec 5510 8 5620
mp 2013 5621 2310
= 25 0
imp 4631 5623
+ 590 127
* 59 5625
= 5626 17
imp 5627 89
imp 1146 5628
imp 5629 89
imp 5630 89
imp 4698 5631
imp 5632 89
imp 5633 89
imp 4674 5634
imp 5635 89
imp 5636 89
imp 4638 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 4636 5651
imp 5652 89
imp 5624 5653
imp 5654 89
imp 4815 5655
imp 4781 5656
imp 4825 216
imp 4892 1661
imp 5659 89
imp 5660 89
imp 4868 5661
imp 5662 89
imp 5663 89
imp 4832 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 4830 5678
imp 5679 89
imp 5658 5680
imp 5681 89
imp 4972 5682
imp 4938 5683
all 5684
= 5074 112
imp 5686 89
all 5687
imp 5688 89
imp 5689 1306
= 113 765
imp 5691 89
all 5692
imp 5693 89
= 1312 1179
imp 5118 1381
imp 5696 89
imp 5697 89
imp 5695 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 5694 5712
imp 5713 89
imp 5690 5714
imp 5715 89
= 5074 380
imp 5717 89
all 5718
imp 5719 89
imp 5720 191
= 740 765
imp 5722 89
all 5723
imp 5724 89
= 1856 1179
imp 5118 1895
imp 5727 89
imp 5728 89
imp 5726 5729
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5725 5743
imp 5744 89
imp 5721 5745
imp 5746 89
= 4978 380
imp 5748 89
all 5749
imp 5750 89
imp 5751 216
= 740 1222
imp 5753 89
all 5754
imp 5755 89
= 1856 1466
imp 5025 1954
imp 5758 89
imp 5759 89
imp 5757 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5756 5774
imp 5775 89
imp 5752 5776
imp 5777 89
imp 5747 5778
imp 5716 5779
all 5780
all 5781
spec 1980 127 2310
spec 5782 112 5783
spec 5685 5 5784
spec 5657 1 5785
mp 1541 5786 2310
mp 1611 5787 2310
mp 1685 5622 5788
intro 5789
intro 5790
intro 5791
gen 5792
gen 5793
gen 5794
gen 5795
gen 5796
mp 2022 5486 5797
intro 5798
imp 1305 89
= 112 17
imp 5801 89
= 17 112
imp 5803 89
imp 2307 89
= 637 5
imp 5806 89
all 5807
imp 5808 89
imp 5805 5809
imp 710 5810
spec 210 17 2310
spec 5811 112 5812
= 1046 5
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
imp 5818 4573
spec 240 112 2310
spec 5819 17 5820
mp 5800 5821 2310
mp 1311 5813 5822
= 1 112
refl 17
law 5825
subst 5824 17 112 2310 5826
mp 5801 2310 5827
intro 5828
mp 5804 5823 5829
= 18 0
imp 1617 5831
* 59 2496
= 5833 17
imp 5834 89
imp 1146 5835
imp 5836 89
imp 5837 89
imp 1587 5838
imp 5839 89
imp 5840 89
imp 1654 5841
imp 5842 89
imp 5843 89
imp 1619 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 642 5858
imp 5859 89
imp 5832 5860
imp 5861 89
imp 1545 1306
imp 1587 1378
imp 5864 89
imp 5865 89
imp 1493 5866
imp 5867 89
imp 5868 89
imp 1552 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 1550 5883
imp 5884 89
imp 5863 5885
imp 5886 89
imp 1451 1982
imp 1493 2221
imp 5889 89
imp 5890 89
imp 1458 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 1456 5905
imp 5906 89
imp 5888 5907
imp 5908 89
+ 636 5
= 5910 446
imp 4727 2504
imp 4757 4420
imp 5913 89
imp 5914 89
imp 4733 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 4732 5929
imp 5930 89
imp 5912 5931
imp 5932 89
= 113 0
imp 4631 5934
+ 597 127
* 59 5936
= 5937 17
imp 5938 89
imp 1146 5939
imp 5940 89
imp 5941 89
imp 4698 5942
imp 5943 89
imp 5944 89
imp 4674 5945
imp 5946 89
imp 5947 89
imp 4638 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 4636 5962
imp 5963 89
imp 5935 5964
imp 5965 89
imp 4815 5966
imp 5933 5967
imp 5911 5968
+ 638 17
= 5970 590
imp 5971 5684
all 5972
+ 848 17
= 5974 597
imp 4982 216
imp 5049 1661
imp 5977 89
imp 5978 89
imp 5025 5979
imp 5980 89
imp 5981 89
imp 4989 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 4987 5996
imp 5997 89
imp 5976 5998
imp 5999 89
imp 5173 6000
imp 5139 6001
imp 5975 6002
all 6003
all 6004
= 1446 765
imp 5183 216
imp 5225 1664
imp 6008 89
imp 6009 89
imp 5189 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 5188 6024
imp 6025 89
imp 6007 6026
imp 6027 89
imp 5343 6028
imp 5312 6029
imp 6006 6030
all 6031
all 6032
all 6033
spec 1692 127 2310
spec 6034 112 6035
spec 6005 1 6036
spec 5973 17 6037
spec 5969 5 6038
mp 1852 6039 2310
mp 5909 6040 2310
mp 5887 6041 2310
mp 5862 2310 6042
intro 6043
gen 6044
mp 1854 5830 6045
intro 6046
dne 6047
mp 1975 2310 6048
intro 6049
imp 1617 191
imp 1654 1590
imp 6052 89
imp 6053 89
imp 1619 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
imp 642 6068
imp 6069 89
imp 6051 6070
imp 6071 89
= 13 51
= 1 17
= 740 112
imp 6075 89
all 6076
imp 6077 89
imp 6078 1694
= 113 112
imp 6080 89
all 6081
imp 6082 89
= 1312 590
imp 1372 1761
imp 6085 89
imp 6086 89
imp 1214 6087
imp 6088 89
imp 6089 89
imp 6084 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 6083 6104
imp 6105 89
imp 6079 6106
imp 6107 89
imp 6078 1306
imp 1214 1381
imp 6110 89
imp 6111 89
imp 6084 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 6083 6126
imp 6127 89
imp 6109 6128
imp 6129 89
= 637 127
imp 6131 89
all 6132
imp 6133 89
imp 6134 1982
= 128 127
imp 6136 89
all 6137
imp 6138 89
= 1457 597
imp 1348 2221
imp 6141 89
imp 6142 89
imp 6140 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 6139 6157
imp 6158 89
imp 6135 6159
imp 6160 89
imp 6134 191
imp 1348 2402
imp 6163 89
imp 6164 89
imp 6140 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 6139 6179
imp 6180 89
imp 6162 6181
imp 6182 89
imp 6183 4593
imp 6161 6184
= 1046 446
imp 6186 89
all 6187
imp 6188 89
imp 6189 1306
= 2615 446
imp 6191 89
all 6192
imp 6193 89
= 2620 765
imp 1493 2683
imp 6196 89
imp 6197 89
imp 6195 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
imp 6194 6212
imp 6213 89
imp 6190 6214
imp 6215 89
imp 6189 191
imp 2680 1272
imp 6218 89
imp 6219 89
imp 1493 6220
imp 6221 89
imp 6222 89
imp 6195 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6194 6237
imp 6238 89
imp 6217 6239
imp 6240 89
imp 6241 104
imp 6216 6242
all 6243
= 4723 112
imp 6245 89
all 6246
imp 6247 89
imp 6248 1306
= 113 590
imp 6250 89
all 6251
imp 6252 89
= 1312 798
imp 4757 1381
imp 6255 89
imp 6256 89
imp 6254 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6253 6271
imp 6272 89
imp 6249 6273
imp 6274 89
imp 6248 191
imp 4757 1406
imp 6277 89
imp 6278 89
imp 6254 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
all 6291
imp 6292 89
imp 6253 6293
imp 6294 89
imp 6276 6295
imp 6296 89
imp 6297 104
imp 6275 6298
all 6299
all 6300
spec 1432 17 2310
spec 6301 17 6302
spec 6244 5 6303
spec 6185 51 6304
subst 2242 112 17 2310 2310
mp 6130 6305 6306
spec 1785 17 2310
mp 6108 6307 6308
refl 5
law 6310
subst 6074 5 51 6309 6311
= 313 51
imp 1611 191
imp 1545 6314
= 4723 17
imp 6316 89
all 6317
imp 6318 89
imp 6319 191
= 25 590
imp 6321 89
all 6322
imp 6323 89
= 1177 798
imp 4757 1275
imp 6326 89
imp 6327 89
imp 6325 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6324 6342
imp 6343 89
imp 6320 6344
imp 6345 89
imp 6346 191
imp 6319 6347
all 6348
spec 1300 112 2310
spec 6349 168 6350
spec 6315 1 6351
= 7 636
imp 6353 89
all 6354
imp 6355 89
= 1 127
refl 112
law 6358
subst 6357 112 17 2310 6359
spec 92 168 2310
subst 6356 17 112 6360 6361
mp 1850 6352 6362
mp 1916 6363 2310
subst 4594 1 0 6364 4603
add0 51
law 6366
subst 6313 0 1 6365 6367
subst 6073 51 5 6312 6368
subst 2308 8 51 6369 2314
imp 6356 1694
= 1551 127
imp 1587 1761
imp 6373 89
imp 6374 89
imp 1731 6375
imp 6376 89
imp 6377 89
imp 6372 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 5809 6392
imp 6393 89
imp 6371 6394
imp 6395 89
= 380 193
refl 168
law 6398
subst 6397 17 112 6360 6399
spec 1785 168 2310
subst 6396 168 380 6400 6401
subst 6072 51 8 6370 6402
mp 1975 2310 6403
intro 6404
mp 5802 6050 6405
intro 6406
dne 6407
mp 1975 2310 6408
intro 6409
= 13 0
imp 1451 191
imp 1493 2402
imp 6413 89
imp 6414 89
imp 1458 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 1456 6429
imp 6430 89
imp 6412 6431
imp 6432 89
imp 6433 191
imp 1451 6434
spec 6349 17 6350
spec 6435 5 6436
mp 1305 6437 2310
mp 1402 6438 2310
subst 6074 5 0 6439 6311
= 2 0
= 113 380
imp 6442 89
all 6443
imp 6444 89
imp 710 5817
imp 1451 6446
imp 108 5444
imp 6319 6448
all 6449
spec 125 380 2310
spec 6450 17 6451
spec 6447 168 6452
mp 1305 6453 2310
spec 102 17 2310
mp 6445 6454 6455
mp 1850 6352 6456
mp 1916 6457 2310
subst 4594 1 0 6458 4603
add0 0
law 6460
subst 6441 0 1 6459 6461
subst 6411 0 5 6440 6462
subst 2308 8 0 6463 2314
= 1613 5
imp 6465 89
all 6466
imp 6467 89
imp 6468 1787
= 8 638
imp 6470 89
all 6471
imp 6472 89
= 1696 1222
imp 1654 1822
imp 6475 89
imp 6476 89
imp 6474 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 6473 6491
imp 6492 89
imp 6469 6493
imp 6494 89
imp 6468 6495
spec 1845 380 2310
spec 6496 168 6497
= 1613 6
imp 6499 89
all 6500
imp 6501 89
imp 5817 6502
spec 175 380 2310
spec 6503 17 6504
mp 1305 6505 2310
mp 1921 6498 6506
subst 6072 0 8 6464 6507
mp 1975 2310 6508
intro 6509
mp 5800 6410 6510
intro 6511
dne 6512
intro 6513
intro 6514
gen 6515
gen 6516
gen 6517
gen 6518
mp 1981 5799 6519
intro 6520
mp 1788 2310 4372
= 169 17
imp 6523 89
all 6524
imp 6525 89
spec 181 5 2310
= 740 5
imp 6528 89
all 6529
imp 6530 89
imp 108 6531
imp 1267 6532
= 637 17
imp 6534 89
all 6535
imp 6536 89
imp 108 5809
imp 6537 6538
all 6539
spec 125 6 2310
spec 6540 1 6541
spec 6533 5 6542
mp 186 6543 2310
mp 204 6544 2310
mp 6526 6527 6545
intro 6546
dne 6547
intro 6548
mp 1840 6522 6549
intro 6550
intro 6551
gen 6552
gen 6553
mp 1846 6521 6554
intro 6555
spec 892 1 2310
imp 6526 1694
= 25 17
imp 6559 89
all 6560
imp 6561 89
= 1177 446
imp 1249 1761
imp 6564 89
imp 6565 89
imp 1813 6566
imp 6567 89
imp 6568 89
imp 6563 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6562 6583
imp 6584 89
imp 6558 6585
imp 6586 89
* 52 51
= 6588 1
= 4359 5
+ 17 0
= 6591 17
= 1756 5
imp 6593 6108
imp 917 6594
imp 1016 6595
imp 1016 6596
imp 6592 6597
= 5393 112
= 1046 1121
imp 6600 89
all 6601
imp 6602 89
+ 1126 446
= 17 6604
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
imp 6603 6609
imp 6610 89
imp 6611 89
imp 1119 6612
imp 6613 89
imp 6614 89
imp 258 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
= 637 1121
imp 6624 89
all 6625
imp 6626 89
+ 1126 127
= 17 6628
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
imp 6627 6633
imp 6634 89
imp 6635 89
imp 1119 6636
imp 6637 89
imp 6638 89
imp 258 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
imp 6134 1694
imp 1517 1761
imp 6649 89
imp 6650 89
imp 1348 6651
imp 6652 89
imp 6653 89
imp 6140 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
imp 6139 6668
imp 6669 89
imp 6648 6670
imp 6671 89
imp 1757 6672
imp 917 6673
imp 6647 6674
imp 6623 6675
imp 6599 6676
all 6677
= 5395 127
imp 6189 1694
imp 2680 1761
imp 6681 89
imp 6682 89
imp 1493 6683
imp 6684 89
imp 6685 89
imp 6195 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
imp 6194 6700
imp 6701 89
imp 6680 6702
imp 6703 89
imp 1757 6704
imp 917 6705
imp 1755 6706
imp 1731 6707
imp 6679 6708
all 6709
all 6710
= 4723 590
imp 6712 89
all 6713
imp 6714 89
imp 6715 1694
= 1030 590
imp 6717 89
all 6718
imp 6719 89
= 1035 798
imp 1112 1761
imp 6722 89
imp 6723 89
imp 4757 6724
imp 6725 89
imp 6726 89
imp 6721 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6720 6741
imp 6742 89
imp 6716 6743
imp 6744 89
imp 1757 6745
imp 1146 6746
imp 1249 6747
imp 1813 6748
imp 6563 6749
all 6750
all 6751
all 6752
= 1023 597
imp 6754 89
all 6755
imp 6756 89
imp 6757 1028
= 3089 597
imp 6759 89
all 6760
imp 6761 89
= 3094 1036
imp 3154 1152
imp 6764 89
imp 6765 89
imp 1075 6766
imp 6767 89
imp 6768 89
imp 6763 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
imp 6762 6783
imp 6784 89
imp 6758 6785
imp 6786 89
imp 1251 6787
imp 1146 6788
imp 1372 6789
imp 1214 6790
imp 6084 6791
all 6792
all 6793
all 6794
all 6795
= 1177 597
= 5074 590
imp 6798 89
all 6799
imp 6800 89
imp 6801 1028
= 1030 765
imp 6803 89
all 6804
imp 6805 89
= 1035 1179
imp 5118 1155
imp 6808 89
imp 6809 89
imp 6807 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 6806 6824
imp 6825 89
imp 6802 6826
imp 6827 89
imp 1251 6828
imp 1146 6829
imp 1249 6830
imp 1348 6831
imp 6797 6832
all 6833
all 6834
all 6835
all 6836
all 6837
spec 1444 5 2310
spec 6838 5 6839
spec 6796 51 6840
spec 6753 0 6841
spec 6711 1 6842
spec 6678 1 6843
spec 6598 51 6844
add0 5
law 6846
mp 6590 6845 6847
mp 847 6848 2310
mp 847 6849 2310
mp 312 6850 2310
* 5 51
* 6852 51
= 6853 1
spec 53 1 2310
= 6853 52
refl 6588
law 6857
subst 6856 52 1 6855 6858
subst 6854 52 1 6855 6859
mp 6589 6851 6860
mp 6587 2310 6861
intro 6862
gen 6863
mp 891 6557 6864
intro 6865
dne 6866
gen 6867
mp 1786 6556 6868
intro 6869
= 740 1224
imp 6871 89
all 6872
imp 6873 89
+ 1229 112
= 17 6875
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
imp 6874 6880
imp 6881 89
imp 6882 89
imp 1221 6883
imp 6884 89
imp 6885 89
imp 258 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
all 6895
spec 892 127 2310
imp 4631 5831
imp 4698 5838
imp 6899 89
imp 6900 89
imp 4674 6901
imp 6902 89
imp 6903 89
imp 4638 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 4636 6918
imp 6919 89
imp 6898 6920
imp 6921 89
= 2252 0
imp 4825 6923
* 59 2743
= 6925 17
imp 6926 89
imp 1146 6927
imp 6928 89
imp 6929 89
imp 4892 6930
imp 6931 89
imp 6932 89
imp 4868 6933
imp 6934 89
imp 6935 89
imp 4832 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
all 6948
imp 6949 89
imp 4830 6950
imp 6951 89
imp 6924 6952
imp 6953 89
imp 4982 3804
* 59 2327
= 6956 17
imp 6957 89
imp 1146 6958
imp 6959 89
imp 6960 89
imp 5049 6961
imp 6962 89
imp 6963 89
imp 5025 6964
imp 6965 89
imp 6966 89
imp 4989 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
imp 4987 6981
imp 6982 89
imp 6955 6983
imp 6984 89
* 638 1
* 1120 6986
* 6987 1696
* 1022 17
= 6988 6989
= 169 1321
imp 6991 89
all 6992
imp 6993 89
imp 6994 297
all 6995
all 6996
* 1222 112
s 6998
+ 6999 1
* 4977 5
s 7001
= 7000 7002
imp 7003 89
all 7004
imp 7005 89
* 1 7002
+ 7007 6998
= 17 7008
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
imp 7006 7013
imp 7014 89
imp 7015 89
imp 6997 7016
imp 7017 89
imp 7018 89
imp 258 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
* 1187 127
s 7028
+ 7029 1
= 7030 1867
imp 7031 89
all 7032
imp 7033 89
+ 1872 7028
= 17 7035
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
imp 7034 7040
imp 7041 89
imp 7042 89
imp 1864 7043
imp 7044 89
imp 7045 89
imp 258 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
* 1321 446
s 7055
+ 7056 1
= 7057 1562
imp 7058 89
all 7059
imp 7060 89
+ 1567 7055
= 17 7062
imp 7063 89
all 7064
imp 7065 89
imp 7066 89
imp 7061 7067
imp 7068 89
imp 7069 89
imp 1559 7070
imp 7071 89
imp 7072 89
imp 258 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
+ 848 638
= 7082 1022
+ 1022 848
= 7084 1222
* 1466 590
s 7086
+ 7087 1
= 7088 1629
imp 7089 89
all 7090
imp 7091 89
+ 1634 7086
= 17 7093
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
imp 7092 7098
imp 7099 89
imp 7100 89
imp 1626 7101
imp 7102 89
imp 7103 89
imp 258 7104
imp 7105 89
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
= 740 1867
imp 7113 89
all 7114
imp 7115 89
+ 1872 112
= 17 7117
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
imp 7116 7122
imp 7123 89
imp 7124 89
imp 1864 7125
imp 7126 89
imp 7127 89
imp 258 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
all 7134
imp 7135 89
* 6989 1
* 7137 1655
= 7138 6998
= 5179 1222
imp 7140 89
all 7141
imp 7142 89
= 1655 0
imp 7143 7144
= 5074 1187
imp 7146 89
all 7147
imp 7148 89
+ 1466 112
= 7150 1085
= 637 5000
imp 7152 89
all 7153
imp 7154 89
+ 5005 127
= 17 7156
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 7155 7161
imp 7162 89
imp 7163 89
imp 4997 7164
imp 7165 89
imp 7166 89
imp 258 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
* 59 2512
= 7176 17
imp 7177 89
imp 1146 7178
imp 7179 89
imp 7180 89
imp 7175 7181
imp 7182 89
imp 7183 89
imp 5225 7184
imp 7185 89
imp 7186 89
imp 7151 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
all 7199
imp 7200 89
imp 7149 7201
imp 7202 89
imp 7145 7203
imp 7204 89
imp 7139 7205
imp 7136 7206
imp 7081 7207
imp 7112 7208
imp 7085 7209
+ 1222 1022
= 7211 1187
* 1085 597
s 7213
+ 7214 1
= 7215 4649
imp 7216 89
all 7217
imp 7218 89
+ 4654 7213
= 17 7220
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
imp 7219 7225
imp 7226 89
imp 7227 89
imp 4646 7228
imp 7229 89
imp 7230 89
imp 258 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
= 740 1562
imp 7240 89
all 7241
imp 7242 89
+ 1567 112
= 17 7244
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
imp 7243 7249
imp 7250 89
imp 7251 89
imp 1559 7252
imp 7253 89
imp 7254 89
imp 258 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
all 7261
imp 7262 89
= 5833 7028
+ 1560 1
= 7265 1187
imp 7266 89
all 7267
imp 7268 89
= 2496 0
imp 7269 7270
= 5247 1321
imp 7272 89
all 7273
imp 7274 89
+ 1085 112
= 7276 1048
v n18
s 7278
= 169 7279
imp 7280 89
all 7281
imp 7282 89
imp 7283 297
all 7284
all 7285
s 4990
* 7287 5
s 7288
= 1046 7289
imp 7290 89
all 7291
imp 7292 89
* 1 7289
+ 7294 446
= 17 7295
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
imp 7293 7300
imp 7301 89
imp 7302 89
imp 7286 7303
imp 7304 89
imp 7305 89
imp 258 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
= 637 5200
imp 7315 89
all 7316
imp 7317 89
+ 5205 127
= 17 7319
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
imp 7318 7324
imp 7325 89
imp 7326 89
imp 5197 7327
imp 7328 89
imp 7329 89
imp 258 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
* 59 2760
= 7339 17
imp 7340 89
imp 1146 7341
imp 7342 89
imp 7343 89
imp 7338 7344
imp 7345 89
imp 7346 89
imp 7314 7347
imp 7348 89
imp 7349 89
imp 7277 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 7275 7364
imp 7365 89
imp 7271 7366
imp 7367 89
imp 7264 7368
imp 7263 7369
imp 4698 7370
imp 7239 7371
imp 7212 7372
all 7373
+ 1187 1222
= 7375 1321
= 740 1629
imp 7377 89
all 7378
imp 7379 89
+ 1634 112
= 17 7381
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
imp 7380 7386
imp 7387 89
imp 7388 89
imp 1626 7389
imp 7390 89
imp 7391 89
imp 258 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
+ 1627 1
= 7401 1321
imp 7402 89
all 7403
imp 7404 89
= 2743 0
imp 7405 7406
+ 1321 1
= 7408 1466
imp 7409 89
all 7410
imp 7411 89
+ 1048 112
= 7413 4639
v n19
s 7415
= 169 7416
imp 7417 89
all 7418
imp 7419 89
imp 7420 297
all 7421
all 7422
s 5190
* 7424 5
s 7425
= 1046 7426
imp 7427 89
all 7428
imp 7429 89
* 1 7426
+ 7431 446
= 17 7432
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
imp 7430 7437
imp 7438 89
imp 7439 89
imp 7423 7440
imp 7441 89
imp 7442 89
imp 258 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
= 637 7289
imp 7452 89
all 7453
imp 7454 89
+ 7294 127
= 17 7456
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
imp 7455 7461
imp 7462 89
imp 7463 89
imp 7286 7464
imp 7465 89
imp 7466 89
imp 258 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
all 7473
imp 7474 89
* 59 2337
= 7476 17
imp 7477 89
imp 1146 7478
imp 7479 89
imp 7480 89
imp 7475 7481
imp 7482 89
imp 7483 89
imp 7451 7484
imp 7485 89
imp 7486 89
imp 7414 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
all 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
imp 7412 7501
imp 7502 89
imp 7407 7503
imp 7504 89
imp 6926 7505
imp 7400 7506
imp 4892 7507
imp 4868 7508
imp 7376 7509
all 7510
all 7511
+ 4647 1
= 7513 1466
imp 7514 89
all 7515
imp 7516 89
= 2327 0
imp 7517 7518
+ 1466 1
= 7520 1085
imp 7521 89
all 7522
imp 7523 89
+ 4639 112
= 7525 4833
v n20
s 7527
= 169 7528
imp 7529 89
all 7530
imp 7531 89
imp 7532 297
all 7533
all 7534
s 7279
* 7536 5
s 7537
= 1046 7538
imp 7539 89
all 7540
imp 7541 89
* 1 7538
+ 7543 446
= 17 7544
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
imp 7542 7549
imp 7550 89
imp 7551 89
imp 7535 7552
imp 7553 89
imp 7554 89
imp 258 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
= 637 7426
imp 7564 89
all 7565
imp 7566 89
+ 7431 127
= 17 7568
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
imp 7567 7573
imp 7574 89
imp 7575 89
imp 7423 7576
imp 7577 89
imp 7578 89
imp 258 7579
imp 7580 89
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
all 7585
imp 7586 89
* 59 2524
= 7588 17
imp 7589 89
imp 1146 7590
imp 7591 89
imp 7592 89
imp 7587 7593
imp 7594 89
imp 7595 89
imp 7563 7596
imp 7597 89
imp 7598 89
imp 7526 7599
imp 7600 89
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
imp 7524 7613
imp 7614 89
imp 7519 7615
imp 7616 89
imp 6957 7617
imp 1146 7618
imp 5049 7619
imp 5025 7620
imp 4989 7621
all 7622
all 7623
all 7624
+ 4841 1
= 7626 1085
imp 7627 89
all 7628
imp 7629 89
imp 7630 1028
+ 1085 1
= 7632 1048
imp 7633 89
all 7634
imp 7635 89
+ 4833 112
= 7637 4990
v n21
s 7639
= 169 7640
imp 7641 89
all 7642
imp 7643 89
imp 7644 297
all 7645
all 7646
s 7416
* 7648 5
s 7649
= 1046 7650
imp 7651 89
all 7652
imp 7653 89
* 1 7650
+ 7655 446
= 17 7656
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
imp 7654 7661
imp 7662 89
imp 7663 89
imp 7647 7664
imp 7665 89
imp 7666 89
imp 258 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
= 637 7538
imp 7676 89
all 7677
imp 7678 89
+ 7543 127
= 17 7680
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
imp 7679 7685
imp 7686 89
imp 7687 89
imp 7535 7688
imp 7689 89
imp 7690 89
imp 258 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 7699 1152
imp 7700 89
imp 7701 89
imp 7675 7702
imp 7703 89
imp 7704 89
imp 7638 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 7636 7719
imp 7720 89
imp 7631 7721
imp 7722 89
imp 1251 7723
imp 1146 7724
imp 7175 7725
imp 5225 7726
imp 7151 7727
all 7728
all 7729
all 7730
all 7731
= 1177 1048
+ 4998 1
= 7734 590
imp 7735 89
all 7736
imp 7737 89
imp 7738 1028
= 1030 4639
imp 7740 89
all 7741
imp 7742 89
= 1035 5190
v n22
s 7745
= 169 7746
imp 7747 89
all 7748
imp 7749 89
imp 7750 297
all 7751
all 7752
s 7528
* 7754 5
s 7755
= 1046 7756
imp 7757 89
all 7758
imp 7759 89
* 1 7756
+ 7761 446
= 17 7762
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
imp 7760 7767
imp 7768 89
imp 7769 89
imp 7753 7770
imp 7771 89
imp 7772 89
imp 258 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
all 7779
imp 7780 89
imp 7781 1155
imp 7782 89
imp 7783 89
imp 7744 7784
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
imp 7743 7798
imp 7799 89
imp 7739 7800
imp 7801 89
imp 1251 7802
imp 1146 7803
imp 1249 7804
imp 7314 7805
imp 7733 7806
all 7807
all 7808
all 7809
all 7810
all 7811
spec 1444 1022 2310
spec 7812 848 7813
spec 7732 1696 7814
spec 7625 638 7815
spec 7512 6989 7816
spec 7374 1120 7817
spec 7210 6986 7818
= 7084 1
+ 848 446
s 7821
+ 1022 590
s 7823
= 7824 193
refl 7822
law 7826
subst 7825 7821 597 2310 7827
+ 446 590
+ 51 7829
+ 51 7830
= 1 7824
= 7824 1
+ 7830 51
+ 590 597
+ 51 7835
+ 7836 51
= 7837 1
+ 7829 51
+ 51 7839
+ 7835 51
+ 51 7841
= 7842 313
= 7841 1
+ 51 590
+ 446 7845
+ 590 313
+ 51 1030
= 7847 7848
+ 597 8
+ 5 3089
= 7850 7851
all 7852
spec 34 446 2310
spec 7853 51 7854
spec 7849 590 7855
+ 446 2747
+ 590 2037
= 7858 1030
+ 1 597
= 3089 7860
spec 15 590 2310
spec 7861 51 7862
refl 7857
law 7864
subst 7859 2747 7845 7863 7865
+ 7835 1
+ 590 3089
= 7867 7868
+ 597 5
+ 7870 1
= 7871 7850
all 7872
spec 23 446 2310
spec 7873 590 7874
spec 7869 51 7875
subst 7844 7857 7846 7866 7876
subst 7844 7846 7830 7856 7877
refl 7840
law 7879
subst 7843 7839 7830 7878 7880
+ 7836 1
+ 51 7867
= 7882 7883
spec 3720 7829 3721
spec 7884 51 7885
subst 7838 7840 7831 7881 7886
s 7830
= 1 7837
+ 7830 0
s 7890
+ 7836 0
s 7892
= 7893 193
add0 7830
law 7895
refl 7891
law 7897
subst 7894 7890 7830 7896 7898
addS 7830 0
law 7900
subst 7838 7891 7888 7899 7901
refl 7834
law 7903
subst 7889 7834 7888 7902 7904
= 7823 1
+ 7845 446
+ 51 597
+ 7908 590
= 7909 1
+ 51 2496
+ 51 2743
= 7912 313
spec 7861 446 7862
refl 7911
law 7915
subst 7913 2496 7829 7914 7916
+ 7908 1
+ 51 3089
= 7918 7919
spec 3720 590 3721
spec 7920 446 7921
subst 7910 7911 7830 7917 7922
+ 1 590
= 7823 7924
= 1022 1
= 1 2037
= 2037 1
+ 590 0
s 7929
+ 597 0
s 7931
= 7932 193
add0 590
law 7934
refl 7930
law 7936
subst 7933 7929 590 7935 7937
addS 590 0
law 7939
subst 7928 7930 848 7938 7940
refl 2747
law 7942
subst 7927 2747 848 7941 7943
subst 7926 2747 7845 7863 7944
refl 7821
law 7946
subst 7925 848 7845 7945 7947
subst 7906 7907 7830 7923 7948
subst 7825 7821 7830 7949 7827
subst 7833 7888 7834 7905 7950
subst 7833 7834 7831 7887 7951
subst 7832 7822 7831 7952 7827
+ 7845 3681
+ 7908 7845
= 7955 1
+ 590 3681
+ 51 7957
+ 597 7845
+ 51 7959
= 7960 313
= 7959 1
+ 597 313
= 7963 7919
+ 765 8
+ 765 1
+ 5 7966
= 7965 7967
all 7968
spec 34 590 2310
spec 7969 51 7970
spec 7964 446 7971
subst 7962 7911 7830 7917 7972
refl 7958
law 7974
subst 7961 7957 7830 7973 7975
spec 7920 3681 7921
subst 7956 7958 7831 7976 7977
+ 7845 638
+ 7908 848
= 7980 7918
= 848 1
= 1030 7924
spec 15 446 2310
spec 7983 51 7984
= 1 2747
= 2747 1
= 7930 193
add0 446
law 7989
refl 5419
law 7991
subst 7988 5418 446 7990 7992
addS 446 0
law 7994
subst 7987 5419 638 7993 7995
refl 2023
law 7997
subst 7986 2023 638 7996 7998
subst 7982 2023 3681 7985 7999
refl 7979
law 8001
subst 7981 638 3681 8000 8002
+ 1 848
= 7084 8004
refl 7082
law 8006
subst 8005 848 7845 7945 8007
subst 7820 7979 7954 8003 8008
subst 7820 7954 7831 7978 8009
subst 7820 7831 7822 7953 8010
subst 7820 7822 1022 7828 8011
mp 7083 7819 8012
= 740 1468
imp 8014 89
all 8015
imp 8016 89
+ 1473 112
= 17 8018
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
imp 8017 8023
imp 8024 89
imp 8025 89
imp 1465 8026
imp 8027 89
imp 8028 89
imp 258 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
* 1466 112
s 8038
+ 8039 1
= 8040 1629
imp 8041 89
all 8042
imp 8043 89
+ 1634 8038
= 17 8045
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
imp 8044 8050
imp 8051 89
imp 8052 89
imp 1626 8053
imp 8054 89
imp 8055 89
imp 258 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 8037 8064
spec 888 597 2310
spec 8065 17 8066
mp 1348 8067 2310
mp 7081 8013 8068
= 740 1323
imp 8070 89
all 8071
imp 8072 89
+ 1328 112
= 17 8074
imp 8075 89
all 8076
imp 8077 89
imp 8078 89
imp 8073 8079
imp 8080 89
imp 8081 89
imp 1320 8082
imp 8083 89
imp 8084 89
imp 258 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
all 8091
imp 8092 89
* 1321 112
s 8094
+ 8095 1
= 8096 1562
imp 8097 89
all 8098
imp 8099 89
+ 1567 8094
= 17 8101
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
imp 8100 8106
imp 8107 89
imp 8108 89
imp 1559 8109
imp 8110 89
imp 8111 89
imp 258 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 8093 8120
spec 888 590 2310
spec 8121 5 8122
mp 1372 8123 2310
mp 7054 8069 8124
= 740 1189
imp 8126 89
all 8127
imp 8128 89
+ 1194 112
= 17 8130
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
imp 8129 8135
imp 8136 89
imp 8137 89
imp 1186 8138
imp 8139 89
imp 8140 89
imp 258 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
* 1187 112
s 8150
+ 8151 1
= 8152 1867
imp 8153 89
all 8154
imp 8155 89
+ 1872 8150
= 17 8157
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
imp 8156 8162
imp 8163 89
imp 8164 89
imp 1864 8165
imp 8166 89
imp 8167 89
imp 258 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
imp 8149 8176
spec 888 446 2310
spec 8177 1 8178
mp 6894 8179 2310
mp 7027 8125 8180
* 6989 1120
* 8182 1655
= 8183 1
* 5 6986
* 8185 127
* 848 8186
* 1120 1
* 8188 112
* 638 8189
+ 8187 8190
* 17 1120
* 8192 446
* 1022 8193
* 6989 5
* 8195 127
* 848 8196
+ 8194 8197
= 8198 1
* 848 17
* 638 17
+ 8200 8201
* 1022 112
* 848 112
+ 8203 8204
* 193 112
= 8205 8206
= 1 765
= 1 7823
subst 8209 7821 597 2310 7947
refl 597
law 8211
subst 8208 597 7821 8210 8212
= 8205 1
* 17 446
* 17 590
+ 8215 8216
+ 17 8217
+ 17 8218
* 7822 17
* 7824 112
= 1 8221
= 8221 1
* 7831 17
+ 51 7836
* 8225 112
= 8226 1
* 51 17
* 7830 17
+ 8228 8229
* 51 112
* 7836 112
+ 8231 8232
= 8233 1
+ 17 8229
+ 112 8232
= 8236 113
= 8232 1
* 7829 17
+ 8228 8239
* 7835 112
+ 8231 8241
= 8242 1
+ 17 8239
+ 112 8241
= 8245 113
= 8241 1
* 446 17
* 590 17
+ 8248 8249
* 590 112
* 597 112
+ 8251 8252
= 8253 1
+ 8215 8249
* 112 590
+ 8256 8252
+ 8256 1
= 8257 8258
* 597 1
* 1 597
= 8260 8261
spec 66 590 2310
spec 8262 17 8263
refl 8255
law 8265
subst 8259 8249 8216 8264 8266
+ 1 8252
= 8253 8268
* 590 1
* 1 590
= 8270 8271
spec 66 446 2310
spec 8272 17 8273
refl 8250
law 8275
subst 8269 8248 8215 8274 8276
subst 8254 8255 8217 8267 8277
* 7835 1
+ 8270 8260
= 8279 8280
* 7870 1
+ 8260 59
= 8282 8283
all 8284
spec 80 446 2310
spec 8285 590 8286
spec 8281 17 8287
subst 8247 8250 8217 8278 8288
refl 8244
law 8290
subst 8246 8239 8217 8289 8291
+ 1 8241
= 8242 8293
spec 56 17 2310
refl 8240
law 8296
subst 8294 8228 17 8295 8297
subst 8243 8244 8218 8292 8298
* 7836 1
+ 55 8279
= 8300 8301
* 3716 1
+ 55 59
= 8303 8304
all 8305
spec 80 51 2310
spec 8306 7829 8307
spec 8302 17 8308
subst 8238 8240 8218 8299 8309
refl 8235
law 8311
subst 8237 8229 8218 8310 8312
+ 1 8232
= 8233 8314
refl 8230
law 8316
subst 8315 8228 17 8295 8317
subst 8234 8235 8219 8313 8318
* 8225 1
+ 55 8300
= 8320 8321
spec 8306 7830 8307
spec 8322 17 8323
subst 8227 8230 8219 8319 8324
* 1 112
= 8221 8326
refl 8220
law 8328
subst 8327 7822 7831 7952 8329
subst 8223 8224 8219 8325 8330
subst 8222 8220 8219 8331 8329
+ 17 8216
+ 17 8215
+ 8333 8334
* 112 597
+ 112 8336
+ 112 8256
+ 8337 8338
= 8339 1
+ 8216 8334
+ 17 8341
+ 8336 8338
+ 112 8343
= 8344 113
= 8343 1
+ 8216 8215
+ 17 8347
+ 8336 8256
+ 112 8349
= 8350 113
+ 8336 1
+ 1 8336
= 8352 8353
spec 15 8216 2310
spec 8354 8215 8355
refl 8348
law 8357
subst 8351 8347 8217 8356 8358
+ 8336 113
+ 112 8352
= 8360 8361
* 127 765
+ 8363 8
+ 8363 1
+ 5 8365
= 8364 8366
all 8367
spec 34 8216 2310
spec 8368 17 8369
spec 8362 8215 8370
subst 8346 8348 8218 8359 8371
refl 8342
law 8373
subst 8345 8341 8218 8372 8374
+ 8337 1
= 8376 8361
+ 127 5
+ 8378 1
+ 127 8
= 8379 8380
all 8381
spec 23 17 2310
spec 8382 8216 8383
spec 8377 8334 8384
subst 8340 8342 8219 8375 8385
+ 8333 8201
+ 8337 8204
= 8388 8376
= 8204 1
* 3681 17
* 7845 112
= 8392 1
+ 8228 8248
+ 8231 8251
= 8395 1
+ 17 8248
+ 112 8251
= 8398 113
refl 8397
law 8400
subst 8399 8248 8215 8274 8401
+ 1 8251
= 8395 8403
refl 8394
law 8405
subst 8404 8228 17 8295 8406
subst 8396 8397 8334 8402 8407
* 7845 1
+ 55 8270
= 8409 8410
spec 8306 446 8307
spec 8411 17 8412
subst 8393 8394 8334 8408 8413
= 8204 8326
refl 8201
law 8416
subst 8415 638 3681 8000 8417
subst 8390 8391 8334 8414 8418
refl 8387
law 8420
subst 8389 8201 8334 8419 8421
+ 1 8204
= 8205 8423
= 8203 1
* 7845 17
* 7908 112
= 8427 1
+ 8228 8249
+ 8231 8252
= 8430 1
+ 17 8249
+ 112 8252
= 8433 113
refl 8432
law 8435
subst 8434 8249 8216 8264 8436
= 8430 8268
refl 8429
law 8439
subst 8438 8228 17 8295 8440
subst 8431 8432 8333 8437 8441
* 7908 1
+ 55 8260
= 8443 8444
spec 8306 590 8307
spec 8445 17 8446
subst 8428 8429 8333 8442 8447
= 8203 8326
refl 8200
law 8450
subst 8449 848 7845 7945 8451
subst 8425 8426 8333 8448 8452
refl 8202
law 8454
subst 8424 8200 8333 8453 8455
subst 8214 8387 8335 8422 8456
subst 8214 8335 8219 8386 8457
subst 8214 8219 8220 8332 8458
subst 8207 7821 597 8213 8459
* 1022 1
+ 8461 8197
= 8462 8205
= 1 8193
+ 590 638
= 8465 597
imp 5078 1028
imp 5118 6766
imp 8468 89
imp 8469 89
imp 5084 8470
imp 8471 89
imp 8472 89
all 8473
imp 8474 89
imp 8475 89
all 8476
imp 8477 89
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
all 8482
imp 8483 89
imp 5083 8484
imp 8485 89
imp 8467 8486
imp 8487 89
= 5247 765
imp 8489 89
all 8490
imp 8491 89
= 446 0
imp 8492 8493
= 7966 798
imp 8495 89
all 8496
imp 8497 89
+ 1179 112
= 8499 1084
= 637 5093
imp 8501 89
all 8502
imp 8503 89
+ 5098 127
= 17 8505
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
imp 8504 8510
imp 8511 89
imp 8512 89
imp 5091 8513
imp 8514 89
imp 8515 89
imp 258 8516
imp 8517 89
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
* 59 798
= 8525 17
imp 8526 89
imp 1146 8527
imp 8528 89
imp 8529 89
imp 8524 8530
imp 8531 89
imp 8532 89
imp 5291 8533
imp 8534 89
imp 8535 89
imp 8500 8536
imp 8537 89
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
imp 8547 89
all 8548
imp 8549 89
imp 8498 8550
imp 8551 89
imp 8494 8552
imp 8553 89
+ 597 848
= 8555 765
= 4723 1468
imp 8557 89
all 8558
imp 8559 89
+ 1473 590
= 17 8561
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
imp 8560 8566
imp 8567 89
imp 8568 89
imp 1465 8569
imp 8570 89
imp 8571 89
imp 258 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
* 70 446
= 8581 112
imp 7136 8582
imp 1348 8583
imp 8580 8584
imp 8556 8585
imp 8554 8586
= 7408 798
imp 8588 89
all 8589
imp 8590 89
= 590 0
imp 8591 8592
+ 798 1
= 8594 1036
imp 8595 89
all 8596
imp 8597 89
+ 1084 112
= 8599 1047
= 169 7278
imp 8601 89
all 8602
imp 8603 89
imp 8604 297
all 8605
all 8606
* 4990 5
s 8608
= 1046 8609
imp 8610 89
all 8611
imp 8612 89
* 1 8609
+ 8614 446
= 17 8615
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
imp 8613 8620
imp 8621 89
imp 8622 89
imp 8607 8623
imp 8624 89
imp 8625 89
imp 258 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
all 8632
imp 8633 89
= 637 5266
imp 8635 89
all 8636
imp 8637 89
+ 5271 127
= 17 8639
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
imp 8638 8644
imp 8645 89
imp 8646 89
imp 5264 8647
imp 8648 89
imp 8649 89
imp 258 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
* 59 1036
= 8659 17
imp 8660 89
imp 1146 8661
imp 8662 89
imp 8663 89
imp 8658 8664
imp 8665 89
imp 8666 89
imp 8634 8667
imp 8668 89
imp 8669 89
imp 8600 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
imp 8675 89
all 8676
imp 8677 89
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
imp 8598 8684
imp 8685 89
imp 8593 8686
imp 8687 89
+ 765 1022
= 8689 798
= 1023 1087
imp 8691 89
all 8692
imp 8693 89
+ 1092 597
= 17 8695
imp 8696 89
all 8697
imp 8698 89
imp 8699 89
imp 8694 8700
imp 8701 89
imp 8702 89
imp 1083 8703
imp 8704 89
imp 8705 89
imp 258 8706
imp 8707 89
imp 8708 89
all 8709
imp 8710 89
imp 8711 89
all 8712
imp 8713 89
= 1984 127
imp 7263 8715
imp 2680 8716
imp 8714 8717
imp 8690 8718
imp 8688 8719
all 8720
= 7520 1036
imp 8722 89
all 8723
imp 8724 89
= 597 0
imp 8725 8726
+ 1036 1
= 8728 1179
imp 8729 89
all 8730
imp 8731 89
+ 1047 112
= 8733 1076
= 169 7415
imp 8735 89
all 8736
imp 8737 89
imp 8738 297
all 8739
all 8740
* 5190 5
s 8742
= 1046 8743
imp 8744 89
all 8745
imp 8746 89
* 1 8743
+ 8748 446
= 17 8749
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
imp 8747 8754
imp 8755 89
imp 8756 89
imp 8741 8757
imp 8758 89
imp 8759 89
imp 258 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
all 8766
imp 8767 89
= 637 8609
imp 8769 89
all 8770
imp 8771 89
+ 8614 127
= 17 8773
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
imp 8772 8778
imp 8779 89
imp 8780 89
imp 8607 8781
imp 8782 89
imp 8783 89
imp 258 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
* 59 1179
= 8793 17
imp 8794 89
imp 1146 8795
imp 8796 89
imp 8797 89
imp 8792 8798
imp 8799 89
imp 8800 89
imp 8768 8801
imp 8802 89
imp 8803 89
imp 8734 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
imp 8732 8818
imp 8819 89
imp 8727 8820
imp 8821 89
+ 798 1222
= 8823 1036
imp 7400 2579
imp 1112 8825
imp 1075 8826
imp 8824 8827
imp 8822 8828
all 8829
all 8830
= 7632 1179
imp 8832 89
all 8833
imp 8834 89
= 765 0
imp 8835 8836
+ 1179 1
= 8838 1084
imp 8839 89
all 8840
imp 8841 89
+ 1076 112
= 8843 1038
= 169 7527
imp 8845 89
all 8846
imp 8847 89
imp 8848 297
all 8849
all 8850
* 7279 5
s 8852
= 1046 8853
imp 8854 89
all 8855
imp 8856 89
* 1 8853
+ 8858 446
= 17 8859
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
imp 8857 8864
imp 8865 89
imp 8866 89
imp 8851 8867
imp 8868 89
imp 8869 89
imp 258 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
imp 8875 89
all 8876
imp 8877 89
= 637 8743
imp 8879 89
all 8880
imp 8881 89
+ 8748 127
= 17 8883
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
imp 8882 8888
imp 8889 89
imp 8890 89
imp 8741 8891
imp 8892 89
imp 8893 89
imp 258 8894
imp 8895 89
imp 8896 89
all 8897
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
* 59 1084
= 8903 17
imp 8904 89
imp 1146 8905
imp 8906 89
imp 8907 89
imp 8902 8908
imp 8909 89
imp 8910 89
imp 8878 8911
imp 8912 89
imp 8913 89
imp 8844 8914
imp 8915 89
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 8842 8928
imp 8929 89
imp 8837 8930
imp 8931 89
imp 1146 1148
imp 3154 8933
imp 5118 8934
imp 5084 8935
imp 8932 8936
all 8937
all 8938
all 8939
+ 1048 1
= 8941 1084
imp 8942 89
all 8943
imp 8944 89
imp 8945 1028
+ 1084 1
= 8947 1047
imp 8948 89
all 8949
imp 8950 89
+ 1038 112
= 8952 2984
= 169 7639
imp 8954 89
all 8955
imp 8956 89
imp 8957 297
all 8958
all 8959
* 7416 5
s 8961
= 1046 8962
imp 8963 89
all 8964
imp 8965 89
* 1 8962
+ 8967 446
= 17 8968
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
imp 8966 8973
imp 8974 89
imp 8975 89
imp 8960 8976
imp 8977 89
imp 8978 89
imp 258 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
all 8985
imp 8986 89
= 637 8853
imp 8988 89
all 8989
imp 8990 89
+ 8858 127
= 17 8992
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
imp 8991 8997
imp 8998 89
imp 8999 89
imp 8851 9000
imp 9001 89
imp 9002 89
imp 258 9003
imp 9004 89
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
imp 9011 1152
imp 9012 89
imp 9013 89
imp 8987 9014
imp 9015 89
imp 9016 89
imp 8953 9017
imp 9018 89
imp 9019 89
all 9020
imp 9021 89
imp 9022 89
all 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
all 9029
imp 9030 89
imp 8951 9031
imp 9032 89
imp 8946 9033
imp 9034 89
imp 8524 1252
imp 5291 9036
imp 8500 9037
imp 9035 9038
all 9039
all 9040
all 9041
all 9042
+ 4639 1
= 9044 590
imp 9045 89
all 9046
imp 9047 89
imp 9048 1028
= 1030 1076
imp 9050 89
all 9051
imp 9052 89
= 1035 3230
= 169 7745
imp 9055 89
all 9056
imp 9057 89
imp 9058 297
all 9059
all 9060
* 7528 5
s 9062
= 1046 9063
imp 9064 89
all 9065
imp 9066 89
* 1 9063
+ 9068 446
= 17 9069
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
imp 9067 9074
imp 9075 89
imp 9076 89
imp 9061 9077
imp 9078 89
imp 9079 89
imp 258 9080
imp 9081 89
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
imp 9088 1155
imp 9089 89
imp 9090 89
imp 9054 9091
imp 9092 89
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
all 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9053 9105
imp 9106 89
imp 9049 9107
imp 9108 89
= 1177 1047
imp 8634 1253
imp 9110 9111
imp 9109 9112
all 9113
all 9114
all 9115
all 9116
all 9117
spec 1262 597 2310
spec 9118 590 9119
spec 9043 127 9120
spec 8940 638 9121
spec 8831 17 9122
spec 8721 5 9123
spec 8587 6986 9124
mp 8488 9125 2310
= 8555 1
subst 8209 7821 7830 7949 7947
= 8555 3089
refl 8465
law 9130
subst 9129 638 3681 8000 9131
subst 9127 7957 7830 7973 9132
subst 9127 7830 7821 9128 9133
subst 9127 7821 597 2310 9134
mp 8466 9126 9135
mp 1348 9136 2310
mp 1372 9137 2310
mp 7027 9138 8180
refl 8186
law 9140
subst 8464 8186 17 9139 9141
* 848 1
+ 8203 9143
= 9144 8205
= 1 8196
= 7821 597
imp 5143 2504
imp 5049 2583
imp 9149 89
imp 9150 89
imp 5118 9151
imp 9152 89
imp 9153 89
imp 5149 9154
imp 9155 89
imp 9156 89
all 9157
imp 9158 89
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
all 9163
imp 9164 89
imp 9165 89
all 9166
imp 9167 89
imp 5148 9168
imp 9169 89
imp 9148 9170
imp 9171 89
= 5247 1222
imp 9173 89
all 9174
imp 9175 89
imp 9176 1028
= 5074 798
imp 9178 89
all 9179
imp 9180 89
= 7150 1084
imp 7175 1152
imp 9183 89
imp 9184 89
imp 5291 9185
imp 9186 89
imp 9187 89
imp 9182 9188
imp 9189 89
imp 9190 89
all 9191
imp 9192 89
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
all 9197
imp 9198 89
imp 9199 89
all 9200
imp 9201 89
imp 9181 9202
imp 9203 89
imp 9177 9204
imp 9205 89
= 7823 765
* 7137 127
= 9208 112
imp 8149 9209
imp 7081 9210
imp 8580 9211
imp 9207 9212
imp 9206 9213
= 7408 1187
imp 9215 89
all 9216
imp 9217 89
imp 9218 8493
= 5247 1036
imp 9220 89
all 9221
imp 9222 89
= 7276 1047
imp 7338 8530
imp 9225 89
imp 9226 89
imp 8634 9227
imp 9228 89
imp 9229 89
imp 9224 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
imp 9238 89
all 9239
imp 9240 89
imp 9241 89
all 9242
imp 9243 89
imp 9223 9244
imp 9245 89
imp 9219 9246
imp 9247 89
+ 1222 597
= 9249 798
= 1373 127
imp 8093 9251
imp 4698 9252
imp 8714 9253
imp 9250 9254
imp 9248 9255
all 9256
= 7520 1321
imp 9258 89
all 9259
imp 9260 89
imp 9261 8592
= 7408 1179
imp 9263 89
all 9264
imp 9265 89
= 7413 1076
imp 7475 8664
imp 9268 89
imp 9269 89
imp 8768 9270
imp 9271 89
imp 9272 89
imp 9267 9273
imp 9274 89
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
imp 9266 9287
imp 9288 89
imp 9262 9289
imp 9290 89
+ 1187 765
= 9292 1036
imp 8037 1985
imp 4892 9294
imp 1075 9295
imp 9293 9296
imp 9291 9297
all 9298
all 9299
= 7632 1466
imp 9301 89
all 9302
imp 9303 89
imp 9304 8726
= 7520 1084
imp 9306 89
all 9307
imp 9308 89
= 7525 1038
imp 7587 8798
imp 9311 89
imp 9312 89
imp 8878 9313
imp 9314 89
imp 9315 89
imp 9310 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
imp 9321 89
all 9322
imp 9323 89
imp 9324 89
all 9325
imp 9326 89
imp 9327 89
all 9328
imp 9329 89
imp 9309 9330
imp 9331 89
imp 9305 9332
imp 9333 89
imp 1146 2579
imp 5049 9335
imp 5118 9336
imp 5149 9337
imp 9334 9338
all 9339
all 9340
all 9341
= 8941 1085
imp 9343 89
all 9344
imp 9345 89
imp 9346 1028
= 7632 1047
imp 9348 89
all 9349
imp 9350 89
= 7637 2984
imp 8987 7702
imp 9353 89
imp 9354 89
imp 9352 9355
imp 9356 89
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
imp 9351 9369
imp 9370 89
imp 9347 9371
imp 9372 89
imp 7175 1252
imp 5291 9374
imp 9182 9375
imp 9373 9376
all 9377
all 9378
all 9379
all 9380
spec 9118 848 9119
spec 9381 112 9382
spec 9342 446 9383
spec 9300 17 9384
spec 9257 1120 9385
spec 9214 1 9386
mp 9172 9387 2310
mp 9147 9388 2310
mp 1348 9389 2310
mp 7054 9390 8124
mp 6894 9391 2310
refl 8189
law 9393
subst 9146 8189 17 9392 9394
subst 9145 17 8189 9395 8455
subst 8463 17 8186 9142 9396
subst 8199 8202 6989 8460 9397
* 5 112
* 1 9399
* 112 446
* 5 9401
* 1 9402
* 446 590
* 112 9404
* 5 9405
* 1 9406
* 5 8256
* 1 9408
* 5 127
* 1 9410
* 127 446
* 5 9412
* 1 9413
* 127 9404
* 5 9415
* 1 9416
* 127 590
* 5 9418
* 1 9419
+ 9417 9420
+ 9414 9421
+ 9411 9422
+ 9409 9423
+ 9407 9424
+ 9403 9425
+ 9400 9426
= 1 8198
+ 9407 9409
+ 9403 9429
+ 9400 9430
+ 9423 9431
* 5 8215
* 17 9404
* 5 9434
* 590 597
* 446 9436
* 17 9437
* 5 9438
* 446 597
* 17 9440
* 5 9441
+ 9439 9442
+ 9435 9443
+ 9433 9444
* 17 127
* 5 9446
* 17 9418
* 5 9448
* 127 9436
* 17 9450
* 5 9451
* 127 597
* 17 9453
* 5 9454
+ 9452 9455
+ 9449 9456
+ 9447 9457
+ 9445 9458
= 9459 1
+ 9409 9422
+ 9407 9461
+ 9403 9462
+ 9400 9463
+ 9411 9464
+ 9455 9444
+ 9452 9466
+ 9449 9467
+ 9447 9468
+ 9433 9469
= 9470 1
+ 9411 9463
+ 9400 9472
+ 9433 9468
+ 9447 9474
+ 9447 1
= 9475 9476
= 9474 1
+ 9411 9462
+ 9403 9479
+ 9433 9467
+ 9449 9481
+ 9449 1
= 9482 9483
= 9481 1
+ 9411 9461
+ 9407 9486
+ 9433 9466
+ 9452 9488
+ 9452 1
= 9489 9490
+ 9455 1
+ 9433 9492
+ 9433 1
+ 9455 9494
= 9493 9495
* 17 8256
+ 9497 8
+ 9497 1
+ 5 9499
= 9498 9500
all 9501
spec 34 9411 2310
spec 9502 9409 9503
spec 9496 9422 9504
refl 9487
law 9506
subst 9491 9486 9424 9505 9507
+ 9433 9490
+ 9452 9494
= 9509 9510
spec 9502 9407 9503
spec 9511 9461 9512
subst 9485 9487 9425 9508 9513
refl 9480
law 9515
subst 9484 9479 9425 9514 9516
+ 9433 9483
+ 9449 9494
= 9518 9519
spec 9502 9403 9503
spec 9520 9462 9521
subst 9478 9480 9426 9517 9522
refl 9473
law 9524
subst 9477 9472 9426 9523 9525
+ 9433 9476
+ 9447 9494
= 9527 9528
spec 9502 9400 9503
spec 9529 9463 9530
subst 9471 9473 9427 9526 9531
+ 9422 9431
+ 9411 9533
+ 9444 9458
+ 9433 9535
= 9536 9494
= 9535 1
+ 9409 9421
+ 9407 9539
+ 9403 9540
+ 9400 9541
+ 9414 9542
+ 9455 9443
+ 9452 9544
+ 9449 9545
+ 9447 9546
+ 9435 9547
= 9548 1
+ 9414 9541
+ 9400 9550
+ 9435 9546
+ 9447 9552
= 9553 9476
= 9552 1
+ 9414 9540
+ 9403 9556
+ 9435 9545
+ 9449 9558
= 9559 9483
= 9558 1
+ 9414 9539
+ 9407 9562
+ 9435 9544
+ 9452 9564
= 9565 9490
+ 9435 9492
+ 9435 1
+ 9455 9568
= 9567 9569
* 112 9436
* 17 9571
+ 9572 8
+ 9572 1
+ 5 9574
= 9573 9575
all 9576
spec 34 9414 2310
spec 9577 9409 9578
spec 9570 9421 9579
refl 9563
law 9581
subst 9566 9562 9461 9580 9582
+ 9435 9490
+ 9452 9568
= 9584 9585
spec 9577 9407 9578
spec 9586 9539 9587
subst 9561 9563 9462 9583 9588
refl 9557
law 9590
subst 9560 9556 9462 9589 9591
+ 9435 9483
+ 9449 9568
= 9593 9594
spec 9577 9403 9578
spec 9595 9540 9596
subst 9555 9557 9463 9592 9597
refl 9551
law 9599
subst 9554 9550 9463 9598 9600
+ 9435 9476
+ 9447 9568
= 9602 9603
spec 9577 9400 9578
spec 9604 9541 9605
subst 9549 9551 9464 9601 9606
+ 9421 9431
+ 9414 9608
+ 9443 9458
+ 9435 9610
= 9611 9568
= 9610 1
+ 9409 9420
+ 9407 9614
+ 9403 9615
+ 9400 9616
+ 9417 9617
+ 9455 9442
+ 9452 9619
+ 9449 9620
+ 9447 9621
+ 9439 9622
= 9623 1
+ 9417 9616
+ 9400 9625
+ 9439 9621
+ 9447 9627
= 9628 9476
= 9627 1
+ 9417 9615
+ 9403 9631
+ 9439 9620
+ 9449 9633
= 9634 9483
= 9633 1
+ 9417 9614
+ 9407 9637
+ 9439 9619
+ 9452 9639
= 9640 9490
+ 9439 9492
+ 9439 1
+ 9455 9643
= 9642 9644
* 597 765
* 590 9646
* 112 9647
* 17 9648
+ 9649 8
+ 9649 1
+ 5 9651
= 9650 9652
all 9653
spec 34 9417 2310
spec 9654 9409 9655
spec 9645 9420 9656
refl 9638
law 9658
subst 9641 9637 9539 9657 9659
+ 9439 9490
+ 9452 9643
= 9661 9662
spec 9654 9407 9655
spec 9663 9614 9664
subst 9636 9638 9540 9660 9665
refl 9632
law 9667
subst 9635 9631 9540 9666 9668
+ 9439 9483
+ 9449 9643
= 9670 9671
spec 9654 9403 9655
spec 9672 9615 9673
subst 9630 9632 9541 9669 9674
refl 9626
law 9676
subst 9629 9625 9541 9675 9677
+ 9439 9476
+ 9447 9643
= 9679 9680
spec 9654 9400 9655
spec 9681 9616 9682
subst 9624 9626 9542 9678 9683
+ 9420 9431
+ 9417 9685
+ 9442 9458
+ 9439 9687
= 9688 9643
= 9687 1
+ 9420 9430
+ 9400 9691
+ 9442 9457
+ 9447 9693
= 9694 9476
= 9693 1
+ 9420 9429
+ 9403 9697
+ 9442 9456
+ 9449 9699
= 9700 9483
= 9699 1
+ 9420 9409
+ 9407 9703
+ 9442 9455
+ 9452 9705
= 9706 9490
+ 9442 1
+ 1 9442
= 9708 9709
spec 15 9420 2310
spec 9710 9409 9711
refl 9704
law 9713
subst 9707 9703 9614 9712 9714
+ 9442 9490
+ 9452 9708
= 9716 9717
* 590 765
* 112 9719
* 17 9720
+ 9721 8
+ 9721 1
+ 5 9723
= 9722 9724
all 9725
spec 34 9420 2310
spec 9726 9407 9727
spec 9718 9409 9728
subst 9702 9704 9615 9715 9729
refl 9698
law 9731
subst 9701 9697 9615 9730 9732
+ 9442 9483
+ 9449 9708
= 9734 9735
spec 9726 9403 9727
spec 9736 9429 9737
subst 9696 9698 9616 9733 9738
refl 9692
law 9740
subst 9695 9691 9616 9739 9741
+ 9442 9476
+ 9447 9708
= 9743 9744
spec 9726 9400 9727
spec 9745 9430 9746
subst 9690 9692 9617 9742 9747
refl 9686
law 9749
subst 9689 9685 9617 9748 9750
+ 9443 1
+ 9439 9708
= 9752 9753
+ 9649 5
+ 9755 1
= 9756 9650
all 9757
spec 23 9417 2310
spec 9758 9420 9759
spec 9754 9431 9760
subst 9613 9686 9618 9751 9761
subst 9613 9618 9542 9684 9762
refl 9609
law 9764
subst 9612 9608 9542 9763 9765
+ 9444 1
+ 9435 9752
= 9767 9768
+ 9572 5
+ 9770 1
= 9771 9573
all 9772
spec 23 9414 2310
spec 9773 9421 9774
spec 9769 9431 9775
subst 9538 9609 9543 9766 9776
subst 9538 9543 9464 9607 9777
refl 9534
law 9779
subst 9537 9533 9464 9778 9780
+ 9445 1
+ 9433 9767
= 9782 9783
+ 9497 5
+ 9785 1
= 9786 9498
all 9787
spec 23 9411 2310
spec 9788 9422 9789
spec 9784 9431 9790
subst 9460 9534 9465 9781 9791
subst 9460 9465 9427 9532 9792
+ 9423 8190
+ 9445 8197
= 9795 9782
= 8197 1
+ 9400 9409
* 3681 9798
+ 9447 9455
* 7845 9800
= 9801 1
+ 9403 9407
+ 9798 9803
+ 9449 9452
+ 9800 9805
= 9806 1
+ 9409 9803
+ 9400 9808
+ 9455 9805
+ 9447 9810
= 9811 9476
= 9810 1
+ 9409 9407
+ 9403 9814
+ 9455 9452
+ 9449 9816
= 9817 9483
+ 1 9455
= 9492 9819
spec 15 9409 2310
spec 9820 9407 9821
refl 9815
law 9823
subst 9818 9814 9429 9822 9824
+ 9455 9483
+ 9449 9492
= 9826 9827
* 446 765
* 112 9829
* 17 9830
+ 9831 8
+ 9831 1
+ 5 9833
= 9832 9834
all 9835
spec 34 9409 2310
spec 9836 9403 9837
spec 9828 9407 9838
subst 9813 9815 9430 9825 9839
refl 9809
law 9841
subst 9812 9808 9430 9840 9842
+ 9800 1
+ 9447 9492
= 9844 9845
* 17 9401
+ 9847 5
+ 9848 1
+ 9847 8
= 9849 9850
all 9851
spec 23 9400 2310
spec 9852 9409 9853
spec 9846 9803 9854
subst 9807 9809 9431 9843 9855
* 51 9798
* 446 9798
+ 9857 9858
* 51 9800
* 590 9800
+ 9860 9861
= 9862 1
+ 9798 9858
+ 9800 9861
= 9865 9844
= 9861 1
* 446 9400
* 446 9409
+ 9868 9869
* 590 9447
* 590 9455
+ 9871 9872
= 9873 1
+ 9403 9869
+ 9449 9872
= 9876 9483
= 9872 1
* 446 9408
* 1 9879
* 590 9454
* 5 9881
= 9882 59
= 9881 1
* 446 8256
* 5 9885
* 590 9453
* 17 9887
= 9888 70
= 9887 1
* 9401 590
* 9418 1
* 127 8270
= 9892 9893
* 446 5
* 9895 1
* 446 59
= 9896 9897
all 9898
spec 86 112 2310
spec 9899 446 9900
spec 9894 590 9901
* 446 112
* 9903 590
* 590 127
* 9905 597
= 9906 8261
spec 8272 112 8273
refl 9904
law 9909
subst 9907 9903 9401 9908 9910
= 1 9906
* 9905 1
* 127 1
* 590 9914
= 9913 9915
* 597 5
* 9917 1
* 597 59
= 9918 9919
all 9920
spec 86 446 2310
spec 9921 112 9922
spec 9916 590 9923
subst 9912 9904 9885 9924 9910
subst 9890 9904 9891 9911 9925
subst 9890 9891 9405 9902 9926
refl 9886
law 9928
subst 9889 9885 9405 9927 9929
* 5 446
* 9931 8256
* 8216 1
* 17 8270
= 9933 9934
* 148 1
* 112 59
= 9936 9937
all 9938
spec 86 5 2310
spec 9939 446 9940
spec 9935 8256 9941
* 9895 8256
* 8249 9453
* 1 9453
= 9944 9945
spec 8272 5 8273
refl 9943
law 9948
subst 9946 9895 9931 9947 9949
= 1 9944
* 8249 1
* 590 70
= 9952 9953
spec 9921 5 9922
spec 9954 8256 9955
subst 9951 9943 9879 9956 9949
subst 9884 9943 9932 9950 9957
subst 9884 9932 9886 9942 9958
subst 9884 9886 9406 9930 9959
refl 9880
law 9961
subst 9883 9879 9406 9960 9962
* 1 446
* 9964 9408
* 5 590
* 9966 1
* 5 8270
= 9967 9968
spec 86 1 2310
spec 85 446 9970
spec 9969 9408 9971
* 446 1
* 9973 9408
* 590 5
* 9975 9454
* 1 9454
= 9976 9977
spec 8272 1 8273
refl 9974
law 9980
subst 9978 9973 9964 9979 9981
= 1 9976
* 9975 1
* 590 59
= 9984 9985
spec 9921 1 9922
spec 9986 9408 9987
subst 9983 9974 9869 9988 9981
subst 9878 9974 9965 9982 9989
subst 9878 9965 9880 9972 9990
subst 9878 9880 9407 9963 9991
refl 9875
law 9993
subst 9877 9869 9407 9992 9994
+ 1 9872
= 9873 9996
= 9871 1
* 446 9399
* 1 9999
* 590 9446
* 5 10001
= 10002 59
= 10001 1
* 5 9903
* 17 9905
= 10006 70
refl 10005
law 10008
subst 10007 9903 9401 9908 10009
* 9931 112
spec 9935 112 9941
* 9895 112
* 8249 127
* 1 127
= 10014 10015
refl 10013
law 10017
subst 10016 9895 9931 9947 10018
= 1 10014
spec 9954 112 9955
subst 10020 10013 9999 10021 10018
subst 10004 10013 10011 10019 10022
subst 10004 10011 10005 10012 10023
subst 10004 10005 9402 10010 10024
refl 10000
law 10026
subst 10003 9999 9402 10025 10027
* 9964 9399
spec 9969 9399 9971
* 9973 9399
* 9975 9446
* 1 9446
= 10032 10033
refl 10031
law 10035
subst 10034 9973 9964 9979 10036
= 1 10032
spec 9986 9399 9987
subst 10038 10031 9868 10039 10036
subst 9998 10031 10029 10037 10040
subst 9998 10029 10000 10030 10041
subst 9998 10000 9403 10028 10042
refl 9870
law 10044
subst 9997 9868 9403 10043 10045
subst 9874 9875 9803 9995 10046
* 590 9476
+ 9871 8270
= 10048 10049
* 597 8
+ 9917 8260
= 10051 10052
all 10053
spec 74 446 2310
spec 10054 9400 10055
spec 10050 9409 10056
subst 9867 9870 9803 10047 10057
refl 9864
law 10059
subst 9866 9858 9803 10058 10060
+ 1 9861
= 9862 10062
= 9860 1
* 51 9400
* 51 9409
+ 10065 10066
* 51 9447
* 51 9455
+ 10068 10069
= 10070 1
+ 9400 10066
+ 9447 10069
= 10073 9476
spec 56 9409 2310
refl 10072
law 10076
subst 10074 10066 9409 10075 10077
+ 1 10069
= 10070 10079
spec 56 9400 2310
refl 10067
law 10082
subst 10080 10065 9400 10081 10083
subst 10071 10072 9798 10078 10084
* 51 9476
+ 10068 55
= 10086 10087
* 51 8
+ 244 55
= 10089 10090
all 10091
spec 74 51 2310
spec 10092 9400 10093
spec 10088 9409 10094
subst 10064 10067 9798 10085 10095
refl 9859
law 10097
subst 10063 9857 9798 10096 10098
subst 9863 9864 9804 10061 10099
spec 8411 9798 8412
subst 9802 9859 9804 10100 10101
subst 9802 9804 9431 9856 10102
* 3681 8189
* 7845 8196
= 10105 8409
= 8196 1
* 1 9966
+ 64 10108
* 10109 112
* 5 17
* 17 597
* 5 10112
+ 10111 10113
* 10114 127
= 10115 1
* 64 112
* 10108 112
+ 10117 10118
* 10111 127
* 10113 127
+ 10120 10121
= 10122 1
+ 9400 10118
+ 9447 10121
= 10125 9476
= 10121 1
* 9966 112
* 1 10128
* 10112 127
* 5 10130
= 10131 59
= 10130 1
* 5 8251
* 597 127
* 17 10135
= 10136 70
spec 8262 112 8263
refl 10134
law 10139
subst 10137 8251 8256 10138 10140
* 10112 1
* 17 8260
= 10142 10143
spec 9939 590 9940
spec 10144 112 10145
subst 10133 10134 9408 10141 10146
refl 10129
law 10148
subst 10132 10128 9408 10147 10149
* 10113 1
* 5 10142
= 10151 10152
spec 85 9966 9970
spec 10153 112 10154
subst 10127 10129 9409 10150 10155
refl 10124
law 10157
subst 10126 10118 9409 10156 10158
+ 1 10121
= 10122 10160
* 10111 1
* 5 70
= 10162 10163
spec 85 5 9970
spec 10164 112 10165
refl 10119
law 10167
subst 10161 10117 9400 10166 10168
subst 10123 10124 9798 10159 10169
* 10114 1
+ 10162 10151
= 10171 10172
* 17 112
+ 10174 5
* 10175 1
* 10174 1
+ 10177 59
= 10176 10178
all 10179
spec 80 64 2310
spec 10180 10108 10181
spec 10173 112 10182
subst 10116 10119 9798 10170 10183
= 8196 10015
= 8195 1
+ 5 9966
* 10187 1
+ 17 10112
* 10189 5
= 10190 1
+ 59 9967
* 10112 5
+ 69 10193
= 10194 1
+ 64 9967
+ 10111 10193
+ 10111 1
= 10197 10198
= 10193 1
* 5 8271
* 5 597
* 17 10202
= 10203 1
* 64 590
spec 10164 590 10165
* 69 597
= 10207 8261
* 1 17
= 70 10209
spec 66 5 2310
spec 10210 1 10211
refl 1984
law 10213
subst 10208 59 64 10212 10214
= 1 10207
spec 9939 1 9940
spec 84 590 10217
subst 10216 1984 10201 10218 10214
subst 10204 1984 10205 10215 10219
subst 10204 10205 10108 10206 10220
* 17 9917
= 10222 70
spec 8262 1 8263
refl 9968
law 10225
subst 10223 8270 8271 10224 10226
spec 10144 1 10145
subst 10200 9968 10201 10227 10228
subst 10200 10201 10108 10221 10229
refl 10196
law 10231
subst 10199 9967 10108 10230 10232
+ 1 10193
= 10194 10234
refl 10192
law 10236
subst 10235 59 64 10212 10237
subst 10195 10196 10109 10233 10238
* 10189 1
+ 70 10142
= 10240 10241
* 135 1
+ 335 59
= 10243 10244
all 10245
spec 80 5 2310
spec 10246 9966 10247
spec 10242 1 10248
subst 10191 10192 10109 10239 10249
= 8195 64
= 6989 1
* 7845 5
* 7908 17
= 10254 1
+ 244 9975
* 597 17
+ 8228 10257
= 10258 1
+ 5 9975
+ 17 10257
= 10261 25
spec 8262 5 8263
refl 10260
law 10264
subst 10262 9975 9966 10263 10265
+ 1 10257
= 10258 10267
spec 56 5 2310
refl 10256
law 10270
subst 10268 244 5 10269 10271
subst 10259 10260 10187 10266 10272
spec 8445 5 8446
subst 10255 10256 10187 10273 10274
= 6989 10209
refl 1120
law 10277
subst 10276 848 7845 7945 10278
subst 10252 10253 10187 10275 10279
refl 8188
law 10281
subst 10251 1120 10187 10280 10282
subst 10186 10188 10109 10250 10283
subst 10185 8188 10109 10284 9394
subst 10107 10110 9798 10184 10285
refl 10104
law 10287
subst 10106 8189 9798 10286 10288
* 1 8196
= 8197 10290
refl 8190
law 10292
subst 10291 638 3681 8000 10293
subst 9797 10104 9799 10289 10294
subst 9797 9799 9431 10103 10295
refl 9794
law 10297
subst 9796 8190 9431 10296 10298
+ 1 8197
= 8198 10300
= 8194 1
+ 9411 9414
* 7845 10303
+ 9433 9435
* 7908 10305
= 10306 1
+ 10303 9421
+ 10305 1
+ 9433 9568
= 10309 10310
spec 9788 9414 9789
spec 10311 9421 10312
* 51 10303
* 590 10303
+ 10314 10315
* 51 10305
* 597 10305
+ 10317 10318
= 10319 1
+ 10303 10315
+ 10305 10318
= 10322 10309
= 10318 1
+ 9420 9417
spec 9710 9417 9711
* 590 9411
* 590 9414
+ 10327 10328
* 597 9433
* 597 9435
+ 10330 10331
= 10332 1
+ 9420 10328
+ 9442 10331
= 10335 9708
= 10331 1
* 590 9413
* 1 10338
* 597 9434
* 5 10340
= 10341 59
= 10340 1
* 590 9412
* 5 10344
* 597 9404
* 17 10346
= 10347 70
= 10346 1
* 590 446
* 127 10350
* 597 590
* 446 10352
= 10353 9973
spec 8262 446 8263
refl 10351
law 10356
subst 10354 10350 9404 10355 10357
* 9418 446
* 9440 1
* 446 8260
= 10360 10361
all 9986
spec 86 127 2310
spec 10363 590 10364
spec 10362 446 10365
* 9905 446
* 597 446
* 10368 590
= 10369 8271
spec 8262 127 8263
refl 10367
law 10372
subst 10370 9905 9418 10371 10373
= 1 10369
* 10368 1
* 597 9973
= 10376 10377
* 765 5
* 10379 1
* 765 59
= 10380 10381
all 10382
spec 86 590 2310
spec 10383 127 10384
spec 10378 446 10385
subst 10375 10367 10344 10386 10373
subst 10349 10367 10359 10374 10387
subst 10349 10359 10351 10366 10388
subst 10349 10351 9415 10358 10389
refl 10345
law 10391
subst 10348 10344 9415 10390 10392
* 9966 9412
spec 10144 9412 10145
* 9975 9412
* 10257 9404
* 1 9404
= 10397 10398
refl 10396
law 10400
subst 10399 9975 9966 10263 10401
= 1 10397
* 10257 1
* 597 70
= 10404 10405
spec 10383 5 10384
spec 10406 9412 10407
subst 10403 10396 10338 10408 10401
subst 10343 10396 10394 10402 10409
subst 10343 10394 10345 10395 10410
subst 10343 10345 9416 10393 10411
refl 10339
law 10413
subst 10342 10338 9416 10412 10414
* 8271 9413
* 10202 1
* 5 8260
= 10417 10418
spec 85 590 9970
spec 10419 9413 10420
* 8270 9413
* 9917 9434
* 1 9434
= 10423 10424
refl 10422
law 10426
subst 10425 8270 8271 10224 10427
= 1 10423
spec 10383 1 10384
spec 9920 9413 10430
subst 10429 10422 10328 10431 10427
subst 10337 10422 10416 10428 10432
subst 10337 10416 10339 10421 10433
subst 10337 10339 9417 10415 10434
refl 10334
law 10436
subst 10336 10328 9417 10435 10437
+ 1 10331
= 10332 10439
= 10330 1
* 590 9410
* 1 10442
* 597 8215
* 5 10444
= 10445 59
= 10444 1
* 5 9905
* 17 10368
= 10449 70
refl 10448
law 10451
subst 10450 9905 9418 10371 10452
* 9966 127
spec 10144 127 10145
* 9975 127
* 10257 446
= 10457 9964
refl 10456
law 10459
subst 10458 9975 9966 10263 10460
= 1 10457
spec 10406 127 10407
subst 10462 10456 10442 10463 10460
subst 10447 10456 10454 10461 10464
subst 10447 10454 10448 10455 10465
subst 10447 10448 9419 10453 10466
refl 10443
law 10468
subst 10446 10442 9419 10467 10469
* 8271 9410
spec 10419 9410 10420
* 8270 9410
* 9917 8215
* 1 8215
= 10474 10475
refl 10473
law 10477
subst 10476 8270 8271 10224 10478
= 1 10474
spec 9920 9410 10430
subst 10480 10473 10327 10481 10478
subst 10441 10473 10471 10479 10482
subst 10441 10471 10443 10472 10483
subst 10441 10443 9420 10470 10484
refl 10329
law 10486
subst 10440 10327 9420 10485 10487
subst 10333 10334 10325 10438 10488
* 597 9494
+ 10330 8260
= 10490 10491
* 765 8
* 765 1
+ 10379 10494
= 10493 10495
all 10496
spec 74 590 2310
spec 10497 9411 10498
spec 10492 9414 10499
subst 10324 10329 10325 10489 10500
subst 10324 10325 9421 10326 10501
refl 10321
law 10503
subst 10323 10315 9421 10502 10504
+ 1 10318
= 10319 10506
= 10317 1
* 51 9411
* 51 9414
+ 10509 10510
* 51 9433
* 51 9435
+ 10512 10513
= 10514 1
+ 9411 10510
+ 9433 10513
= 10517 9494
spec 56 9414 2310
refl 10516
law 10520
subst 10518 10510 9414 10519 10521
+ 1 10513
= 10514 10523
spec 56 9411 2310
refl 10511
law 10526
subst 10524 10509 9411 10525 10527
subst 10515 10516 10303 10522 10528
* 51 9494
+ 10512 55
= 10530 10531
spec 10092 9411 10093
spec 10532 9414 10533
subst 10508 10511 10303 10529 10534
refl 10316
law 10536
subst 10507 10314 10303 10535 10537
subst 10320 10321 10308 10505 10538
spec 8445 10303 8446
subst 10307 10316 10308 10539 10540
subst 10307 10308 9423 10313 10541
* 7845 8186
* 7908 8193
= 10544 8443
= 8193 1
* 1 9931
+ 64 10547
* 10548 127
* 5 8216
+ 10111 10550
* 10551 446
= 10552 1
* 64 127
* 10547 127
+ 10554 10555
* 10111 446
* 10550 446
+ 10557 10558
= 10559 1
+ 9411 10555
+ 9433 10558
= 10562 9494
= 10558 1
* 9931 127
* 1 10565
* 8216 446
* 5 10567
= 10568 59
= 10567 1
* 446 127
* 5 10571
* 17 10350
= 10573 70
spec 8272 127 8273
refl 10572
law 10576
subst 10574 10571 9412 10575 10577
spec 9935 127 9941
subst 10570 10572 9413 10578 10579
refl 10566
law 10581
subst 10569 10565 9413 10580 10582
* 10550 1
* 5 9933
= 10584 10585
spec 85 9931 9970
spec 10586 127 10587
subst 10564 10566 9414 10583 10588
refl 10561
law 10590
subst 10563 10555 9414 10589 10591
+ 1 10558
= 10559 10593
spec 10164 127 10165
refl 10556
law 10596
subst 10594 10554 9411 10595 10597
subst 10560 10561 10303 10592 10598
* 10551 1
+ 10162 10584
= 10600 10601
spec 10180 10547 10181
spec 10602 127 10603
subst 10553 10556 10303 10599 10604
= 8193 9964
= 8192 1
+ 1 9964
* 5 10608
* 17 10187
= 10610 1
* 5 9964
+ 59 10612
* 17 9966
+ 69 10614
= 10615 1
+ 64 10612
+ 10111 10614
= 10618 10198
= 10614 1
* 64 446
spec 10164 446 10165
* 69 590
= 10623 8271
refl 1373
law 10625
subst 10624 59 64 10212 10626
= 1 10623
spec 84 446 10217
subst 10628 1373 10612 10629 10626
subst 10620 1373 10621 10627 10630
subst 10620 10621 10547 10622 10631
refl 10617
law 10633
subst 10619 10612 10547 10632 10634
+ 1 10614
= 10615 10636
refl 10613
law 10638
subst 10637 59 64 10212 10639
subst 10616 10617 10548 10635 10640
* 112 8
+ 148 335
= 10642 10643
all 10644
spec 74 5 2310
spec 10645 1 10646
spec 72 9964 10647
subst 10611 10613 10548 10641 10648
= 8192 70
= 1120 1
* 3681 1
= 10253 1
+ 55 9973
= 10256 1
+ 1 9973
= 10260 8
refl 10656
law 10658
subst 10657 9973 9964 9979 10659
+ 1 9975
= 10256 10661
spec 56 1 2310
refl 10654
law 10664
subst 10662 55 1 10663 10665
subst 10655 10656 10608 10660 10666
spec 8411 1 8412
subst 10653 10654 10608 10667 10668
= 1120 64
refl 6986
law 10671
subst 10670 638 3681 8000 10672
subst 10651 10652 10608 10669 10673
refl 8185
law 10675
subst 10650 6986 10608 10674 10676
subst 10607 10609 10548 10649 10677
subst 10606 8185 10548 10678 9141
subst 10546 10549 10303 10605 10679
refl 10543
law 10681
subst 10545 8186 10303 10680 10682
* 1 8193
= 8194 10684
refl 8187
law 10686
subst 10685 848 7845 7945 10687
subst 10302 10543 10304 10683 10688
subst 10302 10304 9423 10542 10689
refl 8191
law 10691
subst 10301 8187 9423 10690 10692
subst 8199 9794 9432 10299 10693
subst 8199 9432 9427 9793 10694
subst 9428 8191 9427 10695 10692
* 5 9404
* 1 10697
+ 10698 10108
+ 10547 10699
+ 64 10700
* 10701 3673
* 17 9436
* 5 10703
+ 10704 10113
+ 10550 10705
+ 10111 10706
* 10707 3747
= 10708 1
+ 9400 9411
+ 10710 9463
+ 9447 9433
+ 10712 9468
= 10713 1
+ 10712 1
= 10715 9528
spec 9852 9411 9853
spec 10716 9463 10717
subst 10714 9473 9427 9526 10718
* 64 3673
* 10700 3673
+ 10720 10721
* 10111 3747
* 10706 3747
+ 10723 10724
= 10725 1
+ 10710 10721
+ 10712 10724
= 10728 10715
= 10724 1
+ 9403 9414
+ 10731 9540
+ 9449 9435
+ 10733 9545
= 10734 1
+ 10733 1
= 10736 9594
* 112 9440
* 17 10738
+ 10739 5
+ 10740 1
+ 10739 8
= 10741 10742
all 10743
spec 23 9403 2310
spec 10744 9414 10745
spec 10737 9540 10746
subst 10735 9557 9463 9592 10747
* 10547 3673
* 10699 3673
+ 10749 10750
* 10550 3747
* 10705 3747
+ 10752 10753
= 10754 1
+ 10731 10750
+ 10733 10753
= 10757 10736
= 10753 1
+ 9407 9417
+ 10760 9614
+ 9452 9439
+ 10762 9619
= 10763 1
+ 10762 1
= 10765 9662
* 446 9646
* 112 10767
* 17 10768
+ 10769 5
+ 10770 1
+ 10769 8
= 10771 10772
all 10773
spec 23 9407 2310
spec 10774 9417 10775
spec 10766 9614 10776
subst 10764 9638 9540 9660 10777
* 10698 3673
* 10108 3673
+ 10779 10780
* 10704 3747
* 10113 3747
+ 10782 10783
= 10784 1
+ 10760 10780
+ 10762 10783
= 10787 10765
= 10783 1
* 10108 127
+ 10118 10790
* 10113 446
+ 10121 10792
= 10793 1
+ 9409 10790
+ 9455 10792
= 10796 9492
= 10792 1
* 1 10454
* 10112 446
* 5 10800
= 10801 59
= 10800 1
subst 10803 10448 9419 10453 10455
refl 10799
law 10805
subst 10802 10454 9419 10804 10806
spec 10153 127 10154
subst 10798 10799 9420 10807 10808
refl 10795
law 10810
subst 10797 10790 9420 10809 10811
+ 1 10792
= 10793 10813
refl 10791
law 10815
subst 10814 10118 9409 10156 10816
subst 10794 10795 9614 10812 10817
* 10113 128
+ 10121 10151
= 10819 10820
* 112 765
* 17 10822
* 10823 8
* 10823 5
* 10823 1
+ 10825 10826
= 10824 10827
all 10828
spec 74 10108 2310
spec 10829 112 10830
spec 10821 127 10831
subst 10789 10791 9614 10818 10832
refl 10786
law 10834
subst 10788 10780 9614 10833 10835
+ 1 10783
= 10784 10837
= 10782 1
* 10698 112
* 10698 127
+ 10840 10841
* 10704 127
* 10704 446
+ 10843 10844
= 10845 1
+ 9407 10841
+ 9452 10844
= 10848 9490
= 10844 1
* 10697 127
* 1 10851
* 10703 446
* 5 10853
= 10854 59
= 10853 1
* 9404 127
* 5 10857
* 9436 446
* 17 10859
= 10860 70
= 10859 1
* 446 9418
* 590 9440
= 10864 1
* 9412 590
* 9404 1
* 446 8270
= 10867 10868
spec 10363 446 10364
spec 10869 590 10870
* 10571 590
* 10350 597
= 10873 8261
refl 10872
law 10875
subst 10874 10571 9412 10575 10876
= 1 10873
* 10350 1
* 590 9973
= 10879 10880
spec 9921 127 9922
spec 10881 590 10882
subst 10878 10872 10863 10883 10876
subst 10865 10872 10866 10877 10884
subst 10865 10866 9415 10871 10885
* 446 9905
* 590 10368
= 10888 8270
refl 10887
law 10890
subst 10889 9905 9418 10371 10891
* 9436 1
* 590 8260
= 10893 10894
spec 9921 590 9922
spec 10895 127 10896
subst 10862 10887 10863 10892 10897
subst 10862 10863 9415 10886 10898
refl 10858
law 10900
subst 10861 10857 9415 10899 10901
* 10703 1
* 17 10893
= 10903 10904
spec 9939 9404 9940
spec 10905 127 10906
subst 10856 10858 9416 10902 10907
refl 10852
law 10909
subst 10855 10851 9416 10908 10910
* 10704 1
* 5 10903
= 10912 10913
spec 85 10697 9970
spec 10914 127 10915
subst 10850 10852 9417 10911 10916
refl 10847
law 10918
subst 10849 10841 9417 10917 10919
+ 1 10844
= 10845 10921
= 10843 1
* 10697 112
* 1 10924
* 10703 127
* 5 10926
= 10927 59
= 10926 1
* 9404 112
* 5 10930
* 9436 127
* 17 10932
= 10933 70
= 10932 1
* 446 8251
* 590 10135
= 10937 8270
refl 10936
law 10939
subst 10938 8251 8256 10138 10940
spec 10895 112 10896
subst 10935 10936 9885 10941 10942
subst 10935 9885 9405 9927 10943
refl 10931
law 10945
subst 10934 10930 9405 10944 10946
spec 10905 112 10906
subst 10929 10931 9406 10947 10948
refl 10925
law 10950
subst 10928 10924 9406 10949 10951
spec 10914 112 10915
subst 10923 10925 9407 10952 10953
refl 10842
law 10955
subst 10922 10840 9407 10954 10956
subst 10846 10847 10760 10920 10957
* 10704 128
+ 10843 10912
= 10959 10960
* 112 9646
* 17 10962
* 10963 8
* 10963 5
* 10963 1
+ 10965 10966
= 10964 10967
all 10968
spec 74 10698 2310
spec 10969 112 10970
spec 10961 127 10971
subst 10839 10842 10760 10958 10972
refl 10781
law 10974
subst 10838 10779 10760 10973 10975
subst 10785 10786 10761 10836 10976
* 10705 1
+ 10912 10151
= 10978 10979
+ 10963 5
* 10981 1
+ 10966 59
= 10982 10983
all 10984
spec 80 10698 2310
spec 10985 10108 10986
spec 10980 3673 10987
subst 10759 10781 10761 10977 10988
subst 10759 10761 9540 10778 10989
refl 10756
law 10991
subst 10758 10750 9540 10990 10992
+ 1 10753
= 10754 10994
= 10752 1
* 10547 112
+ 10997 10555
* 10550 127
+ 10999 10558
= 11000 1
+ 9403 10555
+ 9449 10558
= 11003 9483
refl 11002
law 11005
subst 11004 10555 9414 10589 11006
= 11000 10593
= 10999 1
* 1 10011
* 8216 127
* 5 11011
= 11012 59
= 11011 1
subst 11014 10005 9402 10010 10012
refl 11010
law 11016
subst 11013 10011 9402 11015 11017
spec 10586 112 10587
subst 11009 11010 9403 11018 11019
refl 10998
law 11021
subst 11008 10997 9403 11020 11022
subst 11001 11002 10731 11007 11023
* 10550 128
+ 10999 10584
= 11025 11026
* 17 8336
* 11028 8
* 11028 5
* 11028 1
+ 11030 11031
= 11029 11032
all 11033
spec 74 10547 2310
spec 11034 112 11035
spec 11027 127 11036
subst 10996 10998 10731 11024 11037
refl 10751
law 11039
subst 10995 10749 10731 11038 11040
subst 10755 10756 10732 10993 11041
* 10706 1
+ 10584 10978
= 11043 11044
+ 11028 5
* 11046 1
+ 11031 59
= 11047 11048
all 11049
spec 80 10547 2310
spec 11050 10699 11051
spec 11045 3673 11052
subst 10730 10751 10732 11042 11053
subst 10730 10732 9463 10748 11054
refl 10727
law 11056
subst 10729 10721 9463 11055 11057
+ 1 10724
= 10725 11059
= 10723 1
+ 10117 10554
+ 10120 10557
= 11063 1
+ 9400 10554
+ 9447 10557
= 11066 9476
refl 11065
law 11068
subst 11067 10554 9411 10595 11069
+ 1 10557
= 11063 11071
refl 11062
law 11073
subst 11072 10117 9400 10166 11074
subst 11064 11065 10710 11070 11075
* 10111 128
+ 10120 10162
= 11077 11078
* 10174 8
* 10174 5
+ 11081 10177
= 11080 11082
all 11083
spec 74 64 2310
spec 11084 112 11085
spec 11079 127 11086
subst 11061 11062 10710 11076 11087
refl 10722
law 11089
subst 11060 10720 10710 11088 11090
subst 10726 10727 10711 11058 11091
* 10707 1
+ 10162 11043
= 11093 11094
spec 10180 10700 10181
spec 11095 3673 11096
subst 10709 10722 10711 11092 11097
subst 10709 10711 9427 10719 11098
* 10701 1696
* 10707 1655
= 11101 11093
refl 11100
law 11103
subst 11102 1696 3673 3696 11104
* 1 1655
= 8183 11106
= 8182 1
* 10187 10608
* 10189 10187
= 11110 1
+ 10548 10699
+ 10551 1
+ 10550 1
+ 10111 11114
= 11113 11115
+ 10175 1
+ 10174 8
= 11117 11118
all 11119
spec 23 64 2310
spec 11120 10547 11121
spec 11116 10699 11122
* 9966 10608
+ 10609 11124
* 10112 10187
+ 10610 11126
= 11127 1
+ 10548 11124
+ 10551 11126
= 11130 11113
= 11126 1
+ 10108 10698
+ 10113 1
+ 1 10113
= 11134 11135
spec 15 10108 2310
spec 11136 10698 11137
* 9966 9964
+ 9967 11139
* 10112 9966
+ 10193 11141
= 11142 1
+ 10108 11139
+ 10113 11141
= 11145 11134
= 11141 1
* 5 10398
* 5 9436
* 17 11149
= 11150 1
* 64 9404
spec 10164 9404 10165
* 59 9404
* 69 9436
* 1 9436
= 11155 11156
refl 11154
law 11158
subst 11157 59 64 10212 11159
= 1 11155
spec 84 9404 10217
subst 11161 11154 11148 11162 11159
subst 11151 11154 11152 11160 11163
subst 11151 11152 10698 11153 11164
* 590 9964
* 5 11166
* 597 9966
* 17 11168
= 11169 70
= 11168 1
* 1 10350
* 5 10352
= 11173 59
refl 11172
law 11175
subst 11174 10350 9404 10355 11176
* 8271 446
spec 10419 446 10420
* 8270 446
* 9917 590
= 11181 8271
refl 11180
law 11183
subst 11182 8270 8271 10224 11184
= 1 11181
spec 9920 446 10430
subst 11186 11180 11166 11187 11184
subst 11171 11180 11178 11185 11188
subst 11171 11178 11172 11179 11189
subst 11171 11172 10398 11177 11190
refl 11167
law 11192
subst 11170 11166 10398 11191 11193
spec 10144 9964 10145
subst 11147 11167 11148 11194 11195
subst 11147 11148 10698 11165 11196
refl 11144
law 11198
subst 11146 11139 10698 11197 11199
+ 1 11141
= 11142 11201
refl 11140
law 11203
subst 11202 9967 10108 10230 11204
subst 11143 11144 11133 11200 11205
* 10112 8
+ 10193 10142
= 11207 11208
* 10822 8
* 10822 5
* 10822 1
+ 11211 11212
= 11210 11213
all 11214
spec 74 9966 2310
spec 11215 1 11216
spec 11209 9964 11217
subst 11132 11140 11133 11206 11218
subst 11132 11133 10699 11138 11219
refl 11129
law 11221
subst 11131 11124 10699 11220 11222
+ 1 11126
= 11127 11224
refl 11125
law 11226
subst 11225 10609 10548 10649 11227
subst 11128 11129 11112 11223 11228
spec 10242 10608 10248
subst 11111 11125 11112 11229 11230
subst 11111 11112 10701 11123 11231
* 10187 6986
* 10189 1120
= 11234 10240
refl 11233
law 11236
subst 11235 6986 10608 10674 11237
* 1 1120
= 8182 11239
refl 6987
law 11241
subst 11240 1120 10187 10280 11242
subst 11108 11233 11109 11238 11243
subst 11108 11109 10701 11232 11244
refl 6988
law 11246
subst 11107 6987 10701 11245 11247
subst 8184 11100 10702 11105 11248
subst 8184 10702 9427 11099 11249
subst 8184 9427 8191 10696 11250
subst 8184 8191 6989 9398 11251
mp 6990 8181 11252
mp 6985 2310 11253
intro 11254
gen 11255
mp 6896 6897 11256
intro 11257
dne 11258
mp 6954 2310 11259
intro 11260
gen 11261
mp 6896 6897 11262
intro 11263
dne 11264
mp 6922 2310 11265
intro 11266
gen 11267
mp 6896 6897 11268
intro 11269
dne 11270
intro 11271
intro 11272
intro 11273
gen 11274
gen 11275
gen 11276
gen 11277
gen 11278
mp 1693 6870 11279
intro 11280
spec 181 590 2310
= 5074 5
imp 11283 89
all 11284
imp 11285 89
imp 3941 11286
imp 5078 11287
= 5247 17
imp 11289 89
all 11290
imp 11291 89
= 5247 5
imp 11293 89
all 11294
imp 11295 89
imp 108 11296
imp 11292 11297
all 11298
spec 125 848 2310
spec 11299 446 11300
spec 11288 590 11301
mp 1027 11302 2310
spec 1032 112 2310
mp 1178 11304 2310
intro 11305
mp 1034 11303 11306
mp 6757 11282 11307
intro 11308
dne 11309
intro 11310
mp 1029 2310 11311
+ 765 590
= 11313 798
imp 8149 2580
imp 11315 89
imp 11316 89
imp 2680 11317
imp 11318 89
imp 11319 89
imp 4757 11320
imp 11321 89
imp 11322 89
imp 11314 11323
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
imp 11328 89
all 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
spec 1170 112 2310
+ 597 446
= 11336 765
= 1023 1468
imp 11338 89
all 11339
imp 11340 89
+ 1473 597
= 17 11342
imp 11343 89
all 11344
imp 11345 89
imp 11346 89
imp 11341 11347
imp 11348 89
imp 11349 89
imp 1465 11350
imp 11351 89
imp 11352 89
imp 258 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
imp 8715 89
imp 6894 11362
imp 11363 89
imp 11364 89
imp 1517 11365
imp 11366 89
imp 11367 89
imp 11361 11368
imp 11369 89
imp 11370 89
imp 11337 11371
imp 11372 89
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
all 11377
imp 11378 89
spec 11332 17 2310
= 5625 597
= 4723 1323
imp 11382 89
all 11383
imp 11384 89
+ 1328 590
= 17 11386
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
imp 11385 11391
imp 11392 89
imp 11393 89
imp 1320 11394
imp 11395 89
imp 11396 89
imp 258 11397
imp 11398 89
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
all 11403
imp 11404 89
= 740 1706
imp 11406 89
all 11407
imp 11408 89
+ 1711 112
= 17 11410
imp 11411 89
all 11412
imp 11413 89
imp 11414 89
imp 11409 11415
imp 11416 89
imp 11417 89
imp 1704 11418
imp 11419 89
imp 11420 89
imp 258 11421
imp 11422 89
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
imp 8582 89
imp 11429 11430
imp 11431 89
imp 11432 89
imp 1214 11433
imp 11434 89
imp 11435 89
imp 11405 11436
imp 11437 89
imp 11438 89
imp 11381 11439
imp 11440 89
imp 11441 89
all 11442
imp 11443 89
spec 11377 5 2310
spec 11442 1 2310
mp 1178 2310 2310
mp 1214 2310 2310
mp 1249 2310 2310
mp 1146 2310 2310
mp 1251 11450 2310
intro 11451
mp 1271 11449 11452
intro 11453
mp 1274 11448 11454
intro 11455
mp 1277 11447 11456
intro 11457
mp 1280 11446 11458
intro 11459
mp 11444 11445 11460
intro 11461
mp 11379 11380 11462
intro 11463
mp 11334 11335 11464
intro 11465
intro 11466
mp 1173 11312 11467
intro 11468
intro 11469
intro 11470
intro 11471
intro 11472
intro 11473
gen 11474
gen 11475
gen 11476
gen 11477
gen 11478
gen 11479
gen 11480
mp 1445 11281 11481
intro 11482
= 127 112
imp 1146 89
all 11485
spec 892 17 2310
= 446 127
= 69 193
imp 11489 89
all 11490
= 59 0
imp 11492 89
spec 198 59 2310
= 0 59
= 0 1
imp 11496 89
imp 326 11497
spec 189 0 2310
spec 11498 59 11499
= 313 148
imp 11501 89
all 11502
imp 11503 89
imp 326 11504
imp 571 11505
spec 333 5 2310
spec 11506 1 11507
imp 8093 326
spec 991 590 2310
spec 11509 5 11510
mp 1372 11511 2310
mp 322 11508 11512
imp 11429 326
spec 991 112 2310
spec 11514 1 11515
mp 1146 11516 2310
mp 326 11513 11517
mp 330 11500 11518
= 1 69
refl 59
law 11521
subst 11520 59 0 2310 11522
mp 11495 11519 11523
intro 11524
mp 11493 11494 11525
= 590 446
* 590 193
* 446 193
= 11528 11529
* 597 193
= 11531 11528
= 597 590
imp 11532 11533
* 765 193
= 11535 221
= 765 5
imp 11536 11537
all 11538
spec 229 590 2310
spec 11539 446 11540
spec 11534 1 11541
= 8260 8270
* 597 430
= 11544 1
* 446 69
* 430 597
= 11547 1
= 127 1
* 69 446
* 430 590
= 11551 1
* 590 430
= 1 11553
= 11553 1
* 446 10111
* 590 10174
= 11557 1
* 5 8248
* 17 8251
= 11560 70
refl 11559
law 11562
subst 11561 8248 8215 8274 11563
* 9931 17
spec 9935 17 9941
* 9895 17
* 8249 112
= 11568 8326
refl 11567
law 11570
subst 11569 9895 9931 9947 11571
= 1 11568
spec 9954 17 9955
subst 11573 11567 11556 11574 11571
subst 11558 11567 11565 11572 11575
subst 11558 11565 11559 11566 11576
subst 11558 11559 9433 11564 11577
= 11553 8270
= 335 8326
spec 66 17 2310
spec 11580 5 11581
refl 11546
law 11583
subst 11579 69 10111 11582 11584
subst 11555 11556 9433 11578 11585
subst 11554 11546 9433 11586 11584
* 17 335
= 10177 11588
spec 9939 17 9940
spec 11589 446 11590
= 11551 8271
refl 11550
law 11593
subst 11592 69 10111 11582 11594
subst 11552 10557 9433 11591 11595
subst 11552 9433 11546 11587 11596
= 1 11551
= 5936 765
+ 765 446
= 11600 798
* 335 590
= 11602 127
imp 6894 11603
imp 8580 11604
imp 8714 11605
imp 11601 11606
imp 8688 11607
+ 798 590
= 11609 1036
= 5074 1050
imp 11611 89
all 11612
imp 11613 89
+ 1055 765
= 17 11615
imp 11616 89
all 11617
imp 11618 89
imp 11619 89
imp 11614 11620
imp 11621 89
imp 11622 89
imp 1045 11623
imp 11624 89
imp 11625 89
imp 258 11626
imp 11627 89
imp 11628 89
all 11629
imp 11630 89
imp 11631 89
all 11632
imp 11633 89
= 2578 446
imp 8149 11635
imp 1112 11636
imp 11634 11637
imp 11610 11638
imp 8822 11639
all 11640
+ 1036 597
= 11642 1179
imp 8093 1148
imp 3154 11644
imp 5118 11645
imp 11643 11646
imp 8932 11647
all 11648
all 11649
= 798 0
imp 8945 11651
* 59 1047
= 11653 17
imp 11654 89
imp 1146 11655
imp 11656 89
imp 11657 89
imp 9011 11658
imp 11659 89
imp 11660 89
imp 8987 11661
imp 11662 89
imp 11663 89
imp 8953 11664
imp 11665 89
imp 11666 89
all 11667
imp 11668 89
imp 11669 89
all 11670
imp 11671 89
imp 11672 89
all 11673
imp 11674 89
imp 11675 89
all 11676
imp 11677 89
imp 8951 11678
imp 11679 89
imp 11652 11680
imp 11681 89
imp 1146 8526
imp 8524 11683
imp 5291 11684
imp 8500 11685
imp 11682 11686
all 11687
all 11688
all 11689
= 9044 1047
imp 11691 89
all 11692
imp 11693 89
imp 11694 1028
+ 1047 1
= 11696 1076
imp 11697 89
all 11698
imp 11699 89
+ 2984 112
= 11701 3230
= 637 8962
imp 11703 89
all 11704
imp 11705 89
+ 8967 127
= 17 11707
imp 11708 89
all 11709
imp 11710 89
imp 11711 89
imp 11706 11712
imp 11713 89
imp 11714 89
imp 8960 11715
imp 11716 89
imp 11717 89
imp 258 11718
imp 11719 89
imp 11720 89
all 11721
imp 11722 89
imp 11723 89
all 11724
imp 11725 89
imp 11726 1152
imp 11727 89
imp 11728 89
imp 9088 11729
imp 11730 89
imp 11731 89
imp 11702 11732
imp 11733 89
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
imp 11740 89
all 11741
imp 11742 89
imp 11743 89
all 11744
imp 11745 89
imp 11700 11746
imp 11747 89
imp 11695 11748
imp 11749 89
imp 8658 1252
imp 8634 11751
imp 8600 11752
imp 11750 11753
all 11754
all 11755
all 11756
all 11757
+ 4833 1
= 11759 590
imp 11760 89
all 11761
imp 11762 89
imp 11763 1028
= 1030 1038
imp 11765 89
all 11766
imp 11767 89
= 1035 7278
v n23
= 169 11770
imp 11771 89
all 11772
imp 11773 89
imp 11774 297
all 11775
all 11776
* 7640 5
s 11778
= 1046 11779
imp 11780 89
all 11781
imp 11782 89
* 1 11779
+ 11784 446
= 17 11785
imp 11786 89
all 11787
imp 11788 89
imp 11789 89
imp 11783 11790
imp 11791 89
imp 11792 89
imp 11777 11793
imp 11794 89
imp 11795 89
imp 258 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
all 11802
imp 11803 89
imp 11804 1155
imp 11805 89
imp 11806 89
imp 11769 11807
imp 11808 89
imp 11809 89
all 11810
imp 11811 89
imp 11812 89
all 11813
imp 11814 89
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
all 11819
imp 11820 89
imp 11768 11821
imp 11822 89
imp 11764 11823
imp 11824 89
= 1177 1076
imp 8768 1253
imp 11826 11827
imp 11825 11828
all 11829
all 11830
all 11831
all 11832
all 11833
spec 1262 765 2310
spec 11834 597 11835
spec 11758 446 11836
spec 11690 127 11837
spec 11650 112 11838
spec 11641 17 11839
spec 11608 5 11840
mp 8554 11841 2310
mp 11599 11842 2310
mp 8580 11843 2310
mp 1348 11844 2310
mp 1755 11845 2310
subst 11598 11550 112 11846 11594
subst 11549 11550 11546 11597 11847
imp 8492 8592
imp 8524 8664
imp 11850 89
imp 11851 89
imp 5291 11852
imp 11853 89
imp 11854 89
imp 8500 11855
imp 11856 89
imp 11857 89
all 11858
imp 11859 89
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
all 11864
imp 11865 89
imp 11866 89
all 11867
imp 11868 89
imp 8498 11869
imp 11870 89
imp 11849 11871
imp 11872 89
imp 8591 8726
imp 8658 8798
imp 11875 89
imp 11876 89
imp 8634 11877
imp 11878 89
imp 11879 89
imp 8600 11880
imp 11881 89
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
all 11889
imp 11890 89
imp 11891 89
all 11892
imp 11893 89
imp 8598 11894
imp 11895 89
imp 11874 11896
imp 11897 89
* 335 597
= 11899 127
imp 6894 11900
imp 8580 11901
imp 8714 11902
imp 11601 11903
imp 11898 11904
imp 8725 8836
imp 8792 8908
imp 11907 89
imp 11908 89
imp 8768 11909
imp 11910 89
imp 11911 89
imp 8734 11912
imp 11913 89
imp 11914 89
all 11915
imp 11916 89
imp 11917 89
all 11918
imp 11919 89
imp 11920 89
all 11921
imp 11922 89
imp 11923 89
all 11924
imp 11925 89
imp 8732 11926
imp 11927 89
imp 11906 11928
imp 11929 89
= 1147 446
imp 8149 11931
imp 1112 11932
imp 11634 11933
imp 11610 11934
imp 11930 11935
all 11936
imp 8835 11651
imp 8902 11658
imp 11939 89
imp 11940 89
imp 8878 11941
imp 11942 89
imp 11943 89
imp 8844 11944
imp 11945 89
imp 11946 89
all 11947
imp 11948 89
imp 11949 89
all 11950
imp 11951 89
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
all 11956
imp 11957 89
imp 8842 11958
imp 11959 89
imp 11938 11960
imp 11961 89
imp 8093 8526
imp 3154 11963
imp 5118 11964
imp 11643 11965
imp 11962 11966
all 11967
all 11968
= 1036 0
imp 8945 11970
* 59 1076
= 11972 17
imp 11973 89
imp 1146 11974
imp 11975 89
imp 11976 89
imp 9011 11977
imp 11978 89
imp 11979 89
imp 8987 11980
imp 11981 89
imp 11982 89
imp 8953 11983
imp 11984 89
imp 11985 89
all 11986
imp 11987 89
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
all 11995
imp 11996 89
imp 8951 11997
imp 11998 89
imp 11971 11999
imp 12000 89
imp 1146 8660
imp 8524 12002
imp 5291 12003
imp 8500 12004
imp 12001 12005
all 12006
all 12007
all 12008
spec 11758 590 11836
spec 12009 127 12010
spec 11969 112 12011
spec 11937 17 12012
spec 11905 5 12013
mp 11873 12014 2310
mp 11599 12015 2310
mp 8580 12016 2310
mp 1348 12017 2310
mp 1755 12018 2310
subst 11548 112 11546 11848 12019
= 1 11547
* 10111 590
spec 11589 590 11590
= 11547 8261
refl 10623
law 12025
subst 12024 69 10111 11582 12026
subst 11548 12022 10550 12023 12027
subst 12021 10623 10550 12028 12026
* 590 10111
* 597 10174
= 12031 1
* 5 8249
* 17 8252
= 12034 70
refl 12033
law 12036
subst 12035 8249 8216 8264 12037
* 9966 17
spec 10144 17 10145
* 9975 17
* 10257 112
= 12042 8326
refl 12041
law 12044
subst 12043 9975 9966 10263 12045
= 1 12042
spec 10406 17 10407
subst 12047 12041 12030 12048 12045
subst 12032 12041 12039 12046 12049
subst 12032 12039 12033 12040 12050
subst 12032 12033 10550 12038 12051
= 11544 8260
* 590 69
refl 12054
law 12055
subst 12053 69 10111 11582 12056
subst 11545 12030 10550 12052 12057
subst 11545 10550 10623 12029 12058
subst 11545 10623 11546 12020 12059
subst 11543 69 193 2310 12060
mp 11530 11542 12061
mp 11527 2310 12062
intro 12063
gen 12064
mp 11491 11526 12065
intro 12066
dne 12067
mp 11488 2310 12068
intro 12069
gen 12070
mp 11486 11487 12071
intro 12072
dne 12073
mp 11484 2310 12074
intro 12075
gen 12076
mp 6896 6897 12077
intro 12078
dne 12079
mp 5801 2310 12080
intro 12081
gen 12082
mp 6896 6897 12083
intro 12084
dne 12085
mp 37 2310 12086
intro 12087
gen 12088
mp 1310 5822 12089
intro 12090
dne 12091
mp 104 2310 12092
intro 12093
spec 6435 1 6436
mp 1305 12095 2310
mp 1427 12096 2310
subst 4594 1 0 12097 4603
subst 4593 0 1 12098 6439
mp 104 2310 12099
intro 12100
mp 5800 12094 12101
intro 12102
dne 12103
intro 12104
intro 12105
gen 12106
gen 12107
gen 12108
gen 12109
mp 1433 11483 12110
intro 12111
mp 1268 2310 2310
intro 12113
intro 12114
mp 1295 2310 12115
intro 12116
dne 12117
mp 1267 12118 2310
intro 12119
intro 12120
gen 12121
gen 12122
gen 12123
mp 1301 12112 12124
intro 12125
mp 1173 2310 2310
intro 12127
intro 12128
mp 1175 2310 12129
intro 12130
dne 12131
mp 1034 12132 11306
= 11550 112
= 11551 127
* 127 112
* 12136 597
= 12137 446
* 10571 765
= 12139 590
* 10350 798
= 12141 1
= 1 597
= 5247 1050
imp 12144 89
all 12145
imp 12146 89
+ 1055 798
= 17 12148
imp 12149 89
all 12150
imp 12151 89
imp 12152 89
imp 12147 12153
imp 12154 89
imp 12155 89
imp 1045 12156
imp 12157 89
imp 12158 89
imp 258 12159
imp 12160 89
imp 12161 89
all 12162
imp 12163 89
imp 12164 89
all 12165
imp 12166 89
= 7408 5093
imp 12168 89
all 12169
imp 12170 89
+ 5098 1036
= 17 12172
imp 12173 89
all 12174
imp 12175 89
imp 12176 89
imp 12171 12177
imp 12178 89
imp 12179 89
imp 5091 12180
imp 12181 89
imp 12182 89
imp 258 12183
imp 12184 89
imp 12185 89
all 12186
imp 12187 89
imp 12188 89
all 12189
imp 12190 89
= 740 5093
imp 12192 89
all 12193
imp 12194 89
+ 5098 112
= 17 12196
imp 12197 89
all 12198
imp 12199 89
imp 12200 89
imp 12195 12201
imp 12202 89
imp 12203 89
imp 5091 12204
imp 12205 89
imp 12206 89
imp 258 12207
imp 12208 89
imp 12209 89
all 12210
imp 12211 89
imp 12212 89
all 12213
imp 12214 89
= 597 1
imp 12215 12216
imp 12191 12217
= 740 5266
imp 12219 89
all 12220
imp 12221 89
+ 5271 112
= 17 12223
imp 12224 89
all 12225
imp 12226 89
imp 12227 89
imp 12222 12228
imp 12229 89
imp 12230 89
imp 5264 12231
imp 12232 89
imp 12233 89
imp 258 12234
imp 12235 89
imp 12236 89
all 12237
imp 12238 89
imp 12239 89
all 12240
imp 12241 89
imp 12242 104
imp 8658 12243
all 12244
spec 1020 1036 2310
spec 12245 590 12246
spec 12218 17 12247
mp 12167 12248 2310
mp 1075 12249 2310
refl 590
law 12251
subst 12143 590 17 12250 12252
* 9964 798
= 12254 112
= 1 590
= 5074 1087
imp 12257 89
all 12258
imp 12259 89
+ 1092 765
= 17 12261
imp 12262 89
all 12263
imp 12264 89
imp 12265 89
imp 12260 12266
imp 12267 89
imp 12268 89
imp 1083 12269
imp 12270 89
imp 12271 89
imp 258 12272
imp 12273 89
imp 12274 89
all 12275
imp 12276 89
imp 12277 89
all 12278
imp 12279 89
= 740 1050
imp 12281 89
all 12282
imp 12283 89
+ 1055 112
= 17 12285
imp 12286 89
all 12287
imp 12288 89
imp 12289 89
imp 12284 12290
imp 12291 89
imp 12292 89
imp 1045 12293
imp 12294 89
imp 12295 89
imp 258 12296
imp 12297 89
imp 12298 89
all 12299
imp 12300 89
imp 12301 89
all 12302
imp 12303 89
= 590 1
imp 12304 12305
imp 12167 12306
imp 12215 104
imp 8524 12308
all 12309
spec 1020 798 2310
spec 12310 446 12311
spec 12307 5 12312
mp 12280 12313 2310
mp 1112 12314 2310
refl 446
law 12316
subst 12256 446 5 12315 12317
* 70 798
= 12319 112
= 1 446
= 1023 1323
imp 12322 89
all 12323
imp 12324 89
+ 1328 597
= 17 12326
imp 12327 89
all 12328
imp 12329 89
imp 12330 89
imp 12325 12331
imp 12332 89
imp 12333 89
imp 1320 12334
imp 12335 89
imp 12336 89
imp 258 12337
imp 12338 89
imp 12339 89
all 12340
imp 12341 89
imp 12342 89
all 12343
imp 12344 89
= 5074 1468
imp 12346 89
all 12347
imp 12348 89
+ 1473 765
= 17 12350
imp 12351 89
all 12352
imp 12353 89
imp 12354 89
imp 12349 12355
imp 12356 89
imp 12357 89
imp 1465 12358
imp 12359 89
imp 12360 89
imp 258 12361
imp 12362 89
imp 12363 89
all 12364
imp 12365 89
imp 12366 89
all 12367
imp 12368 89
= 446 1
imp 8037 12370
imp 12369 12371
= 740 1087
imp 12373 89
all 12374
imp 12375 89
+ 1092 112
= 17 12377
imp 12378 89
all 12379
imp 12380 89
imp 12381 89
imp 12376 12382
imp 12383 89
imp 12384 89
imp 1083 12385
imp 12386 89
imp 12387 89
imp 258 12388
imp 12389 89
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
all 12394
imp 12395 89
imp 12396 104
imp 1112 12397
all 12398
spec 1020 597 2310
spec 12399 127 12400
spec 12372 1 12401
mp 12345 12402 2310
imp 589 297
all 12404
all 12405
* 380 5
s 12407
= 637 12408
imp 12409 89
all 12410
imp 12411 89
* 1 12408
+ 12413 127
= 17 12414
imp 12415 89
all 12416
imp 12417 89
imp 12418 89
imp 12412 12419
imp 12420 89
imp 12421 89
imp 12406 12422
imp 12423 89
imp 12424 89
imp 258 12425
imp 12426 89
imp 12427 89
all 12428
imp 12429 89
imp 12430 89
all 12431
imp 12432 89
+ 798 597
= 1035 12434
+ 1 765
= 3728 12436
= 127 765
imp 12437 12438
= 3693 13
= 446 5
imp 12440 12441
all 12442
spec 46 112 2310
spec 12443 597 12444
spec 12439 798 12445
+ 1036 127
= 12447 1
+ 1036 765
= 1 12449
refl 12434
law 12451
subst 12450 12434 1036 2310 12452
subst 12448 1036 12434 12453 2310
mp 12435 12446 12454
subst 12433 112 597 12455 2310
mp 8093 12403 12456
refl 127
law 12458
subst 12321 127 1 12457 12459
subst 12320 1 127 12460 2310
subst 12255 5 446 12318 12461
subst 12142 17 590 12253 12462
intro 12463
mp 1148 2310 2310
intro 12465
intro 12466
mp 1150 2310 12467
intro 12468
dne 12469
mp 1148 12464 12470
intro 12471
intro 11450
intro 12473
mp 1150 2310 12474
intro 12475
dne 12476
mp 1146 12472 12477
intro 12478
mp 1151 2310 2310
intro 12480
intro 12481
mp 1153 2310 12482
intro 12483
dne 12484
mp 1151 12479 12485
intro 12486
mp 1112 2310 2310
intro 12488
intro 12489
mp 1153 2310 12490
intro 12491
dne 12492
mp 1112 12487 12493
intro 12494
mp 1154 2310 2310
intro 12496
intro 12497
mp 1156 2310 12498
intro 12499
dne 12500
mp 1154 12495 12501
intro 12502
mp 1075 2310 2310
intro 12504
intro 12505
mp 1156 2310 12506
intro 12507
dne 12508
mp 1075 12503 12509
intro 12510
mp 1157 2310 2310
intro 12512
intro 12513
mp 1159 2310 12514
intro 12515
dne 12516
mp 1157 12511 12517
intro 12518
mp 1037 2310 2310
intro 12520
intro 12521
mp 1159 2310 12522
intro 12523
dne 12524
mp 1037 12519 12525
intro 12526
mp 1160 12527 2310
mp 12140 2310 12528
intro 12529
gen 12530
mp 1162 2310 12531
intro 12532
dne 12533
mp 12138 2310 12534
intro 12535
gen 12536
mp 1165 2310 12537
intro 12538
dne 12539
mp 12135 2310 12540
intro 12541
gen 12542
mp 1168 2310 12543
intro 12544
dne 12545
mp 12134 2310 12546
intro 12547
gen 12548
mp 1171 12133 12549
intro 12550
dne 12551
intro 12552
intro 12553
intro 12554
intro 12555
intro 12556
gen 12557
gen 12558
gen 12559
gen 12560
gen 12561
gen 12562
gen 12563
mp 1263 12126 12564
intro 12565
= 169 1022
imp 12567 89
all 12568
imp 12569 89
imp 12570 297
all 12571
all 12572
* 1612 5
s 12574
= 637 12575
imp 12576 89
all 12577
imp 12578 89
* 1 12575
+ 12580 127
= 17 12581
imp 12582 89
all 12583
imp 12584 89
imp 12585 89
imp 12579 12586
imp 12587 89
imp 12588 89
imp 12573 12589
imp 12590 89
imp 12591 89
imp 258 12592
imp 12593 89
imp 12594 89
all 12595
imp 12596 89
imp 12597 89
all 12598
imp 12599 89
= 740 12575
imp 12601 89
all 12602
imp 12603 89
+ 12580 112
= 17 12605
imp 12606 89
all 12607
imp 12608 89
imp 12609 89
imp 12604 12610
imp 12611 89
imp 12612 89
imp 12573 12613
imp 12614 89
imp 12615 89
imp 258 12616
imp 12617 89
imp 12618 89
all 12619
imp 12620 89
imp 12621 89
all 12622
imp 12623 89
imp 12624 104
imp 12600 12625
all 12626
all 12627
imp 1020 12628
all 12629
= 637 245
imp 12631 89
all 12632
imp 12633 89
+ 250 127
= 17 12635
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
imp 12634 12640
imp 12641 89
imp 12642 89
imp 300 12643
imp 12644 89
imp 12645 89
imp 258 12646
imp 12647 89
imp 12648 89
all 12649
imp 12650 89
imp 12651 89
all 12652
imp 12653 89
imp 917 104
imp 12654 12655
all 12656
all 12657
ind 1020
spec 919 1 2310
mp 917 12660 2310
subst 4594 1 51 12661 4603
spec 919 5 2310
mp 12654 12663 2310
subst 4593 51 1 12662 12664
intro 12665
intro 12666
gen 12667
gen 12668
mp 12658 12659 12669
= 17 385
imp 12671 89
imp 1146 12672
imp 12673 89
imp 12674 89
all 12675
= 169 1222
imp 12677 89
all 12678
imp 12679 89
imp 12680 297
all 12681
all 12682
* 4626 5
s 12684
= 740 12685
imp 12686 89
all 12687
imp 12688 89
* 1 12685
+ 12690 112
= 17 12691
imp 12692 89
all 12693
imp 12694 89
imp 12695 89
imp 12689 12696
imp 12697 89
imp 12698 89
imp 12683 12699
imp 12700 89
imp 12701 89
imp 258 12702
imp 12703 89
imp 12704 89
all 12705
imp 12706 89
imp 12707 89
all 12708
imp 12709 89
= 5 646
imp 12711 89
imp 11429 12712
imp 12713 89
imp 12714 89
all 12715
imp 12716 89
imp 12710 12717
spec 988 17 2310
spec 12718 5 12719
mp 12600 12720 2310
= 17 646
imp 12722 89
imp 11429 12723
imp 12724 89
imp 12725 89
all 12726
= 637 12685
imp 12728 89
all 12729
imp 12730 89
+ 12690 127
= 17 12732
imp 12733 89
all 12734
imp 12735 89
imp 12736 89
imp 12731 12737
imp 12738 89
imp 12739 89
imp 12683 12740
imp 12741 89
imp 12742 89
imp 258 12743
imp 12744 89
imp 12745 89
all 12746
imp 12747 89
imp 12748 89
all 12749
imp 12750 89
= 169 1187
imp 12752 89
all 12753
imp 12754 89
imp 12755 297
all 12756
all 12757
* 4820 5
s 12759
= 740 12760
imp 12761 89
all 12762
imp 12763 89
* 1 12760
+ 12765 112
= 17 12766
imp 12767 89
all 12768
imp 12769 89
imp 12770 89
imp 12764 12771
imp 12772 89
imp 12773 89
imp 12758 12774
imp 12775 89
imp 12776 89
imp 258 12777
imp 12778 89
imp 12779 89
all 12780
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
= 5 6986
imp 12786 89
imp 6894 12787
imp 12788 89
imp 12789 89
all 12790
imp 12791 89
imp 12785 12792
spec 988 112 2310
spec 12793 5 12794
mp 12751 12795 2310
= 8201 1
mp 12722 2310 2310
intro 12798
intro 12799
mp 12724 2310 12800
intro 12801
dne 12802
subst 5824 17 646 12803 5826
= 8201 6986
imp 6894 4593
imp 1813 12806
imp 8149 104
imp 1372 12808
all 12809
spec 12810 5 2310
spec 12807 1 12811
= 112 643
imp 12813 89
imp 1755 12814
mp 1755 2310 2310
intro 12816
intro 12817
mp 12815 2310 12818
intro 12819
dne 12820
mp 1755 12812 12821
mp 11429 2310 2310
intro 12823
intro 12824
mp 12724 2310 12825
intro 12826
dne 12827
mp 11429 12822 12828
refl 643
law 12830
subst 12805 5 1 12829 12831
subst 12797 646 17 12804 12832
mp 12813 2310 2310
intro 12834
intro 12835
mp 12815 2310 12836
intro 12837
dne 12838
subst 11549 643 17 12833 12839
mp 5801 2310 12840
intro 12841
gen 12842
mp 12727 12796 12843
intro 12844
dne 12845
mp 37 2310 12846
intro 12847
gen 12848
mp 12676 12721 12849
intro 12850
dne 12851
intro 12852
intro 12853
gen 12854
gen 12855
intro 12856
gen 12857
mp 12630 12670 12858
mp 1021 12566 12859
intro 12860
imp 944 326
all 12862
imp 991 12863
all 12864
imp 917 326
all 12866
ind 991
spec 317 0 2310
subst 326 51 1 12662 12869
intro 12870
gen 12871
mp 12867 12868 12872
= 5 385
imp 12874 89
imp 1146 12875
imp 12876 89
imp 12877 89
all 12878
imp 12879 89
imp 12624 12880
spec 988 5 2310
spec 12881 1 12882
mp 944 12883 2310
subst 6074 5 979 2310 6311
= 313 380
imp 12886 89
all 12887
imp 12888 89
= 313 636
imp 12890 89
all 12891
imp 12892 89
= 313 643
imp 12894 89
all 12895
imp 12896 89
imp 326 12897
imp 12893 12898
spec 333 168 2310
spec 12899 1 12900
spec 317 17 2310
mp 12889 12901 12902
imp 1146 326
spec 12904 1 2310
mp 978 12905 2310
mp 326 12903 12906
subst 326 979 5 12885 12907
intro 12908
mp 980 2310 2310
intro 12910
intro 12911
mp 982 2310 12912
intro 12913
dne 12914
mp 980 12909 12915
intro 12916
mp 978 2310 2310
intro 12918
intro 12919
mp 982 2310 12920
intro 12921
dne 12922
mp 978 12917 12923
intro 12924
mp 983 12925 2310
mp 322 2310 12926
intro 12927
gen 12928
mp 985 12884 12929
intro 12930
dne 12931
intro 12932
gen 12933
intro 12934
gen 12935
mp 12865 12873 12936
mp 992 12861 12937
intro 12938
imp 12676 89
= 112 646
imp 12941 89
imp 11429 12942
imp 12943 89
imp 12944 89
all 12945
imp 12946 89
s 8201
= 7 12948
imp 12949 89
all 12950
imp 12951 89
* 1 12948
+ 12953 5
= 112 12954
imp 12955 89
all 12956
imp 12957 89
imp 12958 89
imp 12952 12959
imp 12960 89
imp 12961 89
all 12962
= 446 270
imp 12964 89
all 12965
imp 12966 89
imp 12967 89
imp 268 12968
imp 12969 89
imp 12970 89
all 12971
imp 12972 89
all 12973
spec 417 5 2310
spec 12974 1 12975
spec 415 112 12976
= 127 6986
imp 12978 89
imp 6894 12979
imp 12980 89
imp 12981 89
all 12982
imp 12983 89
spec 12982 1 2310
= 127 251
imp 12986 89
all 12987
imp 12988 89
imp 12989 89
imp 249 12990
imp 12991 89
= 590 270
imp 12993 89
all 12994
imp 12995 89
imp 12996 89
imp 268 12997
imp 12998 89
= 590 289
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
imp 287 13004
imp 13005 89
imp 12999 13006
imp 1116 13007
all 13008
all 13009
= 169 1121
imp 13011 89
all 13012
imp 13013 89
+ 1126 17
= 127 13015
imp 13016 89
all 13017
imp 13018 89
imp 13019 89
imp 13014 13020
imp 13021 89
imp 13022 89
imp 13010 13023
imp 13024 89
imp 13025 89
imp 12992 13026
imp 13027 89
imp 13028 89
all 13029
imp 13030 89
spec 11427 17 2310
s 8228
= 243 13033
imp 13034 89
all 13035
imp 13036 89
* 1 13033
+ 13038 51
= 112 13039
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
imp 13037 13044
imp 13045 89
* 281 127
s 13047
= 280 13048
imp 13049 89
all 13050
imp 13051 89
* 1 13048
+ 13053 278
= 446 13054
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
imp 13052 13059
imp 13060 89
imp 822 13061
imp 948 13062
all 13063
all 13064
imp 13065 12962
imp 13066 89
imp 13067 89
imp 13046 13068
imp 13069 89
spec 13029 5 2310
mp 13046 2310 2310
= 7 462
imp 13073 89
all 13074
imp 13075 89
* 1 462
+ 13077 5
= 590 13078
imp 13079 89
all 13080
imp 13081 89
imp 13082 89
imp 13076 13083
imp 13084 89
+ 12408 1
s 380
* 13087 446
s 13088
= 13086 13089
imp 13090 89
all 13091
imp 13092 89
* 1 13089
+ 13094 12407
= 590 13095
imp 13096 89
all 13097
imp 13098 89
imp 13099 89
imp 13093 13100
imp 13101 89
imp 13085 13102
imp 5756 13103
* 281 590
s 13105
= 280 13106
imp 13107 89
all 13108
imp 13109 89
* 1 13106
+ 13111 278
= 597 13112
imp 13113 89
all 13114
imp 13115 89
imp 13116 89
imp 13110 13117
imp 13118 89
imp 606 13119
imp 12755 13120
all 13121
spec 13122 5 2310
spec 13104 1 13123
= 3089 1022
imp 13125 89
all 13126
imp 13127 89
= 7966 5
imp 13129 89
all 13130
imp 13131 89
imp 13132 6531
imp 5725 13133
spec 6540 590 6541
spec 13134 848 13135
mp 948 13136 2310
spec 102 590 2310
mp 13128 13137 13138
mp 12570 13124 13139
mp 822 13140 2310
intro 13141
intro 13142
gen 13143
gen 13144
mp 13065 2310 13145
mp 12961 13146 2310
intro 13147
mp 13067 13072 13148
intro 13149
mp 13070 13071 13150
intro 13151
mp 13031 13032 13152
intro 13153
mp 11429 2310 13154
+ 953 1
* 1612 17
s 13157
= 13156 13158
imp 13159 89
all 13160
imp 13161 89
* 1 13158
+ 13163 952
= 112 13164
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
imp 13162 13169
imp 13170 89
= 637 13158
imp 13172 89
all 13173
imp 13174 89
+ 13163 127
= 112 13176
imp 13177 89
all 13178
imp 13179 89
imp 13180 89
imp 13175 13181
imp 13182 89
* 4626 112
s 13184
= 1046 13185
imp 13186 89
all 13187
imp 13188 89
* 1 13185
+ 13190 446
= 127 13191
imp 13192 89
all 13193
imp 13194 89
imp 13195 89
imp 13189 13196
imp 13197 89
= 7 13185
imp 13199 89
all 13200
imp 13201 89
+ 13190 5
= 127 13203
imp 13204 89
all 13205
imp 13206 89
imp 13207 89
imp 13202 13208
imp 13209 89
imp 13210 11549
imp 13198 13211
* 4820 127
s 13213
= 169 13214
imp 13215 89
all 13216
imp 13217 89
* 1 13214
+ 13219 17
= 446 13220
imp 13221 89
all 13222
imp 13223 89
imp 13224 89
imp 13218 13225
imp 13226 89
= 7 13214
imp 13228 89
all 13229
imp 13230 89
+ 13219 5
= 446 13232
imp 13233 89
all 13234
imp 13235 89
imp 13236 89
imp 13231 13237
imp 13238 89
imp 13239 104
imp 13227 13240
all 13241
= 169 462
imp 13243 89
all 13244
imp 13245 89
+ 13077 17
= 590 13247
imp 13248 89
all 13249
imp 13250 89
imp 13251 89
imp 13246 13252
imp 13253 89
imp 13085 104
imp 13254 13255
all 13256
all 13257
= 597 540
imp 13259 89
all 13260
imp 13261 89
imp 13262 89
imp 538 13263
imp 13264 89
= 597 692
imp 13266 89
all 13267
imp 13268 89
imp 13269 89
imp 691 13270
imp 13271 89
imp 13272 104
imp 13265 13273
all 13274
all 13275
all 13276
spec 705 17 2310
spec 13277 5 13278
spec 13258 636 13279
spec 13242 112 13280
spec 13212 646 13281
mp 13183 13282 2310
= 1046 638
imp 13284 89
all 13285
imp 13286 89
= 4723 848
imp 13288 89
all 13289
imp 13290 89
s 8204
= 7 13292
imp 13293 89
all 13294
imp 13295 89
* 1 13292
+ 13297 5
= 127 13298
imp 13299 89
all 13300
imp 13301 89
imp 13302 89
imp 13296 13303
imp 13304 89
+ 1121 1
= 13306 13185
imp 13307 89
all 13308
imp 13309 89
+ 13190 1120
= 127 13311
imp 13312 89
all 13313
imp 13314 89
imp 13315 89
imp 13310 13316
imp 13317 89
imp 13305 13318
imp 13291 13319
imp 12570 13062
all 13321
spec 13322 127 2310
spec 13320 1 13323
spec 92 636 2310
mp 13287 13324 13325
mp 12961 13326 2310
mp 13171 13283 13327
mp 12941 13155 13328
intro 13329
mp 12944 12985 13330
intro 13331
mp 12984 2310 13332
intro 13333
gen 13334
mp 12963 12977 13335
intro 13336
dne 13337
intro 13338
mp 932 2310 2310
intro 13340
intro 13341
mp 934 2310 13342
intro 13343
dne 13344
mp 932 13339 13345
intro 13346
mp 855 2310 2310
intro 13348
intro 13349
mp 934 2310 13350
intro 13351
dne 13352
mp 855 13347 13353
intro 13354
mp 935 2310 2310
intro 13356
intro 13357
mp 937 2310 13358
intro 13359
dne 13360
mp 935 13355 13361
intro 13362
mp 258 2310 2310
intro 13364
intro 13365
mp 937 2310 13366
intro 13367
dne 13368
mp 258 13363 13369
intro 13370
mp 938 13371 2310
mp 12947 2310 13372
intro 13373
gen 13374
mp 940 2310 13375
intro 13376
dne 13377
mp 12940 2310 13378
intro 13379
gen 13380
mp 943 2310 13381
intro 13382
dne 13383
intro 13384
gen 13385
gen 13386
mp 989 12939 13387
intro 13388
= 5 51
= 17 51
= 637 13033
imp 13392 89
all 13393
imp 13394 89
+ 13038 127
= 112 13396
imp 13397 89
all 13398
imp 13399 89
imp 13400 89
imp 13395 13401
imp 13402 89
= 7 13033
imp 13404 89
all 13405
imp 13406 89
+ 13038 5
= 112 13408
imp 13409 89
all 13410
imp 13411 89
imp 13412 89
imp 13407 13413
imp 13414 89
imp 13415 2307
imp 13403 13416
s 8231
= 169 13418
imp 13419 89
all 13420
imp 13421 89
* 1 13418
+ 13423 17
= 127 13424
imp 13425 89
all 13426
imp 13427 89
imp 13428 89
imp 13422 13429
imp 13430 89
= 7 13418
imp 13432 89
all 13433
imp 13434 89
+ 13423 5
= 127 13436
imp 13437 89
all 13438
imp 13439 89
imp 13440 89
imp 13435 13441
imp 13442 89
imp 13443 104
imp 13431 13444
all 13445
= 590 540
imp 13447 89
all 13448
imp 13449 89
imp 13450 89
imp 538 13451
imp 13452 89
= 590 692
imp 13454 89
all 13455
imp 13456 89
imp 13457 89
imp 691 13458
imp 13459 89
imp 13460 104
imp 13453 13461
all 13462
all 13463
all 13464
spec 705 5 2310
spec 13465 1 13466
spec 703 0 13467
spec 13446 17 13468
spec 13417 51 13469
mp 905 13470 2310
mp 258 13471 2310
intro 13472
mp 905 2310 2310
intro 13474
intro 13475
mp 907 2310 13476
intro 13477
dne 13478
mp 905 13473 13479
intro 13480
mp 300 2310 2310
intro 13482
intro 13483
mp 907 2310 13484
intro 13485
dne 13486
mp 300 13481 13487
intro 13488
mp 908 2310 2310
intro 13490
intro 13491
mp 910 2310 13492
intro 13493
dne 13494
mp 908 13489 13495
intro 13496
mp 910 2310 13366
intro 13498
dne 13499
mp 258 13497 13500
intro 13501
mp 911 13502 2310
mp 13391 2310 13503
intro 13504
gen 13505
mp 913 2310 13506
intro 13507
dne 13508
mp 13390 2310 13509
intro 13510
gen 13511
mp 916 2310 13512
intro 13513
dne 13514
intro 13515
gen 13516
mp 920 13389 13517
intro 13518
imp 944 89
all 13520
imp 13521 89
imp 892 13522
all 13523
imp 917 89
all 13525
imp 13526 89
ind 892
spec 13525 51 2310
mp 312 13529 2310
intro 13530
mp 13527 13528 13531
imp 12624 89
all 13533
imp 13534 89
spec 13533 58 2310
* 638 112
s 13537
+ 13538 1
= 13539 12575
imp 13540 89
all 13541
imp 13542 89
+ 12580 13537
= 17 13544
imp 13545 89
all 13546
imp 13547 89
imp 13548 89
imp 13543 13549
imp 13550 89
imp 13551 89
imp 12573 13552
imp 13553 89
imp 13554 89
imp 258 13555
imp 13556 89
imp 13557 89
all 13558
imp 13559 89
imp 13560 89
all 13561
imp 13562 89
imp 978 13563
spec 888 5 2310
spec 13564 1 13565
mp 847 13566 2310
mp 886 13536 13567
intro 13568
mp 13535 2310 13569
intro 13570
gen 13571
mp 891 2310 13572
intro 13573
dne 13574
intro 13575
gen 13576
mp 13524 13532 13577
mp 893 13519 13578
intro 13579
* 638 127
s 13581
+ 13582 1
= 13583 12575
imp 13584 89
all 13585
imp 13586 89
+ 12580 13581
= 17 13588
imp 13589 89
all 13590
imp 13591 89
imp 13592 89
imp 13587 13593
imp 13594 89
imp 13595 89
imp 12573 13596
imp 13597 89
imp 13598 89
imp 258 13599
imp 13600 89
imp 13601 89
all 13602
imp 13603 89
imp 13604 89
all 13605
imp 13606 89
* 848 446
s 13608
+ 13609 1
= 13610 12685
imp 13611 89
all 13612
imp 13613 89
+ 12690 13608
= 17 13615
imp 13616 89
all 13617
imp 13618 89
imp 13619 89
imp 13614 13620
imp 13621 89
imp 13622 89
imp 12683 13623
imp 13624 89
imp 13625 89
imp 258 13626
imp 13627 89
imp 13628 89
all 13629
imp 13630 89
imp 13631 89
all 13632
imp 13633 89
= 7 459
imp 13635 89
all 13636
imp 13637 89
* 1 459
+ 13639 5
= 590 13640
imp 13641 89
all 13642
imp 13643 89
imp 13644 89
imp 13638 13645
imp 13646 89
imp 13647 277
imp 12680 13648
all 13649
all 13650
imp 13651 89
imp 13622 13652
imp 13653 89
imp 13654 89
all 13655
imp 13656 89
imp 13657 89
all 13658
imp 606 277
imp 12755 13660
all 13661
all 13662
imp 13663 89
imp 12773 13664
imp 13665 89
imp 13666 89
all 13667
imp 13668 89
imp 13669 89
all 13670
imp 13671 89
* 380 17
= 798 767
imp 13674 89
all 13675
imp 13676 89
imp 13677 89
imp 764 13678
imp 13679 89
imp 13680 277
imp 758 13681
all 13682
all 13683
imp 13684 89
imp 754 13685
imp 13686 89
imp 13687 89
all 13688
imp 13689 89
imp 13690 89
all 13691
imp 13692 89
all 13693
all 13694
spec 790 5 2310
spec 13695 1 13696
spec 788 380 13697
spec 13672 13673 13698
* 1022 590
s 13700
+ 13701 1
= 13702 12760
imp 13703 89
all 13704
imp 13705 89
+ 12765 13700
= 17 13707
imp 13708 89
all 13709
imp 13710 89
imp 13711 89
imp 13706 13712
imp 13713 89
imp 13714 89
imp 12758 13715
imp 13716 89
imp 13717 89
imp 258 13718
imp 13719 89
imp 13720 89
all 13721
imp 13722 89
imp 13723 89
all 13724
imp 13725 89
* 1222 597
s 13727
+ 13728 1
= 13729 7002
imp 13730 89
all 13731
imp 13732 89
+ 7007 13727
= 17 13734
imp 13735 89
all 13736
imp 13737 89
imp 13738 89
imp 13733 13739
imp 13740 89
imp 13741 89
imp 6997 13742
imp 13743 89
imp 13744 89
imp 258 13745
imp 13746 89
imp 13747 89
all 13748
imp 13749 89
imp 13750 89
all 13751
imp 13752 89
= 112 251
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
imp 249 13758
imp 13759 89
= 446 289
imp 13761 89
all 13762
imp 13763 89
imp 13764 89
imp 287 13765
imp 13766 89
imp 12970 13767
imp 12755 13768
all 13769
all 13770
= 112 13707
imp 13772 89
all 13773
imp 13774 89
imp 13775 89
imp 13706 13776
imp 13777 89
imp 13778 89
imp 13771 13779
imp 13780 89
imp 13781 89
imp 13760 13782
imp 13783 89
imp 13784 89
all 13785
imp 13786 89
spec 13751 5 2310
spec 13785 1 2310
= 243 13418
imp 13790 89
all 13791
imp 13792 89
+ 13423 51
= 127 13794
imp 13795 89
all 13796
imp 13797 89
imp 13798 89
imp 13793 13799
imp 13800 89
= 313 848
imp 13802 89
all 13803
imp 13804 89
= 313 1022
imp 13806 89
all 13807
imp 13808 89
* 51 127
s 13810
= 7 13811
imp 13812 89
all 13813
imp 13814 89
* 1 13811
+ 13816 5
= 446 13817
imp 13818 89
all 13819
imp 13820 89
imp 13821 89
imp 13815 13822
imp 13823 89
imp 13824 13415
imp 13809 13825
spec 13650 0 2310
spec 13826 51 13827
spec 317 446 2310
mp 13805 13828 13829
mp 13801 13830 2310
mp 258 2310 13831
= 5 597
imp 13833 89
* 281 446
s 13835
= 280 13836
imp 13837 89
all 13838
imp 13839 89
* 1 13836
+ 13841 278
= 590 13842
imp 13843 89
all 13844
imp 13845 89
imp 13846 89
imp 13840 13847
imp 13848 89
+ 281 1
= 13850 1222
imp 13851 89
all 13852
imp 13853 89
+ 13087 1
= 13855 1187
imp 13856 89
all 13857
imp 13858 89
* 13087 590
s 13860
= 7 13861
imp 13862 89
all 13863
imp 13864 89
* 1 13861
+ 13866 5
= 597 13867
imp 13868 89
all 13869
imp 13870 89
imp 13871 89
imp 13865 13872
imp 13873 89
* 13087 127
s 13875
= 7 13876
imp 13877 89
all 13878
imp 13879 89
* 1 13876
+ 13881 5
= 446 13882
imp 13883 89
all 13884
imp 13885 89
imp 13886 89
imp 13880 13887
imp 13888 89
imp 13874 13889
imp 13859 13890
imp 774 13647
imp 6994 13892
all 13893
spec 13894 6 2310
spec 13891 58 13895
= 13855 6
imp 13897 89
all 13898
imp 13899 89
imp 6531 13900
spec 175 6 2310
spec 13901 597 13902
mp 1116 13903 2310
mp 13854 13896 13904
= 740 798
imp 13906 89
all 13907
imp 13908 89
* 380 590
s 13910
= 7 13911
imp 13912 89
all 13913
imp 13914 89
* 1 13911
+ 13916 5
= 597 13917
imp 13918 89
all 13919
imp 13920 89
imp 13921 89
imp 13915 13922
imp 13923 89
= 13086 13861
imp 13925 89
all 13926
imp 13927 89
+ 13866 12407
= 597 13929
imp 13930 89
all 13931
imp 13932 89
imp 13933 89
imp 13928 13934
imp 13935 89
imp 13924 13936
imp 13909 13937
* 281 597
s 13939
= 280 13940
imp 13941 89
all 13942
imp 13943 89
* 1 13940
+ 13945 278
= 765 13946
imp 13947 89
all 13948
imp 13949 89
imp 13950 89
imp 13944 13951
imp 13952 89
imp 774 13953
imp 1218 13954
all 13955
spec 13956 5 2310
spec 13938 1 13957
mp 1116 13958 2310
all 13894
imp 1861 808
all 13961
all 13962
= 740 1187
imp 13964 89
all 13965
imp 13966 89
imp 699 13924
imp 13967 13968
imp 13963 13969
* 168 798
s 13971
= 7 13972
imp 13973 89
all 13974
imp 13975 89
* 1 13972
+ 13977 5
= 1036 13978
imp 13979 89
all 13980
imp 13981 89
imp 13982 89
imp 13976 13983
imp 13984 89
imp 13985 774
imp 1556 13986
all 13987
all 13988
imp 13647 774
imp 6994 13990
imp 13989 13991
all 13992
* 168 1036
s 13994
= 7 13995
imp 13996 89
all 13997
imp 13998 89
* 1 13995
+ 14000 5
= 1179 14001
imp 14002 89
all 14003
imp 14004 89
imp 14005 89
imp 13999 14006
imp 14007 89
imp 14008 807
imp 589 14009
all 14010
all 14011
imp 606 807
imp 815 14013
imp 14012 14014
all 14015
all 14016
* 168 1179
s 14018
= 7 14019
imp 14020 89
all 14021
imp 14022 89
* 1 14019
+ 14024 5
= 1084 14025
imp 14026 89
all 14027
imp 14028 89
imp 14029 89
imp 14023 14030
imp 14031 89
= 1036 599
imp 14033 89
all 14034
imp 14035 89
imp 14036 89
imp 596 14037
imp 14038 89
imp 14032 14039
imp 589 14040
all 14041
all 14042
= 765 718
imp 14044 89
all 14045
imp 14046 89
imp 14047 89
imp 716 14048
imp 14049 89
imp 14050 13985
imp 815 14051
imp 14043 14052
all 14053
all 14054
all 14055
* 168 1084
s 14057
= 7 14058
imp 14059 89
all 14060
imp 14061 89
* 1 14058
+ 14063 5
= 1047 14064
imp 14065 89
all 14066
imp 14067 89
imp 14068 89
imp 14062 14069
imp 14070 89
imp 14071 606
imp 589 14072
all 14073
all 14074
imp 822 14008
imp 815 14076
imp 14075 14077
all 14078
all 14079
all 14080
all 14081
= 1076 800
imp 14083 89
all 14084
imp 14085 89
imp 14086 89
imp 797 14087
imp 14088 89
imp 14089 606
imp 589 14090
all 14091
all 14092
= 1084 599
imp 14094 89
all 14095
imp 14096 89
imp 14097 89
imp 596 14098
imp 14099 89
imp 822 14100
imp 815 14101
imp 14093 14102
all 14103
all 14104
all 14105
all 14106
all 14107
spec 831 446 2310
spec 14108 127 14109
spec 14082 112 14110
spec 14056 17 14111
spec 14017 1022 14112
spec 13993 5 14113
spec 13970 1 14114
mp 13960 14115 2310
mp 12680 14116 2310
mp 277 14117 2310
mp 13647 13959 14118
mp 13849 13905 14119
intro 14120
= 25 765
imp 14122 89
all 14123
imp 14124 89
imp 4593 89
imp 14126 6531
imp 121 14127
spec 210 5 2310
spec 14128 597 14129
= 740 6
imp 14131 89
all 14132
imp 14133 89
imp 14134 121
spec 349 5 2310
spec 14135 597 14136
mp 12680 14137 2310
mp 14125 14130 14138
mp 13834 14139 2310
mp 1116 14121 14140
mp 296 2310 14141
intro 14142
* 6 17
s 14144
+ 14145 1
s 6
* 14147 127
s 14148
= 14146 14149
imp 14150 89
all 14151
imp 14152 89
* 1 14149
+ 14154 14144
= 446 14155
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
imp 14153 14160
imp 14161 89
subst 6074 5 597 2310 6311
+ 1189 1
* 1865 127
s 14165
= 14164 14166
imp 14167 89
all 14168
imp 14169 89
* 1 14166
+ 14171 1188
= 446 14172
imp 14173 89
all 14174
imp 14175 89
imp 14176 89
imp 14170 14177
imp 14178 89
= 7 6999
imp 14180 89
all 14181
imp 14182 89
* 1 6999
+ 14184 5
= 127 14185
imp 14186 89
all 14187
imp 14188 89
imp 14189 89
imp 14183 14190
imp 14191 89
= 1023 6999
imp 14193 89
all 14194
imp 14195 89
+ 14184 597
= 127 14197
imp 14198 89
all 14199
imp 14200 89
imp 14201 89
imp 14196 14202
imp 14203 89
= 5074 7029
imp 14205 89
all 14206
imp 14207 89
* 1 7029
+ 14209 765
= 446 14210
imp 14211 89
all 14212
imp 14213 89
imp 14214 89
imp 14208 14215
imp 14216 89
= 7 7029
imp 14218 89
all 14219
imp 14220 89
+ 14209 5
= 446 14222
imp 14223 89
all 14224
imp 14225 89
imp 14226 89
imp 14221 14227
imp 14228 89
imp 14229 12216
imp 14217 14230
= 169 7056
imp 14232 89
all 14233
imp 14234 89
* 1 7056
+ 14236 17
= 590 14237
imp 14238 89
all 14239
imp 14240 89
imp 14241 89
imp 14235 14242
imp 14243 89
= 7 7056
imp 14245 89
all 14246
imp 14247 89
+ 14236 5
= 590 14249
imp 14250 89
all 14251
imp 14252 89
imp 14253 89
imp 14248 14254
imp 14255 89
imp 14256 104
imp 14244 14257
all 14258
= 169 13911
imp 14260 89
all 14261
imp 14262 89
+ 13916 17
= 597 14264
imp 14265 89
all 14266
imp 14267 89
imp 14268 89
imp 14263 14269
imp 14270 89
imp 13924 104
imp 14271 14272
all 14273
all 14274
= 765 540
imp 14276 89
all 14277
imp 14278 89
imp 14279 89
imp 538 14280
imp 14281 89
= 765 692
imp 14283 89
all 14284
imp 14285 89
imp 14286 89
imp 691 14287
imp 14288 89
imp 14289 104
imp 14282 14290
all 14291
all 14292
all 14293
spec 705 112 2310
spec 14294 17 14295
spec 14275 597 14296
spec 14259 590 14297
spec 14231 1 14298
* 1222 446
s 14300
= 1023 14301
imp 14302 89
all 14303
imp 14304 89
* 1 14301
+ 14306 597
= 590 14307
imp 14308 89
all 14309
imp 14310 89
imp 14311 89
imp 14305 14312
imp 14313 89
= 5074 1222
imp 14315 89
all 14316
imp 14317 89
= 5247 1187
imp 14319 89
all 14320
imp 14321 89
* 1187 590
s 14323
= 7 14324
imp 14325 89
all 14326
imp 14327 89
* 1 14324
+ 14329 5
= 597 14330
imp 14331 89
all 14332
imp 14333 89
imp 14334 89
imp 14328 14335
imp 14336 89
imp 14337 14229
imp 14322 14338
spec 13894 597 2310
spec 14339 590 14340
spec 92 1022 2310
mp 14318 14341 14342
mp 14314 14343 2310
mp 14204 14299 14344
= 169 503
imp 14346 89
all 14347
imp 14348 89
* 1 503
+ 14350 17
= 446 14351
imp 14352 89
all 14353
imp 14354 89
imp 14355 89
imp 14349 14356
imp 14357 89
subst 14358 5 597 2310 2310
mp 14192 14345 14359
subst 14179 590 1 14360 2310
subst 14162 597 5 14163 14361
mp 296 2310 14362
intro 14363
mp 13834 14143 14364
intro 14365
dne 14366
intro 14367
intro 14368
gen 14369
gen 14370
mp 12683 2310 14371
mp 13622 14372 2310
intro 14373
mp 13625 13832 14374
intro 14375
mp 13628 13789 14376
intro 14377
mp 13787 13788 14378
intro 14379
intro 14380
mp 13651 2310 2310
intro 14382
intro 14383
mp 13653 2310 14384
intro 14385
dne 14386
mp 13651 14381 14387
intro 14388
mp 13622 2310 2310
intro 14390
intro 14391
mp 13653 2310 14392
intro 14393
dne 14394
mp 13622 14389 14395
intro 14396
mp 13654 14397 2310
mp 13753 2310 14398
intro 14399
gen 14400
mp 13656 2310 14401
intro 14402
dne 14403
mp 13726 2310 14404
intro 14405
gen 14406
mp 13659 13699 14407
intro 14408
dne 14409
intro 14410
mp 754 2310 2310
intro 14412
intro 14413
mp 837 2310 14414
intro 14415
dne 14416
mp 754 14411 14417
intro 14418
mp 835 2310 2310
intro 14420
intro 14421
mp 837 2310 14422
intro 14423
dne 14424
mp 835 14419 14425
intro 14426
mp 838 2310 2310
intro 14428
intro 14429
mp 840 2310 14430
intro 14431
dne 14432
mp 838 14427 14433
intro 14434
mp 840 2310 13366
intro 14436
dne 14437
mp 258 14435 14438
intro 14439
mp 841 14440 2310
mp 13634 2310 14441
intro 14442
gen 14443
mp 843 2310 14444
intro 14445
dne 14446
mp 13607 2310 14447
intro 14448
gen 14449
mp 846 2310 14450
intro 14451
dne 14452
intro 14453
gen 14454
gen 14455
mp 889 13580 14456
intro 14457
* 380 597
s 14459
= 7 14460
imp 14461 89
all 14462
imp 14463 89
* 1 14460
+ 14465 5
= 765 14466
imp 14467 89
all 14468
imp 14469 89
imp 14470 89
imp 14464 14471
imp 14472 89
imp 14473 89
all 14474
imp 807 89
all 14476
imp 14477 89
= 1036 270
imp 14479 89
all 14480
imp 14481 89
imp 14482 89
imp 268 14483
imp 14484 89
imp 14485 89
all 14486
imp 14487 89
all 14488
spec 417 590 2310
spec 14489 446 14490
spec 14478 5 14491
= 169 14460
imp 14493 89
all 14494
imp 14495 89
+ 14465 17
= 765 14497
imp 14498 89
all 14499
imp 14500 89
imp 14501 89
imp 14496 14502
imp 14503 89
* 636 765
s 14505
= 7 14506
imp 14507 89
all 14508
imp 14509 89
* 1 14506
+ 14511 5
= 798 14512
imp 14513 89
all 14514
imp 14515 89
imp 14516 89
imp 14510 14517
imp 14518 89
* 636 590
s 14520
= 169 14521
imp 14522 89
all 14523
imp 14524 89
* 1 14521
+ 14526 17
= 597 14527
imp 14528 89
all 14529
imp 14530 89
imp 14531 89
imp 14525 14532
imp 14533 89
= 7 14521
imp 14535 89
all 14536
imp 14537 89
+ 14526 5
= 597 14539
imp 14540 89
all 14541
imp 14542 89
imp 14543 89
imp 14538 14544
imp 14545 89
imp 14546 104
imp 14534 14547
* 638 597
s 14549
= 169 14550
imp 14551 89
all 14552
imp 14553 89
* 1 14550
+ 14555 17
= 765 14556
imp 14557 89
all 14558
imp 14559 89
imp 14560 89
imp 14554 14561
imp 14562 89
= 7 14550
imp 14564 89
all 14565
imp 14566 89
+ 14555 5
= 765 14568
imp 14569 89
all 14570
imp 14571 89
imp 14572 89
imp 14567 14573
imp 14574 89
imp 14575 104
imp 14563 14576
all 14577
* 380 765
s 14579
= 169 14580
imp 14581 89
all 14582
imp 14583 89
* 1 14580
+ 14585 17
= 798 14586
imp 14587 89
all 14588
imp 14589 89
imp 14590 89
imp 14584 14591
imp 14592 89
= 7 14580
imp 14594 89
all 14595
imp 14596 89
+ 14585 5
= 798 14598
imp 14599 89
all 14600
imp 14601 89
imp 14602 89
imp 14597 14603
imp 14604 89
imp 14605 104
imp 14593 14606
all 14607
all 14608
= 1036 540
imp 14610 89
all 14611
imp 14612 89
imp 14613 89
imp 538 14614
imp 14615 89
= 1036 692
imp 14617 89
all 14618
imp 14619 89
imp 14620 89
imp 691 14621
imp 14622 89
imp 14623 104
imp 14616 14624
all 14625
all 14626
all 14627
spec 705 446 2310
spec 14628 127 14629
spec 14609 17 14630
spec 14578 1 14631
spec 14548 5 14632
imp 14519 14546
imp 1550 14634
imp 758 13986
all 14636
spec 14637 17 2310
spec 14635 1 14638
mp 1855 14639 2310
mp 14473 14640 2310
mp 13085 14633 14641
mp 13254 14642 2310
subst 14519 1 5 14643 2310
mp 14504 2310 14644
intro 14645
gen 14646
mp 14475 14492 14647
intro 14648
dne 14649
intro 14650
intro 14651
intro 14652
gen 14653
gen 14654
gen 14655
gen 14656
gen 14657
gen 14658
gen 14659
mp 832 14458 14660
intro 14661
imp 445 365
imp 326 14663
all 14664
+ 446 17
+ 14666 1
= 14667 5
imp 14668 89
all 14669
imp 14670 89
imp 14671 89
imp 14665 14672
imp 14673 89
imp 14674 89
imp 326 14675
imp 14676 89
imp 14677 89
all 14678
+ 1312 1
= 14680 5
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
imp 368 14685
imp 14686 89
imp 14687 89
imp 326 14688
imp 14689 89
imp 14690 89
all 14691
imp 14692 89
spec 378 113 2310
spec 14693 5 14694
imp 807 277
imp 948 14696
all 14697
all 14698
imp 14699 89
imp 1004 14700
imp 14701 89
imp 14702 89
all 14703
imp 14704 89
imp 14705 89
all 14706
imp 14707 89
imp 774 725
imp 758 14709
all 14710
all 14711
imp 14712 89
all 14713
imp 4573 365
imp 326 14715
all 14716
imp 807 725
imp 948 14718
all 14719
all 14720
imp 14721 89
all 14722
imp 14723 89
imp 3884 14724
imp 14717 14725
imp 326 14726
imp 13985 725
imp 589 14728
all 14729
all 14730
imp 14731 89
all 14732
imp 14733 89
imp 3941 14734
imp 368 14735
imp 326 14736
all 14737
= 1179 599
imp 14739 89
all 14740
imp 14741 89
imp 14742 89
imp 596 14743
imp 14744 89
imp 14745 725
imp 589 14746
all 14747
all 14748
imp 14749 89
all 14750
imp 14751 89
imp 13132 14752
imp 368 14753
imp 326 14754
all 14755
all 14756
spec 738 127 2310
spec 14757 112 14758
spec 14738 17 14759
spec 14727 1 14760
mp 326 14761 2310
mp 14665 14762 2310
= 2615 14666
imp 14764 89
all 14765
imp 14766 89
= 1030 1312
imp 14768 89
all 14769
imp 14770 89
imp 14684 3884
imp 14771 14772
= 3089 17
imp 14774 89
all 14775
imp 14776 89
imp 108 3941
imp 14777 14778
all 14779
spec 125 127 2310
spec 14780 8378 14781
spec 14773 1 14782
= 8378 8378
spec 14765 5 2310
refl 8378
law 14786
mp 14784 14785 14787
intro 14788
mp 14767 14783 14789
mp 14671 14790 2310
mp 3832 14763 14791
imp 13985 277
imp 1116 14793
all 14794
all 14795
imp 14796 89
imp 6611 14797
imp 14798 89
imp 14799 89
all 14800
imp 14801 89
imp 14802 89
all 14803
imp 14804 89
= 637 13538
imp 14806 89
all 14807
imp 14808 89
* 1 13538
+ 14810 127
= 5 14811
imp 14812 89
all 14813
imp 14814 89
imp 14815 89
imp 14809 14816
imp 14817 89
= 127 13640
imp 14819 89
all 14820
imp 14821 89
imp 14822 89
imp 13638 14823
imp 14824 89
= 112 13640
imp 14826 89
all 14827
imp 14828 89
imp 14829 89
imp 13638 14830
imp 14831 89
imp 14825 14832
imp 948 14833
all 14834
all 14835
imp 14836 89
imp 14818 14837
imp 14838 89
imp 14839 89
all 14840
imp 4573 494
imp 326 14842
all 14843
imp 5449 575
imp 326 14845
all 14846
* 848 127
s 14848
= 169 14849
imp 14850 89
all 14851
imp 14852 89
* 1 14849
+ 14854 17
= 5 14855
imp 14856 89
all 14857
imp 14858 89
imp 14859 89
imp 14853 14860
imp 14861 89
= 446 599
imp 14863 89
all 14864
imp 14865 89
imp 14866 89
imp 596 14867
imp 14868 89
imp 14869 613
imp 1116 14870
all 14871
all 14872
imp 14873 89
imp 14862 14874
imp 14875 89
imp 14876 89
all 14877
imp 14878 89
imp 361 14879
imp 14847 14880
imp 571 14881
imp 361 450
imp 326 14883
all 14884
= 5 13247
imp 14886 89
all 14887
imp 14888 89
imp 14889 89
imp 13246 14890
imp 14891 89
= 590 767
imp 14893 89
all 14894
imp 14895 89
imp 14896 89
imp 764 14897
imp 14898 89
= 112 767
imp 14900 89
all 14901
imp 14902 89
imp 14903 89
imp 764 14904
imp 14905 89
imp 14899 14906
imp 589 14907
all 14908
all 14909
imp 14910 89
imp 14892 14911
imp 14912 89
imp 14913 89
all 14914
imp 14915 89
imp 445 14916
imp 14885 14917
imp 441 14918
all 14919
spec 629 1 2310
spec 628 5 14921
spec 14920 112 14922
spec 14882 17 14923
mp 322 14924 2310
mp 14844 14925 2310
= 14680 17
imp 14927 89
all 14928
imp 14929 89
= 113 1312
imp 14931 89
all 14932
imp 14933 89
= 128 5936
imp 14935 89
all 14936
imp 14937 89
+ 5936 1
= 14939 5
imp 14940 89
all 14941
imp 14942 89
imp 14943 710
imp 14938 14944
imp 108 3832
imp 4271 14946
all 14947
spec 125 17 2310
spec 14948 14666 14949
spec 14945 5 14950
+ 17 446
= 14952 14666
spec 14932 446 2310
= 113 4559
spec 15 17 2310
spec 14955 446 14956
mp 14953 14954 14957
intro 14958
mp 14934 14951 14959
mp 14930 14960 2310
mp 117 14926 14961
= 4723 1706
imp 14963 89
all 14964
imp 14965 89
+ 1711 590
= 17 14967
imp 14968 89
all 14969
imp 14970 89
imp 14971 89
imp 14966 14972
imp 14973 89
imp 14008 277
imp 1701 14975
all 14976
all 14977
imp 14978 89
imp 14974 14979
imp 14980 89
imp 14981 89
all 14982
imp 14983 89
imp 14984 89
all 14985
imp 14986 89
spec 14985 1 2310
imp 807 14832
imp 948 14989
all 14990
all 14991
imp 14992 89
imp 14818 14993
imp 14994 89
spec 14800 17 2310
mp 14818 2310 2310
= 446 13917
imp 14998 89
all 14999
imp 15000 89
imp 15001 89
imp 13915 15002
imp 15003 89
= 127 13917
imp 15005 89
all 15006
imp 15007 89
imp 15008 89
imp 13915 15009
imp 15010 89
imp 15004 15011
imp 5725 15012
= 446 767
imp 15014 89
all 15015
imp 15016 89
imp 15017 89
imp 764 15018
imp 15019 89
imp 14899 15020
imp 1701 15021
all 15022
spec 15023 5 2310
spec 15013 1 15024
mp 948 15025 2310
* 380 798
s 15027
= 7 15028
imp 15029 89
all 15030
imp 15031 89
* 1 15028
+ 15033 5
= 1036 15034
imp 15035 89
all 15036
imp 15037 89
imp 15038 89
imp 15032 15039
imp 15040 89
imp 15041 15004
imp 5725 15042
imp 14008 14899
imp 1701 15044
all 15045
spec 15046 5 2310
spec 15043 1 15047
mp 948 15048 2310
mp 807 15049 2310
mp 14825 15026 15050
intro 15051
intro 15052
gen 15053
gen 15054
mp 14992 14997 15055
intro 15056
mp 14995 14996 15057
intro 15058
mp 14802 14988 15059
intro 15060
intro 15061
mp 14836 2310 2310
intro 15063
intro 15064
mp 14838 2310 15065
intro 15066
dne 15067
mp 14836 15062 15068
intro 15069
intro 14997
intro 15071
mp 14838 2310 15072
intro 15073
dne 15074
mp 14818 15070 15075
intro 15076
mp 14839 15077 2310
mp 14987 2310 15078
intro 15079
gen 15080
mp 14841 14962 15081
intro 15082
dne 15083
mp 14805 2310 15084
intro 15085
gen 15086
mp 14714 14792 15087
intro 15088
dne 15089
intro 15090
mp 14671 2310 2310
intro 15092
intro 15093
mp 14673 2310 15094
intro 15095
dne 15096
mp 14671 15091 15097
intro 15098
mp 14665 2310 2310
intro 15100
intro 15101
mp 14673 2310 15102
intro 15103
dne 15104
mp 14665 15099 15105
intro 15106
mp 14674 2310 2310
intro 15108
intro 15109
mp 14676 2310 15110
intro 15111
dne 15112
mp 14674 15107 15113
intro 15114
mp 326 2310 2310
intro 15116
intro 15117
mp 14676 2310 15118
intro 15119
dne 15120
mp 326 15115 15121
intro 15122
mp 14677 15123 2310
mp 14708 2310 15124
intro 15125
gen 15126
mp 14679 14695 15127
intro 15128
dne 15129
gen 15130
gen 15131
gen 15132
gen 15133
mp 791 14662 15134
intro 15135
imp 774 14832
imp 4389 15137
all 15138
all 15139
imp 15140 89
all 15141
imp 15142 89
imp 361 15143
all 15144
spec 15144 5 2310
spec 92 5 2310
mp 6562 15146 15147
intro 15148
= 169 636
imp 15150 89
all 15151
imp 15152 89
imp 15153 15137
all 15154
all 15155
imp 15156 89
all 15157
imp 15158 89
imp 501 15159
imp 15144 15160
all 15161
= 2 17
imp 15163 89
all 15164
imp 15165 89
imp 262 726
all 15167
all 15168
imp 15169 89
all 15170
imp 15171 89
imp 15166 15172
ind 15144
= 0 270
imp 15175 89
all 15176
imp 15177 89
imp 15178 89
imp 268 15179
imp 15180 89
imp 13647 15181
imp 262 15182
all 15183
all 15184
spec 15170 0 2310
= 740 0
imp 15187 89
all 15188
imp 15189 89
imp 97 6531
imp 15190 15191
spec 6540 0 6541
spec 15192 5 15193
mp 262 15194 2310
spec 97 5 2310
mp 15166 15195 15196
mp 6526 6527 15197
intro 15198
dne 15199
intro 15200
intro 15201
gen 15202
gen 15203
mp 15185 15186 15204
intro 15205
intro 15206
mp 15173 15174 15207
mp 361 2310 2310
= 169 638
imp 15210 89
all 15211
imp 15212 89
imp 807 613
imp 15213 15214
all 15215
all 15216
imp 15217 89
all 15218
imp 15219 89
imp 13924 89
all 15221
imp 774 89
all 15223
imp 15224 89
= 798 270
imp 15226 89
all 15227
imp 15228 89
imp 15229 89
imp 268 15230
imp 15231 89
imp 15232 89
all 15233
imp 15234 89
all 15235
spec 417 446 2310
spec 15236 127 15237
spec 15225 5 15238
imp 13985 14906
imp 852 15240
all 15241
all 15242
imp 15243 89
all 15244
imp 15245 89
* 636 446
s 15247
= 169 15248
imp 15249 89
all 15250
imp 15251 89
* 1 15248
+ 15253 17
= 5 15254
imp 15255 89
all 15256
imp 15257 89
imp 15258 89
imp 15252 15259
imp 15260 89
imp 15020 14906
imp 758 15262
all 15263
all 15264
imp 15265 89
imp 15261 15266
imp 15267 89
imp 15268 89
all 15269
= 313 446
imp 15271 89
all 15272
imp 15273 89
= 59 590
imp 15275 89
all 15276
imp 15277 89
imp 4573 15278
imp 326 15279
all 15280
* 638 590
s 15282
= 169 15283
imp 15284 89
all 15285
imp 15286 89
* 1 15283
+ 15288 17
= 5 15289
imp 15290 89
all 15291
imp 15292 89
imp 15293 89
imp 15287 15294
imp 15295 89
= 590 800
imp 15297 89
all 15298
imp 15299 89
imp 15300 89
imp 797 15301
imp 15302 89
= 112 800
imp 15304 89
all 15305
imp 15306 89
imp 15307 89
imp 797 15308
imp 15309 89
imp 15303 15310
imp 948 15311
all 15312
all 15313
imp 15314 89
imp 15296 15315
imp 15316 89
imp 15317 89
all 15318
imp 15319 89
imp 4573 15320
imp 15281 15321
imp 15274 15322
= 313 590
imp 15324 89
all 15325
imp 15326 89
= 59 597
imp 15328 89
all 15329
imp 15330 89
imp 361 15331
imp 326 15332
all 15333
= 5 14497
imp 15335 89
all 15336
imp 15337 89
imp 15338 89
imp 14496 15339
imp 15340 89
= 597 13978
imp 15342 89
all 15343
imp 15344 89
imp 15345 89
imp 13976 15346
imp 15347 89
= 112 13978
imp 15349 89
all 15350
imp 15351 89
imp 15352 89
imp 13976 15353
imp 15354 89
imp 15348 15355
imp 589 15356
all 15357
all 15358
imp 15359 89
imp 15341 15360
imp 15361 89
imp 15362 89
all 15363
imp 15364 89
imp 5449 15365
imp 15334 15366
imp 15327 15367
all 15368
= 765 599
imp 15370 89
all 15371
imp 15372 89
imp 15373 89
imp 596 15374
imp 15375 89
imp 15376 613
imp 589 15377
all 15378
all 15379
imp 15380 89
imp 585 15381
imp 15382 89
imp 15383 89
all 15384
imp 15385 89
imp 361 15386
imp 578 15387
imp 571 15388
all 15389
all 15390
spec 629 5 2310
spec 15391 112 15392
spec 15369 17 15393
spec 15323 1 15394
mp 441 15395 2310
= 8 597
imp 15397 89
all 15398
imp 15399 89
imp 15400 15278
imp 326 15401
spec 15402 1 2310
mp 326 15403 2310
= 128 590
imp 15405 89
all 15406
imp 15407 89
imp 3832 108
imp 4266 15409
spec 125 1 2310
spec 124 112 15411
spec 15410 446 15412
mp 445 15413 2310
mp 15408 15414 2310
mp 5449 15404 15415
intro 15416
intro 15417
gen 15418
mp 453 15396 15419
= 3089 127
imp 15421 89
all 15422
imp 15423 89
imp 13132 108
imp 14125 15425
spec 124 590 15411
spec 15426 112 15427
* 636 597
s 15429
= 7 15430
imp 15431 89
all 15432
imp 15433 89
* 1 15430
+ 15435 5
= 765 15436
imp 15437 89
all 15438
imp 15439 89
imp 15440 89
imp 15434 15441
imp 15442 89
= 8 765
imp 15444 89
all 15445
imp 15446 89
imp 15443 15447
= 8 798
imp 15449 89
all 15450
imp 15451 89
imp 807 15452
all 15453
= 8 1036
imp 15455 89
all 15456
imp 15457 89
imp 14485 15458
all 15459
all 15460
spec 634 590 2310
spec 15461 446 15462
spec 15454 17 15463
spec 15448 1 15464
mp 13924 15465 2310
mp 15400 15428 15466
mp 15424 15467 2310
mp 445 15420 15468
imp 14008 15310
imp 12570 15470
all 15471
all 15472
imp 15473 89
all 15474
imp 15475 89
spec 15474 1 2310
= 5 446
imp 15478 89
= 740 597
imp 15480 89
all 15481
imp 15482 89
= 590 14598
imp 15484 89
all 15485
imp 15486 89
imp 15487 89
imp 14597 15488
imp 15489 89
= 127 14598
imp 15491 89
all 15492
imp 15493 89
imp 15494 89
imp 14597 15495
imp 15496 89
imp 15490 15497
imp 15483 15498
= 446 13978
imp 15500 89
all 15501
imp 15502 89
imp 15503 89
imp 13976 15504
imp 15505 89
imp 15348 15506
imp 1116 15507
all 15508
spec 15509 5 2310
spec 15499 1 15510
mp 758 15511 2310
* 380 1036
s 15513
= 7 15514
imp 15515 89
all 15516
imp 15517 89
* 1 15514
+ 15519 5
= 1179 15520
imp 15521 89
all 15522
imp 15523 89
imp 15524 89
imp 15518 15525
imp 15526 89
imp 15527 15490
imp 15483 15528
imp 14032 15348
imp 1116 15530
all 15531
spec 15532 5 2310
spec 15529 1 15533
mp 758 15534 2310
mp 13985 15535 2310
mp 15020 15512 15536
intro 15537
spec 14128 446 14129
spec 14135 446 14136
mp 852 15540 2310
mp 6324 15539 15541
mp 15479 15542 2310
mp 758 15538 15543
mp 14906 2310 15544
intro 15545
* 6 765
s 15547
= 169 15548
imp 15549 89
all 15550
imp 15551 89
* 1 15548
+ 15553 17
= 127 15554
imp 15555 89
all 15556
imp 15557 89
imp 15558 89
imp 15552 15559
imp 15560 89
subst 6074 5 446 2310 6311
* 848 798
s 15563
= 7 15564
imp 15565 89
all 15566
imp 15567 89
* 1 15564
+ 15569 5
= 1036 15570
imp 15571 89
all 15572
imp 15573 89
imp 15574 89
imp 15568 15575
imp 15576 89
* 1022 765
s 15578
= 7 15579
imp 15580 89
all 15581
imp 15582 89
* 1 15579
+ 15584 5
= 127 15585
imp 15586 89
all 15587
imp 15588 89
imp 15589 89
imp 15583 15590
imp 15591 89
= 637 15564
imp 15593 89
all 15594
imp 15595 89
+ 15569 127
= 1036 15597
imp 15598 89
all 15599
imp 15600 89
imp 15601 89
imp 15596 15602
imp 15603 89
* 1022 1036
s 15605
= 1046 15606
imp 15607 89
all 15608
imp 15609 89
* 1 15606
+ 15611 446
= 1179 15612
imp 15613 89
all 15614
imp 15615 89
imp 15616 89
imp 15610 15617
imp 15618 89
= 7 15606
imp 15620 89
all 15621
imp 15622 89
+ 15611 5
= 1179 15624
imp 15625 89
all 15626
imp 15627 89
imp 15628 89
imp 15623 15629
imp 15630 89
imp 15631 11549
imp 15619 15632
* 1222 1179
s 15634
= 169 15635
imp 15636 89
all 15637
imp 15638 89
* 1 15635
+ 15640 17
= 1084 15641
imp 15642 89
all 15643
imp 15644 89
imp 15645 89
imp 15639 15646
imp 15647 89
= 7 15635
imp 15649 89
all 15650
imp 15651 89
+ 15640 5
= 1084 15653
imp 15654 89
all 15655
imp 15656 89
imp 15657 89
imp 15652 15658
imp 15659 89
imp 15660 104
imp 15648 15661
all 15662
* 380 1084
s 15664
= 169 15665
imp 15666 89
all 15667
imp 15668 89
* 1 15665
+ 15670 17
= 1047 15671
imp 15672 89
all 15673
imp 15674 89
imp 15675 89
imp 15669 15676
imp 15677 89
= 7 15665
imp 15679 89
all 15680
imp 15681 89
+ 15670 5
= 1047 15683
imp 15684 89
all 15685
imp 15686 89
imp 15687 89
imp 15682 15688
imp 15689 89
imp 15690 104
imp 15678 15691
all 15692
all 15693
= 1076 540
imp 15695 89
all 15696
imp 15697 89
imp 15698 89
imp 538 15699
imp 15700 89
= 1076 692
imp 15702 89
all 15703
imp 15704 89
imp 15705 89
imp 691 15706
imp 15707 89
imp 15708 104
imp 15701 15709
all 15710
all 15711
all 15712
spec 705 798 2310
spec 15713 765 15714
spec 15694 446 15715
spec 15663 112 15716
spec 15633 1 15717
mp 15604 15718 2310
mp 15577 15719 2310
subst 15592 112 1 15720 2310
intro 15721
* 6 1036
s 15723
= 169 15724
imp 15725 89
all 15726
imp 15727 89
* 1 15724
+ 15729 17
= 1179 15730
imp 15731 89
all 15732
imp 15733 89
imp 15734 89
imp 15728 15735
imp 15736 89
subst 12256 446 5 15562 12317
subst 15737 5 446 15738 2310
mp 15577 15722 15739
subst 15561 446 5 15562 15740
mp 14906 2310 15741
intro 15742
mp 15479 15546 15743
intro 15744
dne 15745
intro 15746
intro 15747
gen 15748
gen 15749
mp 15243 15477 15750
intro 15751
intro 15752
mp 15265 2310 2310
intro 15754
intro 15755
mp 15267 2310 15756
intro 15757
dne 15758
mp 15265 15753 15759
intro 15760
mp 15261 2310 2310
intro 15762
intro 15763
mp 15267 2310 15764
intro 15765
dne 15766
mp 15261 15761 15767
intro 15768
mp 15268 15769 2310
mp 15476 2310 15770
intro 15771
gen 15772
mp 15270 15469 15773
intro 15774
dne 15775
mp 15246 2310 15776
intro 15777
gen 15778
mp 15222 15239 15779
intro 15780
dne 15781
mp 15220 2310 15782
intro 15783
gen 15784
mp 15142 15209 15785
intro 15786
dne 15787
intro 15788
= 25 168
imp 15790 89
all 15791
imp 15792 89
imp 186 108
imp 15793 15794
spec 124 193 15411
spec 15795 17 15796
spec 102 1 2310
mp 102 15797 15798
mp 501 15799 2310
mp 361 15789 15800
intro 15801
intro 15802
gen 15803
mp 15162 15208 15804
mp 15145 15149 15805
intro 15806
intro 15807
intro 15808
gen 15809
gen 15810
gen 15811
gen 15812
mp 739 15136 15813
intro 15814
+ 548 5
= 15816 446
imp 15817 89
all 15818
imp 15819 89
imp 15820 89
imp 691 15821
imp 15822 89
+ 548 17
= 15824 446
imp 15825 89
all 15826
imp 15827 89
imp 15828 89
imp 538 15829
imp 15830 89
= 740 15248
imp 15832 89
all 15833
imp 15834 89
* 15248 1
+ 15836 112
= 15837 590
imp 15838 89
all 15839
imp 15840 89
imp 15841 89
imp 15835 15842
imp 15843 89
= 7 15248
imp 15845 89
all 15846
imp 15847 89
+ 15836 5
= 15849 590
imp 15850 89
all 15851
imp 15852 89
imp 15853 89
imp 15848 15854
imp 15855 89
imp 15856 4593
imp 15844 15857
* 15283 1
+ 15859 17
= 15860 597
imp 15861 89
all 15862
imp 15863 89
imp 15864 89
imp 15287 15865
imp 15866 89
= 7 15283
imp 15868 89
all 15869
imp 15870 89
+ 15859 5
= 15872 597
imp 15873 89
all 15874
imp 15875 89
imp 15876 89
imp 15871 15877
imp 15878 89
imp 15879 104
imp 15867 15880
all 15881
= 662 765
imp 15883 89
all 15884
imp 15885 89
imp 15886 89
imp 661 15887
imp 15888 89
= 386 765
imp 15890 89
all 15891
imp 15892 89
imp 15893 89
imp 384 15894
imp 15895 89
imp 15896 104
imp 15889 15897
all 15898
all 15899
spec 681 127 2310
spec 15900 263 15901
spec 15882 5 15902
spec 15858 1 15903
+ 15253 5
= 590 15905
imp 15906 89
all 15907
imp 15908 89
imp 15909 89
imp 15848 15910
imp 15911 89
imp 15912 15856
* 592 1
+ 15914 5
= 15915 597
imp 15916 89
all 15917
imp 15918 89
imp 15919 89
imp 596 15920
imp 15921 89
imp 606 15922
all 15923
= 765 270
imp 15925 89
all 15926
imp 15927 89
imp 15928 89
imp 268 15929
imp 15930 89
= 400 765
imp 15932 89
all 15933
imp 15934 89
imp 15935 89
imp 268 15936
imp 15937 89
imp 15931 15938
all 15939
all 15940
spec 686 127 2310
spec 15941 112 15942
spec 15924 17 15943
spec 15913 5 15944
mp 547 15945 2310
mp 15831 15904 15946
spec 15913 1 15944
mp 699 15948 2310
mp 15823 15947 15949
intro 15950
intro 15951
gen 15952
gen 15953
gen 15954
gen 15955
gen 15956
mp 706 15815 15957
intro 15958
mp 268 2310 2310
intro 15960
intro 15961
mp 276 2310 15962
intro 15963
dne 15964
mp 268 2310 15965
mp 274 2310 2310
intro 15967
intro 15968
mp 276 2310 15969
intro 15970
dne 15971
spec 15826 1 2310
* 506 5
+ 15974 17
= 15975 1
subst 12321 127 270 2310 12459
= 15975 42
= 548 539
spec 66 264 2310
spec 15979 1 15980
refl 400
law 15982
subst 15978 399 269 15981 15983
subst 15976 270 127 15977 15984
mp 401 15973 15985
intro 15986
mp 15828 2310 15987
intro 15988
gen 15989
mp 273 15972 15990
intro 15991
dne 15992
mp 404 15966 15993
intro 15994
intro 15995
gen 15996
gen 15997
gen 15998
gen 15999
mp 687 15959 16000
intro 16001
imp 648 89
all 16003
+ 643 17
= 644 16005
= 3728 4559
imp 16007 11484
spec 12443 17 12444
spec 16008 643 16009
+ 8201 127
= 16011 1
+ 6986 112
+ 8201 112
= 16013 16014
imp 361 4593
imp 121 16016
spec 214 5 2310
spec 16017 1 16018
= 740 638
imp 16020 89
all 16021
imp 16022 89
= 637 848
imp 16024 89
all 16025
imp 16026 89
+ 952 112
= 16028 590
+ 6986 127
= 16030 590
imp 16031 204
imp 16029 16032
imp 16027 16033
= 1046 1022
imp 16035 89
all 16036
imp 16037 89
+ 1120 127
= 16039 597
+ 9143 446
= 16041 597
imp 16042 204
imp 16040 16043
imp 16038 16044
all 16045
= 4723 1222
imp 16047 89
all 16048
imp 16049 89
+ 1705 446
= 16051 765
+ 8461 17
= 16053 765
imp 16054 204
imp 16052 16055
imp 16050 16056
all 16057
all 16058
+ 1223 112
= 16060 798
* 1222 1
+ 16062 17
= 16063 798
imp 16064 204
imp 16061 16065
imp 5188 16066
all 16067
all 16068
all 16069
= 644 1036
= 647 1036
imp 16072 204
imp 16071 16073
imp 642 16074
all 16075
all 16076
all 16077
all 16078
spec 656 446 2310
spec 16079 127 16080
spec 16070 17 16081
spec 16059 112 16082
spec 16046 1 16083
spec 16034 5 16084
mp 16023 16085 2310
mp 648 16086 2310
mp 645 16087 2310
mp 108 16019 16088
= 16011 590
= 16013 590
imp 16091 361
imp 16090 16092
imp 4636 16093
+ 1120 446
= 16095 597
+ 9143 127
= 16097 597
imp 16098 204
imp 16096 16099
imp 4830 16100
all 16101
+ 1705 590
= 16103 765
imp 16104 16055
imp 4987 16105
all 16106
all 16107
spec 16070 112 16081
spec 16108 17 16109
spec 16102 5 16110
spec 16094 1 16111
mp 642 16112 2310
mp 645 16113 2310
mp 648 16114 2310
mp 204 16089 16115
subst 6074 5 1 16116 6311
subst 4594 1 5 16117 4603
refl 16005
law 16119
subst 16015 5 1 16118 16120
= 1 16028
refl 647
law 16123
subst 16122 647 446 2310 16124
subst 12305 647 16005 16121 16125
subst 16012 446 16005 16126 2310
mp 16006 16010 16127
mp 5801 2310 16128
intro 16129
gen 16130
mp 16004 2310 16131
intro 16132
dne 16133
mp 37 2310 16134
intro 16135
gen 16136
mp 665 2310 16137
intro 16138
dne 16139
intro 16140
mp 673 2310 2310
intro 16142
intro 16143
mp 675 2310 16144
intro 16145
dne 16146
mp 673 16141 16147
intro 16148
mp 384 2310 2310
intro 16150
intro 16151
mp 675 2310 16152
intro 16153
dne 16154
mp 384 16149 16155
intro 16156
mp 676 16157 2310
intro 16158
mp 666 2310 2310
intro 16160
intro 16161
mp 668 2310 16162
intro 16163
dne 16164
mp 666 16159 16165
intro 16166
mp 661 2310 2310
intro 16168
intro 16169
mp 668 2310 16170
intro 16171
dne 16172
mp 661 16167 16173
intro 16174
mp 669 16175 2310
intro 16176
intro 16177
gen 16178
gen 16179
gen 16180
gen 16181
mp 682 16002 16182
intro 16183
s 16011
+ 16185 1
= 16186 16011
imp 16187 89
all 16188
imp 16189 89
spec 181 644 2310
+ 16028 1
= 16192 16011
imp 16193 89
all 16194
imp 16195 89
= 16186 16028
imp 16197 89
all 16198
imp 16199 89
+ 8204 446
s 16201
+ 16202 1
+ 8200 127
= 16203 16204
imp 16205 89
all 16206
imp 16207 89
+ 16204 1
= 16209 5
imp 16210 89
all 16211
imp 16212 89
= 16203 5
imp 16214 89
all 16215
imp 16216 89
imp 16213 16217
imp 16208 16218
* 1022 127
+ 16220 590
s 16221
+ 16222 1
= 16223 17
imp 16224 89
all 16225
imp 16226 89
= 16223 5
imp 16228 89
all 16229
imp 16230 89
imp 108 16231
imp 16227 16232
all 16233
s 644
spec 125 16235 2310
spec 16234 647 16236
spec 16219 644 16237
+ 8201 638
+ 16239 1
= 16240 16028
imp 16241 89
all 16242
imp 16243 89
= 16186 16239
imp 16245 89
all 16246
imp 16247 89
+ 8204 848
= 16203 16249
imp 16250 89
all 16251
imp 16252 89
+ 16249 1
= 16254 5
imp 16255 89
all 16256
imp 16257 89
imp 16258 16217
imp 16253 16259
+ 643 636
spec 16234 16261 16236
spec 16260 647 16262
+ 8201 636
+ 16264 1
= 16265 16239
imp 16266 89
all 16267
imp 16268 89
= 16186 16264
imp 16270 89
all 16271
imp 16272 89
+ 8204 638
= 16203 16274
imp 16275 89
all 16276
imp 16277 89
+ 16274 1
= 16279 5
imp 16280 89
all 16281
imp 16282 89
imp 16283 16217
imp 16278 16284
+ 643 380
spec 16234 16286 16236
spec 16285 16261 16287
= 16235 16286
= 16185 1
imp 16290 16217
spec 110 16235 2310
spec 16291 16286 16292
= 1 16264
addS 643 112
law 16295
refl 16286
law 16297
subst 16294 16286 16235 16296 16298
mp 16289 16293 16299
mp 16273 16288 16300
+ 8201 1
= 16302 8201
imp 16303 89
all 16304
imp 16305 89
+ 8204 1
= 16307 8204
imp 16308 89
all 16309
imp 16310 89
+ 8204 5
= 16279 16312
imp 16313 89
all 16314
imp 16315 89
imp 5817 16316
imp 16311 16317
+ 16220 1
= 16319 16220
imp 16320 89
all 16321
imp 16322 89
+ 16220 17
+ 16324 1
+ 16220 5
= 16325 16326
imp 16327 89
all 16328
imp 16329 89
imp 108 16330
imp 16323 16331
all 16332
+ 14300 1
= 16334 112
imp 16335 89
all 16336
imp 16337 89
+ 14300 17
+ 16339 1
= 16340 135
imp 16341 89
all 16342
imp 16343 89
imp 108 16344
imp 16338 16345
all 16346
all 16347
spec 144 643 2310
spec 16348 643 16349
spec 16333 380 16350
spec 16318 636 16351
spec 92 643 2310
mp 16306 16352 16353
mp 642 16354 2310
mp 16269 16301 16355
mp 16248 16263 16356
+ 952 1
= 16358 16028
imp 16359 89
all 16360
imp 16361 89
= 16240 952
imp 16363 89
all 16364
imp 16365 89
= 16254 8200
imp 16367 89
all 16368
imp 16369 89
+ 8200 1
= 16371 5
imp 16372 89
all 16373
imp 16374 89
imp 16375 16258
imp 16370 16376
+ 16220 1022
+ 16378 1
= 16379 17
imp 16380 89
all 16381
imp 16382 89
= 16379 5
imp 16384 89
all 16385
imp 16386 89
imp 108 16387
imp 16383 16388
all 16389
spec 125 16261 2310
spec 16390 646 16391
spec 16377 647 16392
* 638 168
+ 16394 1
= 16395 952
imp 16396 89
all 16397
imp 16398 89
= 16240 16394
imp 16400 89
all 16401
imp 16402 89
* 848 380
= 16254 16404
imp 16405 89
all 16406
imp 16407 89
+ 16404 1
= 16409 5
imp 16410 89
all 16411
imp 16412 89
imp 16413 16258
imp 16408 16414
* 636 6
spec 16390 16416 16391
spec 16415 646 16417
= 16261 16416
= 16239 1
imp 16420 16258
spec 110 16261 2310
spec 16421 16416 16422
= 1 16394
mulS 636 5
law 16425
refl 16416
law 16427
subst 16424 16416 16261 16426 16428
mp 16419 16423 16429
mp 16403 16418 16430
= 16409 1120
imp 16432 89
all 16433
imp 16434 89
imp 6531 16435
imp 13291 16436
= 1023 1022
imp 16438 89
all 16439
imp 16440 89
+ 6989 1
= 16442 1705
imp 16443 89
all 16444
imp 16445 89
imp 108 16446
imp 16441 16447
all 16448
* 1222 17
+ 16450 1
= 16451 148
imp 16452 89
all 16453
imp 16454 89
imp 108 16455
imp 5689 16456
all 16457
all 16458
spec 157 636 2310
spec 16459 636 16460
spec 16449 6 16461
spec 16437 1 16462
mp 13287 16463 13325
mp 186 16464 2310
mp 16399 16431 16465
mp 16366 16393 16466
= 647 647
spec 16360 17 2310
mp 16468 16469 16124
intro 16470
mp 16362 16467 16471
mp 16244 16357 16472
mp 16200 16238 16473
= 647 644
= 16028 1
imp 16476 16213
spec 110 647 2310
spec 16477 644 16478
= 1 16011
refl 644
law 16481
subst 16480 644 446 2310 16482
subst 16476 446 644 16483 2310
mp 16475 16479 16484
mp 16196 16474 16485
mp 16190 16191 16486
intro 16487
imp 204 89
spec 236 1 2310
spec 235 5 16490
mp 16489 16491 2310
mp 186 16488 16492
intro 16493
dne 16494
intro 16495
intro 16496
intro 16497
gen 16498
gen 16499
gen 16500
gen 16501
gen 16502
gen 16503
mp 657 16184 16504
intro 16505
+ 5 269
= 16507 127
spec 4264 269 2310
* 5 506
+ 17 16510
= 16511 1
spec 2309 269 2311
subst 16512 270 127 15977 16513
mp 16508 16509 16514
intro 16515
mp 4266 2310 16516
intro 16517
gen 16518
mp 273 15972 16519
intro 16520
dne 16521
intro 16522
gen 16523
gen 16524
gen 16525
gen 16526
mp 635 16506 16527
intro 16528
* 6 446
s 16530
* 16531 1
* 15248 17
s 16533
= 16532 16534
imp 16535 89
all 16536
imp 16537 89
imp 2216 16538
all 16539
imp 16540 89
all 16541
imp 204 450
imp 326 16543
all 16544
* 6 590
s 16546
* 16547 1
* 13911 17
s 16549
= 16548 16550
imp 16551 89
all 16552
imp 16553 89
imp 501 16554
all 16555
imp 16556 89
all 16557
imp 16558 89
imp 16545 16559
imp 441 16560
spec 520 17 2310
spec 16561 5 16562
mp 571 16563 2310
mp 578 16564 2310
+ 15253 112
= 5 16566
imp 16567 89
all 16568
imp 16569 89
imp 16570 89
imp 15835 16571
imp 16572 89
imp 774 14906
imp 758 16574
all 16575
all 16576
imp 16577 89
imp 16573 16578
imp 16579 89
imp 16580 89
all 16581
imp 16582 89
s 15974
* 505 446
+ 16585 17
* 16584 16586
+ 446 16587
= 16588 540
imp 16589 89
all 16590
imp 16591 89
imp 16592 89
imp 538 16593
imp 16594 89
* 15283 112
s 16596
* 15282 597
+ 16598 127
* 16597 16599
+ 597 16600
= 16601 599
imp 16602 89
all 16603
imp 16604 89
imp 16605 89
imp 596 16606
imp 16607 89
imp 606 16608
imp 589 16609
all 16610
all 16611
imp 16612 89
imp 16595 16613
imp 16614 89
s 399
* 263 127
+ 16617 5
* 16616 16618
+ 127 16619
spec 16581 16620 2310
= 25 505
imp 16622 89
all 16623
imp 16624 89
imp 121 14134
spec 175 5 2310
spec 16626 263 16627
= 128 505
imp 16629 89
all 16630
imp 16631 89
= 25 127
imp 16633 89
all 16634
imp 16635 89
= 113 446
imp 16637 89
all 16638
imp 16639 89
imp 3832 121
imp 16640 16641
imp 108 710
imp 4394 16643
all 16644
spec 125 5 2310
spec 16645 112 16646
spec 16642 263 16647
mp 16636 16648 2310
+ 13810 1
= 16650 505
imp 16651 89
all 16652
imp 16653 89
= 128 13810
imp 16655 89
all 16656
imp 16657 89
* 51 446
= 2615 16659
imp 16660 89
all 16661
imp 16662 89
+ 16659 1
= 16664 5
imp 16665 89
all 16666
imp 16667 89
imp 16668 3832
imp 16663 16669
= 1030 17
imp 16671 89
all 16672
imp 16673 89
imp 108 3884
imp 16674 16675
all 16676
spec 125 112 2310
spec 16677 8231 16678
spec 16670 263 16679
= 112 8231
imp 11549 3832
spec 110 112 2310
spec 16682 8231 16683
= 1 13810
spec 56 112 2310
refl 8231
law 16687
subst 16685 8231 112 16686 16688
mp 16681 16684 16689
mp 16658 16680 16690
= 16664 643
imp 16692 89
all 16693
imp 16694 89
imp 3832 16695
imp 12893 16696
= 313 638
imp 16698 89
all 16699
imp 16700 89
+ 8228 1
= 16702 952
imp 16703 89
all 16704
imp 16705 89
imp 108 16706
imp 16701 16707
all 16708
= 16702 148
imp 16710 89
all 16711
imp 16712 89
imp 108 16713
imp 571 16714
all 16715
all 16716
spec 157 51 2310
spec 16717 168 16718
spec 16709 112 16719
spec 16697 112 16720
mp 12889 16721 12902
spec 92 112 2310
mp 6139 16722 16723
mp 16654 16691 16724
mp 16632 16649 16725
mp 16625 16628 16726
mp 538 2310 16727
* 1 16618
+ 16729 127
* 16730 264
+ 16731 5
= 16620 16732
spec 16590 16730 2310
s 548
* 16735 16586
+ 446 16736
* 1 16586
+ 16738 446
* 16739 506
+ 16740 17
= 16737 16741
s 15836
* 15247 590
+ 16744 5
* 16743 16745
+ 590 16746
* 1 16745
+ 16748 590
* 16749 15248
+ 16750 5
= 16747 16751
all 16752
s 15859
* 15282 17
+ 16755 5
* 16754 16756
+ 17 16757
* 1 16756
+ 16759 17
* 16760 15283
+ 16761 5
= 16758 16762
all 16763
all 16764
spec 533 263 2310
spec 16765 127 16766
spec 16753 5 16767
spec 16742 1 16768
mp 16733 16734 16769
intro 16770
mp 16592 16728 16771
intro 16772
mp 16595 2310 16773
= 15914 16600
imp 16775 89
all 16776
imp 16777 89
* 14460 1
= 16779 5
imp 16780 89
all 16781
imp 16782 89
+ 765 5
= 16784 14497
imp 16785 89
all 16786
imp 16787 89
imp 16788 89
imp 14496 16789
imp 16790 89
imp 16783 16791
imp 14504 16792
+ 16744 112
* 16534 16794
= 169 14506
imp 16796 89
all 16797
imp 16798 89
+ 14511 17
= 798 16800
imp 16801 89
all 16802
imp 16803 89
imp 16804 89
imp 16799 16805
imp 16806 89
* 14506 1
= 16808 5
imp 16809 89
all 16810
imp 16811 89
+ 798 5
= 16813 16800
imp 16814 89
all 16815
imp 16816 89
imp 16817 89
imp 16799 16818
imp 16819 89
imp 16812 16820
imp 16807 16821
all 16822
= 169 15028
imp 16824 89
all 16825
imp 16826 89
+ 15033 17
= 1036 16828
imp 16829 89
all 16830
imp 16831 89
imp 16832 89
imp 16827 16833
imp 16834 89
* 15028 1
= 16836 5
imp 16837 89
all 16838
imp 16839 89
+ 1036 5
= 16841 16828
imp 16842 89
all 16843
imp 16844 89
imp 16845 89
imp 16827 16846
imp 16847 89
imp 16840 16848
imp 16835 16849
all 16850
all 16851
= 1179 540
imp 16853 89
all 16854
imp 16855 89
imp 16856 89
imp 538 16857
imp 16858 89
+ 1179 5
= 16860 540
imp 16861 89
all 16862
imp 16863 89
imp 16864 89
imp 538 16865
imp 16866 89
imp 552 16867
imp 16859 16868
all 16869
all 16870
all 16871
spec 566 590 2310
spec 16872 446 16873
spec 16852 5 16874
spec 16823 1 16875
spec 16793 16795 16876
mp 606 16877 2310
= 15914 16597
imp 16879 89
all 16880
imp 16881 89
* 848 597
s 16883
* 16884 127
s 16885
= 16779 16886
imp 16887 89
all 16888
imp 16889 89
* 16886 5
= 16779 16891
imp 16892 89
all 16893
imp 16894 89
imp 16890 16895
= 16808 17
imp 16897 89
all 16898
imp 16899 89
= 16808 69
imp 16901 89
all 16902
imp 16903 89
imp 16900 16904
all 16905
spec 346 16531 2310
spec 16906 16534 16907
spec 16896 16794 16908
* 6 597
s 16910
* 16911 1
= 16912 16886
imp 16913 89
all 16914
imp 16915 89
imp 3879 16916
spec 16917 5 2310
mp 589 16918 2310
mp 16882 16909 16919
mp 16778 16878 16920
intro 16921
intro 16922
gen 16923
gen 16924
mp 16612 16774 16925
intro 16926
mp 16615 16621 16927
intro 16928
mp 16583 2310 16929
intro 16930
gen 16931
mp 16542 16565 16932
intro 16933
dne 16934
intro 16935
intro 16936
intro 16937
gen 16938
gen 16939
gen 16940
gen 16941
mp 630 16529 16942
intro 16943
mp 538 2310 2310
intro 16945
intro 16946
mp 546 2310 16947
intro 16948
dne 16949
mp 538 2310 16950
mp 544 2310 2310
intro 16952
intro 16953
mp 546 2310 16954
intro 16955
dne 16956
+ 590 17
= 16958 16566
imp 16959 89
all 16960
imp 16961 89
= 15836 17
imp 16963 89
all 16964
+ 15288 127
= 1457 16966
imp 16967 89
all 16968
imp 16969 89
* 8 15248
+ 16971 112
= 16958 16972
spec 16968 8 2310
* 18 15283
+ 16975 127
= 4559 16976
* 5 15248
+ 16978 112
subst 12143 590 16979 2310 12252
* 17 15283
+ 16981 127
+ 16982 1
= 16983 16976
* 15283 5
= 1 16985
refl 15836
law 16987
subst 16986 15836 17 2310 16988
subst 5824 17 15836 16989 5826
+ 16982 16985
= 16991 1
* 1 9412
+ 9931 112
+ 9413 16994
+ 5 16995
+ 9964 16996
+ 16993 16997
+ 1 16998
= 1 16976
= 16976 1
+ 9413 9931
+ 5 17002
+ 9964 17003
+ 16993 17004
+ 1 17005
+ 17006 112
+ 9434 8216
+ 17 17008
+ 9966 17009
+ 10697 17010
+ 5 17011
+ 17012 127
= 17013 1
+ 17005 112
+ 1 17015
+ 17011 127
+ 5 17017
= 17018 8
= 17017 1
+ 17004 112
+ 16993 17021
+ 17010 127
+ 10697 17023
+ 10697 1
= 17024 17025
= 17023 1
+ 17003 112
+ 9964 17028
+ 17009 127
+ 9966 17030
+ 9966 1
= 17031 17032
= 17030 1
+ 17002 112
+ 5 17035
+ 17008 127
+ 17 17037
= 17038 25
+ 17008 1
+ 8216 1
+ 9434 17041
= 17040 17042
+ 9571 5
+ 17044 1
+ 9571 8
= 17045 17046
all 17047
spec 23 9413 2310
spec 17048 9931 17049
spec 17043 112 17050
refl 17036
law 17052
subst 17039 17035 16995 17051 17053
+ 17009 1
+ 17 17040
= 17055 17056
+ 112 8
= 159 17058
all 17059
spec 23 5 2310
spec 17060 17002 17061
spec 17057 112 17062
subst 17034 17036 16996 17054 17063
refl 17029
law 17065
subst 17033 17028 16996 17064 17066
+ 17010 1
+ 9966 17055
= 17068 17069
+ 10112 5
+ 17071 1
+ 10112 8
= 17072 17073
all 17074
spec 23 9964 2310
spec 17075 17003 17076
spec 17070 112 17077
subst 17027 17029 16997 17067 17078
refl 17022
law 17080
subst 17026 17021 16997 17079 17081
+ 17011 1
+ 10697 17068
= 17083 17084
+ 10703 5
+ 17086 1
+ 10703 8
= 17087 17088
all 17089
spec 23 16993 2310
spec 17090 17004 17091
spec 17085 112 17092
subst 17020 17022 16998 17082 17093
refl 17016
law 17095
subst 17019 17015 16998 17094 17096
+ 17012 1
+ 5 17083
= 17098 17099
spec 23 1 2310
spec 22 17005 17101
spec 17100 112 17102
subst 17014 17016 16999 17097 17103
= 16976 3728
= 16975 1
+ 9412 446
+ 51 17107
* 13 17108
+ 5 17
+ 9404 590
+ 51 17111
* 17110 17112
= 17113 1
+ 16993 9964
+ 1 17115
+ 17116 17003
+ 10697 9966
+ 5 17118
+ 17119 17009
= 17120 1
+ 17115 17003
+ 1 17122
+ 17118 17009
+ 5 17124
= 17125 8
+ 17118 1
+ 10697 17032
= 17127 17128
spec 17090 9964 17091
spec 17129 17003 17130
refl 17123
law 17132
subst 17126 17122 17005 17131 17133
+ 17119 1
+ 5 17127
= 17135 17136
spec 22 17115 17101
spec 17137 17003 17138
subst 17121 17123 17006 17134 17139
* 1 17108
* 5 17108
+ 17141 17142
* 5 17112
* 17 17112
+ 17144 17145
= 17146 1
+ 17116 17142
+ 17119 17145
= 17149 17135
= 17145 1
* 5 17107
+ 6852 17152
* 17 51
* 17 17111
+ 17154 17155
= 17156 1
+ 5 17152
+ 17 17155
= 17159 25
+ 9404 1
* 17 17161
+ 9434 70
= 17162 17163
spec 10645 9412 10646
spec 17164 446 17165
refl 17158
law 17167
subst 17160 17152 17002 17166 17168
+ 1 17155
= 17156 17170
spec 53 5 2310
refl 17153
law 17173
subst 17171 6852 5 17172 17174
subst 17157 17158 17003 17169 17175
* 17 313
+ 17154 70
= 17177 17178
spec 10645 51 10646
spec 17179 17107 17180
subst 17151 17153 17003 17176 17181
refl 17148
law 17183
subst 17150 17142 17003 17182 17184
+ 1 17145
= 17146 17186
= 17144 1
* 1 17107
+ 52 17189
* 5 17111
+ 6852 17191
= 17192 1
+ 1 17189
+ 5 17191
= 17195 8
* 5 17161
+ 10697 59
= 17197 17198
spec 74 1 2310
spec 73 9412 17200
spec 17199 446 17201
refl 17194
law 17203
subst 17196 17189 17115 17202 17204
+ 1 17191
= 17192 17206
refl 17190
law 17208
subst 17207 52 1 6855 17209
subst 17193 17194 17116 17205 17210
* 5 313
+ 6852 59
= 17212 17213
spec 73 51 17200
spec 17214 17107 17215
subst 17188 17190 17116 17211 17216
refl 17143
law 17218
subst 17187 17141 17116 17217 17219
subst 17147 17148 17117 17185 17220
* 17110 1
+ 59 70
= 17222 17223
spec 80 1 2310
spec 79 5 17225
spec 17224 17108 17226
subst 17114 17143 17117 17221 17227
subst 17114 17117 17006 17140 17228
* 13 15248
* 17110 15283
= 17231 17222
= 15283 1
+ 17107 51
+ 17111 51
= 17235 1
+ 9412 3681
+ 9404 313
+ 51 17161
= 17238 17239
+ 9436 8
+ 9436 1
+ 5 17242
= 17241 17243
all 17244
spec 34 9412 2310
spec 17245 51 17246
spec 17240 446 17247
+ 9412 2023
+ 9404 2747
= 17250 17161
refl 17249
law 17252
subst 17251 2023 3681 7985 17253
+ 17111 1
+ 9404 1030
= 17255 17256
+ 9436 5
+ 17258 1
= 17259 17241
all 17260
spec 23 9412 2310
spec 17261 446 17262
spec 17257 51 17263
subst 17236 17249 17237 17254 17264
subst 17236 17237 17108 17248 17265
s 17107
= 1 17235
+ 17107 0
s 17269
+ 17111 0
s 17271
= 17272 193
add0 17107
law 17274
refl 17270
law 17276
subst 17273 17269 17107 17275 17277
addS 17107 0
law 17279
subst 17236 17270 17267 17278 17280
refl 17234
law 17282
subst 17268 17234 17267 17281 17283
= 15283 193
= 15282 1
* 3678 446
* 3681 590
= 17288 1
+ 446 9412
spec 7983 9412 7984
+ 16659 9412
* 51 590
+ 17293 9404
+ 1 9404
= 17294 17295
spec 56 446 2310
refl 17292
law 17298
subst 17296 16659 446 17297 17299
= 10652 10654
spec 8306 127 8307
spec 17301 446 17302
subst 17289 17292 17290 17300 17303
subst 17289 17290 17107 17291 17304
= 15282 8271
refl 15247
law 17307
subst 17306 636 3678 5432 17308
subst 17286 17287 17107 17305 17309
refl 15248
law 17311
subst 17285 15247 17107 17310 17312
subst 17233 17267 17234 17284 17313
subst 17233 17234 17108 17266 17314
refl 17230
law 17316
subst 17232 15248 17108 17315 17317
= 16975 15288
refl 16971
law 17320
subst 17319 8 13 2312 17321
subst 17106 17230 17109 17318 17322
subst 17106 17109 17006 17229 17323
refl 16972
law 17325
subst 17105 16971 17006 17324 17326
subst 17001 17007 16999 17104 17327
subst 17000 16972 16999 17328 17326
+ 16996 17116
+ 8216 127
+ 9434 17331
+ 17 17332
+ 17333 17119
= 17334 1
+ 9964 16995
+ 16993 17336
+ 1 17337
+ 5 17338
+ 9966 17332
+ 10697 17340
+ 5 17341
+ 17 17342
= 17343 1
+ 5 17337
+ 1 17345
+ 17 17341
+ 5 17347
= 17348 8
= 17347 1
+ 5 17336
+ 16993 17351
+ 17 17340
+ 10697 17353
= 17354 17025
+ 17 17032
+ 9966 25
= 17356 17357
+ 5 113
= 17058 17359
all 17360
spec 34 5 2310
spec 17361 9964 17362
spec 17358 16995 17363
refl 17352
law 17365
subst 17355 17351 16997 17364 17366
+ 17 17025
+ 10697 25
= 17368 17369
spec 17361 16993 17362
spec 17370 17336 17371
subst 17350 17352 16998 17367 17372
refl 17346
law 17374
subst 17349 17345 16998 17373 17375
spec 17361 1 17362
spec 32 17337 17377
subst 17344 17346 16999 17376 17378
+ 16995 17116
+ 5 17380
+ 17332 17119
+ 17 17382
= 17383 25
= 17382 1
+ 9964 16994
+ 16993 17386
+ 1 17387
+ 9413 17388
+ 9966 17331
+ 10697 17390
+ 5 17391
+ 9434 17392
= 17393 1
+ 9413 17387
+ 1 17395
+ 9434 17391
+ 5 17397
= 17398 8
= 17397 1
+ 9413 17386
+ 16993 17401
+ 9434 17390
+ 10697 17403
= 17404 17025
+ 9434 17032
+ 9434 1
+ 9966 17407
= 17406 17408
+ 9571 1
+ 5 17410
= 17046 17411
all 17412
spec 34 9413 2310
spec 17413 9964 17414
spec 17409 16994 17415
refl 17402
law 17417
subst 17405 17401 17336 17416 17418
+ 9434 17025
+ 10697 17407
= 17420 17421
spec 17413 16993 17414
spec 17422 17386 17423
subst 17400 17402 17337 17419 17424
refl 17396
law 17426
subst 17399 17395 17337 17425 17427
+ 9434 8
+ 5 17407
= 17429 17430
spec 17413 1 17414
spec 17431 17387 17432
subst 17394 17396 17338 17428 17433
+ 16994 17116
+ 9413 17435
+ 17331 17119
+ 9434 17437
= 17438 17407
= 17437 1
+ 9964 112
+ 16993 17441
+ 1 17442
+ 9931 17443
+ 9966 127
+ 10697 17445
+ 5 17446
+ 8216 17447
= 17448 1
+ 9931 17442
+ 1 17450
+ 8216 17446
+ 5 17452
= 17453 8
= 17452 1
+ 9931 17441
+ 16993 17456
+ 8216 17445
+ 10697 17458
= 17459 17025
+ 8216 17032
+ 9966 17041
= 17461 17462
+ 8336 8
+ 5 8352
= 17464 17465
all 17466
spec 34 9931 2310
spec 17467 9964 17468
spec 17463 112 17469
refl 17457
law 17471
subst 17460 17456 17386 17470 17472
+ 8216 17025
+ 10697 17041
= 17474 17475
spec 17467 16993 17468
spec 17476 17441 17477
subst 17455 17457 17387 17473 17478
refl 17451
law 17480
subst 17454 17450 17387 17479 17481
+ 8216 8
+ 5 17041
= 17483 17484
spec 17467 1 17468
spec 17485 17442 17486
subst 17449 17451 17388 17482 17487
+ 112 17116
+ 9931 17489
+ 127 17119
+ 8216 17491
= 17492 17041
= 17491 1
+ 112 17115
+ 1 17495
+ 127 17118
+ 5 17497
= 17498 8
= 17497 1
+ 112 9964
+ 16993 17501
+ 127 9966
+ 10697 17503
= 17504 17025
spec 3729 9964 3730
refl 17502
law 17507
subst 17505 17501 17441 17506 17508
+ 127 17025
+ 10697 128
= 17510 17511
spec 3757 16993 3758
spec 17512 9964 17513
subst 17500 17502 17442 17509 17514
refl 17496
law 17516
subst 17499 17495 17442 17515 17517
+ 5 128
= 8380 17519
spec 3757 1 3758
spec 17520 17115 17521
subst 17494 17496 17443 17518 17522
refl 17490
law 17524
subst 17493 17489 17443 17523 17525
+ 17331 1
+ 8216 128
= 17527 17528
+ 8336 5
+ 17530 1
= 17531 17464
all 17532
spec 23 9931 2310
spec 17533 112 17534
spec 17529 17116 17535
subst 17440 17490 17444 17526 17536
subst 17440 17444 17388 17488 17537
refl 17436
law 17539
subst 17439 17435 17388 17538 17540
+ 17332 1
+ 9434 17527
= 17542 17543
spec 17048 16994 17049
spec 17544 17116 17545
subst 17385 17436 17389 17541 17546
subst 17385 17389 17338 17434 17547
refl 17381
law 17549
subst 17384 17380 17338 17548 17550
+ 17333 1
+ 17 17542
= 17552 17553
spec 17060 16995 17061
spec 17554 17116 17555
subst 17335 17381 17339 17551 17556
subst 17335 17339 16999 17379 17557
+ 16996 15836
+ 17333 16985
= 17560 17552
= 16985 1
* 17108 1
* 17112 5
= 17564 1
* 17107 1
+ 55 17566
* 17111 5
+ 244 17568
= 17569 1
+ 1 17566
+ 5 17568
= 17572 8
= 17568 1
* 9412 1
+ 17575 9973
* 9404 5
+ 17577 9975
= 17578 1
+ 16993 9973
+ 10697 9975
= 17581 17025
refl 17580
law 17583
subst 17582 9973 9964 9979 17584
= 17578 10661
= 17577 1
* 127 9964
* 446 9966
= 17589 1
* 10015 446
* 9931 1
* 5 9973
= 17592 17593
spec 85 127 9970
spec 17594 446 17595
* 9914 446
* 9895 590
= 17598 8271
= 9973 9964
spec 66 127 2310
spec 17600 1 17601
refl 17597
law 17603
subst 17599 9914 10015 17602 17604
= 1 17598
spec 10363 1 10364
spec 9898 446 17607
subst 17606 17597 17588 17608 17604
subst 17590 17597 17591 17605 17609
subst 17590 17591 16993 17596 17610
* 127 9973
* 446 9975
= 17613 9973
refl 17612
law 17615
subst 17614 9973 9964 9979 17616
spec 10869 1 10870
subst 17587 17612 17588 17617 17618
subst 17587 17588 16993 17611 17619
refl 17576
law 17621
subst 17586 17575 16993 17620 17622
subst 17579 17580 17115 17585 17623
* 17111 1
+ 10867 8270
= 17625 17626
* 17258 1
+ 10893 59
= 17628 17629
all 17630
spec 80 9412 2310
spec 17631 446 17632
spec 17627 1 17633
subst 17574 17576 17115 17624 17634
refl 17571
law 17636
subst 17573 17566 17115 17635 17637
+ 1 17568
= 17569 17639
refl 17567
law 17641
subst 17640 55 1 10663 17642
subst 17570 17571 17116 17638 17643
* 17112 1
+ 55 17625
= 17645 17646
spec 8306 17107 8307
spec 17647 1 17648
subst 17565 17567 17116 17644 17649
= 16985 64
subst 17651 15248 17108 17315 16988
subst 17562 17563 17116 17650 17652
refl 17559
law 17654
subst 17561 15836 17116 17653 17655
+ 1 16985
= 16991 17657
= 16982 1
= 16982 3728
= 16981 1
= 16981 70
refl 16978
law 17663
subst 17662 15248 17108 17315 17664
subst 17661 17142 17003 17182 17665
refl 16979
law 17667
subst 17660 16978 17003 17666 17668
subst 17659 17028 16996 17064 17669
+ 16979 15836
refl 17671
law 17672
subst 17658 16979 16996 17670 17673
subst 16992 17559 17330 17656 17674
subst 16992 17330 16999 17558 17675
subst 16992 16999 16972 17329 17676
subst 16984 15836 17 16990 17677
subst 16977 16979 590 16980 17678
mp 16973 16974 17679
intro 17680
mp 16970 2310 17681
intro 17682
gen 17683
mp 16965 2310 17684
intro 17685
dne 17686
mp 16962 2310 17687
intro 17688
gen 17689
mp 543 16957 17690
intro 17691
dne 17692
mp 557 16951 17693
intro 17694
intro 17695
intro 17696
gen 17697
gen 17698
gen 17699
gen 17700
gen 17701
mp 567 16944 17702
intro 17703
+ 12136 17
* 741 17705
+ 112 17706
= 17707 1
* 1 10174
* 112 112
* 17 17710
* 1 17711
+ 17 10174
+ 5 17713
+ 17712 17714
+ 17709 17715
+ 9400 17716
+ 64 17717
* 5 17705
+ 17719 112
* 17720 636
+ 17721 17
= 1 17722
= 17722 1
+ 17712 17713
+ 17709 17725
+ 9400 17726
+ 64 17727
+ 17728 5
* 112 127
* 5 17730
* 127 127
* 112 17732
* 5 17733
+ 112 17730
+ 17734 17735
+ 17731 17736
+ 9447 17737
+ 10111 17738
+ 17739 17
= 17740 1
+ 17727 5
+ 64 17742
+ 17738 17
+ 10111 17744
= 17745 10198
= 17744 1
+ 17726 5
+ 9400 17748
+ 17737 17
+ 9447 17750
= 17751 9476
= 17750 1
+ 17725 5
+ 17709 17754
+ 17736 17
+ 17731 17756
+ 17731 1
= 17757 17758
= 17756 1
+ 17713 5
+ 17712 17761
+ 17735 17
+ 17734 17763
+ 17734 1
= 17764 17765
= 17763 1
+ 5 10174
+ 17 17768
+ 112 25
+ 17 113
= 17770 17771
all 17520
spec 34 17 2310
spec 17773 5 17774
spec 17772 10174 17775
+ 17 10175
+ 17730 17
+ 112 17778
= 17779 113
+ 17730 1
+ 1 17730
= 17781 17782
spec 15 10174 2310
spec 17783 5 17784
refl 17777
law 17786
subst 17780 10175 17768 17785 17787
+ 17735 1
+ 112 17781
= 17789 17790
spec 8382 10174 8383
spec 17791 5 17792
subst 17767 17777 17769 17788 17793
subst 17767 17769 17714 17776 17794
refl 17762
law 17796
subst 17766 17761 17714 17795 17797
+ 17736 1
+ 17734 17789
= 17799 17800
* 446 446
* 127 17802
* 17 17803
+ 17804 5
+ 17805 1
+ 17804 8
= 17806 17807
all 17808
spec 23 17712 2310
spec 17809 17713 17810
spec 17801 5 17811
subst 17760 17762 17715 17798 17812
refl 17755
law 17814
subst 17759 17754 17715 17813 17815
+ 17737 1
+ 17731 17799
= 17817 17818
* 17 9412
+ 17820 5
+ 17821 1
+ 17820 8
= 17822 17823
all 17824
spec 23 17709 2310
spec 17825 17725 17826
spec 17819 5 17827
subst 17753 17755 17716 17816 17828
refl 17749
law 17830
subst 17752 17748 17716 17829 17831
+ 17738 1
+ 9447 17817
= 17833 17834
spec 9852 17726 9853
spec 17835 5 17836
subst 17747 17749 17717 17832 17837
refl 17743
law 17839
subst 17746 17742 17717 17838 17840
+ 17739 1
+ 10111 17833
= 17842 17843
spec 11120 17727 11121
spec 17844 5 17845
subst 17741 17743 17718 17841 17846
= 17722 42
= 17721 1
+ 17709 17
+ 64 17850
* 17851 3679
+ 17731 112
+ 10111 17853
* 17854 3678
= 17855 1
+ 64 9400
+ 17857 17726
+ 10111 9447
+ 17859 1
+ 10111 9476
= 17860 17861
spec 11120 9400 11121
spec 17862 17726 17863
* 64 3679
* 17850 3679
+ 17865 17866
* 10111 3678
* 17853 3678
+ 17868 17869
= 17870 1
+ 17857 17866
+ 17859 17869
= 17873 17860
= 17869 1
+ 17709 17712
+ 17876 17713
+ 17731 17734
+ 17878 1
+ 17731 17765
= 17879 17880
spec 17825 17712 17826
spec 17881 17713 17882
* 17709 3679
* 17 3679
+ 17884 17885
* 17731 3678
* 112 3678
+ 17887 17888
= 17889 1
+ 17876 17885
+ 17878 17888
= 17892 17879
= 17888 1
+ 17154 10174
* 112 51
+ 17896 17730
= 17897 17782
spec 53 17 2310
refl 17895
law 17900
subst 17898 17154 17 17899 17901
* 112 313
+ 17896 335
= 17903 17904
* 127 8
* 127 5
+ 17907 9914
= 17906 17908
all 17909
spec 74 17 2310
spec 17910 51 17911
spec 17905 112 17912
subst 17894 17895 17713 17902 17913
refl 17891
law 17915
subst 17893 17885 17713 17914 17916
+ 1 17888
= 17889 17918
= 17887 1
* 17709 51
* 17709 112
+ 17921 17922
* 17731 51
* 17731 127
+ 17924 17925
= 17926 1
+ 17709 17922
+ 17731 17925
= 17929 17758
= 17925 1
* 10174 112
* 1 17932
* 17730 127
* 5 17934
= 17935 59
* 17730 1
* 112 9914
= 17937 17938
* 17907 1
* 127 59
= 17940 17941
all 17942
spec 86 17 2310
spec 17943 112 17944
spec 17939 112 17945
refl 17933
law 17947
subst 17936 17932 17711 17946 17948
* 17731 1
* 5 17937
= 17950 17951
spec 85 10174 9970
spec 17952 112 17953
subst 17931 17933 17712 17949 17954
refl 17928
law 17956
subst 17930 17922 17712 17955 17957
+ 1 17925
= 17926 17959
spec 53 17709 2310
refl 17923
law 17962
subst 17960 17921 17709 17961 17963
subst 17927 17928 17876 17958 17964
* 17731 313
+ 17924 17950
= 17966 17967
* 17820 8
* 17820 5
* 17820 1
+ 17970 17971
= 17969 17972
all 17973
spec 74 17709 2310
spec 17974 51 17975
spec 17968 112 17976
subst 17920 17923 17876 17965 17977
refl 17886
law 17979
subst 17919 17884 17876 17978 17980
subst 17890 17891 17877 17917 17981
* 17853 1
+ 17950 335
= 17983 17984
* 17821 1
+ 17971 59
= 17986 17987
all 17988
spec 80 17709 2310
spec 17989 17 17990
spec 17985 3679 17991
subst 17875 17886 17877 17982 17992
subst 17875 17877 17726 17883 17993
refl 17872
law 17995
subst 17874 17866 17726 17994 17996
+ 1 17869
= 17870 17998
= 17868 1
* 64 51
+ 18001 10117
* 10111 51
+ 18003 10120
= 18004 1
+ 64 10117
+ 10111 10120
= 18007 10198
refl 18006
law 18009
subst 18008 10117 9400 10166 18010
+ 1 10120
= 18004 18012
spec 53 64 2310
refl 18002
law 18015
subst 18013 18001 64 18014 18016
subst 18005 18006 17857 18011 18017
* 10111 313
+ 18003 10162
= 18019 18020
spec 11084 51 11085
spec 18021 112 18022
subst 18000 18002 17857 18018 18023
refl 17867
law 18025
subst 17999 17865 17857 18024 18026
subst 17871 17872 17858 17997 18027
* 17854 1
+ 10162 17983
= 18029 18030
spec 10180 17850 10181
spec 18031 3679 18032
subst 17856 17867 17858 18028 18033
subst 17856 17858 17728 17864 18034
* 17851 380
* 17854 636
= 18037 18029
refl 18036
law 18039
subst 18038 380 3679 5409 18040
* 1 636
= 17721 18042
= 17720 1
+ 64 17709
+ 18045 17
+ 10111 17731
+ 18047 1
+ 10111 17758
= 18048 18049
spec 11120 17709 11121
spec 18050 17 18051
= 17720 4559
= 17719 1
* 1 17768
* 5 25
+ 10111 59
= 18056 18057
spec 73 5 17200
spec 18058 10174 18059
= 17719 59
= 17705 1
= 17705 42
= 9914 10015
spec 66 112 2310
spec 18064 17 18065
refl 523
law 18067
subst 18063 430 10174 18066 18068
subst 18062 10175 17768 17785 18069
refl 526
law 18071
subst 18061 523 17768 18070 18072
subst 18054 18055 18045 18060 18073
refl 527
law 18075
subst 18053 526 18045 18074 18076
subst 18044 18046 17851 18052 18077
refl 528
law 18079
subst 18043 527 17851 18078 18080
subst 17849 18036 17852 18041 18081
subst 17849 17852 17728 18035 18082
refl 529
law 18084
subst 17848 528 17728 18083 18085
subst 17724 17729 17718 17847 18086
subst 17723 529 17718 18087 18085
+ 17712 17768
+ 17709 18089
+ 9400 18090
+ 64 18091
+ 17 18092
+ 17 17730
+ 17734 18094
+ 17731 18095
+ 9447 18096
+ 10111 18097
+ 112 18098
= 18099 1
+ 17 18091
+ 64 18101
+ 112 18097
+ 10111 18103
= 18104 10198
= 18103 1
+ 17 18090
+ 9400 18107
+ 112 18096
+ 9447 18109
= 18110 9476
= 18109 1
+ 17 18089
+ 17709 18113
+ 112 18095
+ 17731 18115
= 18116 17758
= 18115 1
+ 17712 17769
+ 112 18094
+ 17734 18120
= 18121 17765
refl 18119
law 18123
subst 18122 17769 17714 17776 18124
+ 112 17765
+ 17734 113
= 18126 18127
spec 17773 17712 17774
spec 18128 17768 18129
subst 18118 18119 17715 18125 18130
refl 18114
law 18132
subst 18117 18113 17715 18131 18133
+ 112 17758
+ 17731 113
= 18135 18136
spec 17773 17709 17774
spec 18137 18089 18138
subst 18112 18114 17716 18134 18139
refl 18108
law 18141
subst 18111 18107 17716 18140 18142
+ 112 9476
+ 9447 113
= 18144 18145
spec 17773 9400 17774
spec 18146 18090 18147
subst 18106 18108 17717 18143 18148
refl 18102
law 18150
subst 18105 18101 17717 18149 18151
+ 112 10198
+ 10111 113
= 18153 18154
spec 17773 64 17774
spec 18155 18091 18156
subst 18100 18102 17718 18152 18157
= 17707 113
= 17706 1
+ 1 8326
+ 51 18161
* 18162 17768
+ 5 9410
+ 51 18164
* 18165 18094
= 18166 1
+ 9400 17876
+ 64 18168
+ 17768 18169
+ 9447 17878
+ 10111 18171
+ 18094 18172
= 18173 1
+ 17712 10174
+ 17709 18175
+ 9400 18176
+ 64 18177
+ 5 18178
+ 17734 17730
+ 17731 18180
+ 9447 18181
+ 10111 18182
+ 17 18183
= 18184 1
+ 5 18177
+ 64 18186
+ 17 18182
+ 10111 18188
= 18189 10198
= 18188 1
+ 5 18176
+ 9400 18192
+ 17 18181
+ 9447 18194
= 18195 9476
= 18194 1
+ 5 18175
+ 17709 18198
+ 17 18180
+ 17731 18200
= 18201 17758
+ 17 17765
+ 17734 25
= 18203 18204
spec 17361 17712 17362
spec 18205 10174 18206
refl 18199
law 18208
subst 18202 18198 18089 18207 18209
+ 17 17758
+ 17731 25
= 18211 18212
spec 17361 17709 17362
spec 18213 18175 18214
subst 18197 18199 18090 18210 18215
refl 18193
law 18217
subst 18196 18192 18090 18216 18218
+ 17 9476
+ 9447 25
= 18220 18221
spec 17361 9400 17362
spec 18222 18176 18223
subst 18191 18193 18091 18219 18224
refl 18187
law 18226
subst 18190 18186 18091 18225 18227
+ 17 10198
+ 10111 25
= 18229 18230
spec 17361 64 17362
spec 18231 18177 18232
subst 18185 18187 18092 18228 18233
+ 10174 18169
+ 5 18235
+ 17730 18172
+ 17 18237
= 18238 25
= 18237 1
+ 10174 18168
+ 64 18241
+ 17730 18171
+ 10111 18243
= 18244 10198
= 18243 1
+ 10174 17876
+ 9400 18247
+ 17730 17878
+ 9447 18249
= 18250 9476
= 18249 1
+ 10174 17712
+ 17709 18253
+ 17730 17734
+ 17731 18255
= 18256 17758
spec 17783 17712 17784
refl 18254
law 18259
subst 18257 18253 18175 18258 18260
+ 17730 17758
+ 17731 17781
= 18262 18263
+ 9412 8
+ 9412 1
+ 5 18266
= 18265 18267
all 18268
spec 34 10174 2310
spec 18269 17709 18270
spec 18264 17712 18271
subst 18252 18254 18176 18261 18272
refl 18248
law 18274
subst 18251 18247 18176 18273 18275
+ 17730 9476
+ 9447 17781
= 18277 18278
spec 18269 9400 18270
spec 18279 17876 18280
subst 18246 18248 18177 18276 18281
refl 18242
law 18283
subst 18245 18241 18177 18282 18284
+ 17730 10198
+ 10111 17781
= 18286 18287
spec 18269 64 18270
spec 18288 18168 18289
subst 18240 18242 18178 18285 18290
refl 18236
law 18292
subst 18239 18235 18178 18291 18293
+ 18094 1
+ 17 17781
= 18295 18296
spec 17060 10174 17061
spec 18297 18169 18298
subst 18174 18236 18179 18294 18299
subst 18174 18179 18092 18234 18300
* 51 17768
* 18161 17768
+ 18302 18303
* 51 18094
* 18164 18094
+ 18305 18306
= 18307 1
+ 17768 18303
+ 18094 18306
= 18310 18295
= 18306 1
+ 9400 17712
+ 18045 18313
+ 9447 17734
+ 18047 18315
= 18316 1
+ 17709 18313
+ 64 18318
+ 17731 18315
+ 10111 18320
= 18321 10198
+ 17731 9476
+ 9447 17758
= 18323 18324
+ 17820 1
+ 5 18326
= 17823 18327
all 18328
spec 34 17709 2310
spec 18329 9400 18330
spec 18325 17712 18331
refl 18319
law 18333
subst 18322 18318 18168 18332 18334
spec 18050 18313 18051
subst 18317 18319 18169 18335 18336
* 8326 17768
+ 18055 18338
* 5 18094
* 9410 18094
+ 18340 18341
= 18342 1
+ 18045 18338
+ 18047 18341
= 18345 18048
= 18341 1
* 8326 5
* 8326 10174
+ 18348 18349
* 9410 17
* 9410 17730
+ 18351 18352
= 18353 1
+ 9400 18349
+ 9447 18352
= 18356 9476
= 18352 1
* 112 10174
* 1 18359
* 127 17730
* 5 18361
= 18362 59
= 18361 1
* 430 112
* 12136 127
= 18366 10015
refl 18365
law 18368
subst 18367 430 10174 18066 18369
= 1 18366
* 12136 1
* 127 335
= 18372 18373
spec 9899 17 9900
spec 18374 112 18375
subst 18371 18365 18359 18376 18369
subst 18364 18365 17932 18370 18377
subst 18364 17932 17711 17946 18378
refl 18360
law 18380
subst 18363 18359 17711 18379 18381
* 9410 1
* 5 9914
= 18383 18384
spec 85 112 9970
spec 18385 10174 18386
subst 18358 18360 17712 18382 18387
refl 18355
law 18389
subst 18357 18349 17712 18388 18390
+ 1 18352
= 18353 18392
= 18351 1
* 1 148
* 5 146
= 18396 59
spec 18064 5 18065
refl 18395
law 18399
subst 18397 148 9399 18398 18400
spec 18385 5 18386
subst 18394 18395 9400 18401 18402
refl 18350
law 18404
subst 18393 18348 9400 18403 18405
subst 18354 18355 18313 18391 18406
* 9410 25
+ 18351 18383
= 18408 18409
* 8215 8
* 8215 5
* 8215 1
+ 18412 18413
= 18411 18414
all 18415
spec 74 8326 2310
spec 18416 5 18417
spec 18410 10174 18418
subst 18347 18350 18313 18407 18419
refl 18344
law 18421
subst 18346 18338 18313 18420 18422
+ 1 18341
= 18342 18424
refl 18339
law 18426
subst 18425 18055 18045 18060 18427
subst 18343 18344 18314 18423 18428
* 18164 1
+ 59 18383
= 18430 18431
spec 79 8326 17225
spec 18432 17768 18433
subst 18312 18339 18314 18429 18434
subst 18312 18314 18169 18337 18435
refl 18309
law 18437
subst 18311 18303 18169 18436 18438
+ 1 18306
= 18307 18440
= 18305 1
* 51 10174
+ 244 18443
* 51 17730
+ 8228 18445
= 18446 1
+ 5 18443
+ 17 18445
= 18449 25
spec 56 10174 2310
refl 18448
law 18452
subst 18450 18443 10174 18451 18453
+ 1 18445
= 18446 18455
refl 18444
law 18457
subst 18456 244 5 10269 18458
subst 18447 18448 17768 18454 18459
* 51 25
+ 8228 55
= 18461 18462
spec 10092 5 10093
spec 18463 10174 18464
subst 18442 18444 17768 18460 18465
refl 18304
law 18467
subst 18441 18302 17768 18466 18468
subst 18308 18309 18170 18439 18469
* 18165 1
+ 55 18430
= 18471 18472
spec 8306 18161 8307
spec 18473 17768 18474
subst 18167 18304 18170 18470 18475
subst 18167 18170 18092 18301 18476
* 18162 523
* 18165 17705
= 18479 18471
refl 18478
law 18481
subst 18480 523 17768 18070 18482
* 1 17705
= 17706 18484
= 741 1
+ 18161 51
+ 18164 51
= 18488 1
+ 51 8326
+ 1 18490
+ 5 313
= 18492 3718
spec 34 1 2310
spec 33 51 18494
spec 18493 8326 18495
+ 8326 51
+ 1 18497
+ 9410 51
+ 5 18499
= 18500 8
+ 9410 1
+ 1 9410
= 18502 18503
spec 15 8326 2310
spec 18504 51 18505
refl 18498
law 18507
subst 18501 18497 18490 18506 18508
+ 18164 1
+ 5 18502
= 18510 18511
spec 22 8326 17101
spec 18512 51 18513
subst 18489 18498 18491 18509 18514
subst 18489 18491 18162 18496 18515
s 18161
= 1 18488
+ 18161 0
s 18519
+ 18164 0
s 18521
= 18522 193
add0 18161
law 18524
refl 18520
law 18526
subst 18523 18519 18161 18525 18527
addS 18161 0
law 18529
subst 18489 18520 18517 18528 18530
refl 18487
law 18532
subst 18518 18487 18517 18531 18533
= 741 193
= 643 1
* 3679 1
* 3678 5
= 18538 1
+ 55 335
+ 244 17907
= 18541 1
+ 1 335
+ 5 17907
= 18544 8
spec 18064 1 18065
refl 18543
law 18547
subst 18545 335 8326 18546 18548
+ 1 17907
= 18541 18550
refl 18540
law 18552
subst 18551 55 1 10663 18553
subst 18542 18543 18161 18549 18554
* 3678 1
+ 55 9914
= 18556 18557
spec 8306 112 8307
spec 18558 1 18559
subst 18539 18540 18161 18555 18560
= 643 64
refl 385
law 18563
subst 18562 380 3679 5409 18564
subst 18536 18537 18161 18561 18565
refl 522
law 18567
subst 18535 385 18161 18566 18568
subst 18486 18517 18487 18534 18569
subst 18486 18487 18162 18516 18570
refl 524
law 18572
subst 18485 522 18162 18571 18573
subst 18160 18478 18163 18483 18574
subst 18160 18163 18092 18477 18575
refl 525
law 18577
subst 18159 524 18092 18576 18578
subst 17708 18093 17718 18158 18579
subst 17708 17718 529 18088 18580
gen 18581
gen 18582
gen 18583
gen 18584
mp 534 17704 18585
intro 18586
imp 501 16538
all 18588
imp 18589 89
all 18590
imp 18591 89
imp 204 18592
all 18593
spec 18593 1 2310
spec 92 1 2310
mp 92 18595 18596
intro 18597
imp 384 16538
all 18599
imp 18600 89
all 18601
imp 18602 89
imp 234 18603
imp 18593 18604
all 18605
= 7 0
imp 18607 89
all 18608
imp 18609 89
imp 18610 512
all 18611
imp 18612 89
all 18613
imp 18614 89
imp 97 18615
ind 18593
* 6 112
s 18618
* 18619 1
* 264 0
s 18621
= 18620 18622
imp 18623 89
all 18624
imp 18625 89
imp 18610 18626
all 18627
spec 18613 0 2310
spec 181 1 2310
imp 97 186
imp 262 18631
all 6533
spec 125 193 2310
spec 18633 0 18634
spec 18632 1 18635
mp 18610 18636 2310
spec 97 1 2310
mp 97 18637 18638
mp 180 18630 18639
intro 18640
dne 18641
intro 18642
gen 18643
mp 18628 18629 18644
intro 18645
intro 18646
mp 18616 18617 18647
spec 15795 5 15796
mp 102 18649 15798
mp 234 18650 2310
mp 204 2310 18651
* 15283 17
s 18653
= 16548 18654
imp 18655 89
all 18656
imp 18657 89
imp 6356 18658
all 18659
imp 18660 89
all 18661
imp 18662 89
* 462 5
= 18664 16743
imp 18665 89
all 18666
imp 18667 89
imp 18668 89
all 18669
* 592 5
= 18671 16754
imp 18672 89
all 18673
imp 18674 89
imp 18675 89
all 18676
imp 18677 89
imp 2216 18678
imp 6139 18679
imp 15281 18680
imp 15274 18681
imp 5449 15331
imp 326 18683
all 18684
* 760 5
s 16779
= 18686 18687
imp 18688 89
all 18689
imp 18690 89
imp 18691 89
all 18692
imp 18693 89
imp 234 18694
imp 4266 18695
imp 18685 18696
imp 15327 18697
all 18698
= 313 597
imp 18700 89
all 18701
imp 18702 89
= 59 765
imp 18704 89
all 18705
imp 18706 89
imp 445 18707
imp 326 18708
all 18709
* 793 5
* 14580 1
s 18712
= 18711 18713
imp 18714 89
all 18715
imp 18716 89
imp 18717 89
all 18718
imp 18719 89
imp 234 18720
imp 457 18721
imp 18710 18722
imp 18703 18723
all 18724
all 18725
spec 478 112 2310
spec 18726 17 18727
spec 18699 17 18728
spec 18682 5 18729
mp 441 18730 2310
mp 453 18731 2310
spec 92 17 2310
mp 6083 18732 18733
mp 815 18734 2310
= 7 638
imp 18736 89
all 18737
imp 18738 89
* 16884 17
s 18740
= 16912 18741
imp 18742 89
all 18743
imp 18744 89
imp 18739 18745
all 18746
imp 18747 89
all 18748
imp 18749 89
= 7 848
imp 18751 89
all 18752
imp 18753 89
* 15548 1
* 15579 17
s 18756
= 18755 18757
imp 18758 89
all 18759
imp 18760 89
imp 18754 18761
all 18762
imp 18763 89
all 18764
imp 18765 89
* 127 18741
+ 18767 17
* 16884 18768
s 18769
= 16912 18770
imp 18771 89
all 18772
imp 18773 89
imp 18739 18774
all 18775
* 17 16743
+ 18777 1
spec 18764 18778 2310
* 793 1
= 18780 5
imp 18781 89
all 18782
imp 18783 89
s 16985
* 16597 18785
* 112 18785
+ 18787 5
* 15283 18788
s 18789
= 1 18770
* 16884 1
s 18792
* 127 18793
+ 18794 1
* 16884 18795
s 18796
* 16886 18793
= 18797 18798
* 15579 1
s 18800
* 5 18801
+ 18802 1
* 15579 18803
s 18804
* 15579 5
s 18806
* 18807 18801
= 18805 18808
all 18809
spec 489 15283 2310
spec 18810 112 18811
spec 18799 5 18812
refl 18790
law 18814
subst 18791 18790 18786 18813 18815
imp 6357 89
* 16886 18741
= 16912 18818
imp 18819 89
all 18820
imp 18821 89
* 15579 446
s 18823
= 18780 18824
imp 18825 89
all 18826
imp 18827 89
* 18824 5
= 18780 18829
imp 18830 89
all 18831
imp 18832 89
imp 18828 18833
= 16836 17
imp 18835 89
all 18836
imp 18837 89
= 16836 69
imp 18839 89
all 18840
imp 18841 89
imp 18838 18842
all 18843
* 193 590
s 18845
spec 346 18846 2310
spec 18844 16597 18847
spec 18834 18785 18848
= 18755 18824
imp 18850 89
all 18851
imp 18852 89
imp 3879 18853
spec 18854 1 2310
spec 210 1 2310
spec 209 127 18856
spec 349 1 2310
spec 348 127 18858
mp 18739 18859 2310
mp 4573 18857 18860
mp 18817 18861 2310
mp 3827 18855 18862
mp 16916 18849 18863
mp 18822 2310 18864
intro 18865
* 15579 112
s 18867
* 18824 18868
= 18755 18869
imp 18870 89
all 18871
imp 18872 89
subst 4594 1 127 2310 4603
* 848 765
s 18875
* 18876 1
= 18877 5
imp 18878 89
all 18879
imp 18880 89
* 18785 16597
= 1 18818
* 16886 1
* 1 16886
= 18884 18885
spec 66 16597 2310
spec 18886 18785 18887
refl 18786
law 18889
subst 18883 18786 18882 18888 18890
* 14550 1
= 18892 18741
imp 18893 89
all 18894
imp 18895 89
= 18877 18868
imp 18897 89
all 18898
imp 18899 89
* 18868 5
= 18877 18901
imp 18902 89
all 18903
imp 18904 89
imp 18900 18905
* 1022 798
s 18907
* 18908 1
= 18909 17
imp 18910 89
all 18911
imp 18912 89
= 18909 69
imp 18914 89
all 18915
imp 18916 89
imp 18913 18917
all 18918
spec 346 14521 2310
spec 18919 18785 18920
spec 18906 16597 18921
* 14521 17
= 18923 18785
spec 18894 17 2310
mp 18924 18925 2310
intro 18926
mp 18896 18922 18927
subst 18881 18882 18786 18891 18928
subst 18873 127 1 18874 18929
mp 18822 2310 18930
intro 18931
mp 18817 18866 18932
intro 18933
dne 18934
subst 18784 18786 18790 18816 18935
intro 18936
gen 18937
mp 18776 18779 18938
intro 18939
mp 18766 2310 18940
intro 18941
gen 18942
mp 18667 2310 18943
intro 18944
dne 18945
mp 18750 2310 18946
intro 18947
gen 18948
mp 18670 18735 18949
intro 18950
dne 18951
mp 18663 2310 18952
intro 18953
gen 18954
mp 18591 18652 18955
intro 18956
dne 18957
intro 18958
intro 18959
gen 18960
mp 18606 18648 18961
mp 18594 18598 18962
intro 18963
intro 18964
gen 18965
gen 18966
mp 521 18587 18967
intro 18968
s 148
* 17 18970
+ 18971 5
* 112 18972
s 18973
= 18974 1
* 17 17
* 5 18976
* 1 18977
+ 10209 10111
+ 18978 18979
+ 51 18980
s 430
* 18982 18970
= 1 18983
= 18983 1
+ 51 10111
+ 51 10209
* 18986 18987
+ 51 10174
+ 51 9399
* 18989 18990
= 18991 1
+ 18978 10111
+ 18987 18993
* 5 17711
+ 18995 10174
+ 18990 18996
= 18997 1
+ 10209 18993
+ 51 18999
+ 9399 18996
+ 51 19001
= 19002 313
+ 18995 1
+ 9399 19004
+ 9399 1
+ 18995 19006
= 19005 19007
+ 9446 8
+ 9446 1
+ 5 19010
= 19009 19011
all 19012
spec 34 10209 2310
spec 19013 18978 19014
spec 19008 10111 19015
refl 19000
law 19017
subst 19003 18999 18980 19016 19018
+ 18990 1
+ 51 19006
= 19020 19021
spec 3720 10209 3721
spec 19022 18993 19023
subst 18998 19000 18981 19019 19024
* 51 18987
* 10111 18987
+ 19026 19027
* 51 18990
* 10174 18990
+ 19029 19030
= 19031 1
+ 18987 19027
+ 18990 19030
= 19034 19020
= 19030 1
+ 10111 18978
+ 10174 1
+ 1 10174
= 19038 19039
spec 15 10111 2310
spec 19040 18978 19041
* 10111 10209
+ 18003 19043
* 10174 51
* 10174 9399
+ 19045 19046
= 19047 1
+ 10111 19043
+ 10174 19046
= 19050 19038
= 19046 1
* 1 18976
* 5 19053
* 5 17710
* 17 19055
= 19056 1
* 64 18976
spec 10164 18976 10165
* 59 18976
* 69 17710
* 1 17710
= 19061 19062
refl 19060
law 19064
subst 19063 59 64 10212 19065
= 1 19061
spec 84 18976 10217
subst 19067 19060 19054 19068 19065
subst 19057 19060 19058 19066 19069
subst 19057 19058 18978 19059 19070
* 17 10209
* 5 19072
* 112 9399
* 17 19074
= 19075 70
= 19074 1
* 10209 17
* 9399 1
* 5 335
= 19079 19080
spec 85 17 9970
spec 19081 17 19082
* 70 17
* 148 112
= 19085 8326
spec 11580 1 11581
refl 19084
law 19088
subst 19086 70 10209 19087 19089
= 1 19085
spec 17943 1 17944
spec 9938 17 19092
subst 19091 19084 19072 19093 19089
subst 19077 19084 19078 19090 19094
subst 19077 19078 19053 19083 19095
refl 19073
law 19097
subst 19076 19072 19053 19096 19098
spec 11589 10209 11590
subst 19052 19073 19054 19099 19100
subst 19052 19054 18978 19071 19101
refl 19049
law 19103
subst 19051 19043 18978 19102 19104
+ 1 19046
= 19047 19106
spec 53 10111 2310
refl 19044
law 19109
subst 19107 18003 10111 19108 19110
subst 19048 19049 19037 19105 19111
* 10174 313
+ 19045 10177
= 19113 19114
* 17730 8
* 17730 5
+ 19117 17937
= 19116 19118
all 19119
spec 74 10111 2310
spec 19120 51 19121
spec 19115 10209 19122
subst 19036 19044 19037 19112 19123
subst 19036 19037 18993 19042 19124
refl 19033
law 19126
subst 19035 19027 18993 19125 19127
+ 1 19030
= 19031 19129
= 19029 1
* 51 51
* 51 10209
+ 19132 19133
* 51 9399
+ 19132 19135
= 19136 1
+ 51 19133
+ 51 19135
= 19139 313
spec 56 10209 2310
refl 19138
law 19142
subst 19140 19133 10209 19141 19143
+ 1 19135
= 19136 19145
spec 56 51 2310
refl 19134
law 19148
subst 19146 19132 51 19147 19149
subst 19137 19138 18987 19144 19150
* 51 313
+ 19132 55
= 19152 19153
spec 10092 51 10093
spec 19154 10209 19155
subst 19131 19134 18987 19151 19156
refl 19028
law 19158
subst 19130 19026 18987 19157 19159
subst 19032 19033 18994 19128 19160
* 18989 1
+ 55 10177
= 19162 19163
spec 8306 10111 8307
spec 19164 18987 19165
subst 18992 19028 18994 19161 19166
subst 18992 18994 18981 19025 19167
* 18986 480
* 18989 18970
= 19170 19162
= 18970 1
+ 10209 51
+ 1 9399
= 19006 19174
spec 15 10209 2310
spec 19175 51 19176
s 10209
+ 9399 51
= 1 19179
= 19179 1
+ 10209 0
s 19182
+ 9399 0
s 19184
= 19185 193
add0 10209
law 19187
refl 19183
law 19189
subst 19186 19182 10209 19188 19190
addS 10209 0
law 19192
subst 19181 19183 19178 19191 19193
refl 19173
law 19195
subst 19180 19173 19178 19194 19196
= 18970 193
refl 480
law 19199
subst 19198 70 10209 19087 19200
subst 19172 19178 19173 19197 19201
subst 19172 19173 18987 19177 19202
refl 19169
law 19204
subst 19171 480 18987 19203 19205
* 1 18970
= 18983 19207
= 18982 1
+ 10111 51
spec 19040 51 19041
s 10111
+ 10174 51
= 1 19213
= 19213 1
+ 10111 0
s 19216
+ 10174 0
s 19218
= 19219 193
add0 10111
law 19221
refl 19217
law 19223
subst 19220 19216 10111 19222 19224
addS 10111 0
law 19226
subst 19215 19217 19212 19225 19227
refl 19210
law 19229
subst 19214 19210 19212 19228 19230
= 18982 193
refl 485
law 19233
subst 19232 69 10111 11582 19234
subst 19209 19212 19210 19231 19235
subst 19209 19210 18986 19211 19236
refl 486
law 19238
subst 19208 485 18986 19237 19239
subst 18985 19169 18988 19206 19240
subst 18985 18988 18981 19168 19241
subst 18984 486 18981 19242 19239
+ 18980 51
+ 9399 10174
+ 18995 19245
+ 19246 51
= 19247 1
+ 51 18979
+ 18978 19249
+ 18995 313
+ 51 19004
= 19251 19252
* 17 17733
+ 19254 8
+ 19254 1
+ 5 19256
= 19255 19257
all 19258
spec 34 18978 2310
spec 19259 51 19260
spec 19253 18979 19261
+ 18979 51
+ 18978 19263
+ 19245 51
+ 18995 19265
= 19266 19004
= 19265 1
+ 10209 18986
+ 9399 313
= 19270 19021
spec 19013 51 19014
spec 19271 10111 19272
+ 10209 19210
+ 9399 19213
= 19275 19006
refl 19274
law 19277
subst 19276 19210 18986 19211 19278
+ 19245 1
+ 9399 19038
= 19280 19281
+ 9446 5
+ 19283 1
= 19284 19009
all 19285
spec 23 10209 2310
spec 19286 10111 19287
spec 19282 51 19288
subst 19268 19274 19269 19279 19289
subst 19268 19269 19249 19273 19290
refl 19264
law 19292
subst 19267 19263 19249 19291 19293
+ 19246 1
+ 18995 19280
= 19295 19296
+ 19254 5
+ 19298 1
= 19299 19255
all 19300
spec 23 18978 2310
spec 19301 18979 19302
spec 19297 51 19303
subst 19248 19264 19250 19294 19304
subst 19248 19250 18981 19262 19305
s 18980
= 1 19247
+ 18980 0
s 19309
+ 19246 0
s 19311
= 19312 193
add0 18980
law 19314
refl 19310
law 19316
subst 19313 19309 18980 19315 19317
addS 18980 0
law 19319
subst 19248 19310 19307 19318 19320
refl 19244
law 19322
subst 19308 19244 19307 19321 19323
= 18974 193
= 18973 1
* 1 10111
+ 19327 5
+ 1 19328
* 17 19329
* 5 10174
+ 19331 17
+ 5 19332
* 112 19333
= 19334 1
* 17 19328
+ 70 19336
* 112 19332
+ 148 19338
= 19339 1
+ 10209 19336
+ 9399 19338
= 19342 19006
= 19338 1
* 17 19327
+ 19345 69
* 112 19331
+ 19347 430
= 19348 1
+ 18978 69
+ 18995 430
= 19351 19004
refl 19350
law 19353
subst 19352 69 10111 11582 19354
+ 1 430
= 19348 19356
= 19347 1
* 17 10111
* 1 19359
* 5 18359
= 19361 59
= 18359 1
* 10111 17
spec 11589 17 11590
* 69 17
= 18365 8326
refl 19366
law 19368
subst 19367 69 10111 11582 19369
= 1 18365
* 430 1
* 112 70
= 19372 19373
spec 17943 5 17944
spec 19374 17 19375
subst 19371 19366 19359 19376 19369
subst 19363 19366 19364 19370 19377
subst 19363 19364 18977 19365 19378
refl 19360
law 19380
subst 19362 19359 18977 19379 19381
* 10209 10111
spec 19081 10111 19082
* 70 10111
* 148 10174
= 19386 17709
refl 19385
law 19388
subst 19387 70 10209 19087 19389
= 1 19386
spec 9938 10111 19092
subst 19391 19385 19345 19392 19389
subst 19358 19385 19383 19390 19393
subst 19358 19383 19360 19384 19394
subst 19358 19360 18978 19382 19395
refl 19346
law 19397
subst 19357 19345 18978 19396 19398
subst 19349 19350 18993 19355 19399
+ 19331 1
* 112 19401
+ 19347 335
= 19402 19403
spec 17910 19327 17911
spec 19404 5 19405
subst 19344 19346 18993 19400 19406
refl 19341
law 19408
subst 19343 19336 18993 19407 19409
+ 1 19338
= 19339 19411
refl 19337
law 19413
subst 19412 70 10209 19087 19414
subst 19340 19341 18999 19410 19415
spec 17910 1 17911
spec 10644 19328 19417
subst 19335 19337 18999 19416 19418
subst 19335 18999 18980 19016 19419
= 18973 335
= 18972 1
+ 19328 1
+ 19332 5
= 19424 1
+ 19327 13
+ 19331 8
+ 5 19401
= 19427 19428
* 17 17730
+ 19430 8
+ 19430 1
+ 5 19432
= 19431 19433
all 19434
spec 34 19327 2310
spec 19435 1 19436
spec 19429 5 19437
+ 19327 8
+ 19331 18
= 19440 19401
refl 19439
law 19442
subst 19441 8 13 2312 19443
+ 19332 1
+ 19331 25
= 19445 19446
+ 19430 5
+ 19448 1
= 19449 19431
all 19450
spec 23 19327 2310
spec 19451 5 19452
spec 19447 1 19453
subst 19425 19439 19426 19444 19454
subst 19425 19426 19329 19438 19455
= 18972 13
= 18971 1
* 5 18987
* 17 18990
= 19460 1
+ 5 19327
spec 2309 19327 2311
* 5 10209
+ 6852 19464
* 17 9399
+ 17154 19466
= 19467 1
+ 5 19464
+ 17 19466
= 19470 25
= 19466 1
* 64 17
spec 10164 17 10165
* 59 17
* 69 112
= 19476 8326
refl 19475
law 19478
subst 19477 59 64 10212 19479
= 1 19476
spec 84 17 10217
subst 19481 19475 19464 19482 19479
subst 19472 19475 19473 19480 19483
subst 19472 19473 19327 19474 19484
refl 19469
law 19486
subst 19471 19464 19327 19485 19487
+ 1 19466
= 19467 19489
refl 19465
law 19491
subst 19490 6852 5 17172 19492
subst 19468 19469 19462 19488 19493
spec 17179 10209 17180
subst 19461 19465 19462 19494 19495
subst 19461 19462 19328 19463 19496
= 18971 70
refl 481
law 19499
subst 19498 480 18987 19203 19500
subst 19458 19459 19328 19497 19501
refl 482
law 19503
subst 19457 481 19328 19502 19504
subst 19422 19423 19329 19456 19505
refl 483
law 19507
subst 19421 482 19329 19506 19508
subst 19326 19330 18980 19420 19509
refl 484
law 19511
subst 19325 483 18980 19510 19512
subst 18975 19307 19244 19324 19513
subst 18975 19244 18981 19306 19514
subst 18975 18981 486 19243 19515
gen 19516
gen 19517
gen 19518
mp 490 18969 19519
intro 19520
* 13911 5
* 14521 1
s 19523
= 19522 19524
imp 19525 89
all 19526
imp 19527 89
imp 19528 89
all 19529
imp 19530 89
= 58 446
imp 19532 89
all 19533
spec 15280 193 2310
spec 317 1 2310
mp 317 19535 19536
imp 710 186
imp 4389 19538
spec 18633 17 18634
spec 19539 112 19540
+ 193 5
= 19542 17
spec 499 5 2310
+ 6 17
= 19545 1
+ 51 13
+ 168 5
= 1 19548
= 19548 1
+ 51 17
+ 19551 5
= 19552 1
+ 51 18
= 19554 313
refl 3718
law 19556
subst 19555 8 13 2312 19557
+ 19551 1
+ 51 25
= 19559 19560
spec 3720 5 3721
spec 19561 1 19562
subst 19553 3718 19547 19558 19563
= 19548 13
= 168 1
+ 5 51
spec 2309 51 2311
+ 17 51
= 1 19569
= 19569 1
s 4359
s 6591
= 19573 193
refl 19572
law 19575
subst 19574 4359 5 6847 19576
addS 5 0
law 19578
subst 19571 19572 6 19577 19579
refl 19567
law 19581
subst 19570 19567 6 19580 19582
subst 19566 19567 3716 19568 19583
refl 7
law 19585
subst 19565 6 3716 19584 19586
subst 19550 3717 19547 19564 19587
subst 19549 7 19547 19588 19586
+ 313 5
spec 3720 1 3721
spec 3719 5 19591
= 19545 42
= 6 1
spec 15 1 2310
spec 14 51 19595
= 1 19567
= 19567 1
s 4351
= 19572 193
refl 19599
law 19601
subst 19600 4351 1 4366 19602
addS 1 0
law 19604
subst 19598 19599 193 19603 19605
refl 3778
law 19607
subst 19597 3778 193 19606 19608
subst 19594 3778 313 19596 19609
refl 19542
law 19611
subst 19593 193 313 19610 19612
subst 19546 19590 19547 19592 19613
subst 19546 19547 7 19589 19614
subst 19546 7 17 2310 19615
mp 19543 19544 19616
intro 19617
mp 501 19541 19618
mp 1311 19619 2310
mp 2216 19537 19620
* 15430 5
s 18892
= 19622 19623
imp 19624 89
all 19625
imp 19626 89
imp 19627 89
all 19628
imp 19629 89
* 13911 1
* 13910 13910
* 13910 19632
s 19633
= 19631 19634
imp 19635 89
all 19636
= 313 13910
imp 19638 89
all 19639
imp 19640 89
spec 428 458 2310
spec 12899 446 12900
mp 12889 19643 12902
mp 15327 19644 2310
mp 19641 19642 19645
* 638 765
s 19647
* 19648 5
s 18877
= 19649 19650
imp 19651 89
all 19652
imp 19653 89
imp 19654 89
all 19655
imp 19656 89
* 636 17
* 636 15429
* 19658 19659
+ 19660 5
* 15430 19661
= 19662 19623
imp 19663 89
all 19664
imp 19665 89
* 380 13910
* 12407 19667
+ 19668 1
spec 19655 19669 2310
* 13911 19669
* 14521 19668
s 19672
= 19671 19673
spec 19664 19668 2310
= 19662 1
* 13911 19668
+ 19677 19631
* 15430 19660
+ 19679 19622
= 19680 1
+ 19677 19634
* 15429 15429
* 15429 19683
s 19684
+ 19679 19685
= 19686 1
* 591 19668
s 19688
+ 19677 19689
* 14459 19660
s 19691
+ 19679 19692
= 19693 1
+ 13911 591
* 19695 19668
s 19696
+ 15430 14459
* 19698 19660
s 19699
* 1 19660
s 19701
= 19700 19702
= 1 14550
= 14550 1
+ 380 168
* 19706 590
s 19707
+ 636 380
* 19709 597
s 19710
= 19711 1
+ 13910 591
s 19713
= 1 19698
+ 15430 1
+ 15429 1
s 19717
= 19716 19718
spec 11 13910 2310
spec 19719 591 19720
refl 19695
law 19722
subst 19715 19695 19714 19721 19723
= 19711 193
* 19709 1
+ 646 385
= 19726 19727
+ 638 5
* 19729 1
+ 6986 59
= 19730 19731
all 19732
spec 80 380 2310
spec 19733 168 19734
spec 19728 590 19735
refl 19708
law 19737
subst 19725 19707 19713 19736 19738
subst 19712 19714 19695 19724 19739
s 8261
= 14550 19741
s 1446
= 1 19709
addS 380 17
law 19745
refl 19706
law 19747
subst 19744 19706 19743 19746 19748
= 638 193
+ 636 112
= 1 19751
refl 1446
law 19753
subst 19752 1446 127 2310 19754
subst 19750 127 1446 19755 5434
subst 5416 19743 19706 19749 19756
refl 14521
law 19758
subst 19742 636 19706 19757 19759
subst 19705 19708 19695 19740 19760
subst 19704 14521 19695 19761 19759
refl 19697
law 19763
subst 19703 19695 14521 19762 19764
+ 19677 19688
s 19766
+ 19679 19691
s 19768
= 19769 193
= 1 19699
* 19698 1
* 15430 1
* 14459 1
+ 19773 19774
= 19772 19775
+ 19648 5
* 19777 1
* 19648 1
+ 19779 59
= 19778 19780
all 19781
spec 80 13911 2310
spec 19782 591 19783
spec 19776 19668 19784
refl 19696
law 19786
subst 19771 19696 19766 19785 19787
refl 19767
law 19789
subst 19770 19766 19696 19788 19790
addS 19677 19688
law 19792
subst 19694 19767 19697 19791 19793
subst 19694 19697 19673 19765 19794
+ 19679 193
= 19686 19796
= 1 19691
= 19691 1
* 168 12407
* 590 19667
* 19800 19801
* 597 19659
* 1 19803
= 19804 19684
* 380 19658
= 1 19806
= 19806 1
* 380 278
* 636 13673
= 19810 646
refl 19809
law 19812
subst 19811 278 590 2310 19813
+ 19331 9399
+ 10111 19815
+ 5 19816
= 1 19810
= 19810 1
+ 5 10111
* 3679 19820
* 3678 17713
= 19822 1
+ 19820 19815
+ 17713 1
+ 17 19038
= 19825 19826
spec 17060 10111 17061
spec 19827 19815 19828
* 51 19820
* 112 19820
+ 19830 19831
* 51 17713
* 127 17713
+ 19833 19834
= 19835 1
+ 19820 19831
+ 17713 19834
= 19838 19825
= 19834 1
+ 9399 19331
+ 1 9446
= 19010 19842
spec 15 9399 2310
spec 19843 19331 19844
* 112 10111
+ 148 19846
* 127 10174
+ 146 19848
= 19849 1
+ 9399 19846
+ 9446 19848
= 19852 19010
= 19848 1
* 5 430
* 17 12136
= 19856 70
refl 19855
law 19858
subst 19857 430 10174 18066 19859
* 9399 17
* 9446 1
* 17 9914
= 19862 19863
spec 9939 112 9940
spec 19864 17 19865
* 148 17
* 146 112
= 19868 8326
refl 19867
law 19870
subst 19869 148 9399 18398 19871
= 1 19868
* 146 1
* 127 70
= 19874 19875
spec 9899 5 9900
spec 19876 17 19877
subst 19873 19867 19846 19878 19871
subst 19854 19867 19861 19872 19879
subst 19854 19861 19855 19866 19880
subst 19854 19855 19331 19860 19881
refl 19851
law 19883
subst 19853 19846 19331 19882 19884
+ 1 19848
= 19849 19886
refl 19847
law 19888
subst 19887 148 9399 18398 19889
subst 19850 19851 19841 19885 19890
* 127 25
+ 146 9914
= 19892 19893
* 446 8
+ 9895 9973
= 19895 19896
all 19897
spec 74 112 2310
spec 19898 5 19899
spec 19894 10111 19900
subst 19840 19847 19841 19891 19901
subst 19840 19841 19815 19845 19902
refl 19837
law 19904
subst 19839 19831 19815 19903 19905
+ 1 19834
= 19835 19907
= 19833 1
* 51 10111
+ 244 19910
+ 8228 18443
= 19912 1
+ 5 19910
+ 17 18443
= 19915 25
spec 56 10111 2310
refl 19914
law 19918
subst 19916 19910 10111 19917 19919
+ 1 18443
= 19912 19921
refl 19911
law 19923
subst 19922 244 5 10269 19924
subst 19913 19914 19820 19920 19925
spec 18463 10111 18464
subst 19909 19911 19820 19926 19927
refl 19832
law 19929
subst 19908 19830 19820 19928 19930
subst 19836 19837 19824 19906 19931
spec 18558 19820 18559
subst 19823 19832 19824 19932 19933
subst 19823 19824 19817 19829 19934
* 3679 278
* 3678 13673
= 19937 18556
= 13673 1
* 19551 5
* 3679 17
= 19941 1
+ 244 69
+ 8228 430
= 19944 1
+ 5 69
+ 17 430
= 19947 25
refl 19946
law 19949
subst 19948 69 10111 11582 19950
= 19944 19356
refl 19943
law 19953
subst 19952 244 5 10269 19954
subst 19945 19946 19820 19951 19955
= 18537 18540
spec 8306 17 8307
spec 19957 5 19958
subst 19942 19943 19820 19956 19959
= 13673 10209
= 380 1
spec 14955 51 14956
= 1 3406
= 3406 1
= 5394 193
add0 17
law 19967
refl 19573
law 19969
subst 19966 6591 17 19968 19970
addS 17 0
law 19972
subst 19965 19573 168 19971 19973
refl 19569
law 19975
subst 19964 19569 168 19974 19976
subst 19962 19569 19551 19963 19977
refl 278
law 19979
subst 19961 168 19551 19978 19980
subst 19939 19940 19820 19960 19981
refl 19936
law 19983
subst 19938 278 19820 19982 19984
* 1 13673
= 19810 19986
subst 19987 380 3679 5409 19813
subst 19819 19936 19821 19985 19988
subst 19819 19821 19817 19935 19989
subst 19818 19809 19817 19990 19813
+ 5 9399
* 19551 19992
+ 17 9446
* 3679 19994
= 19995 1
+ 10111 19331
+ 19992 19997
+ 10174 19430
+ 19994 19999
= 20000 1
+ 9399 19997
+ 5 20002
+ 9446 19999
+ 17 20004
= 20005 25
= 20004 1
+ 10111 19841
+ 9446 19430
+ 10174 20009
= 20010 19038
refl 20008
law 20012
subst 20011 19841 19815 19845 20013
+ 9446 19038
+ 10174 19010
= 20015 20016
+ 9401 8
+ 9401 1
+ 5 20019
= 20018 20020
all 20021
spec 34 9399 2310
spec 20022 10111 20023
spec 20017 19331 20024
subst 20007 20008 19816 20014 20025
refl 20003
law 20027
subst 20006 20002 19816 20026 20028
+ 19994 1
+ 17 19010
= 20030 20031
spec 17060 9399 17061
spec 20032 19997 20033
subst 20001 20003 19817 20029 20034
* 51 19992
* 17 19992
+ 20036 20037
* 51 19994
* 112 19994
+ 20039 20040
= 20041 1
+ 19992 20037
+ 19994 20040
= 20044 20030
= 20040 1
+ 69 19466
* 112 9446
+ 430 20048
= 20049 1
+ 10111 19466
+ 10174 20048
= 20052 19038
= 20048 1
* 10111 112
spec 11589 112 11590
* 430 127
= 20057 10015
refl 19476
law 20059
subst 20058 69 10111 11582 20060
= 1 20057
spec 19374 112 19375
subst 20062 19476 19466 20063 20060
subst 20054 19476 20055 20061 20064
subst 20054 20055 19331 20056 20065
refl 20051
law 20067
subst 20053 19466 19331 20066 20068
+ 1 20048
= 20049 20070
refl 20047
law 20072
subst 20071 69 10111 11582 20073
subst 20050 20051 19997 20069 20074
* 112 25
+ 430 335
= 20076 20077
spec 17910 5 17911
spec 20078 9399 20079
subst 20046 20047 19997 20075 20080
refl 20043
law 20082
subst 20045 20037 19997 20081 20083
+ 1 20040
= 20041 20085
= 20039 1
+ 244 19135
* 51 9446
+ 8228 20089
= 20090 1
+ 5 19135
+ 17 20089
= 20093 25
spec 56 9399 2310
refl 20092
law 20096
subst 20094 19135 9399 20095 20097
+ 1 20089
= 20090 20099
refl 20088
law 20101
subst 20100 244 5 10269 20102
subst 20091 20092 19992 20098 20103
spec 18463 9399 18464
subst 20087 20088 19992 20104 20105
refl 20038
law 20107
subst 20086 20036 19992 20106 20108
subst 20042 20043 19998 20084 20109
spec 19957 19992 19958
subst 19996 20038 19998 20110 20111
subst 19996 19998 19817 20035 20112
* 19551 12407
* 3679 19658
= 20115 18537
= 19658 1
* 3679 5
* 3678 17
= 20119 1
+ 244 148
+ 8228 146
= 20122 1
+ 5 148
+ 17 146
= 20125 25
refl 20124
law 20127
subst 20126 148 9399 18398 20128
+ 1 146
= 20122 20130
refl 20121
law 20132
subst 20131 244 5 10269 20133
subst 20123 20124 19992 20129 20134
spec 18558 5 18559
subst 20120 20121 19992 20135 20136
= 19658 10209
refl 12407
law 20139
subst 20138 380 3679 5409 20140
subst 20117 20118 19992 20137 20141
refl 20114
law 20143
subst 20116 12407 19992 20142 20144
* 1 19658
= 19806 20146
refl 19800
law 20148
subst 20147 168 19551 19978 20149
subst 19808 20114 19993 20145 20150
subst 19808 19993 19817 20113 20151
subst 19808 19817 19809 19991 20152
subst 19808 19809 13910 19814 20153
subst 19807 19800 13910 20154 20149
* 15429 1
= 20156 19684
= 1 19803
= 19803 1
* 590 380
* 20160 13910
* 597 636
* 20162 15429
* 1 15429
= 20163 20164
spec 8262 380 8263
refl 20161
law 20167
subst 20165 20160 13910 20166 20168
= 1 20163
* 20162 1
* 597 646
= 20171 20172
spec 10383 380 10384
spec 20173 13910 20174
subst 20170 20161 19801 20175 20168
subst 20159 20161 19632 20169 20176
refl 19801
law 20178
subst 20158 19801 19632 20177 20179
refl 19633
law 20181
subst 20157 19632 19801 20180 20182
subst 19805 13910 19800 20155 20183
* 19658 1
* 14459 20185
* 19806 8260
= 20186 20187
* 14505 59
* 643 10494
= 20189 20190
all 20191
* 8201 59
* 952 70
= 20193 20194
all 20195
all 20196
spec 436 168 2310
spec 20197 590 20198
spec 20192 12407 20199
spec 20188 19667 20200
subst 19799 19802 19633 20184 20201
refl 19688
law 20203
subst 19798 19688 19633 20202 20204
refl 19682
law 20206
subst 19797 19633 19688 20205 20207
subst 19687 19690 19673 19795 20208
+ 19679 1
= 19680 20210
refl 19678
law 20212
subst 20211 19631 19634 2310 20213
subst 19681 19682 19673 20209 20214
+ 19660 1
* 15430 20216
+ 19679 19773
= 20217 20218
* 19648 8
+ 19649 19779
= 20220 20221
all 20222
spec 74 13911 2310
spec 20223 19668 20224
spec 20219 1 20225
subst 19676 19678 19673 20215 20226
mp 19674 19675 20227
intro 20228
mp 19666 19670 20229
intro 20230
mp 19657 2310 20231
intro 20232
gen 20233
mp 19637 19646 20234
intro 20235
dne 20236
mp 19630 2310 20237
intro 20238
gen 20239
mp 19534 19621 20240
intro 20241
dne 20242
mp 19531 2310 20243
intro 20244
gen 20245
mp 233 2310 20246
intro 20247
dne 20248
intro 20249
intro 20250
intro 20251
intro 20252
gen 20253
gen 20254
gen 20255
gen 20256
mp 479 19521 20257
intro 20258
* 12136 69
= 20260 1
* 112 83
* 112 69
* 127 20263
= 20264 1
* 112 10163
* 146 148
= 1 20267
spec 19876 70 19877
refl 432
law 20270
subst 20268 432 20266 20269 20271
= 20264 9914
= 20263 1
* 17 148
= 1 20275
= 20275 1
= 20275 70
refl 10163
law 20279
subst 20278 70 10209 19087 20280
subst 20277 19464 19327 19485 20281
subst 20276 10163 19327 20282 20280
* 17 64
= 19846 1
* 1 69
= 19855 59
refl 20286
law 20288
subst 20287 69 10111 11582 20289
* 10209 5
spec 19081 5 19082
* 70 5
= 19867 10209
refl 20293
law 20295
subst 20294 70 10209 19087 20296
= 1 19867
spec 9938 5 19092
subst 20298 20293 20284 20299 20296
subst 20285 20293 20291 20297 20300
subst 20285 20291 20286 20292 20301
subst 20285 20286 19327 20290 20302
= 20263 335
refl 83
law 20305
subst 20304 59 64 10212 20306
subst 20274 20284 19327 20303 20307
subst 20274 19327 10163 20283 20308
refl 20262
law 20310
subst 20273 83 10163 20309 20311
subst 20265 20266 432 20272 20312
spec 18374 59 18375
subst 20261 20262 432 20313 20314
gen 20315
gen 20316
gen 20317
gen 20318
mp 437 20259 20319
intro 20320
spec 419 1 2310
mp 326 20322 2310
* 17 18976
s 20324
= 979 20325
imp 20326 89
all 20327
imp 20328 89
s 59
* 6 20330
= 20331 423
spec 20327 20330 2310
s 64
* 193 20334
* 1 1
* 1 20336
s 20337
= 20335 20338
subst 6074 5 193 2310 6311
* 6 5
s 20341
* 14147 20342
= 20343 1
+ 20336 20337
+ 20336 20345
+ 20336 20346
+ 1 20347
+ 1 20348
+ 1 20349
+ 51 20350
+ 51 20351
* 193 193
* 193 20353
s 20354
* 6 6
* 6 20356
s 20357
= 1 20358
= 20358 1
+ 20351 51
+ 421 422
+ 421 20362
+ 421 20363
+ 5 20364
+ 5 20365
+ 5 20366
+ 51 20367
+ 20368 51
= 20369 1
+ 20350 51
+ 51 20371
+ 20367 51
+ 51 20373
= 20374 313
= 20373 1
+ 51 20349
+ 1 20377
spec 18493 20349 18495
+ 20349 51
+ 1 20380
+ 20366 51
+ 5 20382
= 20383 8
= 20382 1
+ 51 20348
+ 1 20386
spec 18493 20348 18495
+ 20348 51
+ 1 20389
+ 20365 51
+ 5 20391
= 20392 8
= 20391 1
+ 51 20347
+ 1 20395
spec 18493 20347 18495
+ 20347 51
+ 1 20398
+ 20364 51
+ 5 20400
= 20401 8
= 20400 1
+ 51 20346
+ 20336 20404
+ 421 313
+ 421 1
+ 51 20407
= 20406 20408
+ 18976 8
+ 18976 1
+ 5 20411
= 20410 20412
all 20413
spec 34 20336 2310
spec 20414 51 20415
spec 20409 20346 20416
+ 20346 51
+ 20336 20418
+ 20363 51
+ 421 20420
= 20421 20407
= 20420 1
+ 51 20345
+ 20336 20424
spec 20409 20345 20416
+ 20345 51
+ 20336 20427
+ 20362 51
+ 421 20429
= 20430 20407
= 20429 1
+ 51 20337
+ 20336 20433
spec 20409 20337 20416
+ 20337 51
+ 20336 20436
+ 422 51
+ 421 20438
= 20439 20407
+ 422 1
+ 1 422
= 20441 20442
spec 15 20337 2310
spec 20443 51 20444
refl 20437
law 20446
subst 20440 20436 20433 20445 20447
+ 20362 1
+ 421 20441
= 20449 20450
+ 18976 5
+ 20452 1
= 20453 20410
all 20454
spec 23 20336 2310
spec 20455 20337 20456
spec 20451 51 20457
subst 20432 20437 20434 20448 20458
subst 20432 20434 20424 20435 20459
refl 20428
law 20461
subst 20431 20427 20424 20460 20462
+ 20363 1
+ 421 20449
= 20464 20465
spec 20455 20345 20456
spec 20466 51 20467
subst 20423 20428 20425 20463 20468
subst 20423 20425 20404 20426 20469
refl 20419
law 20471
subst 20422 20418 20404 20470 20472
+ 20364 1
+ 421 20464
= 20474 20475
spec 20455 20346 20456
spec 20476 51 20477
subst 20403 20419 20405 20473 20478
subst 20403 20405 20395 20417 20479
refl 20399
law 20481
subst 20402 20398 20395 20480 20482
+ 20365 1
+ 5 20474
= 20484 20485
spec 22 20347 17101
spec 20486 51 20487
subst 20394 20399 20396 20483 20488
subst 20394 20396 20386 20397 20489
refl 20390
law 20491
subst 20393 20389 20386 20490 20492
+ 20366 1
+ 5 20484
= 20494 20495
spec 22 20348 17101
spec 20496 51 20497
subst 20385 20390 20387 20493 20498
subst 20385 20387 20377 20388 20499
refl 20381
law 20501
subst 20384 20380 20377 20500 20502
+ 20367 1
+ 5 20494
= 20504 20505
spec 22 20349 17101
spec 20506 51 20507
subst 20376 20381 20378 20503 20508
subst 20376 20378 20351 20379 20509
refl 20372
law 20511
subst 20375 20371 20351 20510 20512
+ 20368 1
+ 51 20504
= 20514 20515
spec 3720 20350 3721
spec 20516 51 20517
subst 20370 20372 20352 20513 20518
s 20351
= 1 20369
+ 20351 0
s 20522
+ 20368 0
s 20524
= 20525 193
add0 20351
law 20527
refl 20523
law 20529
subst 20526 20522 20351 20528 20530
addS 20351 0
law 20532
subst 20370 20523 20520 20531 20533
refl 20361
law 20535
subst 20521 20361 20520 20534 20536
= 20358 193
= 20357 1
+ 1 20336
+ 1 20540
+ 51 20541
* 313 20542
+ 5 421
+ 5 20544
+ 51 20545
* 3716 20546
= 20547 1
+ 1 20346
+ 20542 20549
+ 5 20363
+ 20546 20551
= 20552 1
+ 20541 20549
+ 51 20554
+ 20545 20551
+ 51 20556
= 20557 313
= 20556 1
+ 20540 20549
+ 1 20560
+ 20544 20551
+ 5 20562
= 20563 8
= 20562 1
+ 20336 20549
+ 1 20566
+ 421 20551
+ 5 20568
= 20569 8
+ 421 8
+ 5 20407
= 20571 20572
spec 20414 1 20415
spec 20573 20346 20574
refl 20567
law 20576
subst 20570 20566 20348 20575 20577
+ 20544 1
= 20579 20572
spec 22 20336 17101
spec 20580 20549 20581
subst 20565 20567 20349 20578 20582
refl 20561
law 20584
subst 20564 20560 20349 20583 20585
+ 20545 1
+ 5 20579
= 20587 20588
spec 22 20540 17101
spec 20589 20549 20590
subst 20559 20561 20350 20586 20591
refl 20555
law 20593
subst 20558 20554 20350 20592 20594
+ 20546 1
+ 51 20587
= 20596 20597
spec 3720 20541 3721
spec 20598 20549 20599
subst 20553 20555 20351 20595 20600
* 51 20542
* 1 20542
+ 20602 20603
* 51 20546
* 5 20546
+ 20605 20606
= 20607 1
+ 20542 20603
+ 20546 20606
= 20610 20596
= 20606 1
* 1 20541
+ 52 20613
* 5 20545
+ 6852 20615
= 20616 1
+ 1 20613
+ 5 20615
= 20619 8
= 20615 1
* 1 20540
+ 20336 20622
* 5 20544
+ 421 20624
= 20625 20407
* 5 8
+ 421 59
= 20627 20628
spec 73 1 17200
spec 20629 20336 20630
refl 20623
law 20632
subst 20626 20622 20345 20631 20633
spec 20629 20540 20630
subst 20621 20623 20346 20634 20635
refl 20618
law 20637
subst 20620 20613 20346 20636 20638
+ 1 20615
= 20616 20640
refl 20614
law 20642
subst 20641 52 1 6855 20643
subst 20617 20618 20549 20639 20644
spec 17214 20541 17215
subst 20612 20614 20549 20645 20646
refl 20609
law 20648
subst 20611 20603 20549 20647 20649
+ 1 20606
= 20607 20651
= 20605 1
* 51 20541
+ 19132 20654
* 51 20545
+ 19132 20656
= 20657 1
+ 51 20654
+ 51 20656
= 20660 313
= 20656 1
* 51 20540
+ 55 20663
* 51 20544
+ 244 20665
= 20666 1
+ 1 20663
+ 5 20665
= 20669 8
= 20665 1
* 51 20336
+ 55 20672
* 51 421
+ 244 20674
= 20675 1
+ 1 20672
+ 5 20674
= 20678 8
spec 56 20336 2310
refl 20677
law 20681
subst 20679 20672 20336 20680 20682
+ 1 20674
= 20675 20684
refl 20673
law 20686
subst 20685 55 1 10663 20687
subst 20676 20677 20540 20683 20688
spec 10092 1 10093
spec 10091 20336 20690
subst 20671 20673 20540 20689 20691
refl 20668
law 20693
subst 20670 20663 20540 20692 20694
+ 1 20665
= 20666 20696
refl 20664
law 20698
subst 20697 55 1 10663 20699
subst 20667 20668 20541 20695 20700
spec 10091 20540 20690
subst 20662 20664 20541 20701 20702
refl 20659
law 20704
subst 20661 20654 20541 20703 20705
+ 1 20656
= 20657 20707
refl 20655
law 20709
subst 20708 19132 51 19147 20710
subst 20658 20659 20542 20706 20711
spec 19154 20541 19155
subst 20653 20655 20542 20712 20713
refl 20604
law 20715
subst 20652 20602 20542 20714 20716
subst 20608 20609 20550 20650 20717
spec 8306 1 8307
spec 8305 20542 20719
subst 20548 20604 20550 20718 20720
subst 20548 20550 20351 20601 20721
* 313 20353
* 3716 20356
= 20724 8303
= 20356 1
* 313 313
* 3716 3716
= 20728 1
+ 313 20540
spec 3719 20540 19591
* 1 313
+ 19152 20732
* 51 3716
* 5 3716
+ 20734 20735
= 20736 1
+ 313 20732
+ 3716 20735
= 20739 3717
= 20735 1
+ 52 20336
+ 6852 421
+ 1 421
= 20743 20744
refl 20742
law 20746
subst 20745 52 1 6855 20747
spec 17214 1 17215
subst 20741 20742 20540 20748 20749
refl 20738
law 20751
subst 20740 20732 20540 20750 20752
+ 1 20735
= 20736 20754
= 20734 1
+ 19132 244
= 20757 1
+ 51 55
+ 51 244
= 20760 313
refl 20759
law 20762
subst 20761 55 1 10663 20763
+ 1 244
= 20757 20765
refl 19153
law 20767
subst 20766 19132 51 19147 20768
subst 20758 20759 313 20764 20769
spec 19154 1 19155
subst 20756 19153 313 20770 20771
refl 20733
law 20773
subst 20755 19152 313 20772 20774
subst 20737 20738 20730 20753 20775
spec 8305 313 20719
subst 20729 20733 20730 20776 20777
subst 20729 20730 20542 20731 20778
* 313 193
* 3716 6
= 20781 8303
refl 20780
law 20783
subst 20782 193 313 19610 20784
* 1 6
= 20356 20786
refl 20353
law 20788
subst 20787 193 313 19610 20789
subst 20726 20780 20727 20785 20790
subst 20726 20727 20542 20779 20791
refl 20723
law 20793
subst 20725 20353 20542 20792 20794
* 1 20356
= 20357 20796
refl 20354
law 20798
subst 20797 193 313 19610 20799
subst 20539 20723 20543 20795 20800
subst 20539 20543 20351 20722 20801
refl 20355
law 20803
subst 20538 20354 20351 20802 20804
subst 20360 20520 20361 20537 20805
subst 20360 20361 20352 20519 20806
subst 20359 20355 20352 20807 20804
+ 51 313
+ 51 20540
* 20809 20810
+ 51 3716
+ 51 20544
* 20812 20813
= 20814 1
+ 1 20549
+ 51 20816
+ 20810 20817
+ 5 20551
+ 51 20819
+ 20813 20820
= 20821 1
+ 20540 20817
+ 51 20823
+ 20544 20820
+ 51 20825
= 20826 313
= 20825 1
+ 20336 20817
+ 1 20829
+ 421 20820
+ 5 20831
= 20832 8
= 20831 1
+ 20336 20816
+ 51 20835
+ 421 20819
+ 51 20837
= 20838 313
= 20837 1
spec 20573 20549 20574
subst 20840 20567 20349 20578 20841
refl 20836
law 20843
subst 20839 20835 20349 20842 20844
spec 20409 20816 20416
subst 20834 20836 20377 20845 20846
refl 20830
law 20848
subst 20833 20829 20377 20847 20849
spec 20580 20817 20581
subst 20828 20830 20378 20850 20851
subst 20828 20378 20351 20379 20852
refl 20824
law 20854
subst 20827 20823 20351 20853 20855
+ 20813 1
+ 51 20579
= 20857 20858
spec 3720 20540 3721
spec 20859 20817 20860
subst 20822 20824 20352 20856 20861
* 51 20810
* 313 20810
+ 20863 20864
* 51 20813
* 3716 20813
+ 20866 20867
= 20868 1
+ 20810 20864
+ 20813 20867
= 20871 20857
= 20867 1
+ 1 20345
+ 20810 20874
+ 5 20362
+ 20813 20876
= 20877 1
+ 20540 20874
+ 51 20879
+ 20544 20876
+ 51 20881
= 20882 313
= 20881 1
+ 20336 20874
+ 1 20885
+ 421 20876
+ 5 20887
= 20888 8
spec 20573 20345 20574
refl 20886
law 20891
subst 20889 20885 20549 20890 20892
spec 20580 20874 20581
subst 20884 20886 20816 20893 20894
refl 20880
law 20896
subst 20883 20879 20816 20895 20897
spec 20859 20874 20860
subst 20878 20880 20817 20898 20899
* 1 20810
+ 20863 20901
* 5 20813
+ 20866 20903
= 20904 1
+ 20810 20901
+ 20813 20903
= 20907 20857
= 20903 1
+ 52 20622
+ 6852 20624
= 20911 1
+ 1 20622
+ 5 20624
= 20914 8
refl 20913
law 20916
subst 20915 20622 20345 20631 20917
+ 1 20624
= 20911 20919
refl 20910
law 20921
subst 20920 52 1 6855 20922
subst 20912 20913 20874 20918 20923
spec 17214 20540 17215
subst 20909 20910 20874 20924 20925
refl 20906
law 20927
subst 20908 20901 20874 20926 20928
+ 1 20903
= 20904 20930
= 20866 1
+ 19132 20663
+ 19132 20665
= 20934 1
+ 51 20663
+ 51 20665
= 20937 313
refl 20936
law 20939
subst 20938 20663 20540 20692 20940
= 20934 20696
refl 20933
law 20943
subst 20942 19132 51 19147 20944
subst 20935 20936 20810 20941 20945
spec 19154 20540 19155
subst 20932 20933 20810 20946 20947
refl 20902
law 20949
subst 20931 20863 20810 20948 20950
subst 20905 20906 20875 20929 20951
spec 8305 20810 20719
subst 20873 20902 20875 20952 20953
subst 20873 20875 20817 20900 20954
refl 20870
law 20956
subst 20872 20864 20817 20955 20957
+ 1 20867
= 20868 20959
refl 20865
law 20961
subst 20960 20863 20810 20948 20962
subst 20869 20870 20818 20958 20963
* 20812 1
+ 55 8303
= 20965 20966
spec 8306 313 8307
spec 20967 20810 20968
subst 20815 20865 20818 20964 20969
subst 20815 20818 20352 20862 20970
* 193 1
s 20972
* 20809 20973
* 20812 20342
= 20975 20965
= 20342 1
+ 20540 51
+ 20544 51
= 20979 1
+ 51 20336
+ 1 20981
spec 18493 20336 18495
+ 20336 51
+ 1 20984
+ 421 51
+ 5 20986
= 20987 8
= 20407 20744
spec 15 20336 2310
spec 20989 51 20990
refl 20985
law 20992
subst 20988 20984 20981 20991 20993
spec 20580 51 20581
subst 20980 20985 20982 20994 20995
subst 20980 20982 20810 20983 20996
s 20540
= 1 20979
+ 20540 0
s 21000
+ 20544 0
s 21002
= 21003 193
add0 20540
law 21005
refl 21001
law 21007
subst 21004 21000 20540 21006 21008
addS 20540 0
law 21010
subst 20980 21001 20998 21009 21011
refl 20978
law 21013
subst 20999 20978 20998 21012 21014
= 20342 193
= 20341 1
* 313 1
* 3716 5
= 21019 1
+ 55 20336
+ 244 421
= 21022 20744
refl 21021
law 21024
subst 21023 55 1 10663 21025
spec 8305 1 20719
subst 21020 21021 20540 21026 21027
= 20341 64
refl 20972
law 21030
subst 21029 193 313 19610 21031
subst 21017 21018 20540 21028 21032
refl 20973
law 21034
subst 21016 20972 20540 21033 21035
subst 20977 20998 20978 21015 21036
subst 20977 20978 20810 20997 21037
refl 20974
law 21039
subst 20976 20973 20810 21038 21040
* 1 20342
= 20343 21042
s 193
= 14147 1
+ 313 51
+ 3716 51
= 21047 1
+ 51 3778
+ 51 19567
= 21050 313
refl 21049
law 21052
subst 21051 3778 313 19596 21053
spec 3719 51 19591
subst 21048 21049 20809 21054 21055
s 313
= 1 21047
+ 313 0
s 21059
+ 3716 0
s 21061
= 21062 193
add0 313
law 21064
refl 21060
law 21066
subst 21063 21059 313 21065 21067
addS 313 0
law 21069
subst 21048 21060 21057 21068 21070
refl 21046
law 21072
subst 21058 21046 21057 21071 21073
= 14147 193
refl 21044
law 21076
subst 21075 193 313 19610 21077
subst 21045 21057 21046 21074 21078
subst 21045 21046 20809 21056 21079
* 21044 20973
refl 21081
law 21082
subst 21043 21044 20809 21080 21083
subst 20344 20974 20811 21041 21084
subst 20344 20811 20352 20971 21085
subst 20344 20352 20355 20808 21086
subst 20339 193 5 20340 21087
mp 20332 20333 21088
intro 21089
mp 20329 2310 21090
intro 21091
gen 21092
mp 196 20323 21093
intro 21094
dne 21095
intro 21096
gen 21097
mp 429 20321 21098
intro 21099
spec 198 1 2310
spec 11498 1 11499
mp 326 21102 2310
subst 4594 1 0 2310 4603
mp 11496 21103 21104
intro 21105
mp 192 21101 21106
intro 21107
gen 21108
mp 420 21100 21109
intro 21110
imp 407 89
all 21112
= 15816 17
imp 21114 89
all 21115
imp 21116 89
imp 21117 89
imp 691 21118
imp 21119 89
imp 21120 89
all 21121
imp 21122 89
* 193 5
spec 397 21124 2310
spec 21123 17 21125
imp 699 89
all 21127
imp 21128 89
spec 21127 1 2310
imp 15823 699
* 459 1
+ 21132 5
= 21133 590
imp 21134 89
all 21135
imp 21136 89
imp 21137 89
imp 13638 21138
imp 21139 89
imp 21140 13647
all 21141
= 400 597
imp 21143 89
all 21144
imp 21145 89
imp 21146 89
imp 268 21147
imp 21148 89
= 597 270
imp 21150 89
all 21151
imp 21152 89
imp 21153 89
imp 268 21154
imp 21155 89
imp 21149 21156
all 21157
all 21158
spec 411 112 2310
spec 21159 17 21160
spec 21142 5 21161
spec 21131 1 21162
mp 407 21163 2310
mp 277 21130 21164
intro 21165
mp 21129 2310 21166
intro 21167
gen 21168
mp 21113 21126 21169
intro 21170
dne 21171
gen 21172
gen 21173
gen 21174
mp 418 21111 21175
intro 21176
mp 406 2310 15962
intro 21178
dne 21179
mp 268 2310 21180
mp 404 2310 2310
intro 21182
intro 21183
mp 406 2310 21184
intro 21185
dne 21186
spec 542 1 2310
= 1 15975
subst 21189 400 127 2310 15983
subst 12370 400 270 15984 21190
mp 271 21188 21191
intro 21192
mp 544 2310 21193
intro 21194
gen 21195
mp 403 21187 21196
intro 21197
dne 21198
mp 274 21181 21199
intro 21200
intro 21201
gen 21202
gen 21203
gen 21204
gen 21205
mp 412 21177 21206
intro 21207
= 386 168
imp 21209 89
all 21210
imp 21211 89
imp 21212 89
imp 384 21213
imp 21214 89
imp 21215 89
all 21216
imp 21217 89
imp 396 21218
all 21219
= 7 168
imp 21221 89
all 21222
imp 21223 89
+ 979 5
= 21225 0
imp 21226 89
all 21227
imp 21228 89
imp 21229 89
imp 21224 21230
imp 21231 89
imp 21232 89
all 21233
imp 21234 89
ind 396
+ 58 0
= 21237 0
imp 21238 89
all 21239
imp 21240 89
imp 21241 89
imp 317 21242
imp 21243 89
spec 21233 0 2310
mp 317 2310 19536
* 193 0
+ 21247 0
= 21248 0
spec 21239 0 2310
* 6 0
+ 21251 0
= 21252 1
mul0 193
law 21254
add0 21247
law 21256
subst 21253 21247 0 21255 21257
mp 21249 21250 21258
intro 21259
mp 21241 21246 21260
intro 21261
mp 21244 21245 21262
intro 21263
mp 21235 21236 21264
+ 646 5
= 21266 380
imp 21267 89
all 21268
imp 21269 89
imp 21270 89
imp 6356 21271
imp 21272 89
imp 21273 89
all 21274
imp 21275 89
mp 390 2310 2310
intro 21277
intro 21278
mp 392 2310 21279
intro 21280
dne 21281
+ 6986 5
= 21283 636
imp 21284 89
all 21285
imp 21286 89
imp 21287 89
imp 18739 21288
imp 21289 89
imp 21290 89
all 21291
imp 21292 89
= 6 380
imp 21294 89
= 13850 636
imp 21296 89
all 21297
imp 21298 89
+ 646 168
= 21300 380
imp 21301 89
all 21302
imp 21303 89
imp 21304 89
imp 21299 21305
imp 21306 89
spec 21291 6 2310
imp 19566 89
= 13855 5
imp 21310 89
all 21311
imp 21312 89
imp 21309 21313
imp 6531 21314
spec 210 6 2310
spec 21315 380 21316
mp 15153 21317 2310
mp 21295 21318 2310
mp 21299 2310 21319
+ 385 6
= 21321 168
spec 21302 1 2310
+ 643 168
= 21324 1
s 386
s 16005
= 21327 193
refl 21326
law 21329
subst 21328 386 17 2310 21330
addS 385 5
law 21332
subst 21325 21326 168 21331 21333
mp 21322 21323 21334
intro 21335
mp 21304 21320 21336
intro 21337
mp 21307 21308 21338
intro 21339
mp 21293 2310 21340
intro 21341
+ 646 0
= 21343 380
imp 21344 89
all 21345
imp 21346 89
imp 21347 89
imp 12893 21348
imp 21349 89
spec 21291 0 2310
spec 317 112 2310
mp 12893 2310 21352
* 380 193
+ 21354 0
= 21355 168
spec 21345 193 2310
+ 16416 0
= 21358 1
+ 385 380
= 16261 1
+ 64 1
+ 64 168
= 21362 21363
= 1 168
refl 6
law 21366
subst 21365 6 380 2310 21367
subst 5390 380 6 21368 5411
+ 58 6
refl 21370
law 21371
subst 21364 6 380 21369 21372
subst 21361 21321 168 21334 21373
mulS 380 1
law 21375
add0 21354
law 21377
subst 21359 21354 21360 21376 21378
subst 21359 21360 168 21374 21379
mp 21356 21357 21380
intro 21381
mp 21347 21353 21382
intro 21383
mp 21350 21351 21384
intro 21385
mp 21293 2310 21386
intro 21387
mp 21295 21342 21388
intro 21389
dne 21390
mp 21293 2310 21391
intro 21392
gen 21393
mp 389 21282 21394
intro 21395
dne 21396
intro 21397
mp 392 2310 16152
intro 21399
dne 21400
mp 384 21398 21401
mp 21276 2310 21402
intro 21403
gen 21404
mp 395 2310 21405
intro 21406
dne 21407
intro 21408
gen 21409
mp 21220 21265 21410
gen 21411
mp 398 21208 21412
intro 21413
= 8 380
imp 21415 89
all 21416
imp 21417 89
imp 21418 365
imp 326 21419
all 21420
imp 21421 369
imp 21422 89
imp 21423 89
imp 326 21424
imp 21425 89
imp 21426 89
all 21427
imp 21428 89
imp 377 21429
all 21430
imp 216 89
all 21432
imp 21433 89
imp 21434 365
imp 326 21435
all 21436
imp 21437 200
imp 21438 89
imp 21439 89
imp 326 21440
imp 21441 89
imp 21442 89
all 21443
imp 21444 89
ind 377
= 59 168
imp 21447 89
all 21448
imp 21449 89
imp 21434 21450
imp 326 21451
all 21452
imp 102 89
imp 21453 21454
imp 21455 89
imp 21456 89
imp 317 21457
imp 21458 89
spec 21443 193 2310
= 313 0
imp 21461 89
all 21462
imp 21463 89
spec 181 0 2310
imp 108 326
imp 322 21466
all 21467
spec 125 51 2310
spec 21468 1 21469
spec 21467 0 21470
mp 326 21471 2310
mp 21434 21472 2310
mp 21464 21465 21473
intro 21474
dne 21475
intro 21476
intro 21477
gen 21478
mp 21453 2310 21479
mp 102 21480 15798
intro 21481
mp 21456 21246 21482
intro 21483
mp 21459 21460 21484
intro 21485
mp 21445 21446 21486
= 8 636
imp 21488 89
all 21489
imp 21490 89
imp 21491 365
imp 326 21492
all 21493
imp 710 89
imp 21494 21495
imp 21496 89
imp 21497 89
imp 326 21498
imp 21499 89
imp 21500 89
all 21501
imp 21502 89
* 5 168
= 313 21504
imp 21505 89
all 21506
imp 21507 89
* 17 380
= 59 21509
imp 21510 89
all 21511
imp 21512 89
imp 21418 21513
imp 326 21514
all 21515
= 113 21504
imp 21517 89
all 21518
imp 21519 89
imp 21520 89
imp 21516 21521
imp 21522 89
imp 21523 89
imp 21508 21524
imp 21525 89
spec 21501 20786 2310
= 313 168
imp 21528 89
all 21529
imp 21530 89
spec 333 1 2310
spec 332 6 21532
mp 326 21533 2310
spec 317 5 2310
mp 21531 21534 21535
mp 21508 2310 21536
imp 21365 89
= 70 112
imp 21539 89
all 21540
imp 21541 89
= 70 148
imp 21543 89
all 21544
imp 21545 89
imp 21542 21546
spec 346 1 2310
spec 345 5 21548
spec 21547 168 21549
imp 445 494
imp 326 21551
spec 21552 1 2310
mp 326 21553 2310
spec 348 17 18858
spec 209 168 18856
mp 21418 21556 2310
mp 21538 21557 2310
mp 384 21555 21558
mp 361 21554 21559
mp 365 21550 21560
mp 21513 2310 21561
intro 21562
= 64 21504
spec 21511 5 2310
= 10209 21509
subst 4594 1 168 2310 4603
* 1 380
= 385 21568
spec 66 168 2310
spec 21569 5 21570
subst 21566 168 1 21567 21571
mp 21564 21565 21572
intro 21573
mp 21513 2310 21574
intro 21575
mp 21538 21563 21576
intro 21577
dne 21578
intro 21579
intro 21580
gen 21581
mp 21516 2310 21582
= 8 21504
imp 21584 89
all 21585
imp 21586 89
spec 14948 1 14949
spec 16644 20786 21588
mp 121 21589 2310
spec 356 1 2310
spec 355 6 21591
mp 21531 21592 21535
mp 21587 21590 21593
mp 21520 21583 21594
intro 21595
mp 21523 21537 21596
intro 21597
mp 21526 21527 21598
intro 21599
intro 21600
mp 121 2310 2310
intro 21602
intro 21603
mp 370 2310 21604
intro 21605
dne 21606
mp 121 21601 21607
intro 21608
mp 368 2310 2310
intro 21610
intro 21611
mp 370 2310 21612
intro 21613
dne 21614
mp 368 21609 21615
intro 21616
mp 371 2310 2310
intro 21618
intro 21619
mp 373 2310 21620
intro 21621
dne 21622
mp 371 21617 21623
intro 21624
mp 373 2310 15118
intro 21626
dne 21627
mp 326 21625 21628
intro 21629
mp 374 21630 2310
mp 21503 2310 21631
intro 21632
gen 21633
mp 376 2310 21634
intro 21635
dne 21636
intro 21637
gen 21638
mp 21431 21487 21639
gen 21640
mp 379 21414 21641
intro 21642
+ 17154 1
= 21644 69
imp 21645 89
all 21646
imp 21647 89
= 25 17154
imp 21649 89
all 21650
imp 21651 89
= 113 17896
imp 21653 89
all 21654
imp 21655 89
+ 17896 1
= 21657 5
imp 21658 89
all 21659
imp 21660 89
imp 21661 121
imp 21656 21662
spec 16645 6852 16646
spec 21663 59 21664
= 5 6852
imp 4593 121
spec 110 5 2310
spec 21667 6852 21668
= 1 17154
refl 6852
law 21671
subst 21670 6852 5 17172 21672
mp 21666 21669 21673
mp 21652 21665 21674
= 21657 148
imp 21676 89
all 21677
imp 21678 89
imp 326 21679
imp 6083 21680
= 147 17907
imp 21682 89
all 21683
imp 21684 89
imp 108 21685
imp 6139 21686
all 21687
= 2615 112
imp 21689 89
all 21690
imp 21691 89
+ 8248 1
= 21693 148
imp 21694 89
all 21695
imp 21696 89
imp 108 21697
imp 21692 21698
all 21699
all 21700
spec 157 5 2310
spec 21701 5 21702
spec 21688 51 21703
spec 21681 1 21704
mp 6562 21705 15147
mp 326 21706 2310
mp 21648 21675 21707
intro 21708
gen 21709
gen 21710
mp 357 21643 21711
intro 21712
+ 19569 1
= 21714 19567
imp 21715 89
all 21716
imp 21717 89
= 8379 18
imp 21719 89
all 21720
imp 21721 89
imp 21722 4394
all 21723
spec 166 5 2310
spec 21724 1 21725
spec 164 51 21726
= 169 19567
imp 21728 89
all 21729
imp 21730 89
= 21714 168
imp 21732 89
all 21733
imp 21734 89
+ 3406 1
= 21736 380
imp 21737 89
all 21738
imp 21739 89
= 21736 5
imp 21741 89
all 21742
imp 21743 89
imp 6531 21744
imp 21740 21745
= 2032 17
imp 21747 89
all 21748
imp 21749 89
= 2032 5
imp 21751 89
all 21752
imp 21753 89
imp 108 21754
imp 21750 21755
all 21756
spec 125 19567 2310
spec 21757 6 21758
spec 21746 3778 21759
= 19567 6
imp 19571 21744
spec 110 19567 2310
spec 21762 6 21763
subst 21365 6 3716 19584 21367
subst 19571 3716 6 21765 19568
mp 21761 21764 21766
mp 21735 21760 21767
= 7 19567
imp 21769 89
all 21770
imp 21771 89
= 740 168
imp 21773 89
all 21774
imp 21775 89
imp 186 6531
imp 21776 21777
spec 6540 193 6541
spec 21778 3778 21779
mp 173 21780 2310
= 193 3778
imp 19594 186
spec 110 193 2310
spec 21783 3778 21784
subst 19597 3778 313 19596 19608
subst 19594 313 3778 21786 19610
mp 21782 21785 21787
mp 21772 21781 21788
mp 21731 21768 21789
mp 21718 21727 21790
intro 21791
gen 21792
gen 21793
mp 350 21713 21794
intro 21795
= 9914 430
imp 21797 89
all 21798
imp 21799 89
* 112 64
= 21801 69
spec 21798 64 2310
* 127 10111
= 21804 1
* 335 5
* 17907 17
= 21807 10209
refl 21806
law 21809
subst 21808 335 17 2310 21810
= 1 21807
spec 9899 1 9900
spec 17942 5 21813
subst 21812 21806 21801 21814 21810
subst 21805 21806 69 21811 21815
mp 21802 21803 21816
intro 21817
mp 21800 2310 21818
intro 21819
gen 21820
mp 338 2310 21821
intro 21822
dne 21823
intro 21824
gen 21825
gen 21826
gen 21827
mp 347 21796 21828
intro 21829
+ 19132 1
= 21831 69
imp 21832 89
all 21833
imp 21834 89
= 313 19132
imp 21836 89
all 21837
imp 21838 89
= 21831 5
imp 21840 89
all 21841
imp 21842 89
imp 21843 326
imp 21839 21844
spec 21468 19132 21469
spec 21845 59 21846
= 51 19132
= 51 1
imp 21849 326
spec 110 51 2310
spec 21850 19132 21851
= 1 19132
refl 19132
law 21854
subst 21853 19132 51 19147 21855
mp 21848 21852 21856
mp 21839 21847 21857
= 21831 148
imp 21859 89
all 21860
imp 21861 89
imp 326 21862
imp 571 21863
= 16702 17907
imp 21865 89
all 21866
imp 21867 89
imp 108 21868
imp 441 21869
all 21870
spec 16717 5 16718
spec 21871 51 21872
spec 21864 1 21873
mp 322 21874 2310
mp 326 21875 2310
mp 21835 21858 21876
intro 21877
intro 21878
gen 21879
gen 21880
mp 334 21830 21881
intro 21882
imp 97 317
spec 175 0 2310
spec 21884 1 21885
mp 97 21886 18638
gen 21887
mp 318 21883 21888
intro 21889
= 51 251
imp 21891 89
all 21892
imp 21893 89
imp 21894 89
imp 249 21895
imp 21896 89
= 51 270
imp 21898 89
all 21899
imp 21900 89
imp 21901 89
imp 268 21902
imp 21903 89
= 51 289
imp 21905 89
all 21906
imp 21907 89
imp 21908 89
imp 287 21909
imp 21910 89
imp 21904 21911
imp 262 21912
all 21913
all 21914
imp 21897 89
imp 21915 21916
imp 21917 89
imp 21918 89
imp 21897 21919
imp 21920 89
imp 21921 89
all 21922
imp 21923 89
spec 310 51 2310
s 19132
= 243 21926
imp 21927 89
all 21928
imp 21929 89
* 1 21926
+ 21931 51
= 51 21932
imp 21933 89
all 21934
imp 21935 89
imp 21936 89
imp 21930 21937
imp 21938 89
* 168 51
s 21940
= 7 21941
imp 21942 89
all 21943
imp 21944 89
* 1 21941
+ 21946 5
= 51 21947
imp 21948 89
all 21949
imp 21950 89
imp 21951 89
imp 21945 21952
imp 21953 89
* 281 51
s 21955
= 280 21956
imp 21957 89
all 21958
imp 21959 89
* 1 21956
+ 21961 278
= 51 21962
imp 21963 89
all 21964
imp 21965 89
imp 21966 89
imp 21960 21967
imp 21968 89
imp 21954 21969
imp 262 21970
all 21971
all 21972
imp 21939 89
imp 21973 21974
imp 21975 89
imp 21976 89
imp 21939 21977
imp 21978 89
spec 21922 51 2310
+ 242 0
= 21981 21926
spec 21928 0 2310
= 21981 1
+ 51 51
= 1 21926
= 21926 1
= 1 21985
= 21985 1
+ 51 0
s 21990
= 21991 193
refl 21991
law 21993
subst 21992 21990 51 6367 21994
addS 51 0
law 21996
subst 21989 21991 242 21995 21997
refl 21985
law 21999
subst 21988 21985 242 21998 22000
= 21926 193
refl 21926
law 22003
subst 22002 19132 51 19147 22004
subst 21987 242 21985 22001 22005
subst 21986 21926 21985 22006 22004
+ 21985 0
add0 21985
law 22009
= 21981 4351
refl 21981
law 22012
subst 22011 242 21985 22001 22013
subst 21984 22008 21985 22010 22014
subst 21984 21985 21926 22007 22015
mp 21982 21983 22016
intro 22017
mp 21930 2310 22018
* 0 21926
+ 22020 51
= 51 22021
spec 21934 0 2310
= 1 22021
= 22021 1
+ 0 51
spec 3 51 2310
= 22021 3778
= 22020 1
* 0 21985
spec 49 21985 2310
= 22020 48
refl 22020
law 22033
subst 22032 21926 21985 22006 22034
subst 22029 22030 0 22031 22035
refl 22021
law 22037
subst 22028 22020 0 22036 22038
subst 22025 22026 51 22027 22039
subst 22024 22021 51 22040 22038
mp 22022 22023 22041
intro 22042
mp 21936 22019 22043
intro 22044
mp 21939 2310 22045
mp 21973 2310 15204
mp 21939 22047 22045
intro 22048
mp 21976 22046 22049
intro 22050
mp 21979 21980 22051
intro 22052
mp 21924 21925 22053
intro 22054
mp 312 21890 22055
intro 22056
mp 186 2310 16492
intro 22058
dne 22059
intro 22060
gen 22061
gen 22062
mp 241 22057 22063
intro 22064
imp 4594 89
spec 209 5 18856
mp 204 22067 4330
spec 21667 1 21668
subst 4594 1 5 2310 4603
mp 104 22069 22070
mp 108 2310 22071
intro 22072
mp 22066 22068 22073
intro 22074
gen 22075
gen 22076
mp 237 22065 22077
intro 22078
imp 117 89
= 221 220
* 112 193
= 220 22082
imp 22083 5803
imp 1311 22084
= 22082 221
imp 22086 4561
imp 4394 22087
all 22088
spec 226 5 2310
spec 22089 17 22090
spec 22085 1 22091
imp 21495 445
spec 206 17 2310
spec 22093 5 22094
mp 22080 22095 2310
mp 457 22092 22096
* 112 6
= 1 22098
refl 220
law 22100
subst 22099 220 221 2310 22101
mp 22081 22097 22102
subst 6074 5 17 22103 6311
mp 37 2310 22104
intro 22105
= 22082 220
imp 22107 5801
imp 132 22108
* 127 193
= 22110 221
= 127 5
imp 22111 22112
imp 4271 22113
all 22114
spec 226 17 2310
spec 22115 5 22116
spec 22109 1 22117
mp 117 22118 2310
mp 222 22119 2310
mp 37 2310 22120
intro 22121
mp 22080 22106 22122
intro 22123
dne 22124
intro 22125
gen 22126
gen 22127
gen 22128
mp 230 22079 22129
intro 22130
= 20786 0
= 127 128
= 1 5395
refl 5393
law 22135
subst 22134 5393 112 5399 22136
subst 22133 0 1 21104 22137
subst 11549 113 17 2310 22138
intro 22139
= 21362 0
= 10198 0
imp 22142 191
spec 218 64 2310
spec 22143 1 22144
+ 10111 5
= 22146 1
= 1 21504
mulS 1 5
law 22149
refl 20786
law 22151
subst 22148 20786 21362 22150 22152
subst 22147 20786 0 2310 22153
mp 22141 22145 22154
mp 191 22140 22155
intro 22156
+ 22098 20786
+ 22098 0
= 22158 22159
+ 1 21504
= 22161 4351
= 21504 0
imp 22162 22163
+ 1 21509
= 22165 13
= 21509 5
imp 22166 22167
all 22168
spec 46 20786 2310
spec 22169 0 22170
spec 22164 22098 22171
* 127 168
+ 22173 21504
= 22174 1
* 113 6
* 8378 168
= 22177 1
* 17 6
* 112 168
= 22180 1
+ 22173 0
= 1 22182
add0 22098
law 22184
refl 22159
law 22186
subst 22183 22159 22098 22185 22187
= 1 22173
refl 22098
law 22190
subst 22189 22098 22179 2310 22191
subst 22181 22098 22159 22188 22192
* 1 168
= 22177 22194
refl 22176
law 22196
subst 22195 113 17 2310 22197
subst 22178 22179 22159 22193 22198
+ 9399 112
+ 64 22200
+ 1 22201
= 1 22177
* 4559 3716
+ 5 127
* 22205 19551
= 22206 1
+ 1 64
+ 22208 22200
+ 19820 1
+ 5 10198
= 22210 22211
spec 22 64 17101
spec 22212 22200 22213
* 1 3716
* 112 3716
+ 22215 22216
* 5 19551
* 127 19551
+ 22218 22219
= 22220 1
+ 22208 22216
+ 19820 22219
= 22223 22210
= 22219 1
+ 112 9399
spec 3729 9399 3730
+ 17896 148
* 127 51
+ 22229 146
= 22230 1
+ 112 148
+ 127 146
= 22233 128
refl 22232
law 22235
subst 22234 148 9399 18398 22236
= 22230 20130
spec 53 112 2310
refl 22228
law 22240
subst 22238 17896 112 22239 22241
subst 22231 22232 22226 22237 22242
* 127 313
+ 22229 9914
= 22244 22245
spec 19898 51 19899
spec 22246 5 22247
subst 22225 22228 22226 22243 22248
subst 22225 22226 22200 22227 22249
refl 22222
law 22251
subst 22224 22216 22200 22250 22252
+ 1 22219
= 22220 22254
= 22218 1
+ 52 64
+ 6852 10111
+ 1 10111
= 22258 22259
refl 22257
law 22261
subst 22260 52 1 6855 22262
spec 17214 5 17215
subst 22256 22257 22208 22263 22264
refl 22217
law 22266
subst 22255 22215 22208 22265 22267
subst 22221 22222 22209 22253 22268
* 22205 1
+ 59 9914
= 22270 22271
spec 79 112 17225
spec 22272 3716 22273
subst 22207 22217 22209 22269 22274
subst 22207 22209 22202 22214 22275
* 4559 6
* 22205 168
= 22278 22270
refl 22277
law 22280
subst 22279 6 3716 19584 22281
spec 3729 1 3730
subst 22195 113 4559 22283 22197
subst 22178 22277 22204 22282 22284
subst 22178 22204 22202 22276 22285
subst 22203 22176 22202 22286 22197
+ 22200 22208
+ 9446 127
+ 22289 19820
= 22290 1
+ 64 112
+ 1 22292
+ 9399 22293
+ 10111 127
+ 5 22295
+ 9446 22296
= 22297 1
+ 9399 22292
+ 1 22299
+ 9446 22295
+ 5 22301
= 22302 8
+ 9446 10198
+ 10111 19010
= 22304 22305
spec 20022 64 20023
spec 22306 112 22307
refl 22300
law 22309
subst 22303 22299 22201 22308 22310
spec 20022 1 20023
spec 19012 22292 22312
subst 22298 22300 22202 22311 22313
+ 112 22208
+ 9399 22315
+ 127 19820
+ 9446 22317
= 22318 19010
= 22317 1
+ 112 64
+ 1 22321
+ 127 10111
+ 5 22323
= 22324 8
spec 3729 64 3730
refl 22322
law 22327
subst 22325 22321 22292 22326 22328
spec 17520 64 17521
subst 22320 22322 22293 22329 22330
refl 22316
law 22332
subst 22319 22315 22293 22331 22333
+ 22289 1
+ 9446 128
= 22335 22336
+ 9401 5
+ 22338 1
= 22339 20018
all 22340
spec 23 9399 2310
spec 22341 112 22342
spec 22337 22208 22343
subst 22291 22316 22294 22334 22344
subst 22291 22294 22202 22314 22345
+ 22200 20786
+ 22289 21504
= 22348 22335
= 21504 1
= 21504 59
subst 22351 6 3716 19584 22152
subst 22350 22215 22208 22265 22352
refl 22347
law 22354
subst 22349 20786 22208 22353 22355
= 22174 22161
= 22173 1
= 22173 9914
subst 22359 6 3716 19584 22191
subst 22358 22216 22200 22250 22360
refl 22158
law 22362
subst 22357 22098 22200 22361 22363
subst 22175 22347 22288 22356 22364
subst 22175 22288 22202 22346 22365
subst 22175 22202 22176 22287 22366
subst 22175 22176 22159 22199 22367
mp 22160 22172 22368
mp 22132 22157 22369
mp 5801 2310 22370
intro 22371
gen 22372
mp 116 2310 22373
intro 22374
dne 22375
intro 22376
intro 22377
gen 22378
gen 22379
gen 22380
mp 227 22131 22381
intro 22382
+ 5 193
= 22384 0
= 193 0
imp 22385 22386
imp 217 22387
all 22388
= 4351 0
imp 22390 1787
ind 217
mp 22391 22392 4372
= 9 0
nz 8
law 22395
s 18
= 22397 1
+ 17 6
= 1 22399
addS 5 1
law 22401
refl 22384
law 22403
subst 22400 22384 9 22402 22404
subst 22398 22384 0 2310 22405
mp 22394 22396 22406
intro 22407
dne 22408
intro 22409
intro 22410
gen 22411
mp 22389 22393 22412
gen 22413
mp 219 22383 22414
intro 22415
spec 14128 1 14129
mp 108 22417 2310
mp 187 22418 2310
mp 186 6543 22419
mp 204 22420 2310
mp 6526 6527 22421
intro 22422
dne 22423
intro 22424
intro 22425
gen 22426
gen 22427
mp 215 22416 22428
intro 22429
mp 192 21101 2310
spec 1303 1 2310
= 5910 1
= 1 133
refl 135
law 22435
subst 22434 135 17 2310 22436
subst 5824 17 135 22437 5826
= 5910 128
+ 51 4559
+ 112 193
+ 127 6
= 1 22442
= 22442 1
+ 112 313
+ 127 3716
= 22446 1
+ 51 113
+ 51 8378
= 22449 313
refl 22448
law 22451
subst 22450 113 4559 22283 22452
spec 3753 1 3759
subst 22447 22448 22440 22453 22454
= 22442 128
refl 22441
law 22457
subst 22456 193 313 19610 22458
subst 22444 22445 22440 22455 22459
subst 22443 22441 22440 22460 22458
+ 3679 1
+ 3678 5
= 22463 1
+ 3678 1
= 22465 3752
spec 3720 112 3721
spec 22466 1 22467
subst 22464 22448 22440 22453 22468
= 5910 13
refl 740
law 22471
subst 22470 380 3679 5409 22472
subst 22433 22462 22440 22469 22473
subst 22433 22440 22441 22461 22474
subst 22439 193 5 20340 22475
subst 22433 135 17 22438 22476
mp 1264 22432 22477
intro 22478
mp 1305 2310 22479
intro 22480
gen 22481
mp 196 22431 22482
intro 22483
dne 22484
mp 1267 2310 22485
intro 22486
= 112 113
= 1 5393
refl 6591
law 22490
subst 22489 6591 17 19968 22491
subst 22488 0 1 21104 22492
subst 2307 25 5 2310 22493
mp 37 2310 22494
intro 22495
dne 22496
mp 1267 2310 22497
intro 22498
mp 192 22487 22499
intro 22500
dne 22501
mp 1267 2310 22502
intro 22503
gen 22504
mp 107 2310 22505
intro 22506
dne 22507
intro 22508
intro 22509
gen 22510
gen 22511
mp 211 22430 22512
intro 22513
= 8 168
imp 22515 89
all 22516
imp 22517 89
imp 238 22518
all 22519
imp 206 22520
all 22521
imp 97 89
imp 22523 21434
all 22524
ind 206
mp 97 2310 18638
intro 22527
dne 22528
intro 22529
gen 22530
mp 22525 22526 22531
= 25 380
imp 22533 89
all 22534
imp 22535 89
spec 175 1 2310
spec 174 17 22537
spec 22093 1 2310
= 637 6
imp 22540 89
all 22541
imp 22542 89
imp 710 22543
spec 175 17 2310
spec 22544 1 22545
mp 121 22546 2310
subst 5809 193 5 20340 22547
mp 1267 2310 22548
intro 22549
mp 369 22539 22550
mp 361 22538 22551
subst 21491 193 5 20340 22552
mp 22536 2310 22553
intro 22554
gen 22555
mp 196 22431 22556
intro 22557
dne 22558
mp 22518 2310 22559
intro 22560
spec 97 6 2310
subst 21418 0 1 21104 22562
mp 22518 2310 22563
intro 22564
mp 192 22561 22565
intro 22566
dne 22567
intro 22568
gen 22569
intro 22570
gen 22571
mp 22522 22532 22572
mp 207 22514 22573
intro 22574
imp 22386 89
= 6 193
imp 22577 89
all 22578
imp 22579 89
imp 22576 22580
imp 198 22581
all 22582
imp 1787 89
= 0 193
imp 22585 89
all 22586
imp 22587 89
imp 22584 22588
ind 198
mp 1787 2310 4371
intro 22591
dne 22592
intro 22593
mp 22589 22590 22594
= 193 193
spec 22578 1 2310
refl 193
law 22598
mp 22596 22597 22599
intro 22600
intro 22601
intro 22602
gen 22603
mp 22583 22595 22604
mp 199 22575 22605
intro 22606
spec 110 1 2310
spec 109 5 22608
subst 6074 5 1 2310 6311
mp 4594 22609 22610
mp 204 6544 22611
mp 6526 6527 22612
intro 22613
intro 22614
gen 22615
gen 22616
mp 190 22607 22617
intro 22618
nz 1
law 22620
= 22384 4359
+ 1 6
= 22623 4351
= 6 0
imp 22624 22625
+ 1 168
= 22627 13
= 168 5
imp 22628 22629
all 22630
spec 46 193 2310
spec 22631 0 22632
spec 22626 5 22633
= 22399 1
= 1 6591
refl 4359
law 22637
subst 22636 4359 5 6847 22638
subst 19550 5 4359 22639 2310
+ 17 3716
= 22641 1
+ 17 313
= 22643 19560
spec 17361 51 17362
spec 22644 1 22645
subst 22642 3718 19547 19558 22646
= 22399 25
subst 22648 193 313 19610 22404
subst 22635 18492 19547 22647 22649
subst 22635 19547 7 19589 22650
subst 22635 7 4359 22640 22651
mp 22622 22634 22652
mp 22386 22621 22653
mp 89 2310 22654
intro 22655
gen 22656
mp 179 2310 22657
intro 22658
dne 22659
intro 22660
gen 22661
mp 182 22619 22662
intro 22663
spec 21774 1 2310
+ 380 5
= 22666 193
subst 4568 25 5 2310 4580
subst 6074 5 25 22668 6311
= 22666 1
+ 51 42
s 25
s 135
= 1 22673
= 22673 1
+ 42 51
+ 5 112
+ 22677 51
= 22678 1
+ 1 19551
spec 18493 17 18495
+ 1 19569
+ 5 3406
= 22683 8
refl 22682
law 22685
subst 22684 19569 19551 19963 22686
+ 22677 1
= 22688 17359
spec 22 17 17101
spec 22689 51 22690
subst 22679 22682 22680 22687 22691
subst 22679 22680 22671 22681 22692
s 42
= 1 22678
+ 42 0
s 22696
+ 22677 0
s 22698
= 22699 193
add0 42
law 22701
refl 22697
law 22703
subst 22700 22696 42 22702 22704
addS 42 0
law 22706
subst 22679 22697 22694 22705 22707
refl 22676
law 22709
subst 22695 22676 22694 22708 22710
= 22673 193
spec 14955 1 14956
refl 22672
law 22714
subst 22712 25 42 22713 22715
subst 22675 22694 22676 22711 22716
subst 22675 22676 22671 22693 22717
subst 22674 22672 22671 22718 22715
+ 3679 5
= 22720 1
+ 51 135
= 22722 313
refl 19560
law 22724
subst 22723 25 42 22713 22725
= 22462 22448
spec 3720 17 3721
spec 22727 1 22728
subst 22721 19560 22671 22726 22729
= 22666 13
refl 169
law 22732
subst 22731 168 19551 19978 22733
subst 22670 19559 22671 22730 22734
subst 22670 22671 22672 22719 22735
subst 22667 25 5 22669 22736
mp 170 22665 22737
intro 22738
mp 21776 2310 22739
intro 22740
gen 22741
mp 107 2310 22742
intro 22743
dne 22744
intro 22745
gen 22746
gen 22747
mp 176 22664 22748
intro 22749
spec 130 1 2310
+ 113 5
= 22752 18
= 8379 113
= 8378 112
imp 22754 22755
= 14667 8
= 14666 5
imp 22757 22758
all 22759
spec 40 113 2310
spec 22760 17 22761
spec 22756 5 22762
+ 8378 17
= 22764 1
+ 1 22677
+ 133 5
= 1 22767
= 22767 1
+ 17 127
+ 22770 5
= 22771 1
+ 5 4559
spec 32 112 17377
+ 17 8378
= 22775 25
refl 17359
law 22777
subst 22776 113 4559 22283 22778
+ 22770 1
+ 17 128
= 22780 22781
spec 17060 112 17061
spec 22782 1 22783
subst 22772 17359 22773 22779 22784
subst 22772 22773 22766 22774 22785
= 22767 13
spec 3729 5 3730
refl 159
law 22789
subst 22787 135 22677 22788 22790
subst 22769 22688 22766 22786 22791
subst 22768 159 22766 22792 22790
+ 4559 5
+ 22205 17
= 22795 1
+ 1 135
+ 5 133
= 22798 8
refl 22797
law 22800
subst 22799 135 22677 22788 22801
+ 22205 1
= 22803 17519
spec 22 112 17101
spec 22804 5 22805
subst 22796 22797 22766 22802 22806
= 22764 42
refl 22752
law 22809
subst 22808 113 4559 22283 22810
subst 22765 22794 22766 22807 22811
subst 22765 22766 159 22793 22812
subst 22765 159 18 2310 22813
mp 22753 22763 22814
mp 114 22751 22815
intro 22816
mp 132 2310 22817
intro 22818
gen 22819
mp 162 2310 22820
intro 22821
dne 22822
intro 22823
gen 22824
gen 22825
gen 22826
mp 167 22750 22827
intro 22828
+ 9903 1
= 22830 146
imp 22831 89
all 22832
imp 22833 89
+ 9905 1
= 22835 9903
imp 22836 89
all 22837
imp 22838 89
+ 9399 9914
+ 9903 22840
= 22841 146
spec 22837 22840 2310
+ 9446 64
+ 9905 22844
= 22845 8326
= 1 16958
refl 553
law 22848
subst 22847 553 127 2310 22849
subst 12321 127 553 22850 12459
* 16958 5
+ 9446 22852
+ 9905 22853
* 16958 1
= 22854 22855
= 1 8378
refl 113
law 22858
subst 22857 113 17 2310 22859
subst 5824 17 113 22860 5826
= 22854 1
+ 9399 9401
+ 9964 22863
+ 64 22864
* 553 113
* 16958 8378
= 1 22867
= 22867 1
+ 5 446
* 22870 4559
+ 17 590
* 22872 22205
= 22873 1
+ 64 9399
+ 9964 9401
+ 22875 22876
+ 10111 9446
+ 9966 9418
+ 22878 22879
= 22880 1
+ 9399 22876
+ 64 22882
+ 9446 22879
+ 10111 22884
= 22885 10198
+ 9446 17032
+ 9966 19010
= 22887 22888
spec 20022 9964 20023
spec 22889 9401 22890
refl 22883
law 22892
subst 22886 22882 22864 22891 22893
+ 22878 1
= 22895 22305
spec 11120 9399 11121
spec 22896 22876 22897
subst 22881 22883 22865 22894 22898
* 5 4559
* 446 4559
+ 22900 22901
* 17 22205
* 590 22205
+ 22903 22904
= 22905 1
+ 22875 22901
+ 22878 22904
= 22908 22895
= 22904 1
+ 9973 9903
+ 9975 9905
= 22912 1
+ 9964 9903
+ 9966 9905
= 22915 17032
refl 22914
law 22917
subst 22916 9903 9401 9908 22918
+ 1 9905
= 22912 22920
refl 22911
law 22922
subst 22921 9973 9964 9979 22923
subst 22913 22914 22876 22919 22924
* 590 8
+ 9975 8270
= 22926 22927
spec 10054 1 10055
spec 22928 112 22929
subst 22910 22911 22876 22925 22930
refl 22907
law 22932
subst 22909 22901 22876 22931 22933
+ 1 22904
= 22905 22935
= 22903 1
+ 59 9399
+ 69 9446
= 22939 19842
refl 22938
law 22941
subst 22940 59 64 10212 22942
spec 72 112 10647
subst 22937 22938 22875 22943 22944
refl 22902
law 22946
subst 22936 22900 22875 22945 22947
subst 22906 22907 22877 22934 22948
* 22872 1
+ 70 8270
= 22950 22951
spec 10246 446 10247
spec 22952 4559 22953
subst 22874 22902 22877 22949 22954
subst 22874 22877 22865 22899 22955
* 22870 113
* 22872 8378
= 22958 22950
refl 22957
law 22960
subst 22959 113 4559 22283 22961
* 1 8378
= 22867 22963
spec 7983 5 7984
refl 22866
law 22966
subst 22964 553 22870 22965 22967
subst 22869 22957 22871 22962 22968
subst 22869 22871 22865 22956 22969
subst 22868 22866 22865 22970 22967
+ 9964 9399
+ 64 22972
+ 9401 22973
+ 9966 9446
+ 10111 22975
+ 9418 22976
= 22977 1
+ 9401 22972
+ 64 22979
+ 9418 22975
+ 10111 22981
= 22982 10198
= 22981 1
+ 9401 9399
+ 9964 22985
+ 9418 9446
+ 9966 22987
= 22988 17032
+ 9418 1
+ 1 9418
= 22990 22991
spec 15 9401 2310
spec 22992 9399 22993
refl 22986
law 22995
subst 22989 22985 22863 22994 22996
+ 9418 17032
+ 9966 22990
= 22998 22999
+ 9440 8
+ 9440 1
+ 5 23002
= 23001 23003
all 23004
spec 34 9401 2310
spec 23005 9964 23006
spec 23000 9399 23007
subst 22984 22986 22864 22997 23008
refl 22980
law 23010
subst 22983 22979 22864 23009 23011
+ 9418 10198
+ 10111 22990
= 23013 23014
spec 23005 64 23006
spec 23015 22972 23016
subst 22978 22980 22865 23012 23017
* 553 1
+ 9399 23019
+ 9401 23020
+ 9418 22853
= 23022 22990
= 22853 1
+ 64 9964
+ 9399 23025
+ 10111 9966
+ 9446 23027
= 23028 1
+ 9399 9964
+ 64 23030
+ 9446 9966
+ 10111 23032
= 23033 10198
spec 19843 9964 19844
refl 23031
law 23036
subst 23034 23030 22972 23035 23037
spec 22306 9964 22307
subst 23029 23031 22973 23038 23039
= 22853 19010
= 22852 1
* 22870 1
* 22872 5
= 23044 1
+ 59 9973
+ 69 9975
= 23047 1
+ 64 9973
+ 10111 9975
= 23050 10198
refl 23049
law 23052
subst 23051 9973 9964 9979 23053
= 23047 10661
refl 23046
law 23056
subst 23055 59 64 10212 23057
subst 23048 23049 23025 23054 23058
spec 22952 1 22953
subst 23045 23046 23025 23059 23060
= 22852 64
refl 23019
law 23063
subst 23062 553 22870 22965 23064
subst 23042 23043 23025 23061 23065
refl 23020
law 23067
subst 23041 23019 23025 23066 23068
subst 23024 23026 22973 23040 23069
refl 23021
law 23071
subst 23023 23020 22973 23070 23072
+ 1 22853
= 22854 23074
+ 9903 23020
refl 23076
law 23077
subst 23075 9903 9401 9908 23078
subst 22862 23021 22974 23073 23079
subst 22862 22974 22865 23018 23080
subst 22862 22865 22866 22971 23081
subst 22856 113 17 22861 23082
subst 22846 553 127 22851 23083
mp 22842 22843 23084
intro 23085
mp 22839 2310 23086
intro 23087
gen 23088
mp 116 2310 23089
intro 23090
dne 23091
mp 22834 2310 23092
intro 23093
gen 23094
mp 131 2310 23095
intro 23096
dne 23097
intro 23098
intro 23099
gen 23100
gen 23101
gen 23102
gen 23103
mp 158 22829 23104
intro 23105
+ 1177 1
= 23107 133
imp 23108 89
all 23109
imp 23110 89
+ 5625 1
= 23112 1177
imp 23113 89
all 23114
imp 23115 89
+ 1177 8
= 23117 133
spec 23114 8 2310
+ 5625 18
= 23120 4559
+ 16958 1
= 23120 23122
= 23120 1
+ 112 446
+ 5 23125
+ 1 23126
+ 553 113
+ 16958 8378
= 1 23129
= 23129 1
+ 22870 4559
+ 22872 22205
= 23133 1
+ 1 23125
+ 5 23135
spec 32 23125 17377
+ 446 4559
+ 5 23138
+ 590 22205
+ 17 23140
= 23141 25
= 23140 1
+ 1 1177
+ 5 5625
= 23145 8
spec 7983 112 7984
refl 23144
law 23148
subst 23146 1177 23125 23147 23149
spec 7853 1 7854
spec 3705 112 23151
subst 23143 23144 23135 23150 23152
refl 23139
law 23154
subst 23142 23138 23135 23153 23155
+ 22872 1
+ 17 1030
= 23157 23158
spec 17060 446 17061
spec 23159 4559 23160
subst 23134 23139 23136 23156 23161
subst 23134 23136 23127 23137 23162
+ 22870 113
+ 22872 8378
= 23165 23157
refl 23164
law 23167
subst 23166 113 4559 22283 23168
+ 1 8378
= 23129 23170
refl 23128
law 23172
subst 23171 553 22870 22965 23173
subst 23131 23164 23132 23169 23174
subst 23131 23132 23127 23163 23175
subst 23130 23128 23127 23176 23173
+ 23125 13
+ 127 590
+ 23179 17110
= 23180 1
+ 1 22870
+ 112 23182
+ 5 22872
+ 127 23184
= 23185 1
+ 112 22870
+ 1 23187
+ 127 22872
+ 5 23189
= 23190 8
+ 127 25
= 23192 22781
spec 3757 5 3758
spec 23193 446 23194
refl 23188
law 23196
subst 23191 23187 23126 23195 23197
spec 17520 22870 17521
subst 23186 23188 23127 23198 23199
+ 446 13
+ 112 23201
+ 590 17110
+ 127 23203
= 23204 128
= 23203 1
+ 1 553
+ 5 16958
= 23208 8
refl 23207
law 23210
subst 23209 553 22870 22965 23211
spec 3705 5 23151
subst 23206 23207 23182 23212 23213
refl 23202
law 23215
subst 23205 23201 23182 23214 23216
+ 23179 1
+ 127 1030
= 23218 23219
spec 3772 446 3773
spec 23220 13 23221
subst 23181 23202 23183 23217 23222
subst 23181 23183 23127 23200 23223
+ 23125 8
+ 23179 18
= 23226 23218
refl 23225
law 23228
subst 23227 8 13 2312 23229
+ 1 18
= 23120 23231
refl 23117
law 23233
subst 23232 1177 23125 23147 23234
subst 23124 23225 23178 23230 23235
subst 23124 23178 23127 23224 23236
subst 23124 23127 23128 23177 23237
subst 23123 113 17 22861 23238
subst 23121 553 127 22851 23239
mp 23118 23119 23240
intro 23241
mp 23116 2310 23242
intro 23243
gen 23244
mp 116 2310 23245
intro 23246
dne 23247
mp 23111 2310 23248
intro 23249
gen 23250
mp 131 2310 23251
intro 23252
dne 23253
intro 23254
intro 23255
gen 23256
gen 23257
gen 23258
gen 23259
mp 145 23106 23260
intro 23261
= 8380 17
spec 21690 8 2310
+ 446 18
= 23265 1
= 23265 13
= 1 14666
subst 23268 8378 112 2310 14787
subst 6357 112 8378 23269 6359
+ 1 22205
+ 14666 5
= 1 23272
= 23272 1
+ 14952 5
= 23275 1
+ 5 3728
spec 32 127 17377
+ 17 553
= 23279 25
spec 3694 1 3695
refl 17519
law 23282
subst 23280 128 3728 23281 23283
+ 14952 1
+ 17 2615
= 23285 23286
spec 17060 127 17061
spec 23287 1 23288
subst 23276 17519 23277 23284 23289
subst 23276 23277 23271 23278 23290
= 23272 13
spec 3694 5 3695
refl 8379
law 23294
subst 23292 8378 22205 23293 23295
subst 23274 22803 23271 23291 23296
subst 23273 8379 23271 23297 23295
+ 127 13
+ 446 17110
= 23300 1
+ 5 14666
= 23302 8
refl 23170
law 23304
subst 23303 8378 22205 23293 23305
spec 3706 1 3707
spec 3756 5 23307
subst 23301 23170 23271 23306 23308
= 23265 2615
refl 8380
law 23311
subst 23310 8 13 2312 23312
subst 23266 23299 23271 23309 23313
subst 23266 23271 8379 23298 23314
subst 23267 8378 112 23270 23315
subst 23266 113 17 22861 23316
mp 23263 23264 23317
intro 23318
mp 21692 2310 23319
intro 23320
gen 23321
mp 116 2310 23322
intro 23323
dne 23324
mp 4394 2310 23325
intro 23326
gen 23327
mp 116 2310 23328
intro 23329
dne 23330
intro 23331
intro 23332
gen 23333
gen 23334
gen 23335
mp 126 23262 23336
intro 23337
spec 106 0 2310
= 6591 1
subst 23340 5 1 2310 6847
mp 4360 23339 23341
intro 23342
intro 23343
gen 23344
gen 23345
mp 111 23338 23346
intro 23347
= 3778 193
spec 100 51 2310
= 1 6
subst 23351 193 313 19610 22599
subst 19598 313 193 23352 19596
mp 23349 23350 23353
intro 23354
gen 23355
mp 103 23348 23356
intro 23357
spec 95 1 2310
spec 3 1 2310
mp 3 23359 23360
intro 23361
gen 23362
mp 98 23358 23363
intro 23364
= 4351 1
spec 90 0 2310
mp 23366 23367 4366
intro 23368
gen 23369
mp 93 23365 23370
intro 23371
* 69 193
* 17 221
= 23373 23374
imp 84 23375
all 23376
* 1 0
* 5 23378
= 1814 23379
ind 84
* 69 0
= 23382 1
* 5 0
* 17 0
= 23385 70
= 1 23384
mul0 1
law 23388
refl 23378
law 23390
subst 23387 23378 0 23389 23391
refl 23384
law 23393
subst 23386 0 23378 23392 23394
= 1 23385
mul0 5
law 23397
subst 23396 23384 0 23398 23394
subst 11496 23384 23379 23395 23399
mul0 59
law 23401
subst 23383 0 23379 23400 23402
mp 23380 23381 23403
* 430 6
= 23405 1
+ 82 69
* 430 5
+ 23408 430
= 23409 1
+ 83 69
+ 20263 430
= 23412 1
+ 59 5
* 17 23414
+ 69 17
* 112 23416
= 23417 335
= 1 22179
mulS 5 1
law 23420
refl 221
law 23422
subst 23419 221 23414 23421 23423
refl 23415
law 23425
subst 23418 23414 221 23424 23426
= 1 23417
+ 69 1
* 112 23429
+ 20263 335
= 23430 23431
spec 17910 59 17911
spec 23432 5 23433
subst 23428 23415 23411 23434 23426
subst 23413 23415 23374 23427 23435
= 23409 19356
refl 23407
law 23438
subst 23437 82 83 2310 23439
subst 23410 23411 23374 23436 23440
mulS 69 1
law 23442
subst 23406 23407 23374 23441 23443
intro 23444
gen 23445
mp 23377 23404 23446
gen 23447
gen 23448
mp 87 23372 23449
intro 23450
* 2252 5
= 23452 1
* 1 18
* 5 2252
= 23455 1
+ 10209 64
+ 9399 10111
= 23458 1
+ 70 64
+ 148 10111
+ 148 1
= 23461 23462
spec 66 1 2310
spec 65 5 23464
refl 23460
law 23466
subst 23463 64 59 23465 23467
= 23458 22259
spec 65 17 23464
refl 23457
law 23471
subst 23469 10209 70 23470 23472
subst 23459 23460 77 23468 23473
* 5 113
+ 9399 59
= 23475 23476
spec 73 17 17200
spec 23477 5 23478
subst 23456 23457 77 23474 23479
* 2252 1
* 1 2252
= 23481 23482
spec 66 18 2310
spec 23483 1 23484
subst 23453 23454 77 23480 23485
gen 23486
gen 23487
gen 23488
mp 81 23451 23489
intro 23490
* 17 22384
+ 69 220
= 23492 23493
imp 72 23494
all 23495
* 5 4351
+ 59 23384
= 23497 23498
ind 72
* 17 4359
= 23501 1
= 69 1
+ 59 0
+ 69 0
= 23505 23429
refl 23504
law 23507
subst 23506 0 23384 23399 23508
= 1 23505
add0 59
law 23511
subst 23510 23504 59 23512 23508
subst 23503 23504 23498 23509 23513
= 23501 70
refl 23497
law 23516
subst 23515 4351 1 4366 23517
subst 23502 59 23498 23514 23518
mp 23499 23500 23519
* 112 22399
= 23521 1
* 17 9
* 112 22397
= 23524 1
+ 68 17
* 112 18
+ 23527 112
= 23528 1
+ 71 17
+ 430 148
+ 23531 112
= 23532 1
+ 70 17
+ 69 23534
+ 148 112
+ 430 23536
+ 430 1
= 23537 23538
mulS 17 1
law 23540
subst 22099 220 23534 23541 22101
refl 23535
law 23543
subst 23539 23534 220 23542 23544
+ 23531 1
+ 430 23462
= 23546 23547
+ 12136 5
+ 23549 1
+ 12136 8
= 23550 23551
all 23552
spec 23 69 2310
spec 23553 70 23554
spec 23548 17 23555
subst 23533 23535 23493 23545 23556
= 23528 4559
refl 23526
law 23559
subst 23558 68 71 2310 23560
subst 23529 23530 23493 23557 23561
mulS 17 8
law 23563
subst 23525 23526 23493 23562 23564
= 23521 335
refl 23492
law 23567
subst 23566 22384 9 22402 23568
subst 23522 23523 23493 23565 23569
intro 23570
gen 23571
mp 23496 23520 23572
gen 23573
gen 23574
mp 75 23491 23575
intro 23576
= 221 21124
imp 65 23578
all 23579
= 23378 48
ind 65
= 23384 1
* 0 5
= 1 23584
spec 49 1 2310
refl 48
law 23587
subst 23585 48 0 23586 23588
subst 23583 0 48 23589 23389
mp 23581 23582 23590
= 22179 1
= 23416 1
+ 64 5
= 1 14144
spec 62 1 2310
spec 61 5 23596
refl 21124
law 23598
subst 23595 21124 23594 23597 23599
= 23416 42
refl 23414
law 23602
subst 23601 59 64 2310 23603
subst 23593 23594 21124 23600 23604
subst 23592 23414 21124 23605 23421
intro 23606
gen 23607
mp 23580 23591 23608
gen 23609
mp 67 23577 23610
intro 23611
* 6 193
+ 221 193
= 23613 23614
imp 61 23615
all 23616
+ 23378 0
= 21247 23618
ind 61
= 21251 1
+ 23384 0
= 1 23622
add0 23378
law 23624
refl 23618
law 23626
subst 23623 23618 23378 23625 23627
subst 11496 23378 23618 23628 23392
subst 23621 0 23618 23629 21255
mp 23619 23620 23630
* 168 6
= 23632 1
+ 278 168
= 23634 1
+ 60 6
+ 69 5
+ 23637 168
= 23638 1
+ 60 5
s 23640
+ 23637 17
s 23642
= 23643 1
+ 23414 1
s 23645
+ 23416 5
s 23647
= 23648 1
+ 23414 193
+ 23416 6
= 23651 22623
refl 23650
law 23653
subst 23652 23414 221 23424 23654
= 1 23651
addS 23414 1
law 23657
subst 23656 23650 23646 23658 23654
subst 23649 23650 23614 23655 23659
= 23643 193
+ 23637 1
+ 23429 5
= 23662 23663
+ 523 1
+ 23538 5
= 23665 23666
all 23667
spec 29 59 2310
spec 23668 1 23669
spec 23664 5 23670
refl 23641
law 23672
subst 23661 23640 23645 23671 23673
subst 23644 23646 23614 23660 23674
addS 60 5
law 23676
subst 23639 23641 23614 23675 23677
= 23634 22627
subst 23679 58 60 2310 21372
subst 23635 23636 23614 23678 23680
mulS 6 1
law 23682
subst 23633 21370 23614 23681 23683
intro 23684
gen 23685
mp 23617 23631 23686
gen 23687
mp 63 23612 23688
intro 23689
* 51 193
= 23691 193
imp 56 23692
all 23693
* 51 0
= 23695 0
ind 56
mul0 51
law 23698
mp 23696 23697 23699
* 51 6
= 23701 1
+ 55 51
+ 244 51
= 23704 1
+ 55 0
s 23706
+ 244 0
s 23708
= 23709 1
s 55
= 245 193
refl 23711
law 23713
subst 23712 55 1 2310 23714
= 23709 193
add0 55
law 23717
refl 23707
law 23719
subst 23716 23706 55 23718 23720
subst 23710 23711 193 23715 23721
addS 55 0
law 23723
subst 23705 23707 193 23722 23724
mulS 51 1
law 23726
subst 23702 23703 193 23725 23727
intro 23728
gen 23729
mp 23694 23700 23730
mp 57 23690 23731
intro 23732
= 6852 1
+ 23378 1
+ 23384 5
= 23736 1
= 23736 13
refl 23735
law 23739
subst 23738 23378 0 23389 23740
subst 23737 2 1 23360 23741
mulS 1 0
law 23743
subst 23734 23735 1 23742 23744
gen 23745
mp 54 23733 23746
intro 23747
* 0 193
= 23749 0
imp 49 23750
all 23751
* 0 0
= 23753 0
ind 49
mul0 0
law 23756
mp 23754 23755 23757
* 0 6
= 23759 1
+ 48 0
+ 23584 0
= 23762 1
add0 48
law 23764
subst 23763 48 0 2310 23765
mulS 0 1
law 23767
subst 23760 23761 0 23766 23768
intro 23769
gen 23770
mp 23752 23758 23771
mp 50 23748 23772
intro 23773
= 113 25
imp 23775 5801
= 128 8
imp 23777 22112
all 23778
spec 40 17 2310
spec 23779 5 23780
spec 23776 1 23781
= 22677 1
spec 14 5 19595
subst 23783 13 8 23784 2310
subst 4297 42 8 23785 22713
mp 36 23782 23786
intro 23787
gen 23788
gen 23789
gen 23790
mp 47 23774 23791
intro 23792
+ 17 193
= 23794 22384
imp 23795 37
imp 38 23796
all 23797
= 4359 4351
imp 23799 104
ind 38
subst 23340 4351 1 4366 2310
subst 4593 4359 1 23802 22639
intro 23803
mp 23800 23801 23804
= 22672 9
inj 25 8
law 23807
+ 112 6
= 23809 1
subst 23810 22384 9 22402 2310
= 1 23809
addS 17 1
law 23813
refl 23794
law 23815
subst 23812 23794 22672 23814 23816
subst 22675 23794 9 23811 23817
mp 23806 23808 23818
mp 36 2310 23819
intro 23820
intro 23821
gen 23822
mp 23798 23805 23823
gen 23824
gen 23825
mp 41 23793 23826
intro 23827
+ 112 18
= 23829 1
+ 2252 5
= 23831 1
+ 17110 1
+ 17 112
+ 23834 1
= 23835 17771
spec 17060 17 17061
spec 23836 1 23837
= 23831 13
spec 14955 5 14956
refl 19
law 23841
subst 23839 18 17110 23840 23842
subst 23832 23833 31 23838 23843
= 1 23831
+ 2252 1
= 23846 17770
spec 8382 5 8383
spec 23847 1 23848
subst 23845 19 20 23849 23842
subst 23830 19 31 23844 23850
gen 23851
gen 23852
gen 23853
mp 35 23828 23854
intro 23855
+ 17 13
+ 135 17
= 1 23858
spec 8382 1 8383
spec 17059 5 23860
refl 26
law 23862
subst 23859 26 23857 23861 23863
= 23829 113
refl 20
law 23866
subst 23865 8 13 2312 23867
subst 23830 23857 26 23864 23868
subst 23832 20 26 23869 23849
gen 23870
gen 23871
gen 23872
mp 30 23856 23873
intro 23874
+ 18 193
+ 17 22384
= 23876 23877
imp 21 23878
all 23879
+ 8 0
+ 5 4351
= 23881 23882
ind 21
+ 18 0
= 23885 1
= 1 4359
refl 4351
law 23888
subst 23887 4351 1 4366 23889
subst 4558 1 4351 23890 2314
add0 8
law 23892
subst 23886 8 23882 23891 23893
mp 23883 23884 23894
+ 2252 6
= 23896 1
s 19
s 23831
= 23899 1
s 20
s 23829
= 23902 1
+ 17 9
+ 112 22397
= 23905 113
refl 23904
law 23907
subst 23906 9 22384 22405 23908
= 1 23905
addS 17 8
law 23911
subst 23910 23904 23901 23912 23908
subst 23903 23904 23877 23909 23913
= 23899 193
refl 23898
law 23916
subst 23915 19 20 2310 23917
subst 23900 23901 23877 23914 23918
addS 18 1
law 23920
subst 23897 23898 23877 23919 23921
intro 23922
gen 23923
mp 23880 23895 23924
gen 23925
gen 23926
mp 24 23875 23927
intro 23928
= 22384 19542
imp 14 23930
all 23931
= 4351 2
ind 14
+ 0 5
= 1 23935
refl 2
law 23937
subst 23936 2 1 23360 23938
subst 4360 1 2 23939 4366
mp 23933 23934 23940
s 13
= 1 19545
spec 11 1 2310
spec 10 5 23944
subst 23943 19542 23942 23945 19612
= 22397 193
refl 9
law 23948
subst 23947 8 13 2310 23949
subst 22398 23942 19542 23946 23950
subst 22635 9 19542 23951 22402
intro 23952
gen 23953
mp 23932 23941 23954
gen 23955
mp 16 23929 23956
intro 23957
+ 6 193
s 22384
= 23959 23960
imp 10 23961
all 23962
+ 193 0
= 23964 19599
ind 10
+ 6 0
= 23967 1
subst 22577 1 4351 23890 22599
add0 193
law 23970
subst 23968 193 19599 23969 23971
mp 23965 23966 23972
+ 168 6
= 23974 1
s 7
s 19548
= 23977 1
s 9
s 22397
= 23980 193
refl 23979
law 23982
subst 23981 9 22384 22405 23983
= 23977 193
refl 23976
law 23986
subst 23985 7 9 2310 23987
subst 23978 23979 23960 23984 23988
addS 6 1
law 23990
subst 23975 23976 23960 23989 23991
intro 23992
gen 23993
mp 23963 23973 23994
gen 23995
mp 12 23958 23996
intro 23997
+ 0 193
= 23999 193
imp 3 24000
all 24001
+ 0 0
= 24003 0
ind 3
mp 24004 24005 6461
+ 0 6
= 24007 1
s 2
s 23935
= 24010 193
refl 24009
law 24012
subst 24011 2 1 2310 24013
addS 0 1
law 24015
subst 24008 24009 193 24014 24016
intro 24017
gen 24018
mp 24002 24006 24019
mp 4 23998 24020"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 9 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = ((n0 + (Nat.succ 0)) + (n1 + (Nat.succ 0)))) → False)) → False) → (((Nat.succ 0) + n5) = ((n0 + (Nat.succ 0)) + (n1 + (Nat.succ 0))))) → ((((∀ n6 : Nat, (((((n0 + (Nat.succ 0)) + (n1 + (Nat.succ 0))) + n6) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (n1 + (Nat.succ 0))) → False)) → False) → (n2 = 0)) → ((((∀ n6 : Nat, ((((n1 + (Nat.succ 0)) + n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, ((((((n1 + (Nat.succ 0)) + n6) = n5) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (n1 + (Nat.succ 0))) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n2) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, ((((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (n0 + (n1 + (Nat.succ 0)))) → False)) → False) → (((Nat.succ 0) + n5) = (n0 + (n1 + (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((n0 + (n1 + (Nat.succ 0))) + n6) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (n1 + (Nat.succ 0))) → False)) → False) → (n3 = 0)) → ((((∀ n6 : Nat, ((((n1 + (Nat.succ 0)) + n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, ((((((n1 + (Nat.succ 0)) + n6) = n5) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (n1 + (Nat.succ 0))) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n3) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, ((((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = ((n0 + (Nat.succ 0)) + n1)) → False)) → False) → (((Nat.succ 0) + n5) = ((n0 + (Nat.succ 0)) + n1))) → ((((∀ n6 : Nat, (((((n0 + (Nat.succ 0)) + n1) + n6) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (n4 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n5) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n4) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (n2 = (n3 + n4)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = ((n0 + (Nat.succ 0)) + (n1 + (Nat.succ 0))))) → (((Nat.succ 0) + n5) = ((n0 + (Nat.succ 0)) + (n1 + (Nat.succ 0))))) ∧ ((∃ n6 : Nat, ((((n0 + (Nat.succ 0)) + (n1 + (Nat.succ 0))) + n6) = (Nat.succ 0))) → (n5 = 0))) ∧ (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (n1 + (Nat.succ 0)))) → (n2 = 0)) ∧ ((∃ n6 : Nat, (((n1 + (Nat.succ 0)) + n6) = n5)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, ((((n1 + (Nat.succ 0)) + n6) = n5) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n5)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (n1 + (Nat.succ 0)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n2) = n7))))))))))))) → ((∃ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = (n0 + (n1 + (Nat.succ 0))))) → (((Nat.succ 0) + n5) = (n0 + (n1 + (Nat.succ 0))))) ∧ ((∃ n6 : Nat, (((n0 + (n1 + (Nat.succ 0))) + n6) = (Nat.succ 0))) → (n5 = 0))) ∧ (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (n1 + (Nat.succ 0)))) → (n3 = 0)) ∧ ((∃ n6 : Nat, (((n1 + (Nat.succ 0)) + n6) = n5)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, ((((n1 + (Nat.succ 0)) + n6) = n5) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n5)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (n1 + (Nat.succ 0)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n3) = n7))))))))))))) → ((∃ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = ((n0 + (Nat.succ 0)) + n1))) → (((Nat.succ 0) + n5) = ((n0 + (Nat.succ 0)) + n1))) ∧ ((∃ n6 : Nat, ((((n0 + (Nat.succ 0)) + n1) + n6) = (Nat.succ 0))) → (n5 = 0))) ∧ (((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n5)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n5) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n5)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n4) = n7))))))))))))) → (n2 = (n3 + n4)))))))))) :=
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
