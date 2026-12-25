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
v n3
+ 4 1
+ 0 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
+ 12 1
+ 0 13
= 3 14
imp 11 15
+ 6 2
= 17 1
imp 18 8
all 19
imp 20 8
= 2 0
imp 21 22
imp 23 8
imp 16 24
imp 25 8
v n1
s 27
+ 28 2
= 29 5
imp 30 8
all 31
imp 32 8
= 27 0
imp 33 34
+ 5 2
= 36 27
imp 37 8
all 38
imp 39 8
v n6
+ 41 1
+ 42 4
v n4
= 43 44
s 1
+ 46 2
* 1 27
s 48
= 47 49
imp 50 8
all 51
imp 52 8
* 2 49
+ 54 1
= 12 55
imp 56 8
all 57
imp 58 8
imp 59 8
imp 53 60
imp 61 8
s 12
+ 63 2
v n9
= 64 65
imp 66 8
all 67
imp 68 8
* 63 4
s 70
= 29 71
imp 72 8
all 73
imp 74 8
* 2 71
+ 76 27
= 44 77
imp 78 8
all 79
imp 80 8
imp 81 8
imp 75 82
imp 83 8
* 63 27
s 85
+ 86 2
s 63
* 88 4
s 89
= 87 90
imp 91 8
all 92
imp 93 8
* 2 90
+ 95 85
= 44 96
imp 97 8
all 98
imp 99 8
imp 100 8
imp 94 101
imp 102 8
imp 84 103
imp 69 104
all 105
all 106
v n5
s 108
+ 109 2
v n7
s 111
* 112 27
s 113
= 110 114
imp 115 8
all 116
imp 117 8
* 2 114
+ 119 108
= 12 120
imp 121 8
all 122
imp 123 8
imp 124 8
imp 118 125
imp 126 8
imp 127 8
imp 107 128
imp 129 8
imp 130 8
imp 62 131
imp 132 8
imp 133 8
all 134
imp 135 8
imp 136 8
all 137
imp 138 8
v n11
+ 140 1
= 64 141
imp 142 8
all 143
imp 144 8
imp 145 104
all 146
all 147
s 44
+ 149 2
+ 65 1
s 151
* 152 27
s 153
= 150 154
imp 155 8
all 156
imp 157 8
* 2 154
+ 159 44
= 12 160
imp 161 8
all 162
imp 163 8
imp 164 8
imp 158 165
imp 166 8
imp 167 8
imp 148 168
imp 169 8
imp 170 8
imp 62 171
imp 172 8
imp 173 8
all 174
imp 175 8
imp 176 8
all 177
imp 178 8
v n8
= 64 180
imp 181 8
all 182
imp 183 8
imp 184 104
all 185
all 186
s 4
+ 188 2
s 41
* 190 27
s 191
= 189 192
imp 193 8
all 194
imp 195 8
* 2 192
+ 197 4
= 12 198
imp 199 8
all 200
imp 201 8
imp 202 8
imp 196 203
imp 204 8
imp 205 8
imp 187 206
imp 207 8
imp 208 8
imp 62 209
imp 210 8
imp 211 8
all 212
imp 213 8
imp 214 8
all 215
imp 216 8
* 27 2
* 218 108
= 219 12
imp 220 8
imp 217 221
imp 222 8
imp 223 8
imp 179 224
imp 225 8
imp 226 8
imp 139 227
imp 228 8
imp 229 8
imp 45 230
imp 231 8
imp 232 8
all 233
imp 234 8
imp 235 8
all 236
imp 237 8
imp 238 8
all 239
imp 240 8
imp 241 8
all 242
imp 243 8
imp 40 244
imp 245 8
imp 35 246
imp 247 8
imp 248 8
imp 26 249
imp 250 8
imp 251 8
all 252
imp 253 8
imp 254 22
all 255
all 256"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 2 5
bot
imp 43 44
all 45
imp 46 44
all 47
= 5 1
= 25 5
imp 50 44
all 51
imp 52 44
imp 49 53
all 54
all 55
v n3
+ 57 1
= 58 17
imp 59 44
all 60
imp 61 44
= 58 5
imp 63 44
all 64
imp 65 44
imp 53 66
imp 62 67
all 68
all 69
all 70
s 17
+ 72 1
= 73 6
imp 74 44
all 75
imp 76 44
imp 53 77
all 78
all 79
= 7 5
imp 81 44
all 82
imp 83 44
imp 84 44
all 85
= 1 0
imp 87 44
s 1
= 5 89
imp 90 44
all 91
imp 92 44
imp 88 93
all 94
imp 53 44
= 8 17
imp 97 44
all 98
imp 99 44
imp 96 100
all 101
all 102
imp 49 44
= 73 5
imp 105 44
all 106
imp 107 44
imp 104 108
imp 53 109
all 110
all 111
imp 100 49
imp 53 113
all 114
all 115
s 57
+ 117 1
= 118 17
imp 119 44
all 120
imp 121 44
imp 122 87
= 25 57
imp 124 44
all 125
imp 126 44
v n5
+ 128 57
v n6
= 129 130
s 0
s 132
+ 133 1
* 132 5
s 135
= 134 136
imp 137 44
all 138
imp 139 44
* 1 136
+ 141 132
= 17 142
imp 143 44
all 144
imp 145 44
imp 146 44
imp 140 147
imp 148 44
v n11
= 73 150
imp 151 44
all 152
imp 153 44
* 72 57
s 155
= 7 156
imp 157 44
all 158
imp 159 44
v n4
* 1 156
+ 162 5
= 161 163
imp 164 44
all 165
imp 166 44
imp 167 44
imp 160 168
imp 169 44
* 72 5
s 171
+ 172 1
s 72
* 174 57
s 175
= 173 176
imp 177 44
all 178
imp 179 44
* 1 176
+ 181 171
= 161 182
imp 183 44
all 184
imp 185 44
imp 186 44
imp 180 187
imp 188 44
imp 170 189
imp 154 190
all 191
all 192
s 128
+ 194 1
v n9
s 196
* 197 5
s 198
= 195 199
imp 200 44
all 201
imp 202 44
* 1 199
+ 204 128
= 17 205
imp 206 44
all 207
imp 208 44
imp 209 44
imp 203 210
imp 211 44
imp 212 44
imp 193 213
imp 214 44
imp 215 44
imp 149 216
imp 217 44
imp 218 44
all 219
imp 220 44
imp 221 44
all 222
imp 223 44
v n10
= 73 225
imp 226 44
all 227
imp 228 44
imp 229 190
all 230
all 231
s 161
+ 233 1
v n8
s 235
* 236 5
s 237
= 234 238
imp 239 44
all 240
imp 241 44
* 1 238
+ 243 161
= 17 244
imp 245 44
all 246
imp 247 44
imp 248 44
imp 242 249
imp 250 44
imp 251 44
imp 232 252
imp 253 44
imp 254 44
imp 149 255
imp 256 44
imp 257 44
all 258
imp 259 44
imp 260 44
all 261
imp 262 44
= 73 235
imp 264 44
all 265
imp 266 44
imp 267 190
all 268
all 269
s 130
* 271 5
s 272
= 118 273
imp 274 44
all 275
imp 276 44
* 1 273
+ 278 57
= 17 279
imp 280 44
all 281
imp 282 44
imp 283 44
imp 277 284
imp 285 44
imp 286 44
imp 270 287
imp 288 44
imp 289 44
imp 149 290
imp 291 44
imp 292 44
all 293
imp 294 44
imp 295 44
all 296
imp 297 44
* 5 1
* 299 161
= 300 17
imp 301 44
imp 298 302
imp 303 44
imp 304 44
imp 263 305
imp 306 44
imp 307 44
imp 224 308
imp 309 44
imp 310 44
imp 131 311
imp 312 44
imp 313 44
all 314
imp 315 44
imp 316 44
all 317
imp 318 44
imp 319 44
all 320
imp 321 44
imp 322 44
all 323
imp 324 44
imp 127 325
imp 326 44
imp 123 327
imp 328 44
imp 329 87
imp 122 330
all 331
all 332
all 333
= 58 161
imp 335 44
all 336
imp 337 44
= 18 57
imp 338 339
+ 161 1
= 341 57
imp 342 44
all 343
imp 344 44
= 5 0
imp 345 346
imp 347 44
imp 340 348
imp 349 44
imp 338 124
imp 345 87
imp 352 44
imp 351 353
imp 354 44
imp 355 49
imp 350 356
all 357
all 358
all 359
all 360
+ 132 1
+ 128 161
= 362 363
imp 364 44
all 365
imp 366 44
+ 161 57
= 362 368
imp 367 369
+ 363 1
= 371 132
imp 372 44
all 373
imp 374 44
imp 375 87
imp 376 44
imp 370 377
imp 378 44
= 7 161
imp 380 44
all 381
imp 382 44
= 17 0
imp 383 384
= 341 5
imp 386 44
all 387
imp 388 44
v n7
+ 390 57
= 391 161
= 73 196
imp 393 44
all 394
imp 395 44
imp 396 190
all 397
all 398
s 390
* 400 5
s 401
= 195 402
imp 403 44
all 404
imp 405 44
* 1 402
+ 407 128
= 17 408
imp 409 44
all 410
imp 411 44
imp 412 44
imp 406 413
imp 414 44
imp 415 44
imp 399 416
imp 417 44
imp 418 44
imp 149 419
imp 420 44
imp 421 44
all 422
imp 423 44
imp 424 44
all 425
imp 426 44
v n12
= 73 428
imp 429 44
all 430
imp 431 44
imp 432 190
all 433
all 434
s 225
* 436 5
s 437
= 234 438
imp 439 44
all 440
imp 441 44
* 1 438
+ 443 161
= 17 444
imp 445 44
all 446
imp 447 44
imp 448 44
imp 442 449
imp 450 44
imp 451 44
imp 435 452
imp 453 44
imp 454 44
imp 149 455
imp 456 44
imp 457 44
all 458
imp 459 44
imp 460 44
all 461
imp 462 44
* 299 130
= 464 17
imp 465 44
imp 298 466
imp 467 44
imp 468 44
imp 463 469
imp 470 44
imp 471 44
imp 427 472
imp 473 44
imp 474 44
imp 392 475
imp 476 44
imp 477 44
all 478
imp 479 44
imp 480 44
all 481
imp 482 44
imp 483 44
all 484
imp 485 44
imp 486 44
all 487
imp 488 44
imp 389 489
imp 490 44
imp 385 491
imp 492 44
imp 493 44
imp 379 494
imp 495 44
imp 496 44
all 497
imp 498 44
imp 369 44
all 500
imp 501 44
+ 57 17
= 362 503
imp 502 504
+ 368 1
= 506 132
imp 507 44
all 508
imp 509 44
imp 510 87
imp 511 44
imp 505 512
imp 513 44
= 7 57
imp 515 44
all 516
imp 517 44
imp 518 346
+ 130 57
= 520 161
= 234 199
imp 522 44
all 523
imp 524 44
+ 204 161
= 17 526
imp 527 44
all 528
imp 529 44
imp 530 44
imp 525 531
imp 532 44
imp 533 44
imp 193 534
imp 535 44
imp 536 44
imp 149 537
imp 538 44
imp 539 44
all 540
imp 541 44
imp 542 44
all 543
imp 544 44
* 299 128
= 546 17
imp 547 44
imp 298 548
imp 549 44
imp 550 44
imp 545 551
imp 552 44
imp 553 44
imp 427 554
imp 555 44
imp 556 44
imp 521 557
imp 558 44
imp 559 44
all 560
imp 561 44
imp 562 44
all 563
imp 564 44
imp 565 44
all 566
imp 567 44
imp 568 44
all 569
imp 570 44
imp 66 571
imp 572 44
imp 519 573
imp 574 44
imp 514 575
imp 499 576
all 577
all 578
all 579
all 580
imp 127 97
imp 62 87
imp 583 44
imp 582 584
imp 585 44
imp 586 44
all 587
imp 588 44
all 589
all 590
imp 97 586
all 592
all 593
all 594
+ 17 132
= 73 596
imp 597 44
all 598
imp 599 44
imp 600 87
+ 596 1
= 602 17
imp 603 44
all 604
imp 605 44
+ 128 132
+ 607 57
= 608 128
= 195 238
imp 610 44
all 611
imp 612 44
+ 243 128
= 17 614
imp 615 44
all 616
imp 617 44
imp 618 44
imp 613 619
imp 620 44
imp 621 44
imp 232 622
imp 623 44
imp 624 44
imp 149 625
imp 626 44
imp 627 44
all 628
imp 629 44
imp 630 44
all 631
imp 632 44
+ 225 132
= 73 634
imp 635 44
all 636
imp 637 44
imp 638 190
all 639
all 640
+ 235 132
s 642
* 643 5
s 644
= 234 645
imp 646 44
all 647
imp 648 44
* 1 645
+ 650 161
= 17 651
imp 652 44
all 653
imp 654 44
imp 655 44
imp 649 656
imp 657 44
imp 658 44
imp 641 659
imp 660 44
imp 661 44
imp 149 662
imp 663 44
imp 664 44
all 665
imp 666 44
imp 667 44
all 668
imp 669 44
imp 670 305
imp 671 44
imp 672 44
imp 633 673
imp 674 44
imp 675 44
imp 609 676
imp 677 44
imp 678 44
all 679
imp 680 44
imp 681 44
all 682
imp 683 44
imp 684 44
all 685
imp 686 44
imp 687 44
all 688
imp 689 44
imp 606 690
imp 691 44
imp 601 692
imp 693 44
+ 57 132
= 118 695
imp 696 44
all 697
imp 698 44
imp 699 87
+ 695 1
= 701 57
imp 702 44
all 703
imp 704 44
+ 130 132
+ 706 57
= 707 130
+ 150 132
= 73 709
imp 710 44
all 711
imp 712 44
imp 713 190
all 714
all 715
+ 196 132
s 717
* 718 5
s 719
= 234 720
imp 721 44
all 722
imp 723 44
* 1 720
+ 725 161
= 17 726
imp 727 44
all 728
imp 729 44
imp 730 44
imp 724 731
imp 732 44
imp 733 44
imp 716 734
imp 735 44
imp 736 44
imp 149 737
imp 738 44
imp 739 44
all 740
imp 741 44
imp 742 44
all 743
imp 744 44
imp 745 305
imp 746 44
imp 747 44
imp 224 748
imp 749 44
imp 750 44
imp 708 751
imp 752 44
imp 753 44
all 754
imp 755 44
imp 756 44
all 757
imp 758 44
imp 759 44
all 760
imp 761 44
imp 762 44
all 763
imp 764 44
imp 705 765
imp 766 44
imp 700 767
imp 768 44
imp 769 87
imp 699 770
= 234 17
imp 772 44
all 773
imp 774 44
imp 775 87
= 25 161
imp 777 44
all 778
imp 779 44
= 129 390
= 195 438
imp 782 44
all 783
imp 784 44
+ 443 128
= 17 786
imp 787 44
all 788
imp 789 44
imp 790 44
imp 785 791
imp 792 44
imp 793 44
imp 435 794
imp 795 44
imp 796 44
imp 149 797
imp 798 44
imp 799 44
all 800
imp 801 44
imp 802 44
all 803
imp 804 44
imp 805 308
imp 806 44
imp 807 44
imp 781 808
imp 809 44
imp 810 44
all 811
imp 812 44
imp 813 44
all 814
imp 815 44
imp 816 44
all 817
imp 818 44
imp 819 44
all 820
imp 821 44
imp 780 822
imp 823 44
imp 776 824
imp 825 44
imp 826 87
imp 775 827
all 828
+ 5 132
hyp
spec 333 5 831
spec 829 830 832
spec 771 1 833
= 6 830
= 72 1
= 118 5
imp 837 44
all 838
imp 839 44
imp 836 840
spec 55 6 831
spec 841 830 842
+ 132 5
= 1 596
= 25 37
spec 15 5 831
spec 846 132 847
refl 830
law 849
subst 845 830 844 848 850
= 596 1
+ 5 0
s 853
+ 17 0
s 855
= 856 89
add0 5
law 858
refl 854
law 860
subst 857 853 5 859 861
addS 5 0
law 863
subst 852 854 6 862 864
subst 845 830 6 865 850
subst 836 830 844 848 866
subst 836 844 830 851 867
mp 835 843 868
mp 600 834 869
+ 0 596
= 362 871
imp 872 44
all 873
imp 874 44
+ 0 830
= 844 876
imp 875 877
+ 871 1
= 879 132
imp 880 44
all 881
imp 882 44
imp 883 346
imp 884 44
imp 878 885
imp 886 44
+ 0 695
= 362 888
imp 889 44
all 890
imp 891 44
imp 892 872
+ 888 1
= 894 132
imp 895 44
all 896
imp 897 44
imp 898 87
imp 899 44
imp 893 900
imp 901 44
= 7 695
imp 903 44
all 904
imp 905 44
imp 906 346
= 701 5
imp 908 44
all 909
imp 910 44
= 707 161
imp 745 551
imp 913 44
imp 914 44
imp 427 915
imp 916 44
imp 917 44
imp 912 918
imp 919 44
imp 920 44
all 921
imp 922 44
imp 923 44
all 924
imp 925 44
imp 926 44
all 927
imp 928 44
imp 929 44
all 930
imp 931 44
imp 911 932
imp 933 44
imp 907 934
imp 935 44
imp 936 44
imp 902 937
imp 938 44
imp 939 44
all 940
imp 941 44
+ 161 132
+ 0 943
= 362 944
imp 945 44
all 946
imp 947 44
imp 948 889
+ 944 1
= 950 132
imp 951 44
all 952
imp 953 44
imp 954 87
imp 955 44
imp 949 956
imp 957 44
= 7 943
imp 959 44
all 960
imp 961 44
imp 962 384
+ 943 1
= 964 5
imp 965 44
all 966
imp 967 44
+ 390 132
+ 969 57
= 970 161
+ 428 132
= 73 972
imp 973 44
all 974
imp 975 44
imp 976 190
all 977
all 978
s 634
* 980 5
s 981
= 234 982
imp 983 44
all 984
imp 985 44
* 1 982
+ 987 161
= 17 988
imp 989 44
all 990
imp 991 44
imp 992 44
imp 986 993
imp 994 44
imp 995 44
imp 979 996
imp 997 44
imp 998 44
imp 149 999
imp 1000 44
imp 1001 44
all 1002
imp 1003 44
imp 1004 44
all 1005
imp 1006 44
imp 1007 469
imp 1008 44
imp 1009 44
imp 427 1010
imp 1011 44
imp 1012 44
imp 971 1013
imp 1014 44
imp 1015 44
all 1016
imp 1017 44
imp 1018 44
all 1019
imp 1020 44
imp 1021 44
all 1022
imp 1023 44
imp 1024 44
all 1025
imp 1026 44
imp 968 1027
imp 1028 44
imp 963 1029
imp 1030 44
imp 1031 44
imp 958 1032
imp 1033 44
imp 1034 44
all 1035
imp 1036 44
imp 902 936
imp 1037 1038
+ 0 607
= 362 1040
imp 1041 44
all 1042
imp 1043 44
imp 1044 945
+ 1040 1
= 1046 132
imp 1047 44
all 1048
imp 1049 44
imp 1050 87
imp 1051 44
imp 1045 1052
imp 1053 44
= 7 607
imp 1055 44
all 1056
imp 1057 44
imp 1058 384
+ 607 1
= 1060 5
imp 1061 44
all 1062
imp 1063 44
+ 642 57
= 1065 161
v n13
+ 1067 132
= 73 1068
imp 1069 44
all 1070
imp 1071 44
imp 1072 190
all 1073
all 1074
s 709
* 1076 5
s 1077
= 234 1078
imp 1079 44
all 1080
imp 1081 44
* 1 1078
+ 1083 161
= 17 1084
imp 1085 44
all 1086
imp 1087 44
imp 1088 44
imp 1082 1089
imp 1090 44
imp 1091 44
imp 1075 1092
imp 1093 44
imp 1094 44
imp 149 1095
imp 1096 44
imp 1097 44
all 1098
imp 1099 44
imp 1100 44
all 1101
imp 1102 44
imp 1103 469
imp 1104 44
imp 1105 44
imp 427 1106
imp 1107 44
imp 1108 44
imp 1066 1109
imp 1110 44
imp 1111 44
all 1112
imp 1113 44
imp 1114 44
all 1115
imp 1116 44
imp 1117 44
all 1118
imp 1119 44
imp 1120 44
all 1121
imp 1122 44
imp 1064 1123
imp 1124 44
imp 1059 1125
imp 1126 44
imp 1127 44
imp 1054 1128
imp 1129 44
imp 1130 44
all 1131
imp 1132 44
imp 962 346
imp 1007 551
imp 1135 44
imp 1136 44
imp 427 1137
imp 1138 44
imp 1139 44
imp 971 1140
imp 1141 44
imp 1142 44
all 1143
imp 1144 44
imp 1145 44
all 1146
imp 1147 44
imp 1148 44
all 1149
imp 1150 44
imp 1151 44
all 1152
imp 1153 44
imp 968 1154
imp 1155 44
imp 1134 1156
imp 1157 44
imp 958 1158
imp 1133 1159
all 1160
+ 0 161
= 362 1162
imp 1163 44
all 1164
imp 1165 44
+ 0 57
= 362 1167
imp 1166 1168
+ 1162 1
= 1170 132
imp 1171 44
all 1172
imp 1173 44
imp 1174 87
imp 1175 44
imp 1169 1176
imp 1177 44
imp 1178 494
imp 1179 44
imp 1180 44
all 1181
imp 1182 44
imp 1168 44
all 1184
imp 1185 44
+ 0 17
= 362 1187
imp 1186 1188
+ 1167 1
= 1190 132
imp 1191 44
all 1192
imp 1193 44
imp 1194 87
imp 1195 44
imp 1189 1196
imp 1197 44
imp 1198 575
imp 1183 1199
all 1200
all 1201
spec 580 0 831
spec 1202 830 1203
spec 1161 1 1204
spec 1039 5 1205
mp 942 1206 831
imp 872 902
= 8 888
= 25 944
imp 1210 44
all 1211
imp 1212 44
imp 1213 1209
= 950 17
imp 1215 44
all 1216
imp 1217 44
imp 1218 87
imp 1219 44
imp 1214 1220
imp 1221 44
imp 1209 1222
all 1223
spec 594 876 831
spec 1224 132 1225
spec 1208 5 1226
= 1 871
= 871 1
+ 0 844
spec 3 844 831
= 871 2
refl 876
law 1233
subst 1232 830 844 848 1234
subst 1229 1230 844 1231 1235
subst 1228 876 844 1236 1234
mp 877 1227 1237
mp 887 1207 1238
mp 694 870 1239
intro 1240
gen 1241
gen 1242
intro 1243
imp 355 44
all 1245
= 25 128
imp 1247 44
all 1248
imp 1249 44
= 8 161
imp 1250 1251
+ 128 1
= 1253 17
imp 1254 44
all 1255
imp 1256 44
imp 1257 87
imp 1258 44
imp 1252 1259
imp 1260 44
imp 1261 44
all 1262
imp 1263 44
spec 590 17 831
spec 1264 5 1265
= 341 128
imp 1267 44
all 1268
imp 1269 44
imp 1270 335
= 1253 161
imp 1272 44
all 1273
imp 1274 44
imp 1275 87
imp 1276 44
imp 1271 1277
imp 1278 44
= 25 18
= 13 37
= 5 17
imp 1281 1282
spec 41 1 831
spec 40 5 1284
spec 1283 17 1285
+ 57 5
= 1287 1
= 1 503
refl 18
law 1290
subst 1289 18 57 831 1291
mp 351 831 831
intro 1293
intro 1294
mp 354 831 1295
intro 1296
dne 1297
spec 336 5 831
mp 339 1299 831
intro 1300
mp 338 1298 1301
subst 1288 57 18 1292 1302
mp 1280 1286 1303
subst 1279 1 5 1304 831
mp 350 831 1305
intro 1306
gen 1307
mp 1246 1266 1308
intro 1309
dne 1310
intro 1311
gen 1312
gen 1313
gen 1314
mp 595 1244 1315
intro 1316
imp 66 44
= 8 57
imp 1319 44
all 1320
imp 1321 44
imp 1318 1322
spec 102 5 831
spec 1323 1 1324
mp 96 1325 831
imp 1246 44
spec 1245 1 831
intro 831
mp 582 831 1329
mp 62 831 831
intro 1331
dne 1332
intro 1333
mp 583 1330 1334
intro 1335
mp 586 1328 1336
intro 1337
mp 1327 831 1338
intro 1339
gen 1340
mp 99 1326 1341
intro 1342
dne 1343
mp 589 831 1344
intro 1345
+ 1 0
= 1347 5
imp 100 1348
= 0 0
imp 53 1350
imp 1351 44
imp 1349 1352
imp 1353 44
spec 587 0 831
= 853 1
spec 115 1 831
spec 114 5 1357
mp 100 1358 831
mp 53 1359 831
add0 1
law 1361
subst 1356 1 5 1360 1362
intro 1363
mp 1349 831 1364
refl 0
law 1366
intro 1367
mp 1351 1365 1368
intro 1369
mp 1354 1355 1370
intro 1371
mp 589 831 1372
intro 1373
mp 96 1346 1374
intro 1375
dne 1376
gen 1377
gen 1378
mp 591 1317 1379
intro 1380
= 73 161
imp 1382 44
all 1383
imp 1384 44
imp 1385 384
= 341 17
imp 1387 44
all 1388
imp 1389 44
= 391 128
imp 633 472
imp 1392 44
imp 1393 44
imp 1391 1394
imp 1395 44
imp 1396 44
all 1397
imp 1398 44
imp 1399 44
all 1400
imp 1401 44
imp 1402 44
all 1403
imp 1404 44
imp 1405 44
all 1406
imp 1407 44
imp 1390 1408
imp 1409 44
imp 1386 1410
imp 1411 44
= 7 128
imp 1413 44
all 1414
imp 1415 44
= 57 0
imp 1416 1417
= 1253 5
imp 1419 44
all 1420
imp 1421 44
+ 235 57
= 1423 161
= 73 1067
imp 1425 44
all 1426
imp 1427 44
imp 1428 190
all 1429
all 1430
s 150
* 1432 5
s 1433
= 234 1434
imp 1435 44
all 1436
imp 1437 44
* 1 1434
+ 1439 161
= 17 1440
imp 1441 44
all 1442
imp 1443 44
imp 1444 44
imp 1438 1445
imp 1446 44
imp 1447 44
imp 1431 1448
imp 1449 44
imp 1450 44
imp 149 1451
imp 1452 44
imp 1453 44
all 1454
imp 1455 44
imp 1456 44
all 1457
imp 1458 44
* 299 390
= 1460 17
imp 1461 44
imp 298 1462
imp 1463 44
imp 1464 44
imp 1459 1465
imp 1466 44
imp 1467 44
imp 427 1468
imp 1469 44
imp 1470 44
imp 1424 1471
imp 1472 44
imp 1473 44
all 1474
imp 1475 44
imp 1476 44
all 1477
imp 1478 44
imp 1479 44
all 1480
imp 1481 44
imp 1482 44
all 1483
imp 1484 44
imp 1422 1485
imp 1486 44
imp 1418 1487
imp 1488 44
= 844 368
imp 367 1490
imp 375 346
imp 1492 44
imp 1491 1493
imp 1494 44
+ 130 128
= 362 1496
imp 1497 44
all 1498
imp 1499 44
= 844 363
imp 1500 1501
+ 1496 1
= 1503 132
imp 1504 44
all 1505
imp 1506 44
imp 1507 346
imp 1508 44
imp 1502 1509
imp 1510 44
imp 1500 364
imp 1507 87
imp 1513 44
imp 1512 1514
imp 1515 44
imp 1516 49
imp 1511 1517
+ 390 130
= 362 1519
imp 1520 44
all 1521
imp 1522 44
= 844 1496
imp 1523 1524
+ 1519 1
= 1526 132
imp 1527 44
all 1528
imp 1529 44
imp 1530 346
imp 1531 44
imp 1525 1532
imp 1533 44
imp 1523 1497
imp 1530 87
imp 1536 44
imp 1535 1537
imp 1538 44
imp 1539 49
imp 1534 1540
all 1541
+ 235 390
= 58 1543
imp 1544 44
all 1545
imp 1546 44
= 18 1519
imp 1547 1548
+ 1543 1
= 1550 57
imp 1551 44
all 1552
imp 1553 44
imp 1554 346
imp 1555 44
imp 1549 1556
imp 1557 44
= 25 1519
imp 1547 1559
imp 1554 87
imp 1561 44
imp 1560 1562
imp 1563 44
imp 1564 49
imp 1558 1565
all 1566
all 1567
spec 360 368 831
spec 1568 132 1569
spec 1542 1 1570
spec 1518 5 1571
mp 379 1572 831
mp 1495 1573 831
subst 1489 1 5 1574 831
intro 1575
mp 493 831 831
intro 1577
intro 1578
mp 495 831 1579
intro 1580
dne 1581
mp 493 1576 1582
intro 1583
mp 379 831 831
intro 1585
intro 1586
mp 495 831 1587
intro 1588
dne 1589
mp 379 1584 1590
intro 1591
mp 496 1592 831
mp 1412 831 1593
intro 1594
gen 1595
mp 498 831 1596
intro 1597
dne 1598
intro 1599
intro 1600
gen 1601
gen 1602
gen 1603
gen 1604
mp 581 1381 1605
intro 1606
imp 345 44
= 18 25
+ 1 57
= 1610 13
= 57 5
imp 1611 1612
all 1613
spec 41 5 831
spec 1614 1 1615
spec 39 17 1616
= 503 1
= 1 1287
imp 1422 44
= 8 128
imp 1621 44
all 1622
imp 1623 44
imp 1620 1624
spec 102 57 831
spec 1625 17 1626
mp 1608 1627 831
mp 338 1298 1628
refl 25
law 1630
subst 1619 25 57 1629 1631
mp 340 831 831
intro 1633
intro 1634
mp 349 831 1635
intro 1636
dne 1637
mp 338 1638 1628
subst 1618 57 25 1632 1639
mp 1609 1617 1640
mp 49 831 1641
intro 1642
= 17 1
= 1 5
mp 352 831 831
intro 1646
intro 1647
mp 354 831 1648
intro 1649
dne 1650
mp 345 1651 831
refl 1
law 1653
subst 1645 1 0 1652 1654
mp 347 831 831
intro 1656
intro 1657
mp 349 831 1658
intro 1659
dne 1660
mp 345 1661 831
subst 1644 0 1 1655 1662
mp 49 831 1663
intro 1664
mp 1608 1643 1665
intro 1666
dne 1667
intro 1668
intro 1669
gen 1670
gen 1671
gen 1672
gen 1673
mp 361 1607 1674
intro 1675
mp 123 831 831
intro 1677
intro 1678
mp 328 831 1679
intro 1680
dne 1681
mp 122 1682 831
intro 1683
intro 1684
gen 1685
gen 1686
gen 1687
mp 334 1676 1688
intro 1689
= 73 17
imp 1691 44
all 1692
imp 1693 44
spec 85 5 831
imp 53 840
imp 122 1696
= 234 5
imp 1698 44
all 1699
imp 1700 44
imp 53 1701
imp 775 1702
all 1703
spec 70 6 831
spec 1704 1 1705
spec 1697 5 1706
imp 1644 44
imp 1708 840
imp 66 1709
spec 111 5 831
spec 1710 1 1711
mp 53 1712 831
mp 104 1713 831
mp 108 1707 1714
mp 100 1715 831
mp 1694 1695 1716
intro 1717
dne 1718
intro 1719
intro 1720
gen 1721
gen 1722
mp 116 1690 1723
intro 1724
spec 94 1 831
mp 88 1726 831
= 234 57
imp 1728 44
all 1729
imp 1730 44
spec 1729 1 831
+ 233 5
= 1733 1
= 1 57
+ 161 17
= 1 1736
refl 1287
law 1738
subst 1737 1287 17 831 1739
refl 17
law 1741
subst 1735 17 1287 1740 1742
= 1733 341
= 1 17
refl 5
law 1746
subst 1745 5 89 831 1747
+ 132 1610
+ 57 89
+ 161 6
= 1 1751
= 1751 1
+ 57 362
+ 161 844
= 1755 1
+ 132 58
+ 161 5
+ 132 1758
= 1759 362
+ 1 161
= 341 1761
spec 15 57 831
spec 1762 1 1763
refl 1757
law 1765
subst 1760 58 1610 1764 1766
+ 161 362
+ 132 341
= 1768 1769
+ 128 8
+ 5 1253
= 1771 1772
all 1773
spec 29 57 831
spec 1774 132 1775
spec 1770 1 1776
subst 1756 1757 1749 1767 1777
= 1751 341
= 6 1
+ 1 132
spec 15 1 831
spec 14 132 1782
= 1 830
= 830 1
s 1347
= 854 89
refl 1786
law 1788
subst 1787 1347 1 1362 1789
addS 1 0
law 1791
subst 1785 1786 89 1790 1792
refl 1781
law 1794
subst 1784 1781 89 1793 1795
subst 1780 1781 362 1783 1796
refl 1750
law 1798
subst 1779 89 362 1797 1799
subst 1753 1754 1749 1778 1800
subst 1752 1750 1749 1801 1799
+ 132 57
+ 1803 1
+ 132 161
+ 1805 5
= 1806 1
+ 1805 1
= 1808 1769
+ 844 1
+ 132 8
= 1810 1811
all 1812
spec 23 132 831
spec 1813 57 1814
spec 1809 1 1815
subst 1807 1757 1749 1767 1816
= 1733 13
= 233 1
spec 1762 132 1763
= 1 943
= 943 1
+ 57 0
s 1823
+ 161 0
s 1825
= 1826 89
add0 57
law 1828
refl 1824
law 1830
subst 1827 1823 57 1829 1831
addS 57 0
law 1833
subst 1822 1824 117 1832 1834
refl 695
law 1836
subst 1821 695 117 1835 1837
subst 1819 695 1803 1820 1838
refl 118
law 1840
subst 1818 117 1803 1839 1841
subst 1734 1804 1749 1817 1842
subst 1734 1749 1750 1802 1843
subst 1744 89 5 1748 1844
subst 1734 1287 17 1743 1845
mp 119 1732 1846
intro 1847
mp 1731 831 1848
intro 1849
gen 1850
mp 92 1727 1851
intro 1852
dne 1853
mp 122 831 1854
intro 1855
= 57 1
= 57 58
subst 1645 1 0 831 1654
= 1 1823
add0 17
law 1861
refl 855
law 1863
subst 1860 855 17 1862 1864
subst 1858 0 1 1859 1865
subst 1857 25 5 831 1866
mp 32 831 1867
intro 1868
dne 1869
mp 122 831 1870
intro 1871
mp 88 1856 1872
intro 1873
dne 1874
mp 122 831 1875
intro 1876
gen 1877
mp 52 831 1878
intro 1879
dne 1880
intro 1881
intro 1882
gen 1883
gen 1884
mp 112 1725 1885
intro 1886
imp 108 44
= 8 72
imp 1889 44
all 1890
imp 1891 44
imp 1888 1892
all 1893
imp 102 1894
all 1895
imp 47 44
= 8 0
imp 1898 44
all 1899
imp 1900 44
imp 1897 1901
all 1902
ind 102
spec 47 1 831
mp 47 831 1905
intro 1906
dne 1907
intro 1908
gen 1909
mp 1903 1904 1910
= 25 117
imp 1912 44
all 1913
imp 1914 44
= 8 233
imp 1916 44
all 1917
imp 1918 44
spec 79 1 831
spec 78 17 1920
imp 389 44
imp 1251 44
all 1923
imp 1924 44
imp 1922 1925
spec 1926 1 831
= 234 6
imp 1928 44
all 1929
imp 1930 44
imp 389 1931
spec 79 17 831
spec 1932 1 1933
mp 66 1934 831
subst 1701 89 5 1748 1935
mp 122 831 1936
intro 1937
mp 1318 1927 1938
mp 1322 1921 1939
subst 1919 89 5 1748 1940
mp 1915 831 1941
intro 1942
gen 1943
mp 92 1727 1944
intro 1945
dne 1946
mp 1892 831 1947
intro 1948
= 8 117
imp 1950 44
all 1951
imp 1952 44
spec 47 6 831
subst 1953 0 1 1859 1954
mp 1892 831 1955
intro 1956
mp 88 1949 1957
intro 1958
dne 1959
intro 1960
gen 1961
intro 1962
gen 1963
mp 1896 1911 1964
mp 103 1887 1965
intro 1966
= 89 0
imp 1968 44
= 6 89
imp 1970 44
all 1971
imp 1972 44
imp 1969 1973
imp 94 1974
all 1975
imp 1350 44
= 0 89
imp 1978 44
all 1979
imp 1980 44
imp 1977 1981
ind 94
mp 1350 831 1367
intro 1984
dne 1985
intro 1986
mp 1982 1983 1987
= 89 89
spec 1971 1 831
refl 89
law 1991
mp 1989 1990 1992
intro 1993
intro 1994
intro 1995
gen 1996
mp 1976 1988 1997
mp 95 1967 1998
intro 1999
nz 1
law 2001
+ 5 89
= 2003 853
+ 1 6
= 2005 1347
= 6 0
imp 2006 2007
+ 1 72
= 2009 13
= 72 5
imp 2010 2011
all 2012
spec 41 89 831
spec 2013 0 2014
spec 2008 5 2015
+ 17 6
= 2017 1
+ 72 5
= 2019 1
= 1 855
refl 853
law 2022
subst 2021 853 5 859 2023
subst 2020 5 853 2024 831
+ 132 13
= 1 2019
+ 132 17
+ 2028 5
= 2029 1
+ 132 18
= 2031 362
spec 846 1 847
refl 1811
law 2034
subst 2032 8 13 2033 2035
+ 2028 1
+ 132 25
= 2037 2038
spec 1813 5 1814
spec 2039 1 2040
subst 2030 1811 2026 2036 2041
= 2019 13
refl 7
law 2044
subst 2043 6 844 867 2045
subst 2020 1810 2026 2042 2046
subst 2027 7 2026 2047 2045
+ 5 362
+ 17 844
= 2050 1
+ 17 362
= 2052 2038
+ 57 8
+ 5 58
= 2054 2055
all 2056
spec 29 5 831
spec 2057 132 2058
spec 2053 1 2059
subst 2051 1811 2026 2036 2060
= 2017 25
refl 2003
law 2063
subst 2062 89 362 1797 2064
subst 2018 2049 2026 2061 2065
subst 2018 2026 7 2048 2066
subst 2018 7 853 2025 2067
mp 2004 2016 2068
mp 1968 2002 2069
mp 44 831 2070
intro 2071
gen 2072
mp 83 831 2073
intro 2074
dne 2075
intro 2076
gen 2077
mp 86 2000 2078
intro 2079
= 118 72
imp 2081 44
all 2082
imp 2083 44
spec 2082 1 831
+ 117 5
= 2086 89
subst 1619 25 5 831 1631
subst 1745 5 25 2088 1747
= 2086 1
+ 132 37
s 25
s 1287
= 1 2093
= 2093 1
+ 37 132
+ 5 57
+ 2097 132
= 2098 1
+ 1 2028
= 2049 1811
spec 29 1 831
spec 28 132 2102
spec 2101 17 2103
+ 1 596
+ 5 695
= 2106 8
= 58 1610
spec 15 17 831
spec 2108 132 2109
refl 2105
law 2111
subst 2107 596 2028 2110 2112
+ 2097 1
= 2114 2055
spec 23 1 831
spec 22 17 2116
spec 2115 132 2117
subst 2099 2105 2100 2113 2118
subst 2099 2100 2091 2104 2119
s 37
= 1 2098
+ 37 0
s 2123
+ 2097 0
s 2125
= 2126 89
add0 37
law 2128
refl 2124
law 2130
subst 2127 2123 37 2129 2131
addS 37 0
law 2133
subst 2099 2124 2121 2132 2134
refl 2096
law 2136
subst 2122 2096 2121 2135 2137
= 2093 89
spec 2108 1 2109
refl 2092
law 2141
subst 2139 25 37 2140 2142
subst 2095 2121 2096 2138 2143
subst 2095 2096 2091 2120 2144
subst 2094 2092 2091 2145 2142
+ 1803 5
= 2147 1
+ 132 1287
= 2149 362
refl 2038
law 2151
subst 2150 25 37 2140 2152
= 1804 1757
spec 1813 17 1814
spec 2154 1 2155
subst 2148 2038 2091 2153 2156
= 2086 13
= 117 1
= 1 695
= 695 1
= 1824 89
refl 856
law 2163
subst 2162 855 17 1862 2164
addS 17 0
law 2166
subst 2161 856 72 2165 2167
refl 596
law 2169
subst 2160 596 72 2168 2170
subst 2159 596 2028 2110 2171
refl 73
law 2173
subst 2158 72 2028 2172 2174
subst 2090 2037 2091 2157 2175
subst 2090 2091 2092 2146 2176
subst 2087 25 5 2089 2177
mp 74 2085 2178
intro 2179
mp 2084 831 2180
intro 2181
gen 2182
mp 52 831 2183
intro 2184
dne 2185
intro 2186
gen 2187
gen 2188
mp 80 2080 2189
intro 2190
= 1253 57
imp 2192 44
all 2193
imp 2194 44
+ 161 8
= 2196 17
spec 2193 8 831
+ 128 18
= 2199 1
= 1 1758
refl 58
law 2202
subst 2201 58 17 831 2203
subst 1735 17 58 2204 1742
= 2199 13
= 1 161
+ 128 17
= 1 2208
refl 1758
law 2210
subst 2209 1758 57 831 2211
refl 57
law 2213
subst 2207 57 1758 2212 2214
+ 5 161
+ 1 2216
+ 1758 1
+ 2208 5
= 1 2219
= 2219 1
+ 2216 1
+ 17 128
+ 2223 5
= 2224 1
+ 5 1761
spec 2057 1 2058
spec 27 161 2227
+ 5 341
+ 128 5
+ 17 2230
= 2231 25
+ 1 128
= 1253 2233
spec 15 161 831
spec 2234 1 2235
refl 2229
law 2237
subst 2232 341 1761 2236 2238
+ 2223 1
+ 17 1253
= 2240 2241
+ 1287 1
= 2243 2054
all 2244
spec 23 5 831
spec 2245 161 2246
spec 2242 1 2247
subst 2225 2229 2226 2239 2248
subst 2225 2226 2217 2228 2249
= 2219 13
spec 2234 5 2235
refl 2218
law 2253
subst 2251 1758 2216 2252 2254
subst 2221 2222 2217 2250 2255
subst 2220 2218 2217 2256 2254
+ 161 13
+ 5 17
+ 128 2259
= 2260 1
+ 1 1758
+ 5 2208
= 2263 8
refl 2262
law 2265
subst 2264 1758 2216 2252 2266
+ 130 8
+ 130 1
+ 5 2269
= 2268 2270
all 2271
spec 29 161 831
spec 2272 1 2273
spec 1773 5 2274
subst 2261 2262 2217 2267 2275
= 2199 1253
refl 2196
law 2278
subst 2277 8 13 2033 2279
subst 2200 2258 2217 2276 2280
subst 2200 2217 2218 2257 2281
subst 2206 1758 57 2215 2282
subst 2200 58 17 2205 2283
mp 2197 2198 2284
intro 2285
mp 2195 831 2286
intro 2287
gen 2288
mp 61 831 2289
intro 2290
dne 2291
mp 1390 831 2292
intro 2293
gen 2294
mp 61 831 2295
intro 2296
dne 2297
intro 2298
intro 2299
gen 2300
gen 2301
gen 2302
mp 71 2191 2303
intro 2304
spec 51 0 831
= 855 1
subst 2307 5 1 831 859
mp 1356 2306 2308
intro 2309
intro 2310
gen 2311
gen 2312
mp 56 2305 2313
intro 2314
spec 45 1 831
spec 3 1 831
mp 3 2316 2317
intro 2318
gen 2319
mp 48 2315 2320
intro 2321
= 58 25
= 57 17
imp 2323 2324
= 341 8
= 161 5
imp 2326 2327
all 2328
spec 35 17 831
spec 2329 5 2330
spec 2325 1 2331
= 2097 1
spec 14 5 1782
subst 2333 13 8 2334 831
subst 1288 37 8 2335 2140
mp 31 2332 2336
intro 2337
gen 2338
gen 2339
gen 2340
mp 42 2322 2341
intro 2342
+ 17 89
= 2344 2003
imp 2345 32
imp 33 2346
all 2347
= 853 1347
imp 2349 49
ind 33
subst 2307 1347 1 1362 831
subst 1644 853 1 2352 2024
intro 2353
mp 2350 2351 2354
= 2092 9
inj 25 8
law 2357
+ 57 6
= 2359 1
addS 5 1
law 2361
subst 2360 2003 9 2362 831
= 1 2359
addS 17 1
law 2365
refl 2344
law 2367
subst 2364 2344 2092 2366 2368
subst 2095 2344 9 2363 2369
mp 2356 2358 2370
mp 31 831 2371
intro 2372
intro 2373
gen 2374
mp 2348 2355 2375
gen 2376
gen 2377
mp 36 2343 2378
intro 2379
+ 57 18
= 2381 1
+ 503 5
= 2383 1
+ 2259 1
+ 17 57
+ 2386 1
+ 17 58
= 2387 2388
spec 2245 17 2246
spec 2389 1 2390
= 2383 13
spec 2108 5 2109
refl 19
law 2394
subst 2392 18 2259 2393 2395
subst 2384 2385 26 2391 2396
= 1 2383
+ 503 1
+ 57 25
= 2399 2400
= 2218 2196
all 2402
spec 23 17 831
spec 2403 5 2404
spec 2401 1 2405
subst 2398 19 20 2406 2395
subst 2382 19 26 2397 2407
gen 2408
gen 2409
gen 2410
mp 30 2380 2411
intro 2412
+ 18 89
+ 17 2003
= 2414 2415
imp 21 2416
all 2417
+ 8 0
+ 5 1347
= 2419 2420
ind 21
+ 18 0
= 2423 1
= 1 853
refl 1347
law 2426
subst 2425 1347 1 1362 2427
refl 8
law 2429
subst 1609 1 1347 2428 2430
add0 8
law 2432
subst 2424 8 2420 2431 2433
mp 2421 2422 2434
+ 503 6
= 2436 1
s 19
s 2383
= 2439 1
s 20
s 2381
= 2442 1
+ 17 9
s 18
+ 57 2445
= 2446 58
= 1 2017
subst 2448 2003 9 2362 2064
refl 2444
law 2450
subst 2447 9 2003 2449 2451
= 1 2446
addS 17 8
law 2454
subst 2453 2444 2441 2455 2451
subst 2443 2444 2415 2452 2456
= 2439 89
refl 2438
law 2459
subst 2458 19 20 831 2460
subst 2440 2441 2415 2457 2461
addS 18 1
law 2463
subst 2437 2438 2415 2462 2464
intro 2465
gen 2466
mp 2418 2435 2467
gen 2468
gen 2469
mp 24 2413 2470
intro 2471
+ 89 5
= 2003 2473
imp 14 2474
all 2475
= 1347 2
ind 14
+ 0 5
= 1 2479
refl 2
law 2481
subst 2480 2 1 2317 2482
subst 1356 1 2 2483 1362
mp 2477 2478 2484
= 2445 1
s 13
+ 6 17
= 1 2488
spec 11 1 831
spec 10 5 2490
refl 2473
law 2492
subst 2489 2473 2487 2491 2493
= 2445 89
refl 9
law 2496
subst 2495 8 13 831 2497
subst 2486 2487 2473 2494 2498
subst 2018 9 2473 2499 2362
intro 2500
gen 2501
mp 2476 2485 2502
gen 2503
mp 16 2472 2504
intro 2505
+ 6 89
s 2003
= 2507 2508
imp 10 2509
all 2510
+ 89 0
= 2512 1786
ind 10
+ 6 0
= 2515 1
subst 1970 1 1347 2428 1992
add0 89
law 2518
subst 2516 89 1786 2517 2519
mp 2513 2514 2520
+ 72 6
= 2522 1
s 7
s 2019
= 2525 1
s 9
s 2445
= 2528 89
refl 2527
law 2530
subst 2529 9 2003 2449 2531
= 2525 89
refl 2524
law 2534
subst 2533 7 9 831 2535
subst 2526 2527 2508 2532 2536
addS 6 1
law 2538
subst 2523 2524 2508 2537 2539
intro 2540
gen 2541
mp 2511 2521 2542
gen 2543
mp 12 2506 2544
intro 2545
+ 0 89
= 2547 89
imp 3 2548
all 2549
+ 0 0
= 2551 0
ind 3
add0 0
law 2554
mp 2552 2553 2555
+ 0 6
= 2557 1
s 2
s 2479
= 2560 89
refl 2559
law 2562
subst 2561 2 1 831 2563
addS 0 1
law 2565
subst 2558 2559 89 2564 2566
intro 2567
gen 2568
mp 2550 2556 2569
mp 4 2546 2570"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 19
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 2
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 19 result0
    (link Peanis.Theory.pa target part0.rest 2 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (0 + (n0 + (Nat.succ 0)))) → False)) → False) → (((Nat.succ 0) + n2) = (0 + (n0 + (Nat.succ 0))))) → ((((∀ n3 : Nat, ((((0 + (n0 + (Nat.succ 0))) + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (n0 + (Nat.succ 0))) → False)) → False) → (n1 = 0)) → ((((∀ n3 : Nat, ((((n0 + (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((((n0 + (Nat.succ 0)) + n3) = n2) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n1) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (n1 = 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ 0) + n3) = (0 + (n0 + (Nat.succ 0))))) → (((Nat.succ 0) + n2) = (0 + (n0 + (Nat.succ 0))))) ∧ ((∃ n3 : Nat, (((0 + (n0 + (Nat.succ 0))) + n3) = (Nat.succ 0))) → (n2 = 0))) ∧ (((∃ n3 : Nat, (((Nat.succ n2) + n3) = (n0 + (Nat.succ 0)))) → (n1 = 0)) ∧ ((∃ n3 : Nat, (((n0 + (Nat.succ 0)) + n3) = n2)) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, ((((n0 + (Nat.succ 0)) + n3) = n2) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (n0 + (Nat.succ 0)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n1) = n4))))))))))))) → (n1 = 0)))) :=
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
