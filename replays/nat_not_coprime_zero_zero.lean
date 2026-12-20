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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
v n0
* 0 1
z
= 2 3
bot
imp 4 5
all 6
imp 7 5
s 3
= 1 9
imp 8 10
imp 8 11
all 12
imp 13 5"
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
= 59 5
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
s 17
+ 122 1
= 123 6
imp 124 89
all 125
imp 126 89
imp 103 127
all 128
all 129
= 7 5
imp 131 89
all 132
imp 133 89
imp 134 89
all 135
= 123 5
imp 137 89
all 138
imp 139 89
imp 99 89
imp 140 141
all 142
all 143
+ 51 1
= 145 6
imp 146 89
all 147
imp 148 89
all 149
= 0 51
= 145 51
imp 152 89
all 153
imp 154 89
= 145 5
imp 156 89
all 157
imp 158 89
= 0 1
imp 160 89
imp 159 161
hyp
spec 143 0 163
spec 162 51 164
spec 149 0 163
mp 155 165 166
imp 49 89
all 168
imp 169 89
= 59 0
imp 171 89
all 172
imp 173 89
= 1 51
imp 174 175
imp 174 176
spec 177 0 163
spec 92 0 163
mp 170 178 179
mp 170 180 179
mp 151 167 181
intro 182
intro 183
imp 97 149
spec 129 0 163
spec 185 1 186
spec 97 1 163
mp 97 187 188
gen 189
mp 150 184 190
intro 191
= 123 17
imp 193 89
all 194
imp 195 89
spec 135 5 163
= 8 17
imp 198 89
all 199
imp 200 89
s 107
+ 202 1
= 203 17
imp 204 89
all 205
imp 206 89
= 203 5
imp 208 89
all 209
imp 210 89
imp 103 211
imp 207 212
v n4
s 214
+ 215 1
= 216 17
imp 217 89
all 218
imp 219 89
= 216 5
imp 221 89
all 222
imp 223 89
imp 103 224
imp 220 225
all 226
spec 120 6 163
spec 227 1 228
spec 213 5 229
mp 140 230 163
= 1 5
spec 105 1 163
spec 104 5 233
= 1 17
refl 5
law 236
subst 235 5 1 163 237
mp 232 234 238
mp 201 231 239
mp 196 197 240
intro 241
intro 242
gen 243
gen 244
mp 144 192 245
intro 246
s 1
= 248 0
nz 1
law 250
+ 5 248
+ 5 0
= 252 253
+ 1 6
+ 1 0
= 255 256
= 6 0
imp 257 258
+ 1 122
= 260 13
= 122 5
imp 261 262
all 263
spec 46 248 163
spec 264 0 265
spec 259 5 266
+ 17 6
= 268 1
+ 122 5
= 270 1
+ 17 0
= 1 272
add0 5
law 274
refl 253
law 276
subst 273 253 5 275 277
subst 271 5 253 278 163
+ 51 13
= 1 270
+ 51 5
+ 282 1
+ 51 17
+ 284 5
= 285 1
+ 51 8
+ 51 18
= 288 145
= 25 42
spec 15 5 163
spec 290 1 291
refl 287
law 293
subst 289 8 13 292 294
+ 284 1
+ 51 25
= 296 297
= 283 287
all 299
spec 23 51 163
spec 300 5 301
spec 298 1 302
subst 286 287 280 295 303
= 270 13
= 122 1
+ 5 51
spec 290 51 291
+ 17 51
= 1 309
= 309 1
s 253
s 272
= 313 248
refl 312
law 315
subst 314 253 5 275 316
addS 5 0
law 318
subst 311 312 6 317 319
refl 307
law 321
subst 310 307 6 320 322
subst 306 307 282 308 323
refl 7
law 325
subst 305 6 282 324 326
subst 271 283 280 304 327
subst 281 7 280 328 326
+ 5 145
+ 17 282
= 331 1
+ 17 145
= 333 297
+ 107 8
+ 5 108
= 335 336
all 337
spec 34 5 163
spec 338 51 339
spec 334 1 340
subst 332 287 280 295 341
= 268 25
= 6 1
+ 1 51
spec 15 1 163
spec 14 51 346
= 1 307
= 307 1
s 256
= 312 248
add0 1
law 352
refl 350
law 354
subst 351 256 1 353 355
addS 1 0
law 357
subst 349 350 248 356 358
refl 345
law 360
subst 348 345 248 359 361
subst 344 345 145 347 362
refl 252
law 364
subst 343 248 145 363 365
subst 269 330 280 342 366
subst 269 280 7 329 367
subst 269 7 253 279 368
mp 254 267 369
mp 249 251 370
mp 89 163 371
intro 372
gen 373
mp 133 163 374
intro 375
dne 376
intro 377
gen 378
mp 136 247 379
intro 380
= 203 122
imp 382 89
all 383
imp 384 89
spec 383 1 163
+ 202 5
= 387 248
+ 107 5
= 1 389
refl 25
law 391
subst 390 25 5 163 392
subst 235 5 25 393 237
= 387 1
+ 51 42
s 25
s 389
= 1 398
= 398 1
+ 42 51
+ 5 107
+ 402 51
= 403 1
+ 1 284
= 330 287
spec 34 1 163
spec 33 51 407
spec 406 17 408
+ 1 309
+ 107 51
+ 5 411
= 412 8
+ 1 107
= 108 414
spec 15 17 163
spec 415 51 416
refl 410
law 418
subst 413 309 284 417 419
+ 402 1
= 421 336
spec 23 1 163
spec 22 17 423
spec 422 51 424
subst 404 410 405 420 425
subst 404 405 396 409 426
s 42
= 1 403
+ 42 0
s 430
+ 402 0
s 432
= 433 248
add0 42
law 435
refl 431
law 437
subst 434 430 42 436 438
addS 42 0
law 440
subst 404 431 428 439 441
refl 401
law 443
subst 429 401 428 442 444
= 398 248
spec 415 1 416
refl 397
law 448
subst 446 25 42 447 449
subst 400 428 401 445 450
subst 400 401 396 427 451
subst 399 397 396 452 449
+ 51 107
+ 454 5
= 455 1
+ 51 389
= 457 145
refl 297
law 459
subst 458 25 42 447 460
+ 454 1
+ 51 108
= 462 463
spec 300 17 301
spec 464 1 465
subst 456 297 396 461 466
= 387 13
= 202 1
= 1 411
= 411 1
+ 107 0
s 472
= 473 248
add0 17
law 475
refl 313
law 477
subst 474 272 17 476 478
addS 17 0
law 480
subst 471 313 122 479 481
refl 309
law 483
subst 470 309 122 482 484
subst 469 309 284 417 485
refl 123
law 487
subst 468 122 284 486 488
subst 395 296 396 467 489
subst 395 396 397 453 490
subst 388 25 5 394 491
mp 124 386 492
intro 493
mp 385 163 494
intro 495
gen 496
mp 102 163 497
intro 498
dne 499
intro 500
gen 501
gen 502
mp 130 381 503
intro 504
+ 214 1
= 506 17
imp 507 89
all 508
imp 509 89
v n5
+ 511 1
= 512 107
imp 513 89
all 514
imp 515 89
+ 214 8
= 517 17
spec 514 8 163
+ 511 18
= 520 1
= 1 107
+ 214 5
= 1 523
refl 108
law 525
subst 524 108 17 163 526
refl 17
law 528
subst 522 17 108 527 529
= 520 13
= 1 214
+ 511 17
= 1 533
refl 523
law 535
subst 534 523 107 163 536
refl 107
law 538
subst 532 107 523 537 539
+ 5 214
+ 1 541
+ 523 1
+ 533 5
= 1 544
= 544 1
+ 541 1
+ 17 511
+ 548 5
= 549 1
+ 1 214
+ 5 551
spec 338 1 339
spec 32 214 553
+ 5 506
+ 511 5
+ 17 556
= 557 25
+ 1 511
= 512 559
spec 15 214 163
spec 560 1 561
refl 555
law 563
subst 558 506 551 562 564
+ 548 1
+ 17 512
= 566 567
+ 389 1
= 569 335
all 570
spec 23 5 163
spec 571 214 572
spec 568 1 573
subst 550 555 552 565 574
subst 550 552 542 554 575
= 544 13
spec 560 5 561
refl 543
law 579
subst 577 523 541 578 580
subst 546 547 542 576 581
subst 545 543 542 582 580
+ 214 13
+ 5 17
+ 511 585
= 586 1
+ 1 523
+ 5 533
= 589 8
refl 588
law 591
subst 590 523 541 578 592
+ 511 8
+ 5 512
= 594 595
v n6
+ 597 8
+ 597 1
+ 5 599
= 598 600
all 601
spec 34 214 163
spec 602 1 603
spec 596 5 604
subst 587 588 542 593 605
= 520 512
refl 517
law 608
subst 607 8 13 292 609
subst 521 584 542 606 610
subst 521 542 543 583 611
subst 531 523 107 540 612
subst 521 108 17 530 613
mp 518 519 614
intro 615
mp 516 163 616
intro 617
gen 618
mp 111 163 619
intro 620
dne 621
mp 510 163 622
intro 623
gen 624
mp 111 163 625
intro 626
dne 627
intro 628
intro 629
gen 630
gen 631
gen 632
mp 121 505 633
intro 634
= 253 1
spec 101 0 163
= 272 1
subst 638 5 1 163 275
mp 636 637 639
intro 640
intro 641
gen 642
gen 643
mp 106 635 644
intro 645
spec 95 1 163
spec 3 1 163
mp 3 647 648
intro 649
gen 650
mp 98 646 651
intro 652
spec 90 51 163
spec 53 1 163
mp 53 654 655
intro 656
gen 657
mp 93 653 658
intro 659
* 69 248
* 5 248
* 17 662
= 661 663
imp 84 664
all 665
* 59 0
* 1 0
* 5 668
= 667 669
ind 84
* 69 0
= 672 1
* 5 0
* 17 0
= 675 70
= 1 674
mul0 1
law 678
refl 668
law 680
subst 677 668 0 679 681
refl 674
law 683
subst 676 0 668 682 684
= 1 675
mul0 5
law 687
subst 686 674 0 688 684
subst 160 674 669 685 689
mul0 59
law 691
subst 673 0 669 690 692
mp 670 671 693
* 107 17
* 695 6
= 696 1
+ 82 69
* 695 5
+ 699 695
= 700 1
+ 83 69
* 107 69
+ 703 695
= 704 1
+ 59 5
* 17 706
+ 69 17
* 107 708
* 107 1
= 709 710
* 17 6
= 1 712
mulS 5 1
law 714
refl 662
law 716
subst 713 662 706 715 717
refl 707
law 719
subst 711 706 662 718 720
= 1 709
+ 69 1
* 107 723
+ 703 710
= 724 725
* 214 8
* 214 5
* 214 1
+ 728 729
= 727 730
all 731
spec 74 17 163
spec 732 59 733
spec 726 5 734
subst 722 707 702 735 720
subst 705 707 663 721 736
+ 1 695
= 700 738
refl 698
law 740
subst 739 82 83 163 741
subst 701 702 663 737 742
mulS 69 1
law 744
subst 697 698 663 743 745
intro 746
gen 747
mp 666 694 748
gen 749
gen 750
mp 87 660 751
intro 752
+ 107 17
* 754 5
= 755 1
* 1 18
* 5 754
= 758 1
* 1 17
+ 760 64
* 5 107
* 5 17
+ 762 763
= 764 1
+ 70 64
* 107 5
+ 767 763
+ 767 1
= 768 769
spec 66 1 163
spec 65 5 771
refl 766
law 773
subst 770 64 59 772 774
+ 1 763
= 764 776
spec 65 17 771
refl 761
law 779
subst 777 760 70 778 780
subst 765 766 77 775 781
* 5 108
+ 762 59
= 783 784
spec 74 1 163
spec 73 17 786
spec 785 5 787
subst 759 761 77 782 788
* 754 1
* 1 754
= 790 791
spec 66 18 163
spec 792 1 793
subst 756 757 77 789 794
gen 795
gen 796
gen 797
mp 81 753 798
intro 799
* 17 252
* 17 248
+ 69 802
= 801 803
imp 72 804
all 805
* 5 256
+ 59 674
= 807 808
ind 72
* 17 253
= 811 1
= 69 1
+ 59 0
+ 69 0
= 815 723
refl 814
law 817
subst 816 0 674 689 818
= 1 815
add0 59
law 821
subst 820 814 59 822 818
subst 813 814 808 819 823
= 811 70
refl 807
law 826
subst 825 256 1 353 827
subst 812 59 808 824 828
mp 809 810 829
* 107 268
= 831 1
* 17 9
s 18
* 107 834
= 835 1
+ 68 17
* 107 18
+ 838 107
= 839 1
+ 71 17
+ 695 767
+ 842 107
= 843 1
+ 70 17
+ 69 845
+ 767 107
+ 695 847
+ 695 1
= 848 849
* 107 6
= 1 851
mulS 17 1
law 853
refl 802
law 855
subst 852 802 845 854 856
refl 846
law 858
subst 850 845 802 857 859
+ 842 1
+ 695 769
= 861 862
* 214 107
+ 864 5
+ 865 1
+ 864 8
= 866 867
all 868
spec 23 69 163
spec 869 70 870
spec 863 17 871
subst 844 846 803 860 872
= 839 414
refl 837
law 875
subst 874 68 71 163 876
subst 840 841 803 873 877
mulS 17 8
law 879
subst 836 837 803 878 880
= 831 710
addS 5 1
law 883
refl 801
law 885
subst 882 252 9 884 886
subst 832 833 803 881 887
intro 888
gen 889
mp 806 830 890
gen 891
gen 892
mp 75 800 893
intro 894
* 248 5
= 662 896
imp 65 897
all 898
= 668 48
ind 65
= 674 1
* 0 5
= 1 903
spec 49 1 163
refl 48
law 906
subst 904 48 0 905 907
subst 902 0 48 908 679
mp 900 901 909
= 712 1
= 708 1
+ 64 5
* 6 17
= 1 914
spec 62 1 163
spec 61 5 916
refl 896
law 918
subst 915 896 913 917 919
= 708 42
refl 706
law 922
subst 921 59 64 163 923
subst 912 913 896 920 924
subst 911 706 896 925 715
intro 926
gen 927
mp 899 910 928
gen 929
mp 67 895 930
intro 931
* 6 248
+ 662 248
= 933 934
imp 61 935
all 936
* 248 0
+ 668 0
= 938 939
ind 61
* 6 0
= 942 1
+ 674 0
= 1 944
add0 668
law 946
refl 939
law 948
subst 945 939 668 947 949
subst 160 668 939 950 682
mul0 248
law 952
subst 943 0 939 951 953
mp 940 941 954
* 122 6
= 956 1
+ 58 6
* 122 5
+ 959 122
= 960 1
+ 60 6
+ 69 5
+ 963 122
= 964 1
+ 60 5
s 966
+ 963 17
s 968
= 969 1
+ 706 1
s 971
+ 708 5
s 973
= 974 1
+ 706 248
+ 708 6
= 977 255
refl 976
law 979
subst 978 706 662 718 980
= 1 977
addS 706 1
law 983
subst 982 976 972 984 980
subst 975 976 934 981 985
= 969 248
+ 963 1
+ 723 5
= 988 989
+ 695 5
+ 991 1
+ 849 5
= 992 993
all 994
spec 29 59 163
spec 995 1 996
spec 990 5 997
refl 967
law 999
subst 987 966 971 998 1000
subst 970 972 934 986 1001
addS 60 5
law 1003
subst 965 967 934 1002 1004
= 960 260
refl 958
law 1007
subst 1006 58 60 163 1008
subst 961 962 934 1005 1009
mulS 6 1
law 1011
subst 957 958 934 1010 1012
intro 1013
gen 1014
mp 937 955 1015
gen 1016
mp 63 932 1017
intro 1018
* 51 248
= 1020 248
imp 56 1021
all 1022
* 51 0
= 1024 0
ind 56
mul0 51
law 1027
mp 1025 1026 1028
* 51 6
= 1030 1
+ 55 51
* 51 5
+ 1033 51
= 1034 1
+ 55 0
s 1036
+ 1033 0
s 1038
= 1039 1
s 55
s 1033
= 1042 248
refl 1041
law 1044
subst 1043 55 1 163 1045
= 1039 248
add0 55
law 1048
refl 1037
law 1050
subst 1047 1036 55 1049 1051
subst 1040 1041 248 1046 1052
addS 55 0
law 1054
subst 1035 1037 248 1053 1055
mulS 51 1
law 1057
subst 1031 1032 248 1056 1058
intro 1059
gen 1060
mp 1023 1029 1061
mp 57 1019 1062
intro 1063
* 5 51
= 1065 1
+ 668 1
+ 674 5
= 1068 1
= 1068 13
refl 1067
law 1071
subst 1070 668 0 679 1072
subst 1069 2 1 648 1073
mulS 1 0
law 1075
subst 1066 1067 1 1074 1076
gen 1077
mp 54 1064 1078
intro 1079
* 0 248
= 1081 0
imp 49 1082
all 1083
* 0 0
= 1085 0
ind 49
mul0 0
law 1088
mp 1086 1087 1089
* 0 6
= 1091 1
+ 48 0
+ 903 0
= 1094 1
add0 48
law 1096
subst 1095 48 0 163 1097
mulS 0 1
law 1099
subst 1092 1093 0 1098 1100
intro 1101
gen 1102
mp 1084 1090 1103
mp 50 1080 1104
intro 1105
= 108 25
= 107 17
imp 1107 1108
= 506 8
= 214 5
imp 1110 1111
all 1112
spec 40 17 163
spec 1113 5 1114
spec 1109 1 1115
= 389 1
= 402 1
spec 14 5 346
subst 1118 13 8 1119 163
subst 1117 42 8 1120 447
mp 36 1116 1121
intro 1122
gen 1123
gen 1124
gen 1125
mp 47 1106 1126
intro 1127
+ 17 248
= 1129 252
imp 1130 37
imp 38 1131
all 1132
= 253 256
imp 1134 99
ind 38
= 17 1
subst 638 256 1 353 163
subst 1137 253 1 1138 278
intro 1139
mp 1135 1136 1140
= 397 9
inj 25 8
law 1143
+ 107 6
= 1145 1
subst 1146 252 9 884 163
= 1 1145
addS 17 1
law 1149
refl 1129
law 1151
subst 1148 1129 397 1150 1152
subst 400 1129 9 1147 1153
mp 1142 1144 1154
mp 36 163 1155
intro 1156
intro 1157
gen 1158
mp 1133 1141 1159
gen 1160
gen 1161
mp 41 1128 1162
intro 1163
+ 107 18
= 1165 1
+ 754 5
= 1167 1
+ 585 1
+ 17 107
+ 1170 1
+ 17 108
= 1171 1172
spec 571 17 572
spec 1173 1 1174
= 1167 13
spec 415 5 416
refl 19
law 1178
subst 1176 18 585 1177 1179
subst 1168 1169 31 1175 1180
= 1 1167
+ 754 1
+ 107 25
= 1183 1184
= 543 517
all 1186
spec 23 17 163
spec 1187 5 1188
spec 1185 1 1189
subst 1182 19 20 1190 1179
subst 1166 19 31 1181 1191
gen 1192
gen 1193
gen 1194
mp 35 1164 1195
intro 1196
+ 17 13
+ 389 17
= 1 1199
spec 1187 1 1188
spec 570 5 1201
refl 26
law 1203
subst 1200 26 1198 1202 1204
= 1165 108
refl 20
law 1207
subst 1206 8 13 292 1208
subst 1166 1198 26 1205 1209
subst 1168 20 26 1210 1190
gen 1211
gen 1212
gen 1213
mp 30 1197 1214
intro 1215
+ 18 248
+ 17 252
= 1217 1218
imp 21 1219
all 1220
+ 8 0
+ 5 256
= 1222 1223
ind 21
+ 18 0
= 1226 1
= 18 25
= 1 253
refl 256
law 1230
subst 1229 256 1 353 1231
refl 8
law 1233
subst 1228 1 256 1232 1234
add0 8
law 1236
subst 1227 8 1223 1235 1237
mp 1224 1225 1238
+ 754 6
= 1240 1
s 19
s 1167
= 1243 1
s 20
s 1165
= 1246 1
+ 17 9
+ 107 834
= 1249 108
= 1 268
subst 1251 252 9 884 365
refl 1248
law 1253
subst 1250 9 252 1252 1254
= 1 1249
addS 17 8
law 1257
subst 1256 1248 1245 1258 1254
subst 1247 1248 1218 1255 1259
= 1243 248
refl 1242
law 1262
subst 1261 19 20 163 1263
subst 1244 1245 1218 1260 1264
addS 18 1
law 1266
subst 1241 1242 1218 1265 1267
intro 1268
gen 1269
mp 1221 1239 1270
gen 1271
gen 1272
mp 24 1216 1273
intro 1274
+ 248 5
= 252 1276
imp 14 1277
all 1278
= 256 2
ind 14
+ 0 5
= 1 1282
refl 2
law 1284
subst 1283 2 1 648 1285
subst 636 1 2 1286 353
mp 1280 1281 1287
= 834 1
s 13
+ 6 17
= 1 1291
spec 11 1 163
spec 10 5 1293
refl 1276
law 1295
subst 1292 1276 1290 1294 1296
= 834 248
refl 9
law 1299
subst 1298 8 13 163 1300
subst 1289 1290 1276 1297 1301
subst 269 9 1276 1302 884
intro 1303
gen 1304
mp 1279 1288 1305
gen 1306
mp 16 1275 1307
intro 1308
+ 6 248
s 252
= 1310 1311
imp 10 1312
all 1313
+ 248 0
= 1315 350
ind 10
+ 6 0
= 1318 1
= 6 248
refl 248
law 1321
subst 1320 1 256 1232 1322
add0 248
law 1324
subst 1319 248 350 1323 1325
mp 1316 1317 1326
+ 122 6
= 1328 1
s 7
s 270
= 1331 1
s 9
s 834
= 1334 248
refl 1333
law 1336
subst 1335 9 252 1252 1337
= 1331 248
refl 1330
law 1340
subst 1339 7 9 163 1341
subst 1332 1333 1311 1338 1342
addS 6 1
law 1344
subst 1329 1330 1311 1343 1345
intro 1346
gen 1347
mp 1314 1327 1348
gen 1349
mp 12 1309 1350
intro 1351
+ 0 248
= 1353 248
imp 3 1354
all 1355
+ 0 0
= 1357 0
ind 3
add0 0
law 1360
mp 1358 1359 1361
+ 0 6
= 1363 1
s 2
s 1282
= 1366 248
refl 1365
law 1368
subst 1367 2 1 163 1369
addS 0 1
law 1371
subst 1364 1365 248 1370 1372
intro 1373
gen 1374
mp 1356 1362 1375
mp 4 1352 1376"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    ((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 * n1) = 0) → False)) → False) → (((∀ n1 : Nat, (((n0 * n1) = 0) → False)) → False) → (n0 = (Nat.succ 0))))) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = 0)) → ((∃ n1 : Nat, ((n0 * n1) = 0)) → (n0 = (Nat.succ 0))))) → False) :=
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
