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
v n0
+ 1 1
= 0 2
bot
imp 3 4
all 5
imp 6 4
imp 7 4
z
s 9
s 10
* 11 1
+ 12 10
= 0 13
imp 14 4
all 15
imp 16 4
imp 8 17
imp 17 8
imp 19 4
imp 18 20
imp 21 4
all 22"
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
+ 51 1
= 215 5
imp 216 83
all 217
imp 218 83
imp 219 196
all 220
= 215 6
imp 222 83
all 223
imp 224 83
all 225
s 111
= 7 227
imp 228 83
all 229
imp 230 83
* 227 1
+ 232 5
= 233 17
imp 234 83
all 235
imp 236 83
imp 237 83
imp 231 238
imp 239 83
imp 240 83
all 241
imp 242 83
all 243
all 244
= 7 111
imp 246 83
all 247
imp 248 83
+ 69 1
= 250 111
imp 251 83
imp 249 252
imp 253 83
imp 254 83
all 255
imp 256 83
imp 257 83
all 258
imp 259 83
imp 219 260
all 261
all 262
= 17 0
= 5 0
imp 264 265
= 215 111
imp 267 83
all 268
imp 269 83
= 7 126
imp 271 83
all 272
imp 273 83
* 111 17
+ 275 1
= 276 126
imp 277 83
imp 274 278
imp 279 83
imp 280 83
all 281
imp 282 83
imp 270 283
imp 284 83
imp 266 285
imp 286 83
imp 254 287
all 288
all 289
all 290
all 291
imp 265 190
= 215 17
imp 294 83
all 295
imp 296 83
imp 297 257
imp 298 83
imp 293 299
imp 300 83
imp 301 83
all 302
imp 303 83
all 304
all 305
= 1 111
imp 264 307
* 111 1
+ 309 5
= 310 126
imp 311 83
all 312
imp 313 83
imp 314 83
imp 249 315
imp 316 83
imp 270 317
imp 318 83
imp 308 319
imp 320 83
imp 254 321
all 322
all 323
all 324
all 325
= 1 17
imp 265 327
= 7 17
imp 329 83
all 330
imp 331 83
+ 70 5
= 333 111
imp 334 83
all 335
imp 336 83
imp 337 83
imp 332 338
imp 339 83
imp 297 340
imp 341 83
imp 328 342
imp 343 83
imp 344 83
all 345
imp 346 83
all 347
all 348
imp 172 107
all 350
all 351
s 51
= 353 0
= 1 5
imp 354 355
= 215 353
imp 357 83
all 358
imp 359 83
= 7 353
imp 361 83
all 362
imp 363 83
* 353 1
+ 365 5
= 366 17
imp 367 83
all 368
imp 369 83
imp 370 83
imp 364 371
imp 372 83
imp 360 373
imp 374 83
imp 356 375
imp 376 83
= 1 51
imp 191 378
imp 377 379
all 380
all 381
+ 1 1
= 5 383
imp 384 83
all 385
imp 386 83
= 365 5
imp 388 83
all 389
imp 390 83
imp 387 391
imp 391 387
imp 393 83
imp 392 394
imp 395 83
all 396
= 8 0
imp 398 83
all 399
imp 400 83
imp 401 190
all 402
= 309 17
imp 404 83
all 405
imp 406 83
= 309 18
imp 408 83
all 409
imp 410 83
= 309 5
imp 412 83
all 413
imp 414 83
imp 411 415
imp 407 416
all 417
all 418
all 419
imp 411 407
imp 415 421
all 422
all 423
all 424
+ 17 147
+ 0 309
= 426 427
imp 428 83
all 429
imp 430 83
imp 431 83
all 432
imp 433 83
= 70 5
imp 435 83
all 436
imp 437 83
imp 434 438
all 439
all 440
* 126 5
+ 111 442
* 126 1
+ 17 444
= 443 445
imp 446 83
all 447
imp 448 83
imp 449 83
all 450
imp 451 83
+ 17 442
+ 111 444
= 453 454
imp 455 83
all 456
imp 457 83
imp 458 83
all 459
imp 460 83
imp 452 461
all 462
all 463
all 464
imp 199 332
all 466
all 467
s 126
+ 469 1
v n5
s 471
= 470 472
imp 473 83
all 474
imp 475 83
* 469 5
+ 477 111
= 478 471
* 469 1
+ 480 17
= 481 471
imp 482 203
imp 479 483
imp 476 484
all 485
all 486
all 487
all 488
all 489
all 490
+ 227 1
= 492 471
imp 493 83
all 494
imp 495 83
* 126 111
+ 497 17
= 498 471
imp 499 83
imp 496 500
imp 501 83
= 7 471
imp 503 83
all 504
imp 505 83
+ 442 1
= 507 471
imp 508 83
imp 506 509
imp 510 83
= 111 5
= 17 1
imp 513 83
imp 512 514
imp 515 83
imp 511 516
imp 502 517
all 518
all 519
all 520
all 521
all 522
all 523
imp 321 254
imp 287 525
imp 270 526
all 527
all 528
all 529
all 530
imp 321 251
imp 287 532
all 533
all 534
all 535
all 536
+ 126 309
= 426 538
imp 539 83
all 540
imp 541 83
imp 542 83
all 543
imp 544 83
imp 344 545
all 546
all 547
all 548
= 25 69
imp 550 83
all 551
imp 552 83
imp 219 553
all 554
all 555
imp 191 107
imp 438 557
all 558
all 559
+ 17 126
* 471 5
+ 561 562
+ 17 111
* 471 1
+ 564 565
= 563 566
imp 567 83
all 568
imp 569 83
imp 570 83
all 571
imp 572 83
+ 126 562
+ 111 565
= 574 575
imp 576 83
all 577
imp 578 83
imp 579 83
all 580
imp 581 83
imp 573 582
all 583
all 584
all 585
all 586
imp 582 573
all 588
all 589
all 590
all 591
imp 438 434
all 593
all 594
+ 111 17
+ 596 444
= 443 597
imp 598 83
all 599
imp 600 83
imp 601 83
all 602
imp 603 83
imp 604 415
imp 415 604
imp 606 83
imp 605 607
imp 608 83
all 609
all 610
all 611
+ 564 1
= 613 5
imp 614 83
all 615
imp 616 83
imp 185 617
imp 452 618
all 619
all 620
all 621
+ 5 111
= 168 623
imp 624 83
all 625
imp 626 83
imp 627 107
imp 452 628
all 629
all 630
all 631
= 168 111
imp 633 83
all 634
imp 635 83
imp 249 103
imp 636 637
imp 452 638
all 639
all 640
all 641
+ 111 562
+ 17 565
= 643 644
imp 645 83
all 646
imp 647 83
imp 648 83
all 649
imp 650 83
= 574 644
imp 652 83
all 653
imp 654 83
imp 655 83
all 656
imp 657 83
imp 651 658
imp 582 659
all 660
all 661
all 662
all 663
+ 17 309
= 426 665
imp 666 83
all 667
imp 668 83
imp 669 83
all 670
imp 671 83
all 672
all 673
* 0 5
+ 111 675
+ 17 48
= 676 677
imp 678 83
all 679
imp 680 83
imp 681 83
all 682
imp 683 83
imp 684 103
imp 103 684
imp 686 83
imp 685 687
imp 688 83
all 689
all 690
= 126 0
= 5 111
imp 692 693
= 215 471
imp 695 83
all 696
imp 697 83
= 168 471
imp 699 83
all 700
imp 701 83
+ 565 17
= 703 126
imp 704 83
all 705
imp 706 83
imp 707 83
imp 702 708
imp 709 83
imp 698 710
imp 711 83
imp 694 712
imp 713 83
imp 692 327
+ 565 5
= 716 111
imp 717 83
all 718
imp 719 83
imp 720 83
imp 506 721
imp 722 83
imp 698 723
imp 724 83
imp 715 725
imp 726 83
v n6
* 728 5
+ 471 729
* 728 1
+ 126 731
= 730 732
imp 733 83
all 734
imp 735 83
imp 736 83
all 737
imp 738 83
imp 739 103
imp 103 739
imp 741 83
imp 740 742
imp 743 83
imp 727 744
imp 714 745
all 746
all 747
all 748
all 749
all 750
imp 264 693
+ 309 17
= 753 126
imp 754 83
all 755
imp 756 83
imp 757 83
imp 636 758
imp 759 83
imp 270 760
imp 761 83
imp 752 762
imp 763 83
imp 321 103
imp 764 765
all 766
all 767
all 768
all 769
= 333 0
imp 771 83
all 772
imp 773 83
imp 774 83
imp 332 775
imp 776 83
imp 297 777
imp 778 83
imp 293 779
imp 780 83
imp 781 190
all 782
all 783
= 70 111
imp 785 83
all 786
imp 787 83
imp 190 788
imp 788 190
imp 790 83
imp 789 791
imp 792 83
imp 344 793
all 794
all 795
all 796
+ 126 69
+ 111 70
= 798 799
imp 800 83
all 801
imp 802 83
imp 803 83
all 804
imp 805 83
imp 265 307
= 333 126
imp 808 83
all 809
imp 810 83
imp 811 83
imp 332 812
imp 813 83
imp 297 814
imp 815 83
imp 807 816
imp 817 83
imp 818 327
all 819
imp 185 820
imp 806 821
all 822
all 823
all 824
imp 377 190
all 826
imp 387 827
imp 827 387
imp 829 83
imp 828 830
imp 831 83
all 832
imp 387 83
imp 377 378
all 835
imp 834 836
imp 836 834
imp 838 83
imp 837 839
imp 840 83
all 841
* 353 5
+ 843 51
= 365 844
imp 845 83
all 846
all 847
imp 847 83
imp 849 83
all 850
= 844 383
imp 852 83
all 853
imp 854 83
imp 855 83
all 856
+ 365 51
= 5 858
imp 859 83
all 860
imp 861 83
imp 862 834
imp 834 862
hyp
imp 354 190
+ 843 1
= 867 17
imp 868 83
imp 364 869
imp 870 83
imp 871 83
all 872
imp 873 83
imp 360 874
imp 875 83
imp 866 876
imp 877 83
imp 878 83
all 879
spec 305 1 865
spec 304 353 881
= 17 858
imp 883 83
all 884
imp 885 83
imp 354 327
= 366 111
imp 888 83
all 889
imp 890 83
imp 891 83
imp 364 892
imp 893 83
imp 360 894
imp 895 83
imp 887 896
imp 897 83
imp 898 83
all 899
imp 818 83
all 901
imp 902 83
spec 348 5 865
spec 903 353 904
= 111 858
imp 906 83
all 907
imp 908 83
= 17 844
spec 907 5 865
* 353 17
+ 912 51
= 1 913
= 913 1
imp 354 265
+ 912 1
= 917 111
imp 918 83
imp 364 919
imp 920 83
imp 921 83
all 922
imp 923 83
imp 360 924
imp 925 83
imp 916 926
imp 927 83
imp 354 264
* 353 111
+ 930 1
= 931 126
imp 932 83
imp 364 933
imp 934 83
imp 935 83
all 936
imp 937 83
imp 360 938
imp 939 83
imp 929 940
imp 941 83
imp 354 307
= 366 126
imp 944 83
all 945
imp 946 83
imp 947 83
imp 364 948
imp 949 83
imp 360 950
imp 951 83
imp 943 952
imp 953 83
imp 954 918
imp 942 955
= 917 471
imp 957 83
imp 364 958
imp 959 83
imp 960 83
all 961
imp 962 83
imp 360 963
imp 964 83
imp 916 965
imp 966 83
= 1 126
imp 354 968
= 366 471
imp 970 83
all 971
imp 972 83
imp 973 83
imp 364 974
imp 975 83
imp 360 976
imp 977 83
imp 969 978
imp 979 83
= 867 126
imp 980 981
imp 967 982
all 983
= 276 728
imp 985 83
imp 274 986
imp 987 83
imp 988 83
all 989
imp 990 83
imp 270 991
imp 992 83
imp 266 993
imp 994 83
= 1 471
imp 264 996
= 310 728
imp 998 83
all 999
imp 1000 83
imp 1001 83
imp 249 1002
imp 1003 83
imp 270 1004
imp 1005 83
imp 997 1006
imp 1007 83
= 250 471
imp 1008 1009
imp 995 1010
all 1011
all 1012
spec 536 17 865
spec 1013 353 1014
spec 984 5 1015
spec 956 1 1016
mp 928 1017 865
mp 898 1018 865
= 913 917
imp 954 378
= 111 383
imp 1022 83
all 1023
imp 1024 83
imp 1025 83
all 1021
imp 1026 1027
imp 1027 1026
imp 1029 83
imp 1028 1030
spec 841 17 865
mp 1028 865 865
intro 1033
intro 1034
mp 1031 1032 1035
intro 1036
dne 1037
mp 1026 1038 865
spec 1021 1 1039
mp 898 1040 865
refl 1
law 1042
subst 355 1 51 1041 1043
refl 844
law 1045
subst 1020 51 1 1044 1046
subst 915 867 17 1019 1047
subst 914 844 17 1048 1046
mp 910 911 1049
intro 1050
mp 909 865 1051
intro 1052
gen 1053
mp 900 905 1054
intro 1055
dne 1056
mp 886 865 1057
intro 1058
gen 1059
mp 880 882 1060
intro 1061
dne 1062
intro 1063
mp 864 865 1064
= 17 383
imp 1066 83
all 1067
imp 1068 83
imp 1069 83
refl 5
law 1071
subst 327 5 858 865 1072
spec 856 1 865
subst 834 858 5 1073 1074
mp 1070 865 1075
intro 1076
gen 1077
mp 861 865 1078
intro 1079
dne 1080
intro 1081
mp 863 1065 1082
intro 1083
gen 1084
intro 1085
spec 850 1 865
imp 855 849
imp 849 855
imp 1089 83
imp 1088 1090
spec 396 858 865
mp 1088 865 865
intro 1093
intro 1094
mp 1091 1092 1095
intro 1096
dne 1097
mp 855 1098 865
mp 849 1087 1099
intro 1100
gen 1101
mp 857 1086 1102
intro 1103
= 365 913
imp 1105 83
spec 847 5 865
spec 1106 1 1107
mp 845 1108 865
mp 83 865 1109
intro 1110
gen 1111
mp 847 865 1112
intro 1113
dne 1114
intro 1115
gen 1116
mp 851 1104 1117
intro 1118
imp 203 83
s 913
+ 1121 1
= 1122 913
imp 1123 83
all 1124
imp 1125 83
spec 180 844 865
+ 913 1
= 1128 913
imp 1129 83
all 1130
imp 1131 83
+ 930 51
s 1133
+ 1134 1
= 1135 1133
imp 1136 83
all 1137
imp 1138 83
+ 1133 1
= 1140 5
imp 1141 83
all 1142
imp 1143 83
= 1135 5
imp 1145 83
all 1146
imp 1147 83
imp 1144 1148
imp 1139 1149
* 353 126
+ 1151 51
s 1152
+ 1153 1
= 1154 17
imp 1155 83
all 1156
imp 1157 83
= 1154 5
imp 1159 83
all 1160
imp 1161 83
imp 107 1162
imp 1158 1163
all 1164
s 844
spec 124 1166 865
spec 1165 844 1167
spec 1150 844 1168
* 353 167
+ 1170 1
= 1171 913
imp 1172 83
all 1173
imp 1174 83
= 1122 1170
imp 1176 83
all 1177
imp 1178 83
* 353 227
= 1135 1180
imp 1181 83
all 1182
imp 1183 83
+ 1180 1
= 1185 5
imp 1186 83
all 1187
imp 1188 83
imp 1189 1148
imp 1184 1190
* 353 6
spec 1165 1192 1167
spec 1191 844 1193
= 1166 1192
= 1121 1
imp 1196 1148
spec 109 1166 865
spec 1197 1192 1198
+ 5 5
+ 51 1200
+ 51 1201
= 1 1170
= 1170 1
+ 51 51
+ 51 5
* 1205 1206
+ 51 17
* 1205 1208
= 1209 1
+ 1206 1206
+ 1208 1208
= 1212 1
+ 5 1206
+ 51 1214
+ 17 1208
+ 51 1216
= 1217 215
+ 17 215
+ 51 25
= 1219 1220
+ 111 8
+ 5 112
= 1222 1223
all 1224
spec 34 5 865
spec 1225 51 1226
spec 1221 5 1227
refl 1215
law 1229
subst 1218 1214 1201 1228 1230
+ 1208 1
= 1232 1220
+ 1206 1
+ 51 8
= 1234 1235
all 1236
spec 23 51 865
spec 1237 5 1238
spec 1233 1206 1239
subst 1213 1215 1202 1231 1240
* 51 1206
+ 1242 1242
* 51 1208
+ 1244 1244
= 1245 1
+ 1206 1242
+ 1208 1244
= 1248 1232
= 1244 1
* 51 51
* 51 5
+ 1251 1252
* 51 17
+ 1251 1254
= 1255 1
+ 51 1252
+ 51 1254
= 1258 215
spec 56 5 865
refl 1257
law 1261
subst 1259 1252 5 1260 1262
+ 1 1254
= 1255 1264
spec 56 51 865
refl 1253
law 1267
subst 1265 1251 51 1266 1268
subst 1256 1257 1206 1263 1269
* 51 215
+ 1251 55
= 1271 1272
* 51 8
+ 1252 55
= 1274 1275
all 1276
spec 74 51 865
spec 1277 51 1278
spec 1273 5 1279
subst 1250 1253 1206 1270 1280
refl 1247
law 1282
subst 1249 1242 1206 1281 1283
+ 1 1244
= 1245 1285
refl 1243
law 1287
subst 1286 1242 1206 1281 1288
subst 1246 1247 1211 1284 1289
* 1205 1
+ 55 55
= 1291 1292
* 1206 1
+ 55 59
= 1294 1295
all 1296
spec 80 51 865
spec 1297 51 1298
spec 1293 1206 1299
subst 1210 1243 1211 1290 1300
subst 1210 1211 1202 1241 1301
* 1205 6
* 1205 167
= 1304 1291
= 167 1
+ 5 51
= 25 42
spec 15 5 865
spec 1308 51 1309
+ 17 51
= 1 1311
= 1311 1
+ 5 0
s 1314
+ 17 0
s 1316
= 1317 192
add0 5
law 1319
refl 1315
law 1321
subst 1318 1314 5 1320 1322
addS 5 0
law 1324
subst 1313 1315 6 1323 1325
refl 1307
law 1327
subst 1312 1307 6 1326 1328
subst 1306 1307 1206 1310 1329
refl 1303
law 1331
subst 1305 6 1206 1330 1332
* 1 167
= 1170 1334
= 1 1205
= 1205 1
+ 51 0
s 1338
= 1339 192
add0 51
law 1341
refl 1339
law 1343
subst 1340 1338 51 1342 1344
addS 51 0
law 1346
subst 1337 1339 353 1345 1347
refl 1205
law 1349
subst 1336 1205 353 1348 1350
refl 1192
law 1352
subst 1335 353 1205 1351 1353
subst 1204 1303 1207 1333 1354
subst 1204 1207 1202 1302 1355
subst 1203 1192 1202 1356 1353
+ 1201 51
+ 17 17
+ 51 1359
+ 1360 51
= 1361 1
+ 1200 51
+ 51 1363
+ 1359 51
+ 51 1365
= 1366 215
= 1365 1
+ 5 1307
+ 17 1311
= 1370 25
refl 1369
law 1372
subst 1371 1307 1206 1310 1373
+ 1359 1
+ 17 25
= 1375 1376
= 158 1222
all 1378
spec 23 5 865
spec 1379 5 1380
spec 1377 51 1381
subst 1368 1369 1214 1374 1382
subst 1368 1214 1201 1228 1383
refl 1364
law 1385
subst 1367 1363 1201 1384 1386
+ 1360 1
+ 51 1375
= 1388 1389
spec 1237 1200 1238
spec 1390 51 1391
subst 1362 1364 1202 1387 1392
s 1201
= 1 1361
+ 1201 0
s 1396
+ 1360 0
s 1398
= 1399 192
add0 1201
law 1401
refl 1397
law 1403
subst 1400 1396 1201 1402 1404
addS 1201 0
law 1406
subst 1362 1397 1394 1405 1407
refl 1358
law 1409
subst 1395 1358 1394 1408 1410
= 1121 192
+ 1 51
= 913 1413
= 912 1
* 1205 5
* 1205 17
= 1417 1
+ 1252 1252
+ 1254 1254
= 1420 1
+ 5 1252
+ 17 1254
= 1423 25
refl 1422
law 1425
subst 1424 1252 5 1260 1426
= 1420 1264
refl 1419
law 1429
subst 1428 1252 5 1260 1430
subst 1421 1422 1200 1427 1431
spec 1293 5 1299
subst 1418 1419 1200 1432 1433
* 1 17
= 912 1435
refl 843
law 1437
subst 1436 353 1205 1351 1438
subst 1415 1416 1200 1434 1439
subst 1414 843 1200 1440 1046
subst 915 1363 1201 1384 1441
refl 1166
law 1443
subst 1412 844 1201 1442 1444
subst 1196 1394 1358 1411 1445
subst 1196 1358 1202 1393 1446
subst 1196 1202 1192 1357 1447
mp 1195 1199 1448
mp 1179 1194 1449
= 867 913
imp 1451 83
all 1452
imp 1453 83
= 1171 843
imp 1455 83
all 1456
imp 1457 83
= 1185 912
imp 1459 83
all 1460
imp 1461 83
= 917 5
imp 1463 83
all 1464
imp 1465 83
imp 1466 1189
imp 1462 1467
* 353 469
+ 1469 1
= 1470 17
imp 1471 83
all 1472
imp 1473 83
= 1470 5
imp 1475 83
all 1476
imp 1477 83
imp 107 1478
imp 1474 1479
all 1480
spec 124 1192 865
spec 1481 365 1482
spec 1468 844 1483
+ 353 1
= 1485 353
imp 1486 83
all 1487
imp 1488 83
= 492 5
imp 1490 83
all 1491
imp 1492 83
= 1185 843
imp 1494 83
all 1495
imp 1496 83
imp 1493 1497
imp 1489 1498
= 917 843
imp 1500 83
all 1501
imp 1502 83
imp 107 1503
imp 1489 1504
all 1505
= 1485 111
imp 1507 83
all 1508
imp 1509 83
= 917 147
imp 1511 83
all 1512
imp 1513 83
imp 107 1514
imp 1510 1515
all 1516
all 1517
spec 156 353 865
spec 1518 353 1519
spec 1506 6 1520
spec 1499 1 1521
spec 91 353 865
mp 1489 1522 1523
spec 467 1 865
spec 466 5 1525
mp 1120 1526 865
mp 185 1524 1527
mp 1458 1484 1528
= 843 1
imp 1530 1466
spec 109 365 865
spec 1531 844 1532
mp 845 1533 865
mp 1454 1529 1534
mp 1175 1450 1535
mp 1126 1169 1536
spec 91 844 865
mp 1132 1537 1538
mp 1126 1127 1539
mp 83 865 1540
intro 1541
s 912
+ 1543 1
= 1544 912
imp 1545 83
all 1546
imp 1547 83
spec 180 843 865
= 917 912
imp 1550 83
all 1551
imp 1552 83
s 930
+ 1554 1
= 1555 930
imp 1556 83
all 1557
imp 1558 83
= 931 5
imp 1560 83
all 1561
imp 1562 83
= 1555 5
imp 1564 83
all 1565
imp 1566 83
imp 1563 1567
imp 1559 1568
s 1151
+ 1570 1
= 1571 17
imp 1572 83
all 1573
imp 1574 83
= 1571 5
imp 1576 83
all 1577
imp 1578 83
imp 107 1579
imp 1575 1580
all 1581
s 843
spec 124 1583 865
spec 1582 843 1584
spec 1569 843 1585
= 867 912
imp 1587 83
all 1588
imp 1589 83
= 1544 843
imp 1591 83
all 1592
imp 1593 83
= 1555 912
imp 1595 83
all 1596
imp 1597 83
imp 1466 1567
imp 1598 1599
spec 1582 365 1584
spec 1600 843 1601
= 1583 365
= 1543 1
imp 1604 1567
spec 109 1583 865
spec 1605 365 1606
= 1 843
refl 365
law 1609
subst 1608 365 844 865 1610
subst 914 844 1201 1442 1046
s 1200
= 1 1365
+ 1200 0
s 1615
+ 1359 0
s 1617
= 1618 192
add0 1200
law 1620
refl 1616
law 1622
subst 1619 1615 1200 1621 1623
addS 1200 0
law 1625
subst 1368 1616 1613 1624 1626
refl 1363
law 1628
subst 1614 1363 1613 1627 1629
= 1543 192
refl 1583
law 1632
subst 1631 843 1200 1440 1633
subst 1604 1613 1363 1630 1634
subst 1604 1363 1201 1384 1635
subst 1604 1201 844 1612 1636
subst 1604 844 365 1611 1637
mp 1603 1607 1638
mp 1594 1602 1639
spec 1506 1 1520
spec 1505 5 1641
mp 1489 1642 1523
mp 203 1643 865
mp 1590 1640 1644
mp 1548 1586 1645
spec 91 843 865
mp 1553 1646 1647
mp 1548 1549 1648
mp 83 865 1649
intro 1650
mp 1120 1542 1651
intro 1652
dne 1653
intro 1654
gen 1655
gen 1656
mp 848 1119 1657
intro 1658
imp 898 379
spec 381 5 865
spec 1660 1 1661
mp 377 1662 865
= 365 17
imp 1664 83
all 1665
imp 1666 83
imp 1069 1667
imp 1667 1069
imp 1669 83
imp 1668 1670
spec 396 5 865
mp 1669 865 865
intro 1673
intro 1674
mp 1671 1672 1675
intro 1676
dne 1677
imp 190 1667
imp 1667 190
imp 1680 83
imp 1679 1681
= 365 111
imp 1683 83
all 1684
imp 1685 83
imp 190 1686
imp 1686 190
imp 1688 83
imp 1687 1689
imp 1690 83
imp 898 1691
= 70 126
imp 1693 83
all 1694
imp 1695 83
imp 190 1696
imp 1696 190
imp 1698 83
imp 1697 1699
imp 1700 83
imp 818 1701
all 1702
spec 796 5 865
spec 1703 353 1704
spec 1692 1 1705
mp 377 1706 865
mp 1679 865 865
intro 1708
intro 1709
mp 1682 1707 1710
intro 1711
dne 1712
mp 190 1713 865
mp 1667 1678 1714
mp 1069 865 1715
intro 1716
mp 191 1663 1717
intro 1718
gen 1719
intro 1720
mp 837 865 1721
imp 377 83
all 1723
spec 348 1 865
spec 347 353 1725
= 0 51
= 215 51
imp 1728 83
all 1729
imp 1730 83
= 0 1
imp 1732 83
imp 219 1733
spec 188 0 865
spec 1734 51 1735
spec 225 0 865
mp 1731 1736 1737
imp 898 378
spec 1739 1 865
mp 377 1740 865
imp 898 190
all 1742
imp 1069 1743
imp 1743 1069
imp 1745 83
imp 1744 1746
spec 832 5 865
mp 1744 865 865
intro 1749
intro 1750
mp 1747 1748 1751
intro 1752
dne 1753
mp 1069 1754 865
spec 1742 1 1755
mp 377 1756 865
subst 355 1 0 1757 1043
subst 1732 1 51 1741 1758
mp 1727 1738 1759
mp 83 865 1760
intro 1761
gen 1762
mp 1724 1726 1763
intro 1764
dne 1765
intro 1766
intro 1767
mp 838 1722 1768
intro 1769
gen 1770
mp 842 1659 1771
intro 1772
+ 17 843
+ 0 365
= 1774 1775
imp 1776 83
all 1777
imp 1778 83
imp 1779 83
all 1780
imp 1781 83
+ 111 69
+ 0 70
= 1783 1784
imp 1785 83
all 1786
imp 1787 83
imp 1788 83
all 1789
imp 1790 83
imp 344 190
all 1792
imp 219 1793
imp 1791 1794
spec 824 1 865
spec 823 0 1796
spec 1795 353 1797
imp 391 1782
spec 594 353 865
spec 1799 1 1800
spec 396 1 865
mp 392 865 865
intro 1803
intro 1804
mp 395 1802 1805
intro 1806
dne 1807
mp 387 1808 865
mp 391 1801 1809
mp 1782 1798 1810
= 1205 353
spec 358 51 865
= 1 353
refl 353
law 1815
subst 1814 353 1205 1351 1816
mp 1812 1813 1817
intro 1818
mp 360 1811 1819
intro 1820
mp 828 865 1821
mp 393 865 865
intro 1823
intro 1824
mp 395 1802 1825
intro 1826
dne 1827
imp 1782 391
spec 440 353 865
spec 1829 1 1830
+ 111 843
= 1832 1775
imp 1833 83
all 1834
imp 1835 83
imp 1836 83
all 1837
imp 1838 83
+ 126 843
+ 17 365
= 1840 1841
imp 1842 83
all 1843
imp 1844 83
imp 1845 83
all 1846
imp 1847 83
spec 1742 1 865
mp 377 1849 865
+ 111 365
= 1774 1851
imp 1852 83
all 1853
imp 1854 83
imp 1855 83
all 1856
imp 1857 83
= 1832 1841
imp 1859 83
all 1860
imp 1861 83
imp 1862 83
all 1863
imp 1864 83
imp 1865 1858
all 1866
spec 464 353 865
spec 1867 1 1868
spec 1866 5 1869
+ 126 365
= 1774 1871
imp 1872 83
all 1873
imp 1874 83
imp 1875 83
all 1876
imp 1877 83
imp 898 1878
+ 471 309
= 426 1880
imp 1881 83
all 1882
imp 1883 83
imp 1884 83
all 1885
imp 1886 83
imp 818 1887
all 1888
spec 548 5 865
spec 1889 353 1890
spec 1879 1 1891
mp 377 1892 865
mp 1858 1870 1893
subst 1848 1 0 1850 1894
mp 1839 865 1895
intro 1896
gen 1897
mp 1724 1726 1898
intro 1899
dne 1900
mp 1782 1831 1901
mp 391 1828 1902
intro 1903
mp 829 1822 1904
intro 1905
gen 1906
mp 833 1773 1907
intro 1908
= 492 17
imp 1910 83
all 1911
imp 1912 83
= 168 126
imp 1914 83
all 1915
imp 1916 83
imp 274 103
imp 1917 1918
imp 651 1919
all 1920
spec 641 5 865
spec 1921 1 1922
spec 639 17 1923
+ 471 147
= 1925 538
imp 1926 83
all 1927
imp 1928 83
imp 1929 83
all 1930
imp 1931 83
+ 728 444
= 443 1933
imp 1934 83
all 1935
imp 1936 83
imp 1937 83
all 1938
imp 1939 83
+ 728 442
= 1941 445
imp 1942 83
all 1943
imp 1944 83
imp 1945 83
all 1946
imp 1947 83
imp 1948 452
imp 1940 1949
+ 126 729
+ 111 731
= 1951 1952
imp 1953 83
all 1954
imp 1955 83
imp 1956 83
all 1957
imp 1958 83
+ 111 729
+ 17 731
= 1960 1961
imp 1962 83
all 1963
imp 1964 83
imp 1965 83
all 1966
imp 1967 83
= 1951 1961
imp 1969 83
all 1970
imp 1971 83
imp 1972 83
all 1973
imp 1974 83
imp 1968 1975
imp 1959 1976
all 1977
all 1978
spec 663 5 865
spec 1979 1 1980
spec 661 111 1981
spec 1950 17 1982
imp 264 968
= 310 471
imp 1985 83
all 1986
imp 1987 83
imp 1988 83
imp 249 1989
imp 1990 83
imp 270 1991
imp 1992 83
imp 1984 1993
imp 1994 83
= 453 1933
imp 1996 83
all 1997
imp 1998 83
imp 1999 83
all 2000
imp 2001 83
imp 1995 2002
imp 265 996
= 333 728
imp 2005 83
all 2006
imp 2007 83
imp 2008 83
imp 332 2009
imp 2010 83
imp 297 2011
imp 2012 83
imp 2004 2013
imp 2014 83
v n7
+ 2016 309
= 426 2017
imp 2018 83
all 2019
imp 2020 83
imp 2021 83
all 2022
imp 2023 83
imp 2015 2024
all 2025
spec 548 111 865
spec 2026 5 2027
spec 2003 1 2028
mp 818 2029 865
mp 1887 1983 2030
mp 1932 2031 865
mp 545 1924 2032
mp 815 865 865
intro 2034
intro 2035
mp 817 865 2036
intro 2037
dne 2038
= 215 227
imp 2040 83
all 2041
imp 2042 83
= 215 469
imp 2044 83
all 2045
imp 2046 83
= 470 5
imp 2048 83
all 2049
imp 2050 83
imp 2051 219
imp 2047 2052
imp 107 219
imp 297 2054
all 2055
spec 124 51 865
spec 2056 167 2057
spec 2053 5 2058
= 2 111
imp 2060 83
all 2061
imp 2062 83
imp 96 225
spec 174 0 865
spec 2064 17 2065
spec 96 17 865
mp 2063 2066 2067
mp 2043 2059 2068
mp 1913 2069 865
mp 297 2039 2070
mp 332 865 865
intro 2072
intro 2073
mp 813 2071 2074
intro 2075
dne 2076
mp 332 2033 2077
mp 1913 2078 865
intro 2079
gen 2080
intro 2081
intro 2082
gen 2083
gen 2084
gen 2085
mp 825 1909 2086
intro 2087
+ 126 147
= 2089 427
imp 2090 83
all 2091
imp 2092 83
imp 2093 83
all 2094
imp 2095 83
+ 0 444
= 453 2097
imp 2098 83
all 2099
imp 2100 83
imp 2101 83
all 2102
imp 2103 83
imp 2104 415
spec 440 5 865
spec 2105 17 2106
+ 471 442
= 2108 445
imp 2109 83
all 2110
imp 2111 83
imp 2112 83
all 2113
imp 2114 83
+ 17 562
= 2116 575
imp 2117 83
all 2118
imp 2119 83
imp 2120 83
all 2121
imp 2122 83
imp 651 2123
all 2124
spec 464 5 865
spec 2125 1 2126
spec 462 17 2127
+ 471 444
= 453 2129
imp 2130 83
all 2131
imp 2132 83
imp 2133 83
all 2134
imp 2135 83
imp 321 2136
imp 265 968
= 333 471
imp 2139 83
all 2140
imp 2141 83
imp 2142 83
imp 332 2143
imp 2144 83
imp 297 2145
imp 2146 83
imp 2138 2147
imp 2148 83
+ 728 309
= 426 2150
imp 2151 83
all 2152
imp 2153 83
imp 2154 83
all 2155
imp 2156 83
imp 2149 2157
all 2158
spec 548 17 865
spec 2159 5 2160
spec 2137 1 2161
mp 344 2162 865
mp 545 2128 2163
subst 2115 1 0 865 2164
mp 2096 2107 2165
intro 2166
mp 789 865 2167
imp 264 190
= 310 0
imp 2170 83
all 2171
imp 2172 83
imp 2173 83
imp 249 2174
imp 2175 83
imp 270 2176
imp 2177 83
imp 2169 2178
imp 2179 83
imp 2180 83
all 2181
imp 781 83
all 2183
imp 2184 83
spec 348 0 865
spec 2185 5 2186
= 111 0
imp 2188 190
= 215 126
imp 2190 83
all 2191
imp 2192 83
+ 444 5
= 2194 0
imp 2195 83
all 2196
imp 2197 83
imp 2198 83
imp 274 2199
imp 2200 83
imp 2193 2201
imp 2202 83
imp 2189 2203
imp 2204 83
imp 2205 190
spec 783 17 865
spec 2206 1 2207
mp 2180 2208 865
= 2108 2097
imp 2210 83
all 2211
imp 2212 83
imp 2213 83
all 2214
imp 2215 83
imp 2216 103
imp 103 2216
imp 2218 83
imp 2217 2219
= 17 126
imp 2188 2221
= 492 126
imp 2223 83
all 2224
imp 2225 83
+ 444 111
= 2227 471
imp 2228 83
all 2229
imp 2230 83
imp 2231 83
imp 2226 2232
imp 2233 83
imp 2193 2234
imp 2235 83
imp 2222 2236
imp 2237 83
+ 728 562
+ 0 565
= 2239 2240
imp 2241 83
all 2242
imp 2243 83
imp 2244 83
all 2245
imp 2246 83
imp 2247 513
imp 513 2247
imp 2249 83
imp 2248 2250
imp 2251 83
imp 2205 2252
imp 2238 2253
= 5 471
imp 692 2255
= 703 728
imp 2257 83
all 2258
imp 2259 83
imp 2260 83
imp 702 2261
imp 2262 83
imp 698 2263
imp 2264 83
imp 2256 2265
imp 2266 83
imp 692 190
= 716 0
imp 2269 83
all 2270
imp 2271 83
imp 2272 83
imp 506 2273
imp 2274 83
imp 698 2275
imp 2276 83
imp 2268 2277
imp 2278 83
+ 2016 729
+ 0 731
= 2280 2281
imp 2282 83
all 2283
imp 2284 83
imp 2285 83
all 2286
imp 2287 83
imp 2288 103
imp 103 2288
imp 2290 83
imp 2289 2291
imp 2292 83
imp 2279 2293
imp 2267 2294
all 2295
= 471 0
= 5 728
imp 2297 2298
= 215 728
imp 2300 83
all 2301
imp 2302 83
= 168 728
imp 2304 83
all 2305
imp 2306 83
+ 731 17
= 2308 2016
imp 2309 83
all 2310
imp 2311 83
imp 2312 83
imp 2307 2313
imp 2314 83
imp 2303 2315
imp 2316 83
imp 2299 2317
imp 2318 83
imp 2297 327
= 7 728
imp 2321 83
all 2322
imp 2323 83
+ 731 5
= 2325 111
imp 2326 83
all 2327
imp 2328 83
imp 2329 83
imp 2324 2330
imp 2331 83
imp 2303 2332
imp 2333 83
imp 2320 2334
imp 2335 83
v n8
* 2016 5
+ 2337 2338
* 2016 1
+ 126 2340
= 2339 2341
imp 2342 83
all 2343
imp 2344 83
imp 2345 83
all 2346
imp 2347 83
imp 2348 103
imp 103 2348
imp 2350 83
imp 2349 2351
imp 2352 83
imp 2336 2353
imp 2319 2354
all 2355
all 2356
= 728 0
imp 2358 693
= 215 2016
imp 2360 83
all 2361
imp 2362 83
= 168 2016
imp 2364 83
all 2365
imp 2366 83
+ 2340 17
= 2368 126
imp 2369 83
all 2370
imp 2371 83
imp 2372 83
imp 2367 2373
imp 2374 83
imp 2363 2375
imp 2376 83
imp 2359 2377
imp 2378 83
imp 2358 327
= 7 2016
imp 2381 83
all 2382
imp 2383 83
+ 2340 5
= 2385 111
imp 2386 83
all 2387
imp 2388 83
imp 2389 83
imp 2384 2390
imp 2391 83
imp 2363 2392
imp 2393 83
imp 2380 2394
imp 2395 83
* 2337 5
+ 471 2397
* 2337 1
+ 126 2399
= 2398 2400
imp 2401 83
all 2402
imp 2403 83
imp 2404 83
all 2405
imp 2406 83
imp 2407 103
imp 103 2407
imp 2409 83
imp 2408 2410
imp 2411 83
imp 2396 2412
imp 2379 2413
all 2414
all 2415
all 2416
spec 750 17 865
spec 2417 111 2418
spec 2357 0 2419
spec 2296 5 2420
spec 2254 1 2421
mp 764 2422 865
mp 2180 2423 865
mp 2217 865 865
intro 2425
intro 2426
mp 2220 2424 2427
intro 2428
dne 2429
= 309 126
imp 2431 83
all 2432
imp 2433 83
= 444 5
imp 2435 83
all 2436
imp 2437 83
= 2116 2240
imp 2439 83
all 2440
imp 2441 83
imp 2442 83
all 2443
imp 2444 83
imp 2438 2445
spec 594 17 865
spec 2446 111 2447
mp 2434 2448 865
mp 2216 2430 2449
subst 513 1 0 2209 2450
mp 265 865 2451
intro 2452
gen 2453
mp 2182 2187 2454
intro 2455
dne 2456
intro 2457
mp 790 2168 2458
intro 2459
intro 2460
gen 2461
gen 2462
gen 2463
mp 797 2088 2464
intro 2465
= 0 0
imp 265 2467
+ 70 0
= 2469 0
imp 2470 83
all 2471
imp 2472 83
imp 2473 83
imp 297 2474
imp 2475 83
imp 297 2476
imp 2477 83
imp 2468 2478
imp 2479 83
= 753 0
imp 2481 83
all 2482
imp 2483 83
imp 2484 83
imp 636 2485
imp 2486 83
imp 270 2487
imp 2488 83
imp 266 2489
imp 2490 83
imp 2180 103
imp 2491 2492
imp 2188 265
+ 444 17
= 2495 0
imp 2496 83
all 2497
imp 2498 83
imp 2499 83
imp 1917 2500
imp 2501 83
imp 2193 2502
imp 2503 83
imp 2494 2504
imp 2505 83
imp 2205 103
imp 2506 2507
all 2508
all 2493
all 2510
spec 769 0 865
spec 2511 5 2512
spec 2509 1 2513
spec 2493 0 2514
mp 781 2515 865
refl 0
law 2517
intro 2518
mp 2468 865 2519
mp 297 865 865
* 5 0
+ 2522 0
= 2523 0
spec 2471 0 865
* 17 0
+ 2526 0
= 2527 1
+ 0 0
add0 0
law 2530
+ 1 0
= 2527 2532
mul0 5
law 2534
refl 2523
law 2536
subst 2533 2522 0 2535 2537
subst 2528 2529 0 2531 2538
mp 2524 2525 2539
intro 2540
mp 2473 2521 2541
intro 2542
intro 2543
mp 2477 2520 2544
intro 2545
mp 2480 2516 2546
intro 2547
gen 2548
gen 2549
mp 784 2466 2550
intro 2551
imp 264 83
imp 2226 755
imp 2554 83
= 2495 471
imp 2556 83
all 2557
imp 2558 83
imp 2559 83
imp 1917 2560
imp 2561 83
= 111 17
imp 496 2557
imp 2564 83
imp 2563 83
imp 103 2566
= 470 471
imp 2568 83
all 2569
imp 2570 83
+ 442 111
= 2572 471
imp 2573 83
imp 2571 2574
imp 2575 83
+ 472 1
= 2577 728
imp 2578 83
all 2579
imp 2580 83
* 471 17
+ 2582 126
= 2583 728
imp 2584 83
imp 2581 2585
imp 2586 83
+ 562 1
= 2588 728
imp 2589 83
imp 2324 2590
imp 2591 83
= 126 1
imp 2593 83
imp 37 2594
imp 2595 83
imp 2592 2596
imp 2587 2597
s 728
+ 2599 1
= 2600 2016
imp 2601 83
all 2602
imp 2603 83
* 728 111
+ 2605 471
= 2606 2016
imp 2607 83
imp 2604 2608
imp 2609 83
+ 729 1
= 2611 2016
imp 2612 83
imp 2384 2613
imp 2614 83
= 471 1
imp 2616 83
imp 512 2617
imp 2618 83
imp 2615 2619
imp 2610 2620
all 2621
= 492 2337
imp 2623 83
all 2624
imp 2625 83
* 2016 126
+ 2627 17
= 2628 2337
imp 2629 83
imp 2626 2630
imp 2631 83
= 7 2337
imp 2633 83
all 2634
imp 2635 83
+ 2338 1
= 2637 2337
imp 2638 83
imp 2636 2639
imp 2640 83
= 126 5
imp 2642 514
imp 2643 83
imp 2641 2644
imp 2632 2645
all 2646
all 2647
v n9
= 492 2649
imp 2650 83
all 2651
imp 2652 83
* 2337 111
+ 2654 17
= 2655 2649
imp 2656 83
imp 2653 2657
imp 2658 83
= 7 2649
imp 2660 83
all 2661
imp 2662 83
+ 2397 1
= 2664 2649
imp 2665 83
imp 2663 2666
imp 2667 83
imp 2668 516
imp 2659 2669
all 2670
all 2671
all 2672
v n10
= 498 2674
imp 2675 83
imp 496 2676
imp 2677 83
= 507 2674
imp 2679 83
imp 506 2680
imp 2681 83
imp 2682 516
imp 2678 2683
all 2684
all 2685
all 2686
all 2687
spec 523 471 865
spec 2688 126 2689
spec 2673 5 2690
spec 2648 111 2691
spec 2622 1 2692
spec 2598 17 2693
mp 2576 2694 865
mp 2565 2695 865
mp 2563 865 865
intro 2697
intro 2698
mp 2567 2696 2699
intro 2700
dne 2701
intro 2702
mp 496 865 865
mp 2556 2704 865
intro 2705
mp 2565 2703 2706
mp 2563 865 2707
intro 2708
gen 2709
mp 2558 865 2710
intro 2711
dne 2712
intro 2713
mp 2559 865 865
intro 2715
intro 2716
mp 2561 865 2717
intro 2718
dne 2719
mp 2559 2714 2720
intro 2721
mp 1917 865 865
intro 2723
intro 2724
mp 2561 865 2725
intro 2726
dne 2727
mp 1917 2722 2728
intro 2729
= 5 126
imp 2188 2731
imp 2193 2562
imp 2733 83
imp 2732 2734
mp 2733 865 865
intro 2736
intro 2737
mp 2735 865 2738
intro 2739
dne 2740
= 0 111
imp 2742 83
= 2 126
imp 2744 83
all 2745
imp 2746 83
imp 1733 219
imp 96 2748
spec 209 0 865
spec 2749 111 2750
spec 96 111 865
mp 2747 2751 2752
subst 190 0 111 865 2518
mp 2188 865 2754
intro 2755
mp 2743 2753 2756
mp 2193 2741 2757
mp 2562 2730 2758
intro 2759
mp 2226 865 865
mp 754 2761 865
intro 2762
mp 2555 2760 2763
mp 37 865 2764
intro 2765
gen 2766
mp 756 865 2767
intro 2768
dne 2769
intro 2770
mp 757 865 865
intro 2772
intro 2773
mp 759 865 2774
intro 2775
dne 2776
mp 757 2771 2777
intro 2778
mp 636 865 865
intro 2780
intro 2781
mp 759 865 2782
intro 2783
dne 2784
mp 636 2779 2785
intro 2786
mp 761 865 865
intro 2788
intro 2789
mp 763 865 2790
intro 2791
dne 2792
= 0 17
imp 2794 83
spec 2749 17 2750
mp 2063 2796 2067
subst 190 0 17 865 2518
mp 264 865 2798
intro 2799
mp 2795 2797 2800
mp 270 2793 2801
mp 760 2787 2802
mp 103 865 2803
intro 2804
mp 308 865 865
intro 2806
intro 2807
mp 320 865 2808
intro 2809
dne 2810
mp 264 2811 865
subst 355 1 111 2812 1043
mp 752 865 865
intro 2814
intro 2815
mp 763 865 2816
intro 2817
dne 2818
mp 264 2819 865
subst 513 111 1 2813 2820
mp 103 865 2821
intro 2822
mp 2553 2805 2823
intro 2824
dne 2825
intro 2826
intro 2827
gen 2828
gen 2829
gen 2830
gen 2831
mp 770 2552 2832
intro 2833
imp 692 83
+ 126 2338
+ 17 2340
= 2836 2837
imp 2838 83
all 2839
imp 2840 83
imp 2841 83
all 2842
imp 2843 83
= 492 728
imp 2845 83
all 2846
imp 2847 83
imp 2324 513
imp 2848 2849
imp 2844 2850
+ 111 2397
+ 17 2399
= 2852 2853
imp 2854 83
all 2855
imp 2856 83
imp 2857 83
all 2858
imp 2859 83
imp 2384 103
imp 2367 2861
imp 2860 2862
all 2863
spec 641 126 865
spec 2864 5 2865
spec 2851 1 2866
= 730 1961
imp 2868 83
all 2869
imp 2870 83
imp 2871 83
all 2872
imp 2873 83
+ 471 731
= 1960 2875
imp 2876 83
all 2877
imp 2878 83
imp 2879 83
all 2880
imp 2881 83
+ 728 2340
= 2836 2883
imp 2884 83
all 2885
imp 2886 83
imp 2887 83
all 2888
imp 2889 83
+ 728 2338
= 2891 2837
imp 2892 83
all 2893
imp 2894 83
imp 2895 83
all 2896
imp 2897 83
imp 2898 2844
imp 2890 2899
+ 111 2399
= 2398 2901
imp 2902 83
all 2903
imp 2904 83
imp 2905 83
all 2906
imp 2907 83
= 2398 2853
imp 2909 83
all 2910
imp 2911 83
imp 2912 83
all 2913
imp 2914 83
imp 2860 2915
imp 2908 2916
all 2917
* 2649 5
+ 126 2919
* 2649 1
+ 111 2921
= 2920 2922
imp 2923 83
all 2924
imp 2925 83
imp 2926 83
all 2927
imp 2928 83
+ 111 2919
+ 17 2921
= 2930 2931
imp 2932 83
all 2933
imp 2934 83
imp 2935 83
all 2936
imp 2937 83
= 2920 2931
imp 2939 83
all 2940
imp 2941 83
imp 2942 83
all 2943
imp 2944 83
imp 2938 2945
imp 2929 2946
all 2947
all 2948
spec 663 126 865
spec 2949 5 2950
spec 2918 111 2951
spec 2900 1 2952
imp 2297 968
= 2325 471
imp 2955 83
all 2956
imp 2957 83
imp 2958 83
imp 2324 2959
imp 2960 83
imp 2303 2961
imp 2962 83
imp 2954 2963
imp 2964 83
+ 17 2338
= 2966 2883
imp 2967 83
all 2968
imp 2969 83
imp 2970 83
all 2971
imp 2972 83
imp 2965 2973
spec 2026 126 2027
spec 2974 5 2975
mp 714 2976 865
mp 2882 2953 2977
+ 471 2340
= 2891 2979
imp 2980 83
all 2981
imp 2982 83
imp 2983 83
all 2984
imp 2985 83
+ 471 2338
= 2987 2837
imp 2988 83
all 2989
imp 2990 83
imp 2991 83
all 2992
imp 2993 83
imp 2994 2898
imp 2986 2995
+ 2016 2397
= 2997 2901
imp 2998 83
all 2999
imp 3000 83
imp 3001 83
all 3002
imp 3003 83
= 2997 2853
imp 3005 83
all 3006
imp 3007 83
imp 3008 83
all 3009
imp 3010 83
imp 2860 3011
imp 3004 3012
all 3013
spec 2949 111 2950
spec 3014 17 3015
spec 2996 1 3016
mp 739 3017 865
+ 17 729
= 3019 732
imp 3020 83
all 3021
imp 3022 83
imp 3023 83
all 3024
imp 3025 83
+ 111 2338
= 3027 2837
imp 3028 83
all 3029
imp 3030 83
imp 3031 83
all 3032
imp 3033 83
+ 111 2340
= 2966 3035
imp 3036 83
all 3037
imp 3038 83
imp 3039 83
all 3040
imp 3041 83
imp 3034 3042
+ 17 2397
= 3044 2901
imp 3045 83
all 3046
imp 3047 83
imp 3048 83
all 3049
imp 3050 83
imp 2860 3051
all 3052
spec 464 126 865
spec 3053 1 3054
spec 3043 17 3055
imp 2297 307
= 2325 126
imp 3058 83
all 3059
imp 3060 83
imp 3061 83
imp 2324 3062
imp 3063 83
imp 2303 3064
imp 3065 83
imp 3057 3066
imp 3067 83
= 2966 2979
imp 3069 83
all 3070
imp 3071 83
imp 3072 83
all 3073
imp 3074 83
imp 3068 3075
spec 2159 126 2160
spec 3076 1 3077
mp 727 3078 865
mp 3026 3056 3079
mp 1975 3018 3080
mp 2874 2978 3081
mp 1968 2867 3082
mp 711 865 865
intro 3084
intro 3085
mp 713 865 3086
intro 3087
dne 3088
= 0 126
imp 3090 83
= 2 471
imp 3092 83
all 3093
imp 3094 83
spec 2749 126 2750
spec 96 126 865
mp 3095 3096 3097
subst 190 0 126 865 2518
mp 692 865 3099
intro 3100
mp 3091 3098 3101
mp 698 3089 3102
mp 702 865 865
intro 3104
intro 3105
mp 709 3103 3106
intro 3107
dne 3108
mp 702 3083 3109
mp 724 865 865
intro 3111
intro 3112
mp 726 865 3113
intro 3114
dne 3115
mp 698 3116 3102
mp 506 865 865
intro 3118
intro 3119
mp 722 3117 3120
intro 3121
dne 3122
mp 506 3110 3123
mp 103 865 3124
intro 3125
mp 715 865 865
intro 3127
intro 3128
mp 726 865 3129
intro 3130
dne 3131
mp 692 3132 865
subst 355 1 17 3133 1043
+ 471 675
+ 126 48
= 3135 3136
imp 3137 83
all 3138
imp 3139 83
imp 3140 83
all 3141
imp 3142 83
imp 3143 2563
imp 2563 3143
imp 3145 83
imp 3144 3146
+ 728 675
= 3148 677
imp 3149 83
all 3150
imp 3151 83
imp 3152 83
all 3153
imp 3154 83
imp 3155 2593
imp 2593 3155
imp 3157 83
imp 3156 3158
imp 3159 83
spec 690 111 865
spec 3160 17 3161
mp 3144 865 865
intro 3163
intro 3164
mp 3147 3162 3165
intro 3166
dne 3167
+ 728 69
+ 471 70
= 3169 3170
imp 3171 83
all 3172
imp 3173 83
imp 3174 83
all 3175
imp 3176 83
subst 3177 126 0 865 865
mp 3143 3168 3178
subst 2593 17 1 3134 3179
mp 694 865 865
intro 3181
intro 3182
mp 713 865 3183
intro 3184
dne 3185
mp 692 3186 865
subst 513 111 1 3180 3187
mp 103 865 3188
intro 3189
mp 2835 3126 3190
intro 3191
dne 3192
intro 3193
mp 740 865 3194
= 1960 732
imp 3196 83
all 3197
imp 3198 83
imp 3199 83
all 3200
imp 3201 83
= 730 1952
imp 3203 83
all 3204
imp 3205 83
imp 3206 83
all 3207
imp 3208 83
= 2891 2341
imp 3210 83
all 3211
imp 3212 83
imp 3213 83
all 3214
imp 3215 83
imp 2844 2898
imp 3216 3217
spec 3014 5 3015
spec 3218 17 3219
= 2966 2341
imp 3221 83
all 3222
imp 3223 83
imp 3224 83
all 3225
imp 3226 83
imp 2844 3227
spec 3053 5 3054
spec 3228 111 3229
mp 2882 3230 2977
mp 3209 3220 3231
subst 327 5 1 865 1072
subst 3075 1 5 3233 3079
mp 3202 3232 3234
intro 3235
mp 741 3195 3236
intro 3237
intro 3238
intro 3239
gen 3240
gen 3241
gen 3242
gen 3243
gen 3244
mp 751 2834 3245
intro 3246
* 0 17
+ 126 3248
= 3249 1
= 676 1
add0 17
law 3252
= 676 112
spec 49 1 865
refl 677
law 3256
subst 3254 48 0 3255 3257
subst 3251 1316 17 3253 3258
subst 3250 677 17 3259 865
= 1 3249
+ 111 0
add0 111
law 3263
= 3249 127
spec 49 5 865
refl 676
law 3267
subst 3265 675 0 3266 3268
subst 3250 3262 111 3264 3269
subst 3261 676 111 3270 3268
subst 2593 676 17 3260 3271
mp 2563 865 3272
intro 3273
gen 3274
mp 680 865 3275
intro 3276
dne 3277
mp 37 865 3278
intro 3279
gen 3280
mp 683 865 3281
intro 3282
dne 3283
intro 3284
mp 685 865 3285
+ 126 675
= 3287 677
imp 3288 83
all 3289
imp 3290 83
imp 3291 83
all 3292
imp 3293 83
+ 17 675
= 3295 677
imp 3296 83
all 3297
imp 3298 83
imp 3299 83
all 3300
imp 3301 83
spec 673 0 865
spec 3302 5 3303
subst 3294 5 1 865 3304
intro 3305
mp 686 3286 3306
intro 3307
gen 3308
gen 3309
mp 691 3247 3310
intro 3311
+ 5 2526
+ 5 70
= 3313 3314
imp 3315 83
all 3316
imp 3317 83
spec 670 0 865
+ 1 2522
= 3320 3320
spec 3316 0 865
refl 3320
law 3323
mp 3321 3322 3324
intro 3325
mp 3318 3319 3326
intro 3327
gen 3328
gen 3329
mp 674 3312 3330
intro 3331
= 2987 2341
imp 3333 83
all 3334
imp 3335 83
imp 3336 83
all 3337
+ 471 2399
= 2997 3339
imp 3340 83
all 3341
imp 3342 83
imp 3343 83
all 3344
imp 3345 83
+ 2337 2919
+ 728 2921
= 3347 3348
imp 3349 83
all 3350
imp 3351 83
imp 3352 83
all 3353
imp 3354 83
* 2337 132
+ 2016 3356
= 3357 3339
imp 3358 83
all 3359
imp 3360 83
spec 3353 134 865
* 2016 134
+ 728 3363
* 2016 25
+ 126 3365
= 3364 3366
spec 3359 25 865
= 3357 1
* 2016 111
+ 728 3370
+ 3371 2338
* 2337 126
+ 2016 3373
* 2337 17
+ 3374 3375
= 3376 1
* 2016 17
+ 471 3378
+ 3379 2338
+ 728 2654
+ 3381 3375
= 3382 1
+ 2987 3378
+ 728 3375
+ 3385 2654
= 3386 1
+ 2341 3378
+ 2398 2654
= 3389 1
* 1 2016
* 17 2016
+ 3392 126
+ 3391 3393
* 2337 134
+ 471 3395
= 1 3396
= 3396 1
+ 3391 3392
+ 126 3399
* 5 2337
* 111 2337
+ 3401 3402
+ 471 3403
= 3404 1
+ 126 3392
+ 3391 3406
+ 471 3402
+ 3401 3408
+ 3401 1
= 3409 3410
+ 471 1
+ 1 471
= 3412 3413
spec 15 126 865
spec 3414 3392 3415
refl 3407
law 3417
subst 3411 3406 3393 3416 3418
+ 471 3410
+ 3401 3412
= 3420 3421
+ 728 8
+ 728 1
+ 5 3424
= 3423 3425
all 3426
spec 34 126 865
spec 3427 3391 3428
spec 3422 3392 3429
subst 3405 3407 3394 3419 3430
= 3396 3412
= 3395 1
* 2016 42
* 2337 623
= 3435 1
+ 2340 3378
+ 2397 2654
= 3438 1
+ 3391 3378
+ 3401 2654
= 3441 3410
* 1 2337
= 2399 3443
spec 66 2016 865
spec 3444 17 3445
refl 3440
law 3447
subst 3442 3378 3392 3446 3448
+ 1 2654
= 3438 3450
spec 3444 1 3445
refl 3437
law 3453
subst 3451 2340 3391 3452 3454
subst 3439 3440 3399 3449 3455
* 2337 8
+ 2397 2399
= 3457 3458
* 2649 8
+ 2919 2921
= 3460 3461
all 3462
spec 74 2016 865
spec 3463 1 3464
spec 3459 17 3465
subst 3436 3437 3399 3456 3466
= 3395 2399
+ 1 111
= 112 3469
spec 15 17 865
spec 3470 1 3471
refl 3365
law 3473
subst 3468 25 42 3472 3474
subst 3433 3434 3399 3467 3475
refl 3366
law 3477
subst 3432 3365 3399 3476 3478
subst 3398 3400 3394 3431 3479
subst 3397 3366 3394 3480 3478
+ 3391 126
+ 3482 3392
+ 3401 471
+ 3484 3402
= 3485 1
+ 3484 1
= 3487 3421
* 17 2649
+ 3489 5
+ 3490 1
+ 3489 8
= 3491 3492
all 3493
spec 23 3391 865
spec 3494 126 3495
spec 3488 3392 3496
subst 3486 3407 3394 3419 3497
+ 3482 3378
+ 3484 2654
= 3500 3487
refl 3499
law 3502
subst 3501 3378 3392 3446 3503
= 3389 3450
= 2398 1
+ 126 3391
spec 3414 3391 3415
= 2398 3412
refl 2341
law 3510
subst 3509 2340 3391 3452 3511
subst 3506 3507 3482 3508 3512
refl 3388
law 3514
subst 3505 2341 3482 3513 3515
subst 3390 3499 3483 3504 3516
subst 3390 3483 3394 3498 3517
subst 3390 3394 3366 3481 3518
= 3386 3450
refl 3384
law 3521
subst 3520 2987 2341 865 3522
subst 3387 3388 3366 3519 3523
* 5 2016
+ 3392 471
+ 3525 3526
= 1 3386
+ 3525 471
+ 3529 3392
* 17 2337
+ 3531 728
+ 3532 3402
= 3533 1
+ 471 3392
+ 3525 3535
+ 728 3402
+ 3531 3537
+ 3531 1
= 3538 3539
+ 1 728
= 3424 3541
spec 15 471 865
spec 3542 3392 3543
refl 3536
law 3545
subst 3540 3535 3526 3544 3546
+ 3532 1
+ 3531 3424
= 3548 3549
* 111 2649
+ 3551 5
+ 3552 1
+ 3551 8
= 3553 3554
all 3555
spec 23 3525 865
spec 3556 471 3557
spec 3550 3392 3558
subst 3534 3536 3527 3547 3559
+ 3529 3378
+ 3532 2654
= 3562 3548
refl 3561
law 3564
subst 3563 3378 3392 3446 3565
= 3385 1
+ 471 3525
spec 3542 3525 3543
= 3385 3424
spec 3444 5 3445
refl 2987
law 3572
subst 3570 2338 3525 3571 3573
subst 3567 3568 3529 3569 3574
subst 3520 2987 3529 3575 3522
subst 3387 3561 3530 3566 3576
subst 3387 3530 3527 3560 3577
subst 3528 3384 3527 3578 3522
+ 3526 3525
+ 3402 728
+ 3581 3531
= 3582 1
+ 3392 3529
+ 3402 3539
+ 3402 1
+ 3531 3586
= 3585 3587
* 126 2649
+ 3589 8
+ 3589 1
+ 5 3591
= 3590 3592
all 3593
spec 34 3392 865
spec 3594 3525 3595
spec 3588 471 3596
+ 3392 3568
+ 728 3531
+ 3402 3599
= 3600 3586
refl 3598
law 3602
subst 3601 3568 3529 3569 3603
+ 3581 1
+ 3402 3424
= 3605 3606
+ 3589 5
+ 3608 1
= 3609 3590
all 3610
spec 23 3392 865
spec 3611 471 3612
spec 3607 3525 3613
subst 3583 3598 3584 3604 3614
subst 3583 3584 3527 3597 3615
+ 3526 2338
+ 3581 3375
= 3618 3605
refl 3617
law 3620
subst 3619 2338 3525 3571 3621
+ 1 3375
= 3382 3623
= 3381 1
= 3381 3424
refl 3379
law 3627
subst 3626 3378 3392 3446 3628
subst 3625 3535 3526 3544 3629
refl 3380
law 3631
subst 3624 3379 3526 3630 3632
subst 3383 3617 3580 3622 3633
subst 3383 3580 3527 3616 3634
subst 3383 3527 3384 3579 3635
subst 3383 3384 3366 3524 3636
= 3376 3623
refl 3372
law 3639
subst 3638 3371 3379 865 3640
subst 3377 3380 3366 3637 3641
* 111 2016
+ 3643 728
+ 3525 3644
= 1 3376
+ 3644 3525
* 126 2337
+ 3648 2016
+ 3649 3531
= 3650 1
+ 3525 728
+ 3643 3652
+ 3648 3539
+ 3648 1
+ 3531 3655
= 3654 3656
* 471 2649
+ 3658 8
+ 3658 1
+ 5 3660
= 3659 3661
all 3662
spec 34 3643 865
spec 3663 3525 3664
spec 3657 728 3665
+ 728 3525
+ 3643 3667
+ 2016 3531
+ 3648 3669
= 3670 3655
+ 2016 1
+ 1 2016
= 3672 3673
spec 15 728 865
spec 3674 3525 3675
refl 3668
law 3677
subst 3671 3667 3652 3676 3678
+ 3649 1
+ 3648 3672
= 3680 3681
+ 3658 5
+ 3683 1
= 3684 3659
all 3685
spec 23 3643 865
spec 3686 728 3687
spec 3682 3525 3688
subst 3651 3668 3653 3679 3689
subst 3651 3653 3645 3666 3690
+ 3644 2338
+ 3649 3375
= 3693 3680
refl 3692
law 3695
subst 3694 2338 3525 3571 3696
= 3374 1
+ 728 3643
spec 3674 3643 3675
= 3374 3672
spec 3444 111 3445
refl 3371
law 3703
subst 3701 3370 3643 3702 3704
subst 3698 3699 3644 3700 3705
subst 3638 3371 3644 3706 3640
subst 3377 3692 3647 3697 3707
subst 3377 3647 3645 3691 3708
subst 3646 3372 3645 3709 3640
+ 3525 3643
+ 728 3711
+ 3531 3648
+ 2016 3713
= 3714 1
+ 3525 3699
+ 2016 3648
+ 3531 3717
= 3718 3539
refl 3716
law 3720
subst 3719 3699 3644 3700 3721
+ 2016 3539
+ 3531 3672
= 3723 3724
+ 2337 8
+ 2337 1
+ 5 3727
= 3726 3728
all 3729
spec 34 728 865
spec 3730 3525 3731
spec 3725 3643 3732
subst 3715 3716 3645 3722 3733
= 3357 3672
= 3356 1
* 2016 623
* 2337 561
= 3738 1
+ 2338 3370
+ 3375 3373
= 3741 1
+ 3525 3370
+ 3531 3373
= 3744 3539
refl 3743
law 3746
subst 3745 3370 3643 3702 3747
+ 1 3373
= 3741 3749
refl 3740
law 3751
subst 3750 2338 3525 3571 3752
subst 3742 3743 3711 3748 3753
* 2337 25
+ 3375 2399
= 3755 3756
spec 3463 5 3464
spec 3757 111 3758
subst 3739 3740 3711 3754 3759
= 3356 2399
+ 1 126
= 127 3762
spec 15 111 865
spec 3763 5 3764
refl 3363
law 3766
subst 3761 134 623 3765 3767
subst 3736 3737 3711 3760 3768
refl 3364
law 3770
subst 3735 3363 3711 3769 3771
subst 3369 3712 3645 3734 3772
subst 3369 3645 3372 3710 3773
subst 3369 3372 3366 3642 3774
mp 3367 3368 3775
intro 3776
mp 3361 3362 3777
intro 3778
mp 3355 865 3779
intro 3780
gen 3781
mp 3335 865 3782
intro 3783
dne 3784
mp 3346 865 3785
intro 3786
gen 3787
mp 3338 865 3788
intro 3789
dne 3790
mp 3216 865 3791
intro 3792
gen 3793
mp 578 865 3794
intro 3795
dne 3796
mp 3209 865 3797
intro 3798
gen 3799
mp 581 865 3800
intro 3801
dne 3802
intro 3803
intro 3804
gen 3805
gen 3806
gen 3807
gen 3808
mp 664 3332 3809
intro 3810
= 8 111
imp 3812 83
all 3813
imp 3814 83
imp 3815 513
imp 120 3816
spec 213 5 865
spec 3817 1 3818
+ 5 126
= 492 3820
imp 3821 83
all 3822
imp 3823 83
imp 3824 120
imp 658 3825
+ 5 471
= 168 3827
imp 3828 83
all 3829
imp 3830 83
imp 3831 107
imp 1968 3832
all 3833
spec 631 17 865
spec 3834 5 3835
spec 3826 1 3836
mp 452 3837 865
= 112 623
imp 3839 83
all 3840
imp 3841 83
= 127 5
imp 3843 83
all 3844
imp 3845 83
imp 3846 1493
imp 2226 3847
= 470 17
imp 3849 83
all 3850
imp 3851 83
imp 107 2051
imp 3852 3853
all 3854
spec 124 6 865
spec 3855 17 3856
spec 3848 42 3857
mp 636 3858 865
spec 3840 1 865
mp 1308 3860 3472
intro 3861
mp 3842 3859 3862
mp 627 3838 3863
mp 107 3819 3864
= 7 564
imp 3866 83
all 3867
imp 3868 83
= 168 3820
imp 3870 83
all 3871
imp 3872 83
imp 3873 107
imp 651 3874
spec 3834 1 3835
spec 3875 5 3876
+ 126 565
= 2116 3878
imp 3879 83
all 3880
imp 3881 83
imp 3882 83
all 3883
imp 3884 83
imp 658 3885
= 3019 1952
imp 3887 83
all 3888
imp 3889 83
imp 3890 83
all 3891
imp 3892 83
imp 1968 3893
all 3894
spec 464 17 865
spec 3895 5 3896
spec 3886 1 3897
mp 452 3898 865
mp 461 3877 3899
= 112 564
imp 3901 83
all 3902
imp 3903 83
imp 3846 185
imp 1917 3905
+ 5 17
imp 107 1493
imp 1913 3908
all 3909
spec 124 192 865
spec 3910 17 3911
spec 3906 3907 3912
mp 249 3913 865
= 18 3907
spec 3902 5 865
spec 3470 5 3471
mp 3915 3916 3917
intro 3918
mp 3904 3914 3919
mp 3869 3900 3920
mp 203 3865 3921
intro 3922
intro 3923
intro 3924
gen 3925
gen 3926
gen 3927
mp 642 3811 3928
intro 3929
= 168 17
imp 3931 83
all 3932
imp 3933 83
spec 180 5 865
+ 623 1
= 3936 17
imp 3937 83
all 3938
imp 3939 83
= 492 561
imp 3941 83
all 3942
imp 3943 83
+ 561 1
= 3945 5
imp 3946 83
all 3947
imp 3948 83
imp 3949 1493
imp 3944 3950
spec 3855 42 3856
spec 3951 5 3952
mp 627 3953 865
imp 185 3949
imp 651 3955
+ 17 471
+ 3957 1
= 3958 5
imp 3959 83
all 3960
imp 3961 83
imp 185 3962
imp 1968 3963
all 3964
spec 621 17 865
spec 3965 1 3966
spec 3956 5 3967
mp 461 3968 3899
imp 120 83
imp 3970 249
spec 467 5 865
spec 3971 1 3972
mp 199 3973 865
mp 332 3969 3974
mp 3940 3954 3975
mp 3934 3935 3976
intro 3977
dne 3978
intro 3979
intro 3980
gen 3981
gen 3982
gen 3983
mp 632 3930 3984
intro 3985
= 25 167
imp 3987 83
all 3988
imp 3989 83
= 112 227
imp 3991 83
all 3992
imp 3993 83
imp 1493 120
imp 3994 3995
= 127 17
imp 3997 83
all 3998
imp 3999 83
imp 107 3846
imp 4000 4001
all 4002
spec 124 5 865
spec 4003 6 4004
spec 3996 1 4005
spec 101 5 865
mp 3990 4006 4007
mp 185 4008 865
+ 111 126
+ 4010 1
= 4011 17
imp 4012 83
all 4013
imp 4014 83
= 158 17
imp 4016 83
all 4017
imp 4018 83
= 4011 134
imp 4020 83
all 4021
imp 4022 83
+ 126 471
+ 4024 1
= 4025 132
imp 4026 83
all 4027
imp 4028 83
= 133 5
imp 4030 83
all 4031
imp 4032 83
= 4025 5
imp 4034 83
all 4035
imp 4036 83
imp 4033 4037
imp 4029 4038
+ 471 728
+ 4040 1
= 4041 17
imp 4042 83
all 4043
imp 4044 83
= 4041 5
imp 4046 83
all 4047
imp 4048 83
imp 107 4049
imp 4045 4050
all 4051
spec 124 564 865
spec 4052 25 4053
spec 4039 5 4054
= 112 111
imp 4056 83
all 4057
imp 4058 83
= 127 126
imp 4060 83
all 4061
imp 4062 83
= 3412 5
imp 4064 83
all 4065
imp 4066 83
+ 126 5
= 4025 4068
imp 4069 83
all 4070
imp 4071 83
imp 4067 4072
imp 4063 4073
= 3412 471
imp 4075 83
all 4076
imp 4077 83
+ 471 17
+ 4079 1
+ 471 5
= 4080 4081
imp 4082 83
all 4083
imp 4084 83
imp 107 4085
imp 4078 4086
all 4087
= 3424 111
imp 4089 83
all 4090
imp 4091 83
+ 728 17
+ 4093 1
= 4094 134
imp 4095 83
all 4096
imp 4097 83
imp 107 4098
imp 4092 4099
all 4100
all 4101
spec 143 17 865
spec 4102 17 4103
spec 4088 111 4104
spec 4074 1 4105
spec 91 17 865
mp 4059 4106 4107
= 565 5
imp 4109 83
all 4110
imp 4111 83
imp 191 4067
imp 4112 4113
spec 559 111 865
spec 4114 1 4115
+ 132 565
= 574 4117
imp 4118 83
all 4119
imp 4120 83
imp 4121 83
all 4122
imp 4123 83
imp 4124 2438
imp 2438 4124
imp 4126 83
imp 4125 4127
+ 4079 731
= 730 4129
imp 4130 83
all 4131
imp 4132 83
imp 4133 83
all 4134
imp 4135 83
imp 4136 4112
imp 4112 4136
imp 4138 83
imp 4137 4139
imp 4140 83
+ 596 2340
= 3027 4142
imp 4143 83
all 4144
imp 4145 83
imp 4146 83
all 4147
imp 4148 83
= 731 5
imp 4150 83
all 4151
imp 4152 83
imp 4149 4153
imp 4153 4149
imp 4155 83
imp 4154 4156
imp 4157 83
all 4158
spec 611 111 865
spec 4159 17 4160
spec 4141 1 4161
mp 4125 865 865
intro 4163
intro 4164
mp 4128 4162 4165
intro 4166
dne 4167
= 1 134
refl 25
law 4170
subst 4169 25 5 865 4171
subst 2874 5 25 4172 865
mp 4124 4168 4173
mp 2438 4116 4174
mp 191 4175 865
mp 3846 4108 4176
mp 4023 4055 4177
= 134 1
imp 4179 4033
spec 109 25 865
spec 4180 5 4181
mp 104 4182 865
mp 4019 4178 4183
intro 4184
= 111 1
imp 4186 83
imp 2051 4187
spec 188 17 865
spec 4188 5 4189
mp 1913 4190 865
= 3262 1
= 3262 112
subst 355 1 0 865 1043
refl 1316
law 4195
subst 4193 0 1 4194 4196
subst 4192 25 5 865 4197
= 1 3262
subst 4199 1316 17 3253 4196
subst 4186 1316 5 4198 4200
mp 37 4191 4201
intro 4202
mp 191 4185 4203
mp 4015 865 4204
intro 4205
gen 4206
mp 106 4009 4207
intro 4208
dne 4209
intro 4210
intro 4211
gen 4212
gen 4213
gen 4214
mp 622 3986 4215
intro 4216
imp 2445 2438
spec 440 17 865
spec 4218 1 4219
+ 596 442
+ 3262 444
= 4221 4222
imp 4223 83
all 4224
imp 4225 83
imp 4226 83
all 4227
imp 4228 83
+ 564 562
+ 1316 565
= 4230 4231
imp 4232 83
all 4233
imp 4234 83
imp 4235 83
all 4236
imp 4237 83
= 643 2240
imp 4239 83
all 4240
imp 4241 83
imp 4242 83
all 4243
imp 4244 83
imp 4238 4245
+ 561 729
+ 564 731
= 4247 4248
imp 4249 83
all 4250
imp 4251 83
imp 4252 83
all 4253
imp 4254 83
imp 4255 1959
all 4256
+ 561 2338
+ 564 2340
= 4258 4259
imp 4260 83
all 4261
imp 4262 83
imp 4263 83
all 4264
imp 4265 83
= 2836 3035
imp 4267 83
all 4268
imp 4269 83
imp 4270 83
all 4271
imp 4272 83
imp 4266 4273
all 4274
all 4275
spec 586 17 865
spec 4276 1 4277
spec 4257 0 4278
spec 4246 5 4279
+ 126 111
+ 4281 562
= 4282 644
imp 4283 83
all 4284
imp 4285 83
imp 4286 83
all 4287
imp 4288 83
= 1 1316
refl 1314
law 4291
subst 4290 1314 5 1320 4292
refl 8
law 4294
spec 3886 8 3897
mp 604 4296 865
subst 3885 8 8 4295 4297
subst 4289 5 1314 4293 4298
mp 4229 4280 4299
mp 2104 4220 4300
intro 4301
mp 605 865 4302
= 4221 454
imp 4304 83
all 4305
imp 4306 83
imp 4307 83
all 4308
imp 4309 83
+ 4281 565
= 2116 4311
imp 4312 83
all 4313
imp 4314 83
imp 4315 83
all 4316
imp 4317 83
imp 4289 4318
spec 3895 8 3896
spec 4319 5 4320
+ 126 0
+ 4322 565
= 2116 4323
imp 4324 83
all 4325
imp 4326 83
imp 4327 83
all 4328
imp 4329 83
imp 4245 4238
imp 1959 4255
all 4332
imp 4273 4266
all 4334
all 4335
spec 591 17 865
spec 4336 1 4337
spec 4333 0 4338
spec 4331 5 4339
spec 2446 1 2447
mp 415 4341 865
mp 2104 4340 4342
subst 4330 8 8 4295 4343
subst 4289 1314 5 1320 4344
mp 4310 4321 4345
intro 4346
mp 606 4303 4347
intro 4348
gen 4349
gen 4350
gen 4351
mp 612 4217 4352
intro 4353
= 443 2097
imp 4355 83
all 4356
imp 4357 83
imp 4358 83
all 4359
imp 4360 83
* 111 0
+ 17 4362
= 4363 427
imp 4364 83
all 4365
imp 4366 83
spec 4359 0 865
= 3313 1784
spec 4365 1 865
= 4363 1
= 147 1
+ 0 147
= 1 4373
= 4373 1
+ 0 1435
spec 3 1435 865
= 4373 2
* 1 111
= 309 4379
spec 66 17 865
spec 4380 1 4381
refl 1784
law 4383
subst 4378 70 1435 4382 4384
subst 4375 4376 1435 4377 4385
subst 4374 1784 1435 4386 4384
subst 4372 1435 1784 4387 4382
= 1 147
refl 70
law 4390
subst 4389 70 5 865 4391
subst 513 70 1784 4388 4392
= 4363 25
mul0 17
law 4395
refl 3313
law 4397
subst 4394 2526 0 4396 4398
subst 4371 1314 5 1320 4399
subst 4371 5 1784 4393 4400
mp 4369 4370 4401
intro 4402
mp 4367 4368 4403
intro 4404
mp 4361 865 4405
intro 4406
gen 4407
mp 437 865 4408
intro 4409
dne 4410
intro 4411
gen 4412
gen 4413
mp 595 4354 4414
intro 4415
+ 111 471
+ 4417 729
+ 4010 731
= 4418 4419
imp 4420 83
all 4421
imp 4422 83
imp 4423 83
all 4424
imp 4425 83
+ 126 728
+ 4427 2338
+ 4024 2340
= 4428 4429
imp 4430 83
all 4431
imp 4432 83
imp 4433 83
all 4434
imp 4435 83
* 728 17
+ 4417 4437
= 4438 4419
imp 4439 83
all 4440
imp 4441 83
spec 4434 5 865
spec 4440 1 865
= 4438 1
+ 17 574
+ 471 4437
+ 111 4447
= 4448 1
+ 17 575
+ 111 1951
= 4451 1
* 1 471
+ 4453 564
+ 4010 729
= 1 4455
= 4455 1
+ 564 4453
* 5 728
+ 4010 4459
= 4460 1
+ 4453 111
+ 17 4462
+ 4459 1
+ 111 4464
+ 4459 112
= 4465 4466
+ 126 8
+ 5 127
= 4468 4469
all 4470
spec 34 17 865
spec 4471 4453 4472
spec 4467 111 4473
+ 111 4453
+ 17 4475
+ 126 4459
+ 111 4477
= 4478 112
spec 3763 4453 3764
refl 4476
law 4481
subst 4479 4475 4462 4480 4482
+ 111 127
= 4011 4484
+ 4068 1
= 4486 4468
all 4487
spec 23 17 865
spec 4488 111 4489
spec 4485 4453 4490
subst 4461 4476 4463 4483 4491
subst 4461 4463 4454 4474 4492
= 4455 4011
* 1 728
= 731 4495
spec 66 471 865
spec 4496 1 4497
refl 566
law 4499
subst 4494 565 4453 4498 4500
subst 4457 4458 4454 4493 4501
subst 4456 566 4454 4502 4500
= 4451 112
= 1951 1
= 1951 127
refl 575
law 4507
subst 4506 565 4453 4498 4508
subst 4505 4475 4462 4480 4509
refl 4450
law 4511
subst 4504 575 4462 4510 4512
subst 4452 4463 4454 4474 4513
subst 4452 4454 566 4503 4514
= 4448 112
refl 4446
law 4517
subst 4516 574 575 865 4518
subst 4449 4450 566 4515 4519
* 5 471
+ 4521 561
= 1 4448
+ 4521 126
+ 17 4524
* 17 728
+ 4526 1
+ 111 4527
+ 4526 112
= 4528 4529
spec 4471 4521 4472
spec 4530 126 4531
= 4447 1
+ 126 4521
spec 3414 4521 3415
= 4447 3412
spec 4496 5 4497
refl 574
law 4538
subst 4536 562 4521 4537 4539
subst 4533 4534 4524 4535 4540
subst 4516 574 4524 4541 4518
subst 4449 4525 4522 4532 4542
subst 4523 4446 4522 4543 4518
+ 561 4521
+ 4417 4526
= 4546 1
+ 17 4534
+ 471 4526
+ 111 4549
= 4550 112
refl 4548
law 4552
subst 4551 4534 4524 4535 4553
+ 4417 1
+ 111 3412
= 4555 4556
spec 4488 126 4489
spec 4557 4521 4558
subst 4547 4548 4525 4554 4559
subst 4547 4525 4522 4532 4560
= 4438 4555
refl 563
law 4563
subst 4562 562 4521 4537 4564
subst 4445 4545 4522 4561 4565
subst 4445 4522 4446 4544 4566
subst 4445 4446 566 4520 4567
mp 567 4444 4568
intro 4569
mp 4442 4443 4570
intro 4571
mp 4436 865 4572
intro 4573
gen 4574
mp 578 865 4575
intro 4576
dne 4577
mp 4426 865 4578
intro 4579
gen 4580
mp 581 865 4581
intro 4582
dne 4583
intro 4584
gen 4585
gen 4586
gen 4587
gen 4588
mp 592 4416 4589
intro 4590
= 4447 732
imp 4592 83
all 4593
imp 4594 83
spec 2984 5 865
spec 4593 1 865
= 4446 4450
+ 1 4447
+ 1 1951
= 4599 4600
= 4447 1951
imp 4601 4602
+ 1 3371
= 4604 13
= 3371 5
imp 4605 4606
all 4607
spec 46 574 865
spec 4608 575 4609
spec 4603 17 4610
= 1 4451
subst 4612 4450 4454 4514 4512
subst 4457 4454 4450 4613 4502
subst 4445 566 4450 4614 865
= 1 4438
subst 4616 563 4522 4566 4564
subst 4449 4522 563 4617 4543
subst 4449 563 4450 4615 4618
mp 4598 4611 4619
mp 576 4597 4620
intro 4621
mp 4595 4596 4622
intro 4623
mp 2986 865 4624
intro 4625
gen 4626
mp 569 865 4627
intro 4628
dne 4629
mp 739 865 4630
intro 4631
gen 4632
mp 572 865 4633
intro 4634
dne 4635
intro 4636
gen 4637
gen 4638
gen 4639
gen 4640
mp 587 4591 4641
intro 4642
+ 147 1
= 4644 17
imp 4645 83
all 4646
imp 4647 83
= 112 147
imp 4649 83
all 4650
imp 4651 83
= 127 145
imp 4653 83
all 4654
imp 4655 83
= 146 5
imp 4657 83
all 4658
imp 4659 83
imp 4660 3846
imp 4656 4661
= 3412 17
imp 4663 83
all 4664
imp 4665 83
imp 107 4067
imp 4666 4667
all 4668
spec 124 17 865
spec 4669 70 4670
spec 4662 5 4671
= 127 442
imp 4673 83
all 4674
imp 4675 83
imp 219 4676
spec 555 17 865
spec 4677 1 4678
spec 2749 1 2750
spec 96 1 865
mp 96 4680 4681
subst 190 0 1 865 2518
mp 190 865 4683
intro 4684
mp 1733 4682 4685
mp 219 4679 4686
mp 4652 4672 4687
imp 4372 4660
spec 109 70 865
spec 4689 5 4690
mp 435 4691 865
mp 4648 4688 4692
intro 4693
= 147 309
subst 4695 1 0 865 4391
subst 4372 2526 0 4396 4696
subst 513 70 0 4697 4392
mp 265 865 4698
intro 4699
mp 191 4694 4700
mp 116 865 4701
intro 4702
gen 4703
mp 437 865 4704
intro 4705
dne 4706
intro 4707
intro 4708
gen 4709
gen 4710
mp 560 4643 4711
intro 4712
* 17 51
+ 4714 1
= 4715 69
imp 4716 83
all 4717
imp 4718 83
= 25 4714
imp 4720 83
all 4721
imp 4722 83
* 111 51
= 112 4724
imp 4725 83
all 4726
imp 4727 83
+ 4724 1
= 4729 5
imp 4730 83
all 4731
imp 4732 83
imp 4733 120
imp 4728 4734
* 5 51
spec 4003 4736 4004
spec 4735 59 4737
= 5 4736
imp 513 120
spec 109 5 865
spec 4740 4736 4741
= 1 4714
spec 53 5 865
refl 4736
law 4745
subst 4743 4736 5 4744 4746
mp 4739 4742 4747
mp 4723 4738 4748
= 25 17
imp 4750 83
all 4751
imp 4752 83
= 4729 147
imp 4754 83
all 4755
imp 4756 83
imp 219 4757
imp 4059 4758
= 146 442
imp 4760 83
all 4761
imp 4762 83
imp 107 4763
imp 4063 4764
all 4765
= 3412 111
imp 4767 83
all 4768
imp 4769 83
+ 2582 1
= 4771 147
imp 4772 83
all 4773
imp 4774 83
imp 107 4775
imp 4770 4776
all 4777
all 4778
spec 156 5 865
spec 4779 5 4780
spec 4766 51 4781
spec 4759 1 4782
spec 91 5 865
mp 4753 4783 4784
mp 219 4785 865
mp 4719 4749 4786
intro 4787
gen 4788
gen 4789
mp 556 4713 4790
intro 4791
= 4644 126
imp 4793 83
imp 274 4794
imp 4795 83
imp 4796 83
all 4797
imp 4798 83
imp 270 4799
imp 4800 83
imp 2169 4801
imp 4802 83
imp 4803 83
all 4804
imp 1009 83
imp 249 4806
imp 4807 83
imp 4808 83
all 4809
imp 4810 83
imp 297 4811
imp 4812 83
imp 293 4813
imp 4814 83
imp 4815 83
all 4816
imp 4817 83
spec 305 17 865
spec 4818 5 4819
= 443 2129
imp 4821 83
all 4822
imp 4823 83
imp 4824 83
all 4825
imp 4826 83
spec 4825 1 865
+ 111 2526
= 3314 4829
spec 540 0 865
= 426 1
+ 147 17
= 4833 1
+ 126 4362
= 1 4835
= 4835 1
= 4835 127
refl 4829
law 4839
subst 4838 2526 0 4396 4840
subst 4837 3262 111 3264 4841
subst 4836 4829 111 4842 4840
= 146 471
imp 4844 83
imp 506 4845
imp 4846 83
imp 4847 83
all 4848
imp 4849 83
imp 2193 4850
imp 4851 83
imp 2494 4852
imp 4853 83
imp 2188 968
= 2194 471
imp 4856 83
all 4857
imp 4858 83
imp 4859 83
imp 274 4860
imp 4861 83
imp 2193 4862
imp 4863 83
imp 4855 4864
imp 4865 83
imp 4866 4793
imp 4854 4867
imp 692 265
= 4771 728
imp 4870 83
imp 2324 4871
imp 4872 83
imp 4873 83
all 4874
imp 4875 83
imp 698 4876
imp 4877 83
imp 4869 4878
imp 4879 83
imp 692 996
= 716 728
imp 4882 83
all 4883
imp 4884 83
imp 4885 83
imp 506 4886
imp 4887 83
imp 698 4888
imp 4889 83
imp 4881 4890
imp 4891 83
imp 4892 508
imp 4880 4893
all 4894
= 276 2016
imp 4896 83
imp 274 4897
imp 4898 83
imp 4899 83
all 4900
imp 4901 83
imp 270 4902
imp 4903 83
imp 266 4904
imp 4905 83
= 1 728
imp 264 4907
= 310 2016
imp 4909 83
all 4910
imp 4911 83
imp 4912 83
imp 249 4913
imp 4914 83
imp 270 4915
imp 4916 83
imp 4908 4917
imp 4918 83
= 250 728
imp 4919 4920
imp 4906 4921
all 4922
all 4923
spec 536 111 865
spec 4924 17 4925
spec 4895 1 4926
spec 4868 5 4927
mp 4803 4928 865
mp 764 4929 865
subst 4834 111 4829 4843 4930
+ 1435 5
= 1 4833
= 4833 42
refl 333
law 4935
subst 4934 70 1435 4382 4936
subst 4933 333 4932 4937 4936
+ 5 1435
spec 1308 1435 1309
= 426 25
refl 3314
law 4942
subst 4941 70 1435 4382 4943
subst 4832 4939 4932 4940 4944
subst 4832 4932 333 4938 4945
subst 4832 333 4829 4931 4946
mp 4830 4831 4947
intro 4948
mp 542 4828 4949
intro 4950
mp 4827 865 4951
intro 4952
gen 4953
mp 4805 4820 4954
intro 4955
dne 4956
intro 4957
gen 4958
gen 4959
gen 4960
mp 549 4792 4961
intro 4962
imp 2188 264
+ 497 1
= 4965 471
imp 4966 83
imp 506 4967
imp 4968 83
imp 4969 83
all 4970
imp 4971 83
imp 2193 4972
imp 4973 83
imp 4964 4974
imp 4975 83
imp 4866 280
imp 4976 4977
imp 2193 4978
imp 4892 511
imp 4880 4980
imp 698 4981
all 4982
imp 4920 83
imp 249 4984
imp 4985 83
imp 4919 4986
imp 4906 4987
imp 270 4988
all 4989
all 4990
spec 530 111 865
spec 4991 17 4992
spec 4983 5 4993
spec 4979 1 4994
mp 270 4995 2801
mp 287 4996 865
mp 321 4997 865
mp 251 865 865
intro 4999
intro 5000
mp 253 4998 5001
intro 5002
dne 5003
mp 251 865 5004
intro 5005
+ 275 5
= 5007 1
spec 3 1 865
= 5007 13
= 275 1
= 275 1435
refl 69
law 5013
subst 5012 17 0 865 5014
subst 5011 675 0 3266 5015
refl 250
law 5017
subst 5010 69 0 5016 5018
subst 5008 2 1 5009 5019
subst 5008 1 111 2812 5020
mp 251 865 5021
intro 5022
mp 2553 5006 5023
intro 5024
dne 5025
intro 5026
intro 5027
gen 5028
gen 5029
gen 5030
gen 5031
mp 537 4963 5032
intro 5033
mp 284 865 865
intro 5035
intro 5036
mp 286 865 5037
intro 5038
dne 5039
mp 270 5040 865
= 5007 126
imp 5042 83
imp 1917 5043
imp 5044 83
* 471 126
+ 5046 1
= 5047 728
imp 5048 83
imp 2324 5049
imp 5050 83
= 5 17
imp 5052 83
imp 4186 5053
+ 497 5
= 5055 471
imp 5056 83
imp 702 5057
imp 5058 83
+ 5046 17
= 5060 728
imp 5061 83
imp 2848 5062
imp 5063 83
imp 2592 2644
imp 5064 5065
= 470 2016
imp 5067 83
all 5068
imp 5069 83
* 728 471
+ 5071 111
= 5072 2016
imp 5073 83
imp 5070 5074
imp 5075 83
= 471 5
imp 5077 4187
imp 5078 83
imp 2615 5079
imp 5076 5080
all 5081
* 2016 728
+ 5083 17
= 5084 2337
imp 5085 83
imp 2626 5086
imp 5087 83
= 728 5
imp 5089 514
imp 5090 83
imp 2641 5091
imp 5088 5092
all 5093
all 5094
spec 2673 111 2690
spec 5095 5 5096
spec 5082 1 5097
spec 5066 17 5098
mp 5059 5099 865
mp 2565 5100 865
mp 5052 865 865
intro 5102
intro 5103
mp 5054 5101 5104
intro 5105
dne 5106
subst 5051 5 17 5107 865
intro 5108
mp 2565 5109 2706
mp 502 865 5110
intro 5111
gen 5112
mp 2558 865 5113
intro 5114
dne 5115
intro 5116
mp 2559 5117 2720
intro 5118
mp 1917 5119 2728
intro 5120
mp 2193 2741 865
mp 2562 5121 5122
intro 5123
mp 277 865 865
intro 5125
intro 5126
mp 279 865 5127
intro 5128
dne 5129
mp 277 5124 5130
intro 5131
mp 274 865 865
intro 5133
intro 5134
mp 279 865 5135
intro 5136
dne 5137
mp 274 5132 5138
intro 5139
mp 280 5140 865
mp 5045 865 5141
intro 5142
gen 5143
mp 282 5041 5144
intro 5145
dne 5146
intro 5147
intro 5148
intro 5149
gen 5150
gen 5151
gen 5152
gen 5153
mp 531 5034 5154
intro 5155
= 471 192
imp 5157 83
all 5158
spec 220 126 865
spec 2053 126 2058
mp 2043 5161 2068
intro 2704
intro 5163
mp 501 865 5164
intro 5165
dne 5166
mp 496 5162 5167
mp 698 5160 5168
= 126 17
imp 512 83
imp 5170 5171
imp 5172 83
= 470 6
imp 5174 83
all 5175
imp 5176 83
* 192 126
+ 5178 111
= 5179 728
imp 5180 83
imp 5177 5181
imp 5182 83
* 192 17
+ 5184 5
= 5185 728
imp 5186 83
imp 172 5187
imp 5188 83
= 112 471
imp 5190 83
all 5191
imp 5192 83
= 3424 5
imp 5194 83
all 5195
imp 5196 83
= 8 728
imp 5198 83
all 5199
imp 5200 83
imp 5201 2616
imp 5197 5202
spec 213 126 865
spec 5203 17 5204
= 492 167
imp 5206 83
all 5207
imp 5208 83
* 6 111
+ 5210 17
= 5211 2016
+ 58 126
= 5213 2016
= 8 126
imp 5215 83
all 5216
imp 5217 83
imp 5214 5218
imp 5212 5219
imp 5209 5220
= 470 227
imp 5222 83
all 5223
imp 5224 83
* 167 5
+ 5226 111
= 5227 2337
* 167 1
+ 5229 471
= 5230 2337
imp 5231 203
imp 5228 5232
imp 5225 5233
all 5234
= 2577 469
imp 5236 83
all 5237
imp 5238 83
* 227 5
+ 5240 126
= 5241 2649
+ 232 17
= 5243 2649
imp 5244 203
imp 5242 5245
imp 5239 5246
all 5247
all 5248
= 478 2674
= 481 2674
imp 5251 203
imp 5250 5252
imp 476 5253
all 5254
all 5255
all 5256
v n11
= 478 5258
= 481 5258
imp 5260 203
imp 5259 5261
imp 476 5262
all 5263
all 5264
all 5265
all 5266
spec 490 728 865
spec 5267 1 5268
spec 5257 5 5269
spec 5249 111 5270
spec 5235 17 5271
spec 5221 126 5272
mp 172 5273 865
mp 5186 5274 865
mp 5180 5275 865
mp 4770 5205 5276
= 2577 167
imp 5278 83
all 5279
imp 5280 83
* 6 471
+ 5282 126
= 5283 2016
+ 58 17
= 5285 2016
imp 5286 5201
imp 5284 5287
imp 5281 5288
= 2600 227
imp 5290 83
all 5291
imp 5292 83
+ 5226 471
= 5294 2337
+ 5229 111
= 5296 2337
imp 5297 203
imp 5295 5298
imp 5293 5299
all 5300
s 2016
+ 5302 1
= 5303 469
imp 5304 83
all 5305
imp 5306 83
+ 5240 728
= 5308 2649
imp 5309 5245
imp 5307 5310
all 5311
all 5312
spec 5257 111 5269
spec 5313 5 5314
spec 5301 126 5315
spec 5289 17 5316
mp 5177 5317 865
mp 5180 5318 865
mp 5186 5319 865
mp 5193 5277 5320
mp 5170 865 5321
+ 5178 5
= 5179 5323
= 3762 42
imp 5325 5170
= 3413 13
imp 5327 5077
all 5328
spec 46 111 865
spec 5329 5 5330
spec 5326 5178 5331
= 5283 1
= 2016 1
= 5211 5285
refl 126
law 5336
subst 996 126 17 5321 5337
refl 5185
law 5339
subst 5335 17 126 5338 5340
= 1 5211
subst 5342 5185 728 865 5340
subst 5334 5185 5323 5341 5343
subst 5333 728 5323 5344 865
mp 5324 5332 5345
mp 512 5322 5346
intro 5347
intro 5348
mp 5186 865 865
intro 5350
intro 5351
mp 5188 865 5352
intro 5353
dne 5354
mp 5186 5349 5355
intro 5356
mp 172 865 865
intro 5358
intro 5359
mp 5188 865 5360
intro 5361
dne 5362
mp 172 5357 5363
intro 5364
+ 4379 17
= 5366 2016
imp 5367 83
imp 1493 5368
imp 5369 83
subst 5370 471 192 865 865
mp 5189 5365 5371
intro 5372
mp 5180 865 865
intro 5374
intro 5375
mp 5182 865 5376
intro 5377
dne 5378
mp 5180 5373 5379
intro 5380
mp 5177 865 865
intro 5382
intro 5383
mp 5182 865 5384
intro 5385
dne 5386
mp 5177 5381 5387
intro 5388
= 2577 5
imp 5390 83
all 5391
imp 5392 83
+ 4453 126
= 5394 2016
imp 5395 83
imp 5393 5396
imp 5397 83
subst 5398 471 192 865 865
mp 5183 5389 5399
mp 5173 865 5400
intro 5401
gen 5402
mp 5159 5169 5403
intro 5404
dne 5405
intro 5406
intro 5407
gen 5408
gen 5409
gen 5410
gen 5411
gen 5412
gen 5413
mp 524 5156 5414
intro 5415
* 472 17
+ 5417 126
s 5418
+ 5419 1
= 5420 5418
imp 5421 83
all 5422
imp 5423 83
spec 180 478 865
* 472 5
+ 5426 111
+ 5427 1
= 5428 5418
imp 5429 83
all 5430
imp 5431 83
= 5420 5427
imp 5433 83
all 5434
imp 5435 83
* 2599 111
+ 5437 471
s 5438
+ 5439 1
* 2599 17
+ 5441 126
= 5440 5442
imp 5443 83
all 5444
imp 5445 83
+ 5442 1
= 5447 5
imp 5448 83
all 5449
imp 5450 83
= 5440 5
imp 5452 83
all 5453
imp 5454 83
imp 5451 5455
imp 5446 5456
* 5302 126
+ 5458 728
s 5459
+ 5460 1
= 5461 17
imp 5462 83
all 5463
imp 5464 83
= 5461 5
imp 5466 83
all 5467
imp 5468 83
imp 107 5469
imp 5465 5470
all 5471
s 478
spec 124 5473 865
spec 5472 481 5474
spec 5457 478 5475
+ 5417 472
+ 5477 1
= 5478 5427
imp 5479 83
all 5480
imp 5481 83
= 5420 5477
imp 5483 83
all 5484
imp 5485 83
+ 5437 2599
= 5440 5487
imp 5488 83
all 5489
imp 5490 83
+ 5487 1
= 5492 5
imp 5493 83
all 5494
imp 5495 83
imp 5496 5455
imp 5491 5497
+ 477 469
spec 5472 5499 5474
spec 5498 481 5500
+ 5417 469
+ 5502 1
= 5503 5477
imp 5504 83
all 5505
imp 5506 83
= 5420 5502
imp 5508 83
all 5509
imp 5510 83
+ 5437 472
= 5440 5512
imp 5513 83
all 5514
imp 5515 83
+ 5512 1
= 5517 5
imp 5518 83
all 5519
imp 5520 83
imp 5521 5455
imp 5516 5522
+ 477 227
spec 5472 5524 5474
spec 5523 5499 5525
= 5473 5524
= 5419 1
imp 5528 5455
spec 109 5473 865
spec 5529 5524 5530
= 1 5502
addS 477 111
law 5533
refl 5524
law 5535
subst 5532 5524 5473 5534 5536
mp 5527 5531 5537
mp 5511 5526 5538
+ 5417 1
= 5540 5417
imp 5541 83
all 5542
imp 5543 83
+ 5437 1
= 5545 5437
imp 5546 83
all 5547
imp 5548 83
+ 5437 5
= 5517 5550
imp 5551 83
all 5552
imp 5553 83
imp 5393 5554
imp 5549 5555
+ 5458 1
= 5557 5458
imp 5558 83
all 5559
imp 5560 83
+ 5458 17
+ 5562 1
+ 5458 5
= 5563 5564
imp 5565 83
all 5566
imp 5567 83
imp 107 5568
imp 5561 5569
all 5570
s 2337
* 5572 471
+ 5573 1
= 5574 111
imp 5575 83
all 5576
imp 5577 83
+ 5573 17
+ 5579 1
= 5580 134
imp 5581 83
all 5582
imp 5583 83
imp 107 5584
imp 5578 5585
all 5586
all 5587
spec 143 477 865
spec 5588 477 5589
spec 5571 227 5590
spec 5556 469 5591
spec 91 477 865
mp 5544 5592 5593
mp 476 5594 865
mp 5507 5539 5595
mp 5486 5501 5596
+ 5426 1
= 5598 5427
imp 5599 83
all 5600
imp 5601 83
= 5478 5426
imp 5603 83
all 5604
imp 5605 83
= 5492 5441
imp 5607 83
all 5608
imp 5609 83
+ 5441 1
= 5611 5
imp 5612 83
all 5613
imp 5614 83
imp 5615 5496
imp 5610 5616
+ 5458 5302
+ 5618 1
= 5619 17
imp 5620 83
all 5621
imp 5622 83
= 5619 5
imp 5624 83
all 5625
imp 5626 83
imp 107 5627
imp 5623 5628
all 5629
spec 124 5499 865
spec 5630 480 5631
spec 5617 481 5632
* 472 167
+ 5634 1
= 5635 5426
imp 5636 83
all 5637
imp 5638 83
= 5478 5634
imp 5640 83
all 5641
imp 5642 83
* 2599 227
= 5492 5644
imp 5645 83
all 5646
imp 5647 83
+ 5644 1
= 5649 5
imp 5650 83
all 5651
imp 5652 83
imp 5653 5496
imp 5648 5654
* 469 6
spec 5630 5656 5631
spec 5655 480 5657
= 5499 5656
= 5477 1
imp 5660 5496
spec 109 5499 865
spec 5661 5656 5662
= 1 5634
mulS 469 5
law 5665
refl 5656
law 5667
subst 5664 5656 5499 5666 5668
mp 5659 5663 5669
mp 5643 5658 5670
= 2577 472
imp 5672 83
all 5673
imp 5674 83
= 2600 2599
imp 5676 83
all 5677
imp 5678 83
* 2599 5
= 5649 5680
imp 5681 83
all 5682
imp 5683 83
imp 1493 5684
imp 5679 5685
= 5303 5302
imp 5687 83
all 5688
imp 5689 83
* 5302 17
+ 5691 1
* 5302 5
= 5692 5693
imp 5694 83
all 5695
imp 5696 83
imp 107 5697
imp 5690 5698
all 5699
+ 5572 1
= 5701 111
imp 5702 83
all 5703
imp 5704 83
* 5572 17
+ 5706 1
= 5707 147
imp 5708 83
all 5709
imp 5710 83
imp 107 5711
imp 5705 5712
all 5713
all 5714
spec 156 469 865
spec 5715 469 5716
spec 5700 6 5717
spec 5686 1 5718
spec 91 469 865
mp 5675 5719 5720
mp 185 5721 865
mp 5639 5671 5722
mp 5606 5633 5723
= 481 481
spec 5600 17 865
refl 481
law 5727
mp 5725 5726 5728
intro 5729
mp 5602 5724 5730
mp 5482 5597 5731
mp 5436 5476 5732
= 481 478
= 5427 1
imp 5735 5451
spec 109 481 865
spec 5736 478 5737
= 1 5418
refl 478
law 5740
subst 5739 478 471 865 5741
subst 5735 471 478 5742 865
mp 5734 5738 5743
mp 5432 5733 5744
mp 5424 5425 5745
intro 5746
mp 185 5747 1527
intro 5748
dne 5749
intro 5750
intro 5751
intro 5752
gen 5753
gen 5754
gen 5755
gen 5756
gen 5757
gen 5758
mp 491 5416 5759
intro 5760
imp 355 83
spec 209 1 865
spec 208 5 5763
imp 3970 3815
spec 205 5 865
spec 5765 1 5766
mp 199 5767 865
mp 203 5764 5768
spec 4740 1 4741
subst 355 1 5 865 1043
mp 103 5770 5771
mp 107 865 5772
intro 5773
mp 5762 5769 5774
intro 5775
gen 5776
gen 5777
mp 468 5761 5778
intro 5779
= 643 3878
imp 5781 83
all 5782
imp 5783 83
imp 5784 83
all 5785
imp 5786 83
= 1951 2875
imp 5788 83
all 5789
imp 5790 83
imp 5791 83
all 5792
imp 5793 83
spec 5792 1 865
= 445 443
spec 5782 5 865
+ 126 2582
= 1 5798
refl 443
law 5800
subst 5799 443 445 865 5801
mp 5796 5797 5802
intro 5803
mp 5784 5795 5804
intro 5805
mp 5794 865 5806
intro 5807
gen 5808
mp 448 865 5809
intro 5810
dne 5811
mp 5787 865 5812
intro 5813
gen 5814
mp 451 865 5815
intro 5816
dne 5817
intro 5818
gen 5819
gen 5820
gen 5821
mp 465 5780 5822
intro 5823
= 444 111
imp 5825 83
all 5826
imp 5827 83
+ 111 145
= 444 5829
imp 5830 83
all 5831
imp 5832 83
= 444 145
imp 5834 83
all 5835
imp 5836 83
= 565 4068
imp 5838 83
all 5839
imp 5840 83
= 565 126
imp 5842 83
all 5843
imp 5844 83
imp 5841 5845
imp 4112 5846
= 731 18
imp 5848 83
all 5849
imp 5850 83
= 731 17
imp 5852 83
all 5853
imp 5854 83
imp 5851 5855
imp 4153 5856
all 5857
spec 424 111 865
spec 5858 17 5859
spec 5847 147 5860
= 147 147
spec 5835 5 865
refl 147
law 5864
mp 5862 5863 5865
intro 5866
mp 5837 5861 5867
= 309 426
spec 5831 1 865
= 442 1
= 1 5829
refl 426
law 5873
subst 5872 426 427 865 5874
+ 0 442
= 1 5876
= 5876 1
+ 0 4379
spec 3 4379 865
= 5876 2
* 1 126
= 444 5882
spec 66 111 865
spec 5883 1 5884
refl 427
law 5886
subst 5881 309 4379 5885 5887
subst 5878 5879 4379 5880 5888
subst 5877 427 4379 5889 5887
subst 5871 4379 427 5890 5885
subst 5871 427 426 5875 5891
mp 5869 5870 5892
intro 5893
mp 5833 5868 5894
mp 5828 865 5895
intro 5896
gen 5897
mp 430 865 5898
intro 5899
dne 5900
mp 407 865 5901
intro 5902
gen 5903
mp 433 865 5904
intro 5905
dne 5906
intro 5907
gen 5908
gen 5909
mp 441 5824 5910
intro 5911
= 309 3907
imp 5913 83
all 5914
imp 5915 83
= 444 17
imp 5917 83
all 5918
imp 5919 83
= 444 18
imp 5921 83
all 5922
imp 5923 83
imp 5924 2438
imp 5920 5925
= 565 17
imp 5927 83
all 5928
imp 5929 83
= 565 18
imp 5931 83
all 5932
imp 5933 83
imp 5934 4112
imp 5930 5935
all 5936
spec 419 17 865
spec 5937 1 5938
spec 5926 5 5939
mp 415 5940 865
spec 1308 1 1309
subst 2438 8 13 5942 865
mp 5916 5941 5943
intro 5944
intro 5945
gen 5946
gen 5947
gen 5948
mp 425 5912 5949
intro 5950
= 444 596
imp 5952 83
all 5953
= 565 111
imp 5955 83
all 5956
imp 5957 83
+ 4281 1
= 5959 126
imp 5960 83
all 5961
imp 5962 83
refl 17
law 5964
subst 307 17 0 865 5965
spec 86 126 865
subst 4153 0 17 5966 5967
intro 5968
= 112 0
imp 5970 83
all 5971
imp 5972 83
spec 402 17 865
+ 0 126
= 4011 5975
imp 5976 83
all 5977
imp 5978 83
+ 0 5
= 4486 5980
imp 5981 83
all 5982
imp 5983 83
= 127 0
imp 5985 83
all 5986
imp 5987 83
imp 5984 5988
+ 4081 1
= 5990 18
imp 5991 83
all 5992
imp 5993 83
imp 5994 4666
all 5995
spec 165 17 865
spec 5996 0 5997
spec 5989 111 5998
= 5959 5975
imp 6000 83
all 6001
imp 6002 83
= 4011 4281
imp 6004 83
all 6005
imp 6006 83
+ 471 126
= 4025 6008
imp 6009 83
all 6010
imp 6011 83
+ 6008 1
= 6013 5
imp 6014 83
all 6015
imp 6016 83
imp 6017 4037
imp 6012 6018
+ 0 111
spec 4052 596 4053
spec 6019 6020 6021
= 564 596
= 4010 1
imp 6024 4037
spec 109 564 865
spec 6025 596 6026
= 1 4281
spec 3763 17 3764
refl 596
law 6030
subst 6028 596 564 6029 6031
mp 6023 6027 6032
mp 6007 6022 6033
= 127 5975
imp 6035 83
all 6036
imp 6037 83
= 6013 471
imp 6039 83
all 6040
imp 6041 83
imp 4067 6017
imp 6042 6043
+ 728 471
+ 6045 1
= 6046 17
imp 6047 83
all 6048
imp 6049 83
= 6046 5
imp 6051 83
all 6052
imp 6053 83
imp 107 6054
imp 6050 6055
all 6056
spec 124 596 865
spec 6057 111 6058
spec 6044 6020 6059
mp 5963 6060 865
= 111 6020
imp 2593 4067
spec 109 111 865
spec 6063 6020 6064
= 1 5975
spec 3 111 865
refl 6020
law 6068
subst 6066 6020 111 6067 6069
mp 6062 6065 6070
mp 6038 6061 6071
mp 6003 6034 6072
mp 5979 5999 6073
mp 5973 5974 6074
mp 264 5969 6075
intro 6076
= 2588 126
imp 6078 83
all 6079
imp 6080 83
= 5959 562
imp 6082 83
all 6083
imp 6084 83
= 6013 4437
imp 6086 83
all 6087
imp 6088 83
+ 4437 1
= 6090 5
imp 6091 83
all 6092
imp 6093 83
imp 6094 6017
imp 6089 6095
spec 6057 444 6058
spec 6096 111 6097
= 596 444
= 4281 1
imp 6100 6017
spec 109 596 865
spec 6101 444 6102
= 1 562
refl 444
law 6105
subst 6104 444 596 865 6106
mp 6099 6103 6107
mp 6085 6098 6108
= 4771 126
imp 6110 83
all 6111
imp 6112 83
= 2588 2582
imp 6114 83
all 6115
imp 6116 83
= 6090 2605
imp 6118 83
all 6119
imp 6120 83
+ 2605 1
= 6122 5
imp 6123 83
all 6124
imp 6125 83
imp 6126 6094
imp 6121 6127
+ 3370 1
= 6129 17
imp 6130 83
all 6131
imp 6132 83
= 6129 5
imp 6134 83
all 6135
imp 6136 83
imp 107 6137
imp 6133 6138
all 6139
spec 124 444 865
spec 6140 442 6141
spec 6128 111 6142
= 3424 728
imp 6144 83
all 6145
imp 6146 83
= 6090 729
imp 6148 83
all 6149
imp 6150 83
imp 107 6151
imp 6147 6152
= 3672 2016
imp 6154 83
all 6155
imp 6156 83
+ 3378 1
= 6158 2338
imp 6159 83
all 6160
imp 6161 83
imp 107 6162
imp 6157 6163
all 6164
= 3727 111
imp 6166 83
all 6167
imp 6168 83
+ 3375 1
= 6170 147
imp 6171 83
all 6172
imp 6173 83
imp 107 6174
imp 6169 6175
all 6176
all 6177
spec 156 126 865
spec 6178 126 6179
spec 6165 1 6180
spec 6153 5 6181
spec 91 126 865
mp 4078 6182 6183
mp 203 6184 5768
mp 6117 6143 6185
= 442 111
= 2582 1
imp 6188 6126
spec 109 442 865
spec 6189 111 6190
mp 6187 6191 865
mp 6113 6186 6192
mp 6081 6109 6193
mp 5963 6077 6194
mp 5958 865 6195
intro 6196
= 731 126
imp 6198 83
all 6199
imp 6200 83
spec 6199 1 865
= 3878 4281
+ 1 729
= 6204 3762
= 729 126
imp 6205 6206
+ 1 3378
= 6208 13
= 3378 5
imp 6209 6210
all 6211
spec 46 565 865
spec 6212 111 6213
spec 6207 126 6214
= 730 1
+ 2582 565
+ 2605 729
= 6218 1
* 471 25
* 728 134
= 6221 1
= 6221 731
refl 6220
law 6224
subst 6223 25 5 865 6225
subst 6222 562 4281 865 6226
= 1 6221
* 728 112
+ 2605 731
= 6229 6230
* 2016 8
+ 2338 2340
= 6232 6233
all 6234
spec 74 471 865
spec 6235 17 6236
spec 6231 1 6237
subst 6228 6220 6217 6238 6225
subst 6219 6220 4281 6227 6239
= 730 6204
= 1 2605
refl 2582
law 6243
subst 6242 2582 126 865 6244
refl 3878
law 6246
subst 6241 126 2582 6245 6247
subst 6216 6217 4281 6240 6248
mp 6203 6215 6249
mp 5955 6202 6250
intro 6251
mp 6201 865 6252
intro 6253
gen 6254
mp 106 865 6255
intro 6256
dne 6257
mp 5958 865 6258
intro 6259
mp 199 6197 6260
intro 6261
dne 6262
mp 5958 865 6263
intro 6264
gen 6265
mp 5954 865 6266
intro 6267
dne 6268
mp 5920 865 6269
intro 6270
gen 6271
mp 406 865 6272
intro 6273
dne 6274
intro 6275
intro 6276
gen 6277
gen 6278
gen 6279
mp 420 5951 6280
intro 6281
spec 213 1 865
spec 212 0 6283
mp 401 6284 865
mp 96 6285 4681
intro 6286
gen 6287
mp 403 6282 6288
intro 6289
spec 1665 1 865
subst 327 5 383 865 1072
= 1416 1
= 1419 1
+ 1 55
= 1422 8
spec 56 1 865
refl 6295
law 6298
subst 6296 55 1 6297 6299
+ 1 1252
= 1419 6301
refl 1292
law 6303
subst 6302 55 1 6297 6304
subst 6294 6295 383 6300 6305
spec 1293 1 1299
subst 6293 1292 383 6306 6307
= 843 64
subst 6309 353 1205 1351 1610
subst 1530 1291 383 6308 6310
subst 1530 383 5 6292 6311
mp 388 6291 6312
intro 6313
mp 1667 865 6314
intro 6315
gen 6316
mp 386 865 6317
intro 6318
dne 6319
intro 6320
mp 392 865 6321
spec 1067 1 865
subst 1608 365 5 865 1610
subst 513 365 383 6311 6324
mp 384 6323 6325
intro 6326
mp 1069 865 6327
intro 6328
gen 6329
mp 390 865 6330
intro 6331
dne 6332
intro 6333
mp 393 6322 6334
intro 6335
gen 6336
mp 397 6290 6337
intro 6338
= 8 51
imp 6340 83
all 6341
imp 6342 83
spec 212 51 6283
spec 351 1 865
spec 350 51 6345
mp 374 865 865
intro 6347
intro 6348
mp 376 865 6349
intro 6350
dne 6351
spec 225 51 865
mp 360 6352 6353
mp 364 865 865
intro 6355
intro 6356
mp 372 6354 6357
intro 6358
dne 6359
mp 364 6346 6360
mp 6343 6344 6361
mp 219 6362 4686
intro 6363
intro 6364
gen 6365
gen 6366
mp 382 6339 6367
intro 6368
+ 1311 1
= 6370 1307
imp 6371 83
all 6372
imp 6373 83
= 4486 18
imp 6375 83
all 6376
imp 6377 83
imp 6378 4000
all 6379
spec 165 5 865
spec 6380 1 6381
spec 163 51 6382
= 168 1307
imp 6384 83
all 6385
imp 6386 83
= 6370 167
imp 6388 83
all 6389
imp 6390 83
+ 111 51
+ 6392 1
= 6393 227
imp 6394 83
all 6395
imp 6396 83
= 6393 5
imp 6398 83
all 6399
imp 6400 83
imp 1493 6401
imp 6397 6402
+ 126 51
+ 6404 1
= 6405 17
imp 6406 83
all 6407
imp 6408 83
= 6405 5
imp 6410 83
all 6411
imp 6412 83
imp 107 6413
imp 6409 6414
all 6415
spec 124 1307 865
spec 6416 6 6417
spec 6403 1413 6418
= 1307 6
imp 1313 6401
spec 109 1307 865
spec 6421 6 6422
= 1 167
refl 6
law 6425
subst 6424 6 1206 1330 6426
subst 1313 1206 6 6427 1310
mp 6420 6423 6428
mp 6391 6419 6429
= 7 1307
imp 6431 83
all 6432
imp 6433 83
imp 185 1493
imp 5209 6435
spec 3855 192 3856
spec 6436 1413 6437
mp 172 6438 865
= 192 1413
= 6 1
imp 6441 185
spec 109 192 865
spec 6442 1413 6443
= 1 1307
spec 15 1 865
spec 14 51 6446
refl 1413
law 6448
subst 6445 1413 215 6447 6449
= 1307 1
s 2532
= 1315 192
add0 1
law 6454
refl 6452
law 6456
subst 6453 2532 1 6455 6457
addS 1 0
law 6459
subst 6451 6452 192 6458 6460
subst 6445 1413 192 6461 6449
subst 6441 1413 215 6447 6462
subst 6441 215 1413 6450 6463
mp 6440 6444 6464
mp 6434 6439 6465
mp 6387 6430 6466
mp 6374 6383 6467
intro 6468
gen 6469
gen 6470
mp 352 6369 6471
intro 6472
= 250 126
imp 6474 83
imp 249 6475
imp 6476 83
imp 6477 83
all 6478
imp 6479 83
imp 6480 83
all 6481
imp 6482 83
imp 219 6483
spec 262 5 865
spec 6484 1 6485
mp 219 6486 4686
imp 321 83
all 6488
imp 6489 83
imp 4866 83
all 6491
imp 6492 83
spec 6491 1 865
imp 280 4866
imp 511 4892
all 6496
imp 4986 4919
all 6498
all 6499
spec 325 111 865
spec 6500 17 6501
spec 6497 5 6502
spec 6495 1 6503
mp 254 6504 865
mp 321 6494 6505
intro 6506
mp 6493 865 6507
intro 6508
gen 6509
mp 256 865 6510
intro 6511
dne 6512
mp 6490 865 6513
intro 6514
gen 6515
mp 259 6487 6516
intro 6517
dne 6518
mp 347 865 6519
intro 6520
= 5 5
imp 190 6522
+ 59 17
= 6524 17
imp 6525 83
all 6526
imp 6527 83
imp 6528 83
imp 185 6529
imp 6530 83
imp 219 6531
imp 6532 83
imp 6523 6533
imp 6534 83
spec 345 5 865
intro 1072
mp 6523 865 6537
spec 1734 1 1735
mp 219 6539 865
mp 1732 6540 4194
intro 6541
dne 6542
intro 6543
mp 6532 6538 6544
intro 6545
mp 6535 6536 6546
intro 6547
mp 347 865 6548
intro 6549
mp 191 6521 6550
intro 6551
dne 6552
gen 6553
gen 6554
mp 349 6473 6555
intro 6556
spec 1734 17 1735
= 215 167
imp 6559 83
all 6560
imp 6561 83
imp 185 219
imp 6562 6563
spec 2056 192 2057
spec 6564 17 6565
spec 2064 1 2065
mp 96 6567 4681
mp 225 6566 6568
mp 249 865 865
intro 6570
intro 6571
mp 253 865 6572
intro 6573
dne 6574
mp 249 6569 6575
mp 270 6558 6576
mp 2794 6577 5966
intro 6578
dne 6579
intro 6580
mp 308 865 6581
mp 249 865 6575
spec 312 5 865
mp 253 865 5001
intro 6585
dne 6586
mp 251 6584 6587
intro 6588
mp 314 6583 6589
intro 6590
intro 6591
mp 318 6582 6592
intro 6593
intro 6594
gen 6595
gen 6596
gen 6597
gen 6598
mp 326 6557 6599
intro 6600
imp 4805 83
imp 511 83
all 6603
imp 6604 83
imp 2193 6605
imp 6606 83
imp 2189 6607
imp 6608 83
imp 6609 83
all 6610
imp 6611 83
spec 6610 5 865
imp 280 4976
imp 511 4880
all 6615
imp 4986 4906
all 6617
all 6618
spec 291 111 865
spec 6619 17 6620
spec 6616 5 6621
spec 6614 1 6622
mp 254 6623 865
mp 287 6613 6624
intro 6625
mp 6612 865 6626
intro 6627
gen 6628
mp 256 865 6629
intro 6630
dne 6631
mp 6602 865 6632
intro 6633
gen 6634
mp 259 6487 6635
intro 6636
dne 6637
mp 304 865 6638
intro 6639
imp 190 2467
+ 2522 1
= 6642 17
imp 6643 83
imp 332 6644
imp 6645 83
imp 6646 83
all 6647
imp 6648 83
imp 219 6649
imp 6650 83
imp 6641 6651
imp 6652 83
spec 302 0 865
mp 6641 865 2519
mp 6650 6655 6544
intro 6656
mp 6653 6654 6657
intro 6658
mp 304 865 6659
intro 6660
mp 191 6640 6661
intro 6662
dne 6663
gen 6664
gen 6665
mp 306 6601 6666
intro 6667
mp 266 865 6581
spec 281 1 865
mp 254 6670 865
intro 6671
intro 6672
mp 284 6669 6673
intro 6674
intro 6675
gen 6676
gen 6677
gen 6678
gen 6679
mp 292 6668 6680
intro 6681
spec 220 1 865
mp 219 6683 865
imp 4799 83
all 6685
imp 6686 83
imp 4811 83
all 6688
imp 6689 83
subst 327 5 192 865 1072
= 7 167
imp 6692 83
all 6693
imp 6694 83
+ 5229 5
= 6696 126
imp 6697 83
all 6698
imp 6699 83
imp 6700 83
imp 6695 6701
imp 6702 83
imp 6703 83
all 6704
spec 244 1 865
spec 243 17 6706
= 7 469
imp 6708 83
all 6709
imp 6710 83
+ 5240 1
= 6712 471
imp 6713 83
imp 6711 6714
imp 6715 83
imp 6716 83
all 6717
imp 6718 83
imp 6719 83
all 6720
imp 6721 83
= 7 472
imp 6723 83
all 6724
imp 6725 83
+ 477 1
= 6727 728
imp 6728 83
imp 6726 6729
imp 6730 83
imp 6731 83
all 6732
imp 6733 83
imp 6734 83
all 6735
imp 6736 83
spec 6735 1 865
= 168 227
imp 6739 83
all 6740
imp 6741 83
imp 6742 6698
imp 6743 83
spec 6717 5 865
mp 6742 865 865
mp 6697 6746 865
intro 6747
mp 6744 6745 6748
intro 6749
mp 6719 6738 6750
intro 6751
mp 6737 865 6752
intro 6753
gen 6754
mp 6699 865 6755
intro 6756
dne 6757
intro 6758
mp 6700 865 865
intro 6760
intro 6761
mp 6702 865 6762
intro 6763
dne 6764
mp 6700 6759 6765
intro 6766
mp 6695 865 865
intro 6768
intro 6769
mp 6702 865 6770
intro 6771
dne 6772
mp 6695 6767 6773
intro 6774
mp 6703 6775 865
mp 6722 865 6776
intro 6777
gen 6778
mp 6705 6707 6779
intro 6780
dne 6781
subst 6690 192 5 6691 6782
mp 6687 865 6783
intro 6784
gen 6785
mp 195 6684 6786
intro 6787
dne 6788
intro 6789
gen 6790
gen 6791
mp 263 6682 6792
intro 6793
= 233 167
imp 6795 83
all 6796
imp 6797 83
imp 6798 83
imp 231 6799
imp 6800 83
imp 6801 83
all 6802
imp 6803 83
imp 243 6804
all 6805
= 6696 0
imp 6807 83
all 6808
imp 6809 83
imp 6810 83
imp 6695 6811
imp 6812 83
imp 6813 83
all 6814
imp 6815 83
ind 243
+ 58 0
= 6818 0
imp 6819 83
all 6820
imp 6821 83
imp 6822 83
imp 225 6823
imp 6824 83
spec 6814 0 865
spec 225 1 865
mp 225 865 6827
* 192 0
+ 6829 0
= 6830 0
spec 6820 0 865
* 6 0
+ 6833 0
= 6834 1
mul0 192
law 6836
add0 6829
law 6838
subst 6835 6829 0 6837 6839
mp 6831 6832 6840
intro 6841
mp 6822 6828 6842
intro 6843
mp 6825 6826 6844
intro 6845
mp 6816 6817 6846
+ 480 5
= 6848 227
imp 6849 83
all 6850
imp 6851 83
imp 6852 83
imp 6711 6853
imp 6854 83
imp 6855 83
all 6856
imp 6857 83
mp 237 865 865
intro 6859
intro 6860
mp 239 865 6861
intro 6862
dne 6863
* 472 1
+ 6865 5
= 6866 469
imp 6867 83
all 6868
imp 6869 83
imp 6870 83
imp 6726 6871
imp 6872 83
imp 6873 83
all 6874
imp 6875 83
= 6 227
imp 6877 83
s 167
+ 6879 1
= 6880 469
imp 6881 83
all 6882
imp 6883 83
+ 480 167
= 6885 227
imp 6886 83
all 6887
imp 6888 83
imp 6889 83
imp 6884 6890
imp 6891 83
spec 6874 6 865
= 168 469
imp 6894 83
all 6895
imp 6896 83
imp 1306 83
s 227
+ 6899 1
= 6900 5
imp 6901 83
all 6902
imp 6903 83
imp 6898 6904
imp 1493 6905
spec 209 6 865
spec 6906 227 6907
mp 6897 6908 865
mp 6878 6909 865
mp 6884 865 6910
+ 232 6
= 6912 167
spec 6887 1 865
+ 477 167
= 6915 1
s 233
+ 477 17
s 6918
= 6919 192
refl 6917
law 6921
subst 6920 233 17 865 6922
addS 232 5
law 6924
subst 6916 6917 167 6923 6925
mp 6913 6914 6926
intro 6927
mp 6889 6911 6928
intro 6929
mp 6892 6893 6930
intro 6931
mp 6876 865 6932
intro 6933
+ 480 0
= 6935 227
imp 6936 83
all 6937
imp 6938 83
imp 6939 83
imp 2047 6940
imp 6941 83
spec 6874 0 865
spec 225 111 865
mp 2047 865 6944
* 227 192
+ 6946 0
= 6947 167
spec 6937 192 865
+ 5656 0
= 6950 1
+ 232 227
= 5499 1
+ 64 1
+ 64 167
= 6954 6955
= 1 469
subst 6424 6 227 865 6426
refl 227
law 6959
subst 6957 227 6 6958 6960
+ 58 6
refl 6962
law 6963
subst 6956 6 227 6961 6964
subst 6953 6912 167 6926 6965
mulS 227 1
law 6967
add0 6946
law 6969
subst 6951 6946 6952 6968 6970
subst 6951 6952 167 6966 6971
mp 6948 6949 6972
intro 6973
mp 6939 6945 6974
intro 6975
mp 6942 6943 6976
intro 6977
mp 6876 865 6978
intro 6979
mp 6878 6934 6980
intro 6981
dne 6982
mp 6876 865 6983
intro 6984
gen 6985
mp 236 6864 6986
intro 6987
dne 6988
intro 6989
mp 231 865 865
intro 6991
intro 6992
mp 239 865 6993
intro 6994
dne 6995
mp 231 6990 6996
mp 6858 865 6997
intro 6998
gen 6999
mp 242 865 7000
intro 7001
dne 7002
intro 7003
gen 7004
mp 6806 6847 7005
gen 7006
mp 245 6794 7007
intro 7008
gen 6568
mp 226 7009 7010
intro 7011
spec 197 1 865
mp 191 7013 6542
intro 7014
gen 7015
mp 221 7012 7016
intro 7017
spec 3855 1 3856
spec 3909 5 7019
imp 514 1493
imp 120 7021
spec 209 5 865
spec 7022 1 7023
mp 107 7024 865
mp 186 7025 865
mp 185 7020 7026
mp 203 7027 865
mp 3934 3935 7028
intro 7029
dne 7030
intro 7031
intro 7032
gen 7033
gen 7034
mp 214 7018 7035
intro 7036
mp 191 7013 865
= 470 111
imp 7039 83
all 7040
imp 7041 83
spec 7040 1 865
+ 469 5
= 7044 1
= 1 132
refl 134
law 7047
subst 7046 134 17 865 7048
subst 307 17 134 7049 5965
= 7044 127
+ 51 3469
+ 111 192
+ 126 6
= 1 7054
= 7054 1
+ 111 215
+ 126 1206
= 7058 1
+ 51 112
+ 51 4068
= 7061 215
spec 3763 1 3764
refl 7060
law 7064
subst 7062 112 3469 7063 7065
+ 126 215
+ 51 127
= 7067 7068
+ 471 8
+ 5 3412
= 7070 7071
all 7072
spec 34 111 865
spec 7073 51 7074
spec 7069 1 7075
subst 7059 7060 7052 7066 7076
= 7054 127
refl 7053
law 7079
subst 7078 192 215 6463 7080
subst 7056 7057 7052 7077 7081
subst 7055 7053 7052 7082 7080
+ 51 111
+ 7084 1
+ 51 126
+ 7086 5
= 7087 1
+ 7086 1
= 7089 7068
spec 1237 111 1238
spec 7090 1 7091
subst 7088 7060 7052 7066 7092
= 7044 13
= 469 1
spec 3763 51 3764
= 1 6404
= 6404 1
s 3262
s 4322
= 7100 192
refl 7099
law 7102
subst 7101 3262 111 3264 7103
addS 111 0
law 7105
subst 7098 7099 227 7104 7106
refl 6392
law 7108
subst 7097 6392 227 7107 7109
subst 7095 6392 7084 7096 7110
refl 492
law 7112
subst 7094 227 7084 7111 7113
subst 7045 7085 7052 7093 7114
subst 7045 7052 7053 7083 7115
subst 7051 192 5 6691 7116
subst 7045 134 17 7050 7117
mp 1910 7043 7118
intro 7119
mp 7042 865 7120
intro 7121
gen 7122
mp 195 7038 7123
intro 7124
dne 7125
mp 1913 865 7126
intro 7127
= 111 112
subst 7129 0 1 4194 4200
subst 4186 25 5 865 7130
mp 37 865 7131
intro 7132
dne 7133
mp 1913 865 7134
intro 7135
mp 191 7128 7136
intro 7137
dne 7138
mp 1913 865 7139
intro 7140
gen 7141
mp 106 865 7142
intro 7143
dne 7144
intro 7145
intro 7146
gen 7147
gen 7148
mp 210 7037 7149
intro 7150
imp 185 83
= 8 167
imp 7153 83
all 7154
imp 7155 83
imp 7152 7156
all 7157
imp 205 7158
all 7159
imp 96 83
imp 7161 401
all 7162
ind 205
mp 96 865 4681
intro 7165
dne 7166
intro 7167
gen 7168
mp 7163 7164 7169
= 25 227
imp 7171 83
all 7172
imp 7173 83
= 8 469
imp 7175 83
all 7176
imp 7177 83
spec 174 1 865
spec 173 17 7179
imp 3846 83
imp 7181 5218
spec 7182 1 865
imp 3846 5177
spec 174 17 865
spec 7184 1 7185
mp 120 7186 865
subst 2051 192 5 6691 7187
mp 1913 865 7188
intro 7189
mp 3970 7183 7190
mp 3815 7180 7191
subst 7178 192 5 6691 7192
mp 7174 865 7193
intro 7194
gen 7195
mp 195 7038 7196
intro 7197
dne 7198
mp 7156 865 7199
intro 7200
= 8 227
imp 7202 83
all 7203
imp 7204 83
spec 96 6 865
subst 7205 0 1 4194 7206
mp 7156 865 7207
intro 7208
mp 191 7201 7209
intro 7210
dne 7211
intro 7212
gen 7213
intro 7214
gen 7215
mp 7160 7170 7216
mp 206 7151 7217
intro 7218
= 192 0
imp 7220 83
= 6 192
imp 7222 83
all 7223
imp 7224 83
imp 7221 7225
imp 197 7226
all 7227
imp 2467 83
= 0 192
imp 7230 83
all 7231
imp 7232 83
imp 7229 7233
ind 197
mp 2467 865 2518
intro 7236
dne 7237
intro 7238
mp 7234 7235 7239
= 192 192
spec 7223 1 865
refl 192
law 7243
mp 7241 7242 7244
intro 7245
intro 7246
intro 7247
gen 7248
mp 7228 7240 7249
mp 198 7219 7250
intro 7251
mp 185 7020 865
spec 109 1 865
spec 108 5 7254
mp 355 7255 3233
mp 203 7253 7256
mp 3934 3935 7257
intro 7258
intro 7259
gen 7260
gen 7261
mp 189 7252 7262
intro 7263
nz 1
law 7265
+ 5 192
= 7267 1314
+ 1 6
= 7269 2532
= 6 0
imp 7270 7271
+ 1 167
= 7273 13
= 167 5
imp 7274 7275
all 7276
spec 46 192 865
spec 7277 0 7278
spec 7272 5 7279
+ 17 6
= 7281 1
+ 167 5
= 7283 1
subst 7284 5 1314 4293 865
+ 51 13
= 1 7283
+ 1208 5
= 7288 1
+ 51 18
= 7290 215
refl 1235
law 7292
subst 7291 8 13 5942 7293
spec 1233 1 1239
subst 7289 1235 7286 7294 7295
= 7283 13
refl 7
law 7298
subst 7297 6 1206 1330 7299
subst 7284 1234 7286 7296 7300
subst 7287 7 7286 7301 7299
+ 5 215
+ 17 1206
= 7304 1
spec 1221 1 1227
subst 7305 1235 7286 7294 7306
= 7281 25
refl 7267
law 7309
subst 7308 192 215 6463 7310
subst 7282 7303 7286 7307 7311
subst 7282 7286 7 7302 7312
subst 7282 7 1314 7285 7313
mp 7268 7280 7314
mp 7220 7266 7315
mp 83 865 7316
intro 7317
gen 7318
mp 178 865 7319
intro 7320
dne 7321
intro 7322
gen 7323
mp 181 7264 7324
intro 7325
spec 5207 1 865
+ 227 5
= 7328 192
subst 327 5 25 4172 1072
= 7328 1
+ 51 42
s 25
s 134
= 1 7334
= 7334 1
+ 42 51
+ 623 51
= 7338 1
+ 1 1208
= 7303 1235
spec 34 1 865
spec 33 51 7342
spec 7341 17 7343
+ 1 1311
+ 5 6392
= 7346 8
spec 3470 51 3471
refl 7345
law 7349
subst 7347 1311 1208 7348 7350
= 3936 1223
spec 23 1 865
spec 22 17 7353
spec 7352 51 7354
subst 7339 7345 7340 7351 7355
subst 7339 7340 7332 7344 7356
s 42
= 1 7338
+ 42 0
s 7360
+ 623 0
s 7362
= 7363 192
add0 42
law 7365
refl 7361
law 7367
subst 7364 7360 42 7366 7368
addS 42 0
law 7370
subst 7339 7361 7358 7369 7371
refl 7337
law 7373
subst 7359 7337 7358 7372 7374
= 7334 192
refl 7333
law 7377
subst 7376 25 42 3472 7378
subst 7336 7358 7337 7375 7379
subst 7336 7337 7332 7357 7380
subst 7335 7333 7332 7381 7378
+ 7084 5
= 7383 1
+ 51 134
= 7385 215
refl 1220
law 7387
subst 7386 25 42 3472 7388
= 7085 7060
spec 1237 17 1238
spec 7390 1 7391
subst 7384 1220 7332 7389 7392
= 7328 13
= 227 1
= 1 6392
= 6392 1
= 7099 192
refl 1317
law 7399
subst 7398 1316 17 3253 7400
addS 17 0
law 7402
subst 7397 1317 167 7401 7403
refl 1311
law 7405
subst 7396 1311 167 7404 7406
subst 7395 1311 1208 7348 7407
refl 168
law 7409
subst 7394 167 1208 7408 7410
subst 7331 1232 7332 7393 7411
subst 7331 7332 7333 7382 7412
subst 7329 25 5 7330 7413
mp 169 7327 7414
intro 7415
mp 5209 865 7416
intro 7417
gen 7418
mp 106 865 7419
intro 7420
dne 7421
intro 7422
gen 7423
gen 7424
mp 175 7326 7425
intro 7426
spec 129 1 865
+ 112 5
= 7429 18
= 4486 112
= 4068 111
imp 7431 7432
= 4080 8
= 4079 5
imp 7434 7435
all 7436
spec 40 112 865
spec 7437 17 7438
spec 7433 5 7439
+ 4068 17
= 7441 1
+ 1 623
+ 132 5
= 1 7444
= 7444 1
+ 561 5
= 7447 1
+ 5 3469
spec 1225 1 1226
spec 32 111 7450
+ 17 4068
= 7452 25
refl 1223
law 7454
subst 7453 112 3469 7063 7455
+ 17 127
= 3945 7457
spec 1379 111 1380
spec 7458 1 7459
subst 7448 1223 7449 7456 7460
subst 7448 7449 7443 7451 7461
= 7444 13
refl 158
law 7464
subst 7463 134 623 3765 7465
subst 7446 3936 7443 7462 7466
subst 7445 158 7443 7467 7465
+ 3469 5
+ 3820 17
= 7470 1
+ 1 134
+ 5 132
= 7473 8
refl 7472
law 7475
subst 7474 134 623 3765 7476
+ 3820 1
= 7478 4469
spec 22 111 7353
spec 7479 5 7480
subst 7471 7472 7443 7477 7481
= 7441 42
refl 7429
law 7484
subst 7483 112 3469 7063 7485
subst 7442 7469 7443 7482 7486
subst 7442 7443 158 7468 7487
subst 7442 158 18 865 7488
mp 7430 7440 7489
mp 113 7428 7490
intro 7491
mp 131 865 7492
intro 7493
gen 7494
mp 161 865 7495
intro 7496
dne 7497
intro 7498
gen 7499
gen 7500
gen 7501
mp 166 7427 7502
intro 7503
* 471 111
+ 7505 1
= 7506 145
imp 7507 83
all 7508
imp 7509 83
* 728 126
+ 7511 1
= 7512 7505
imp 7513 83
all 7514
imp 7515 83
* 5 111
+ 7517 444
+ 7505 7518
= 7519 145
spec 7514 7518 865
* 17 126
+ 7522 64
+ 7511 7523
= 7524 4379
= 1 4093
refl 4081
law 7527
subst 7526 4081 126 865 7528
subst 996 126 4081 7529 5337
* 4093 5
+ 7522 7531
+ 7511 7532
* 4093 1
= 7533 7534
= 1 4068
refl 112
law 7537
subst 7536 112 17 865 7538
subst 307 17 112 7539 5965
= 7533 1
* 111 471
+ 7517 7542
+ 4453 7543
+ 64 7544
* 4081 112
* 4093 4068
= 1 7547
= 7547 1
* 3827 3469
+ 17 728
* 7551 3820
= 7552 1
+ 64 7517
+ 4453 7542
+ 7554 7555
* 5 17
+ 7557 7522
* 126 728
+ 4459 7559
+ 7558 7560
= 7561 1
+ 7517 7555
+ 64 7563
+ 7522 7560
+ 7557 7565
+ 7557 1
= 7566 7567
+ 7522 4464
+ 7522 1
+ 4459 7570
= 7569 7571
+ 7542 8
+ 7542 1
+ 5 7574
= 7573 7575
all 7576
spec 34 7517 865
spec 7577 4453 7578
spec 7572 7542 7579
refl 7564
law 7581
subst 7568 7563 7544 7580 7582
+ 7558 1
+ 7557 7570
= 7584 7585
* 17 111
+ 7587 5
+ 7588 1
+ 7587 8
= 7589 7590
all 7591
spec 23 64 865
spec 7592 7517 7593
spec 7586 7555 7594
subst 7562 7564 7545 7583 7595
* 5 3469
* 471 3469
+ 7597 7598
* 17 3820
* 728 3820
+ 7600 7601
= 7602 1
+ 7554 7598
+ 7558 7601
= 7605 7584
= 7601 1
+ 565 7505
+ 729 7511
= 7609 1
+ 4453 7505
+ 4459 7511
= 7612 4464
spec 4496 111 4497
refl 7611
law 7615
subst 7613 7505 7542 7614 7616
+ 1 7511
= 7609 7618
refl 7608
law 7620
subst 7619 565 4453 4498 7621
subst 7610 7611 7555 7617 7622
* 728 8
+ 729 731
= 7624 7625
spec 6235 1 6236
spec 7626 111 7627
subst 7607 7608 7555 7623 7628
refl 7604
law 7630
subst 7606 7598 7555 7629 7631
+ 1 7601
= 7602 7633
= 7600 1
+ 59 7517
+ 69 7522
+ 1 7522
= 7637 7638
= 70 1435
spec 66 5 865
spec 7640 1 7641
refl 7636
law 7643
subst 7639 59 64 7642 7644
* 111 8
+ 147 309
= 7646 7647
all 7648
spec 74 5 865
spec 7649 1 7650
spec 72 111 7651
subst 7635 7636 7554 7645 7652
refl 7599
law 7654
subst 7634 7597 7554 7653 7655
subst 7603 7604 7556 7632 7656
* 7551 1
+ 70 731
= 7658 7659
* 134 1
+ 309 59
= 7661 7662
all 7663
spec 80 5 865
spec 7664 471 7665
spec 7660 3469 7666
subst 7553 7599 7556 7657 7667
subst 7553 7556 7545 7596 7668
* 3827 112
* 7551 4068
= 7671 7658
refl 7670
law 7673
subst 7672 112 3469 7063 7674
* 1 4068
= 7547 7676
spec 3542 5 3543
refl 7546
law 7679
subst 7677 4081 3827 7678 7680
subst 7549 7670 7550 7675 7681
subst 7549 7550 7545 7669 7682
subst 7548 7546 7545 7683 7680
+ 4453 7517
+ 64 7685
+ 7542 7686
+ 4459 7522
+ 7557 7688
+ 7559 7689
= 7690 1
+ 7542 7685
+ 64 7692
+ 7559 7688
+ 7557 7694
= 7695 7567
= 7694 1
+ 7542 7517
+ 4453 7698
+ 7559 7522
+ 4459 7700
= 7701 4464
+ 7559 1
+ 1 7559
= 7703 7704
spec 15 7542 865
spec 7705 7517 7706
refl 7699
law 7708
subst 7702 7698 7543 7707 7709
+ 7559 4464
+ 4459 7703
= 7711 7712
* 471 2016
+ 7714 8
+ 7714 1
+ 5 7716
= 7715 7717
all 7718
spec 34 7542 865
spec 7719 4453 7720
spec 7713 7517 7721
subst 7697 7699 7544 7710 7722
refl 7693
law 7724
subst 7696 7692 7544 7723 7725
+ 7559 7567
+ 7557 7703
= 7727 7728
spec 7719 64 7720
spec 7729 7685 7730
subst 7691 7693 7545 7726 7731
* 4081 1
+ 7517 7733
+ 7542 7734
+ 7559 7532
= 7736 7703
= 7532 1
+ 64 4453
+ 7517 7739
+ 7557 4459
+ 7522 7741
= 7742 1
+ 7517 4453
+ 64 7744
+ 7522 4459
+ 7557 7746
= 7747 7567
= 7570 7638
spec 15 7517 865
spec 7749 4453 7750
refl 7745
law 7752
subst 7748 7744 7685 7751 7753
+ 7522 7567
= 7755 7585
spec 7577 64 7578
spec 7756 4453 7757
subst 7743 7745 7686 7754 7758
= 7532 7570
= 7531 1
* 3827 1
* 7551 5
= 7763 1
+ 59 565
+ 69 729
= 7766 1
+ 64 565
+ 7557 729
= 7769 7567
refl 7768
law 7771
subst 7770 565 4453 4498 7772
= 7766 6204
refl 7765
law 7775
subst 7774 59 64 7642 7776
subst 7767 7768 7739 7773 7777
spec 7660 1 7666
subst 7764 7765 7739 7778 7779
= 7531 64
refl 7733
law 7782
subst 7781 4081 3827 7678 7783
subst 7761 7762 7739 7780 7784
refl 7734
law 7786
subst 7760 7733 7739 7785 7787
subst 7738 7740 7686 7759 7788
refl 7735
law 7790
subst 7737 7734 7686 7789 7791
+ 1 7532
= 7533 7793
+ 7505 7734
refl 7795
law 7796
subst 7794 7505 7542 7614 7797
subst 7541 7735 7687 7792 7798
subst 7541 7687 7545 7732 7799
subst 7541 7545 7546 7684 7800
subst 7535 112 17 7540 7801
subst 7525 4081 126 7530 7802
mp 7520 7521 7803
intro 7804
mp 7516 865 7805
intro 7806
gen 7807
mp 115 865 7808
intro 7809
dne 7810
mp 7510 865 7811
intro 7812
gen 7813
mp 130 865 7814
intro 7815
dne 7816
intro 7817
intro 7818
gen 7819
gen 7820
gen 7821
gen 7822
mp 157 7504 7823
intro 7824
+ 471 111
+ 7826 1
= 7827 132
imp 7828 83
all 7829
imp 7830 83
+ 728 126
+ 7832 1
= 7833 7826
imp 7834 83
all 7835
imp 7836 83
+ 7826 8
= 7838 132
spec 7835 8 865
+ 7832 18
= 7841 3469
= 7841 4094
= 7841 1
+ 5 4417
+ 1 7845
+ 4081 112
+ 4093 4068
= 1 7848
= 7848 1
+ 3827 3469
+ 7551 3820
= 7852 1
+ 1 4417
+ 5 7854
spec 32 4417 7450
+ 471 3469
+ 5 7857
+ 728 3820
+ 17 7859
= 7860 25
= 7859 1
+ 1 7826
+ 5 7832
= 7864 8
spec 3542 111 3543
refl 7863
law 7867
subst 7865 7826 4417 7866 7868
+ 2016 8
+ 5 3672
= 7870 7871
all 7872
spec 34 471 865
spec 7873 1 7874
spec 3426 111 7875
subst 7862 7863 7854 7869 7876
refl 7858
law 7878
subst 7861 7857 7854 7877 7879
+ 7551 1
+ 17 3424
= 7881 7882
spec 1379 471 1380
spec 7883 3469 7884
subst 7853 7858 7855 7880 7885
subst 7853 7855 7846 7856 7886
+ 3827 112
+ 7551 4068
= 7889 7881
refl 7888
law 7891
subst 7890 112 3469 7063 7892
+ 1 4068
= 7848 7894
refl 7847
law 7896
subst 7895 4081 3827 7678 7897
subst 7850 7888 7851 7893 7898
subst 7850 7851 7846 7887 7899
subst 7849 7847 7846 7900 7897
+ 4417 13
+ 4427 3907
= 7903 1
+ 1 3827
+ 111 7905
+ 5 7551
+ 126 7907
= 7908 1
+ 111 3827
+ 1 7910
+ 126 7551
+ 5 7912
= 7913 8
+ 126 25
= 7915 7457
spec 7073 5 7074
spec 7916 471 7917
refl 7911
law 7919
subst 7914 7910 7845 7918 7920
spec 7073 1 7074
spec 4470 3827 7922
subst 7909 7911 7846 7921 7923
+ 471 13
+ 111 7925
+ 728 3907
+ 126 7927
= 7928 127
= 7927 1
+ 1 4081
+ 5 4093
= 7932 8
refl 7931
law 7934
subst 7933 4081 3827 7678 7935
spec 3426 5 7875
subst 7930 7931 7905 7936 7937
refl 7926
law 7939
subst 7929 7925 7905 7938 7940
+ 4427 1
+ 126 3424
= 7942 7943
= 5990 7070
all 7945
spec 23 111 865
spec 7946 471 7947
spec 7944 13 7948
subst 7904 7926 7906 7941 7949
subst 7904 7906 7846 7924 7950
+ 4417 8
+ 4427 18
= 7953 7942
refl 7952
law 7955
subst 7954 8 13 5942 7956
+ 1 18
= 7841 7958
refl 7838
law 7960
subst 7959 7826 4417 7866 7961
subst 7844 7952 7902 7957 7962
subst 7844 7902 7846 7951 7963
subst 7844 7846 7847 7901 7964
subst 7843 112 17 7540 7965
subst 7842 4081 126 7530 7966
mp 7839 7840 7967
intro 7968
mp 7837 865 7969
intro 7970
gen 7971
mp 115 865 7972
intro 7973
dne 7974
mp 7831 865 7975
intro 7976
gen 7977
mp 130 865 7978
intro 7979
dne 7980
intro 7981
intro 7982
gen 7983
gen 7984
gen 7985
gen 7986
mp 144 7825 7987
intro 7988
= 4468 17
spec 4768 8 865
+ 471 18
= 7992 1
= 7992 13
= 1 4079
refl 4068
law 7996
subst 7995 4068 111 865 7997
refl 111
law 7999
subst 968 111 4068 7998 8000
+ 1 3820
+ 4079 5
= 1 8003
= 8003 1
+ 3957 5
= 8006 1
+ 5 3762
spec 32 126 7450
+ 17 4081
= 8010 25
spec 3414 1 3415
refl 4469
law 8013
subst 8011 127 3762 8012 8014
+ 17 3412
= 3958 8016
spec 1379 126 1380
spec 8017 1 8018
subst 8007 4469 8008 8015 8019
subst 8007 8008 8002 8009 8020
= 8003 13
spec 3414 5 3415
refl 4486
law 8024
subst 8022 4068 3820 8023 8025
subst 8005 7478 8002 8021 8026
subst 8004 4486 8002 8027 8025
+ 126 13
+ 471 3907
= 8030 1
+ 5 4079
= 8032 8
refl 7894
law 8034
subst 8033 4068 3820 8023 8035
spec 3427 1 3428
spec 7072 5 8037
subst 8031 7894 8002 8036 8038
= 7992 3412
refl 4468
law 8041
subst 8040 8 13 5942 8042
subst 7993 8029 8002 8039 8043
subst 7993 8002 4486 8028 8044
subst 7994 4068 111 8001 8045
subst 7993 112 17 7540 8046
mp 7990 7991 8047
intro 8048
mp 4770 865 8049
intro 8050
gen 8051
mp 115 865 8052
intro 8053
dne 8054
mp 4000 865 8055
intro 8056
gen 8057
mp 115 865 8058
intro 8059
dne 8060
intro 8061
intro 8062
gen 8063
gen 8064
gen 8065
mp 125 7989 8066
intro 8067
= 1314 1
spec 105 0 865
= 1316 1
subst 8071 5 1 865 1320
mp 8069 8070 8072
intro 8073
intro 8074
gen 8075
gen 8076
mp 110 8068 8077
intro 8078
= 1413 192
spec 99 51 865
= 1 6
subst 8082 192 215 6463 7244
subst 6451 215 192 8083 6447
mp 8080 8081 8084
intro 8085
gen 8086
mp 102 8079 8087
intro 8088
spec 94 1 865
mp 3 8090 5009
intro 8091
gen 8092
mp 97 8089 8093
intro 8094
= 2532 1
spec 89 0 865
mp 8096 8097 6455
intro 8098
gen 8099
mp 92 8095 8100
intro 8101
* 1 0
= 8103 0
spec 84 0 865
mul0 1
law 8106
mp 8104 8105 8107
intro 8108
gen 8109
mp 87 8102 8110
intro 8111
* 596 5
= 8113 1
* 1 18
* 5 596
= 8116 1
+ 1435 64
+ 7517 7557
= 8119 1
+ 70 64
+ 147 7557
= 8122 4644
spec 66 1 865
spec 65 5 8124
refl 8121
law 8126
subst 8123 64 59 8125 8127
+ 1 7557
= 8119 8129
spec 65 17 8124
refl 8118
law 8132
subst 8130 1435 70 8131 8133
subst 8120 8121 77 8128 8134
* 5 112
+ 7517 59
= 8136 8137
spec 74 1 865
spec 73 17 8139
spec 8138 5 8140
subst 8117 8118 77 8135 8141
* 596 1
* 1 596
= 8143 8144
spec 66 18 865
spec 8145 1 8146
subst 8114 8115 77 8142 8147
gen 8148
gen 8149
gen 8150
mp 81 8112 8151
intro 8152
* 17 7267
* 17 192
+ 69 8155
= 8154 8156
imp 72 8157
all 8158
* 5 2532
+ 59 2522
= 8160 8161
ind 72
* 17 1314
= 8164 1
= 69 1
+ 59 0
+ 69 0
= 8168 250
= 1 2526
refl 2522
law 8171
subst 8170 2522 0 2535 8172
refl 8167
law 8174
subst 8169 0 2522 8173 8175
= 1 8168
add0 59
law 8178
subst 8177 8167 59 8179 8175
subst 8166 8167 8161 8176 8180
= 8164 70
refl 8160
law 8183
subst 8182 2532 1 6455 8184
subst 8165 59 8161 8181 8185
mp 8162 8163 8186
* 111 7281
= 8188 1
* 17 9
s 18
* 111 8191
= 8192 1
+ 68 17
* 111 18
+ 8195 111
= 8196 1
+ 71 17
+ 275 147
+ 8199 111
= 8200 1
+ 70 17
+ 69 8202
+ 147 111
+ 275 8204
= 8205 276
* 111 6
= 1 8207
mulS 17 1
law 8209
refl 8155
law 8211
subst 8208 8155 8202 8210 8212
refl 8203
law 8214
subst 8206 8202 8155 8213 8215
+ 8199 1
+ 275 4644
= 8217 8218
+ 5055 1
+ 497 8
= 8220 8221
all 8222
spec 23 69 865
spec 8223 70 8224
spec 8219 17 8225
subst 8201 8203 8156 8216 8226
= 8196 3469
refl 8194
law 8229
subst 8228 68 71 865 8230
subst 8197 8198 8156 8227 8231
mulS 17 8
law 8233
subst 8193 8194 8156 8232 8234
= 8188 309
addS 5 1
law 8237
refl 8154
law 8239
subst 8236 7267 9 8238 8240
subst 8189 8190 8156 8235 8241
intro 8242
gen 8243
mp 8159 8187 8244
gen 8245
gen 8246
mp 75 8153 8247
intro 8248
* 5 192
* 192 5
= 8250 8251
imp 65 8252
all 8253
= 8103 48
ind 65
= 2522 1
= 1 675
refl 48
law 8259
subst 8258 48 0 3255 8260
subst 8257 0 48 8261 8107
mp 8255 8256 8262
* 17 6
= 8264 1
+ 59 5
+ 69 17
= 8267 1
+ 64 5
* 6 17
= 1 8270
spec 62 1 865
spec 61 5 8272
refl 8251
law 8274
subst 8271 8251 8269 8273 8275
= 8267 42
refl 8266
law 8278
subst 8277 59 64 865 8279
subst 8268 8269 8251 8276 8280
mulS 5 1
law 8282
subst 8265 8266 8251 8281 8283
intro 8284
gen 8285
mp 8254 8263 8286
gen 8287
mp 67 8249 8288
intro 8289
* 6 192
+ 8250 192
= 8291 8292
imp 61 8293
all 8294
+ 8103 0
= 6829 8296
ind 61
= 6833 1
= 1 2523
add0 8103
law 8301
refl 8296
law 8303
subst 8300 8296 8103 8302 8304
= 1 2522
refl 8103
law 8307
subst 8306 8103 0 8107 8308
subst 1732 8103 8296 8305 8309
subst 8299 0 8296 8310 6837
mp 8297 8298 8311
* 167 6
= 8313 1
+ 5226 167
= 8315 1
+ 60 6
+ 69 5
+ 8318 167
= 8319 1
+ 60 5
s 8321
+ 8318 17
s 8323
= 8324 1
+ 8266 1
s 8326
+ 8267 5
s 8328
= 8329 1
+ 8266 192
+ 8267 6
= 8332 7269
= 1 8264
refl 8250
law 8335
subst 8334 8250 8266 8283 8336
refl 8331
law 8338
subst 8333 8266 8250 8337 8339
= 1 8332
addS 8266 1
law 8342
subst 8341 8331 8327 8343 8339
subst 8330 8331 8292 8340 8344
= 8324 192
+ 8318 1
+ 250 5
= 8347 8348
+ 5007 1
+ 276 5
= 8350 8351
all 8352
spec 29 59 865
spec 8353 1 8354
spec 8349 5 8355
refl 8322
law 8357
subst 8346 8321 8326 8356 8358
subst 8325 8327 8292 8345 8359
addS 60 5
law 8361
subst 8320 8322 8292 8360 8362
= 8315 7273
subst 8364 58 60 865 6964
subst 8316 8317 8292 8363 8365
mulS 6 1
law 8367
subst 8314 6962 8292 8366 8368
intro 8369
gen 8370
mp 8295 8312 8371
gen 8372
mp 63 8290 8373
intro 8374
* 51 192
= 8376 192
imp 56 8377
all 8378
* 51 0
= 8380 0
ind 56
mul0 51
law 8383
mp 8381 8382 8384
* 51 6
= 8386 1
+ 55 51
+ 1252 51
= 8389 1
+ 55 0
s 8391
+ 1252 0
s 8393
= 8394 1
s 55
s 1252
= 8397 192
refl 8396
law 8399
subst 8398 55 1 865 8400
= 8394 192
add0 55
law 8403
refl 8392
law 8405
subst 8402 8391 55 8404 8406
subst 8395 8396 192 8401 8407
addS 55 0
law 8409
subst 8390 8392 192 8408 8410
mulS 51 1
law 8412
subst 8387 8388 192 8411 8413
intro 8414
gen 8415
mp 8379 8385 8416
mp 57 8375 8417
intro 8418
= 4736 1
+ 8103 1
+ 2522 5
= 8422 1
= 8422 13
refl 8421
law 8425
subst 8424 8103 0 8107 8426
subst 8423 2 1 5009 8427
mulS 1 0
law 8429
subst 8420 8421 1 8428 8430
gen 8431
mp 54 8419 8432
intro 8433
* 0 192
= 8435 0
imp 49 8436
all 8437
* 0 0
= 8439 0
ind 49
mul0 0
law 8442
mp 8440 8441 8443
* 0 6
= 8445 1
+ 48 0
+ 675 0
= 8448 1
add0 48
law 8450
subst 8449 48 0 865 8451
mulS 0 1
law 8453
subst 8446 8447 0 8452 8454
intro 8455
gen 8456
mp 8438 8444 8457
mp 50 8434 8458
intro 8459
= 112 25
imp 8461 2563
= 127 8
imp 8463 2642
all 8464
spec 40 17 865
spec 8465 5 8466
spec 8462 1 8467
= 623 1
spec 14 5 6446
subst 8469 13 8 8470 865
subst 4179 42 8 8471 3472
mp 36 8468 8472
intro 8473
gen 8474
gen 8475
gen 8476
mp 47 8460 8477
intro 8478
+ 17 192
= 8480 7267
imp 8481 37
imp 38 8482
all 8483
= 1314 2532
imp 8485 103
ind 38
subst 8071 2532 1 6455 865
subst 513 1314 1 8488 4293
intro 8489
mp 8486 8487 8490
= 7333 9
inj 25 8
law 8493
+ 111 6
= 8495 1
subst 8496 7267 9 8238 865
= 1 8495
addS 17 1
law 8499
refl 8480
law 8501
subst 8498 8480 7333 8500 8502
subst 7336 8480 9 8497 8503
mp 8492 8494 8504
mp 36 865 8505
intro 8506
intro 8507
gen 8508
mp 8484 8491 8509
gen 8510
gen 8511
mp 41 8479 8512
intro 8513
+ 111 18
= 8515 1
+ 596 5
= 8517 1
+ 3907 1
+ 17 112
= 613 8520
spec 1379 17 1380
spec 8521 1 8522
= 8517 13
refl 19
law 8525
subst 8524 18 3907 3917 8526
subst 8518 8519 31 8523 8527
= 1 8517
+ 596 1
+ 111 25
= 8530 8531
spec 4488 5 4489
spec 8532 1 8533
subst 8529 19 20 8534 8526
subst 8516 19 31 8528 8535
gen 8536
gen 8537
gen 8538
mp 35 8514 8539
intro 8540
+ 17 13
+ 134 17
= 1 8543
spec 4488 1 4489
spec 1378 5 8545
refl 26
law 8547
subst 8544 26 8542 8546 8548
= 8515 112
refl 20
law 8551
subst 8550 8 13 5942 8552
subst 8516 8542 26 8549 8553
subst 8518 20 26 8554 8534
gen 8555
gen 8556
gen 8557
mp 30 8541 8558
intro 8559
+ 18 192
+ 17 7267
= 8561 8562
imp 21 8563
all 8564
+ 8 0
+ 5 2532
= 8566 8567
ind 21
+ 18 0
= 8570 1
= 18 25
= 1 1314
refl 2532
law 8574
subst 8573 2532 1 6455 8575
subst 8572 1 2532 8576 4295
add0 8
law 8578
subst 8571 8 8567 8577 8579
mp 8568 8569 8580
+ 596 6
= 8582 1
s 19
s 8517
= 8585 1
s 20
s 8515
= 8588 1
+ 17 9
+ 111 8191
= 8591 112
= 1 7281
subst 8593 7267 9 8238 7310
refl 8590
law 8595
subst 8592 9 7267 8594 8596
= 1 8591
addS 17 8
law 8599
subst 8598 8590 8587 8600 8596
subst 8589 8590 8562 8597 8601
= 8585 192
refl 8584
law 8604
subst 8603 19 20 865 8605
subst 8586 8587 8562 8602 8606
addS 18 1
law 8608
subst 8583 8584 8562 8607 8609
intro 8610
gen 8611
mp 8565 8581 8612
gen 8613
gen 8614
mp 24 8560 8615
intro 8616
+ 192 5
= 7267 8618
imp 14 8619
all 8620
= 2532 2
ind 14
= 1 5980
refl 2
law 8625
subst 8624 2 1 5009 8626
subst 8069 1 2 8627 6455
mp 8622 8623 8628
= 8191 1
s 13
+ 6 17
= 1 8632
spec 11 1 865
spec 10 5 8634
refl 8618
law 8636
subst 8633 8618 8631 8635 8637
= 8191 192
refl 9
law 8640
subst 8639 8 13 865 8641
subst 8630 8631 8618 8638 8642
subst 7282 9 8618 8643 8238
intro 8644
gen 8645
mp 8621 8629 8646
gen 8647
mp 16 8617 8648
intro 8649
+ 6 192
s 7267
= 8651 8652
imp 10 8653
all 8654
+ 192 0
= 8656 6452
ind 10
+ 6 0
= 8659 1
subst 7222 1 2532 8576 7244
add0 192
law 8662
subst 8660 192 6452 8661 8663
mp 8657 8658 8664
+ 167 6
= 8666 1
s 7
s 7283
= 8669 1
s 9
s 8191
= 8672 192
refl 8671
law 8674
subst 8673 9 7267 8594 8675
= 8669 192
refl 8668
law 8678
subst 8677 7 9 865 8679
subst 8670 8671 8652 8676 8680
addS 6 1
law 8682
subst 8667 8668 8652 8681 8683
intro 8684
gen 8685
mp 8655 8665 8686
gen 8687
mp 12 8650 8688
intro 8689
+ 0 192
= 8691 192
imp 3 8692
all 8693
= 2529 0
ind 3
mp 8695 8696 2531
+ 0 6
= 8698 1
s 2
s 5980
= 8701 192
refl 8700
law 8703
subst 8702 2 1 865 8704
addS 0 1
law 8706
subst 8699 8700 192 8705 8707
intro 8708
gen 8709
mp 8694 8697 8710
mp 4 8690 8711"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 6
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 6 result5
    (link Peanis.Theory.pa target part5.rest 3 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((((((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False) → False) → ((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False)) → ((((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((((∃ n1 : Nat, (n0 = (n1 + n1))) → False) → (∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → ((∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) ∧ (∃ n1 : Nat, (n0 = (n1 + n1))))) → False)) :=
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
