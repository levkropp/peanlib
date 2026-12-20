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
  peanis_table% "v n2
* 0 0
s 1
v n0
+ 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
s 5
+ 11 3
z
s 13
+ 0 14
* 15 15
= 12 16
imp 17 7
all 18
imp 19 7
* 3 3
= 21 5
imp 22 7
all 23
imp 24 7
imp 25 7
imp 20 26
imp 10 27
all 28
all 29"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
* 121 17
+ 127 1
* 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
s 17
+ 140 1
= 141 6
imp 142 83
all 143
imp 144 83
imp 102 145
all 146
all 147
= 7 5
imp 149 83
all 150
imp 151 83
imp 152 83
all 153
= 1 0
imp 155 83
s 1
= 5 157
imp 158 83
all 159
imp 160 83
imp 156 161
all 162
imp 102 83
= 8 17
imp 165 83
all 166
imp 167 83
imp 164 168
all 169
all 170
imp 98 83
= 141 5
imp 173 83
all 174
imp 175 83
imp 172 176
imp 102 177
all 178
all 179
imp 168 98
imp 102 181
all 182
all 183
= 7 17
imp 185 83
all 186
imp 187 83
imp 164 188
all 189
all 190
imp 176 83
imp 192 168
all 193
all 194
* 17 17
+ 196 1
= 197 106
imp 198 83
all 199
imp 200 83
* 5 5
+ 202 1
= 203 106
imp 204 83
all 205
imp 206 83
s 106
+ 208 1
* 6 6
= 209 210
imp 211 83
all 212
imp 213 83
imp 214 83
imp 207 215
imp 216 83
imp 217 102
imp 201 218
all 219
all 220
all 221
* 140 140
= 209 223
imp 224 83
all 225
imp 226 83
imp 227 83
imp 201 228
imp 229 83
imp 217 98
imp 230 231
all 232
all 233
all 234
s 202
+ 236 1
= 237 210
imp 238 83
all 239
imp 240 83
all 241
= 203 202
imp 243 83
all 244
imp 245 83
imp 241 83
imp 246 247
imp 248 83
all 249
= 203 196
imp 251 83
all 252
imp 253 83
s 196
+ 255 1
= 256 210
imp 257 83
all 258
imp 259 83
imp 260 83
imp 254 261
imp 262 83
= 1 5
imp 263 264
all 265
all 266
= 202 17
imp 217 264
imp 268 269
all 270
all 271
all 272
* 1 1
= 274 5
imp 275 83
all 276
hyp
* 106 106
+ 279 1
= 280 17
imp 281 83
all 282
imp 283 83
* 208 208
= 141 285
imp 286 83
all 287
imp 288 83
imp 289 83
imp 284 290
imp 291 83
s 279
+ 293 1
= 294 279
imp 295 83
all 296
imp 297 83
spec 153 196 278
= 25 279
imp 300 83
all 301
imp 302 83
= 294 17
imp 304 83
all 305
imp 306 83
* 121 121
s 308
+ 309 1
= 310 106
imp 311 83
all 312
imp 313 83
= 310 5
imp 315 83
all 316
imp 317 83
imp 115 318
imp 314 319
v n5
* 321 321
s 322
+ 323 1
= 324 17
imp 325 83
all 326
imp 327 83
= 324 5
imp 329 83
all 330
imp 331 83
imp 102 332
imp 328 333
all 334
spec 119 255 278
spec 335 5 336
spec 320 196 337
mp 307 338 278
= 5 196
= 17 1
imp 341 115
spec 104 5 278
spec 342 196 343
= 202 274
= 1 106
= 202 106
= 203 121
imp 348 83
all 349
imp 350 83
s 121
+ 352 1
= 353 210
imp 354 83
all 355
imp 356 83
imp 357 83
imp 351 358
imp 359 83
imp 360 264
imp 347 361
all 362
spec 272 5 278
spec 363 1 364
spec 270 17 365
mp 275 366 278
mp 292 367 278
refl 17
law 369
subst 346 17 1 368 370
refl 274
law 372
subst 345 1 17 371 373
= 1 202
subst 375 274 5 278 373
subst 341 274 196 374 376
mp 340 344 377
mp 303 339 378
mp 298 299 379
intro 380
= 280 293
imp 382 83
all 383
imp 384 83
+ 308 1
= 386 309
imp 387 83
all 388
imp 389 83
= 386 5
imp 391 83
all 392
imp 393 83
imp 318 394
imp 390 395
+ 322 1
= 397 17
imp 398 83
all 399
imp 400 83
= 397 5
imp 402 83
all 403
imp 404 83
imp 102 405
imp 401 406
all 407
spec 119 196 278
spec 408 255 409
spec 396 5 410
spec 96 196 278
mp 385 411 412
mp 307 413 278
mp 284 278 414
= 209 5
imp 416 83
all 417
imp 418 83
+ 17 51
* 420 420
+ 106 51
* 422 422
= 423 1
+ 17 196
+ 17 425
+ 51 426
= 1 285
= 285 1
+ 51 17
* 430 430
+ 51 106
* 432 432
= 433 1
+ 430 425
+ 432 1
+ 51 107
= 436 437
+ 51 5
+ 439 1
+ 51 8
= 440 441
all 442
spec 23 51 278
spec 443 17 444
spec 438 425 445
* 51 430
* 17 430
+ 447 448
* 51 432
* 106 432
+ 450 451
= 452 1
+ 430 448
+ 432 451
= 455 436
= 451 1
* 17 51
+ 458 196
* 106 51
+ 460 279
+ 1 279
= 461 462
spec 53 17 278
refl 459
law 465
subst 463 458 17 464 466
+ 51 1
* 106 468
* 106 1
+ 460 470
= 469 471
* 121 8
* 121 5
* 121 1
+ 474 475
= 473 476
all 477
spec 74 17 278
spec 478 51 479
spec 472 17 480
subst 457 459 425 467 481
refl 454
law 483
subst 456 448 425 482 484
+ 1 451
= 452 486
= 450 1
* 51 51
* 51 17
+ 489 490
* 51 106
+ 489 492
= 493 1
+ 51 490
+ 51 492
= 496 468
spec 56 17 278
refl 495
law 499
subst 497 490 17 498 500
+ 1 492
= 493 502
spec 56 51 278
refl 491
law 505
subst 503 489 51 504 506
subst 494 495 430 501 507
* 51 468
+ 489 55
= 509 510
* 51 8
* 51 5
+ 513 55
= 512 514
all 515
spec 74 51 278
spec 516 51 517
spec 511 17 518
subst 488 491 430 508 519
refl 449
law 521
subst 487 447 430 520 522
subst 453 454 435 485 523
* 432 1
+ 55 470
= 525 526
* 439 1
+ 55 59
= 528 529
all 530
spec 80 51 278
spec 531 17 532
spec 527 430 533
subst 434 449 435 524 534
subst 434 435 427 446 535
* 430 140
* 432 208
= 538 525
= 208 1
+ 1 106
= 107 541
spec 15 17 278
spec 542 51 543
= 1 422
= 422 1
+ 17 0
s 547
+ 106 0
s 549
= 550 157
add0 17
law 552
refl 548
law 554
subst 551 547 17 553 555
addS 17 0
law 557
subst 546 548 140 556 558
refl 420
law 560
subst 545 420 140 559 561
subst 540 420 430 544 562
refl 537
law 564
subst 539 140 430 563 565
* 1 208
= 285 567
refl 223
law 569
subst 568 140 430 563 570
subst 429 537 431 566 571
subst 429 431 427 536 572
subst 428 223 427 573 570
* 430 420
* 432 422
= 576 525
refl 575
law 578
subst 577 420 430 544 579
* 1 422
= 423 581
refl 421
law 583
subst 582 420 430 544 584
subst 424 575 431 580 585
subst 424 431 427 536 586
subst 424 427 223 574 587
subst 419 421 223 588 278
mp 289 415 589
intro 590
mp 292 381 591
mp 83 278 592
intro 593
gen 594
mp 277 278 595
intro 596
dne 597
intro 598
intro 599
intro 600
gen 601
gen 602
intro 603
= 203 279
imp 605 83
all 606
imp 607 83
= 294 210
imp 609 83
all 610
imp 611 83
imp 612 83
imp 608 613
imp 614 83
= 1 17
imp 615 616
spec 266 5 278
spec 617 1 618
= 197 5
imp 620 83
all 621
imp 622 83
= 7 223
imp 624 83
all 625
imp 626 83
imp 627 83
imp 623 628
imp 629 83
= 1 196
refl 202
law 632
subst 631 202 17 278 633
subst 630 17 202 634 278
mp 263 619 635
intro 636
intro 637
gen 638
gen 639
gen 640
mp 273 604 641
intro 642
= 197 196
imp 644 83
all 645
imp 646 83
= 256 223
imp 648 83
all 649
imp 650 83
imp 651 83
imp 647 652
imp 653 83
= 197 279
imp 655 83
all 656
imp 657 83
= 294 223
imp 659 83
all 660
imp 661 83
imp 662 83
imp 658 663
imp 664 83
imp 615 98
imp 665 666
= 197 308
imp 668 83
all 669
imp 670 83
= 310 223
imp 672 83
all 673
imp 674 83
imp 675 83
imp 671 676
imp 677 83
= 203 308
imp 679 83
all 680
imp 681 83
= 310 210
imp 683 83
all 684
imp 685 83
imp 686 83
imp 682 687
imp 688 83
imp 689 98
imp 678 690
all 691
spec 234 202 278
spec 692 1 693
spec 667 5 694
mp 263 695 278
spec 249 5 278
mp 654 696 697
intro 698
gen 699
gen 700
mp 267 643 701
intro 702
spec 86 274 278
mp 246 278 704
spec 241 1 278
mp 241 705 706
intro 707
gen 708
mp 250 703 709
intro 710
s 274
+ 1 1
+ 712 713
* 157 157
= 714 715
spec 239 713 278
+ 5 5
+ 236 718
= 719 1
+ 1 274
+ 1 721
+ 51 722
= 1 210
= 210 1
* 468 468
* 439 439
= 727 1
+ 468 721
spec 443 1 444
spec 442 721 730
* 1 468
+ 509 732
* 51 439
* 5 439
+ 734 735
= 736 1
+ 468 732
+ 439 735
= 739 440
= 735 1
+ 52 274
* 5 51
+ 743 202
+ 1 202
= 744 745
spec 53 1 278
refl 742
law 748
subst 746 52 1 747 749
* 5 468
+ 743 59
= 751 752
spec 74 1 278
spec 73 51 754
spec 753 1 755
subst 741 742 721 750 756
refl 738
law 758
subst 740 732 721 757 759
+ 1 735
= 736 761
= 734 1
+ 489 513
= 764 1
+ 51 55
+ 51 513
= 767 468
spec 56 1 278
refl 766
law 770
subst 768 55 1 769 771
+ 1 513
= 764 773
refl 510
law 775
subst 774 489 51 504 776
subst 765 766 468 772 777
spec 511 1 518
subst 763 510 468 778 779
refl 733
law 781
subst 762 509 468 780 782
subst 737 738 729 760 783
spec 531 1 532
spec 530 468 785
subst 728 733 729 784 786
subst 728 729 723 731 787
* 468 157
* 439 6
= 790 528
= 6 1
+ 1 51
spec 15 1 278
spec 14 51 794
+ 5 51
= 1 796
= 796 1
+ 1 0
s 799
+ 5 0
s 801
= 802 157
add0 1
law 804
refl 800
law 806
subst 803 799 1 805 807
addS 1 0
law 809
subst 798 800 157 808 810
refl 793
law 812
subst 797 793 157 811 813
subst 792 793 468 795 814
refl 789
law 816
subst 791 157 468 815 817
* 1 6
= 210 819
refl 715
law 821
subst 820 157 468 815 822
subst 725 789 726 818 823
subst 725 726 723 788 824
subst 724 715 723 825 822
+ 51 274
+ 827 713
+ 51 202
+ 829 718
= 830 1
+ 274 713
+ 51 832
+ 202 718
+ 51 834
= 835 468
= 834 1
+ 274 1
+ 1 838
+ 202 5
+ 5 840
= 841 8
= 203 745
spec 15 274 278
spec 843 1 844
refl 839
law 846
subst 842 838 721 845 847
+ 202 8
+ 5 203
= 849 850
+ 196 8
+ 5 197
= 852 853
all 854
spec 34 274 278
spec 855 1 856
spec 851 1 857
subst 837 839 722 848 858
refl 833
law 860
subst 836 832 722 859 861
+ 829 1
+ 51 203
= 863 864
spec 443 274 444
spec 865 713 866
subst 831 833 723 862 867
+ 1 718
= 719 869
= 236 1
+ 274 51
spec 843 51 844
+ 202 51
= 1 874
= 874 1
+ 274 0
s 877
+ 202 0
s 879
= 880 157
add0 274
law 882
refl 878
law 884
subst 881 877 274 883 885
addS 274 0
law 887
subst 876 878 712 886 888
refl 872
law 890
subst 875 872 712 889 891
subst 871 872 827 873 892
refl 714
law 894
subst 870 712 827 893 895
subst 720 828 723 868 896
subst 720 723 715 826 897
mp 716 717 898
intro 899
gen 900
mp 242 711 901
intro 902
= 8 106
imp 904 83
all 905
imp 906 83
imp 907 341
imp 115 908
spec 183 5 278
spec 909 1 910
= 280 121
imp 912 83
all 913
imp 914 83
imp 360 115
imp 915 916
= 197 321
imp 918 83
all 919
imp 920 83
= 203 321
imp 922 83
all 923
imp 924 83
s 321
+ 926 1
= 927 210
imp 928 83
all 929
imp 930 83
imp 931 83
imp 925 932
imp 933 83
imp 934 102
imp 921 935
all 936
spec 221 17 278
spec 937 5 938
spec 917 1 939
mp 201 278 278
intro 941
intro 942
mp 229 278 943
intro 944
dne 945
mp 201 940 946
mp 217 947 278
mp 102 911 948
= 197 121
imp 950 83
all 951
imp 952 83
imp 360 102
imp 953 954
spec 937 1 938
spec 955 5 956
mp 207 278 278
intro 958
intro 959
mp 216 278 960
intro 961
dne 962
mp 207 957 963
mp 230 964 278
mp 168 949 965
intro 966
intro 967
gen 968
gen 969
gen 970
mp 235 903 971
intro 972
imp 188 83
spec 194 1 278
spec 193 5 975
= 209 106
imp 977 83
all 978
imp 979 83
spec 153 17 278
+ 210 1
= 982 106
imp 983 83
all 984
imp 985 83
= 353 223
imp 987 83
all 988
imp 989 83
+ 223 1
= 991 5
imp 992 83
all 993
imp 994 83
= 353 5
imp 996 83
all 997
imp 998 83
imp 995 999
imp 990 1000
= 927 17
imp 1002 83
all 1003
imp 1004 83
= 927 5
imp 1006 83
all 1007
imp 1008 83
imp 102 1009
imp 1005 1010
all 1011
spec 119 140 278
spec 1012 715 1013
spec 1001 17 1014
mp 214 278 278
intro 1016
intro 1017
mp 216 278 1018
intro 1019
dne 1020
mp 214 1015 1021
= 982 196
imp 1023 83
all 1024
imp 1025 83
= 991 279
imp 1027 83
all 1028
imp 1029 83
= 280 5
imp 1031 83
all 1032
imp 1033 83
imp 1034 995
imp 1030 1035
+ 285 1
= 1037 17
imp 1038 83
all 1039
imp 1040 83
= 1037 5
imp 1042 83
all 1043
imp 1044 83
imp 102 1045
imp 1041 1046
all 1047
spec 119 715 278
spec 1048 202 1049
spec 1036 17 1050
= 141 106
imp 1052 83
all 1053
imp 1054 83
= 991 129
imp 1056 83
all 1057
imp 1058 83
imp 176 1059
imp 1055 1060
= 209 121
imp 1062 83
all 1063
imp 1064 83
* 208 17
+ 1066 1
= 1067 474
imp 1068 83
all 1069
imp 1070 83
imp 102 1071
imp 1065 1072
all 1073
= 353 106
imp 1075 83
all 1076
imp 1077 83
* 352 17
+ 1079 1
= 1080 129
imp 1081 83
all 1082
imp 1083 83
imp 102 1084
imp 1078 1085
all 1086
all 1087
spec 138 157 278
spec 1088 5 1089
spec 1074 157 1090
spec 1061 5 1091
mp 188 1092 278
mp 188 1093 278
mp 1026 1051 1094
mp 201 1095 278
mp 986 1022 1096
mp 980 981 1097
intro 1098
mp 974 976 1099
intro 1100
intro 1101
gen 1102
gen 1103
gen 1104
mp 222 973 1105
intro 1106
imp 168 83
spec 190 1 278
spec 189 5 1109
mp 1108 1110 278
mp 176 278 1111
intro 1112
dne 1113
intro 1114
gen 1115
gen 1116
mp 195 1107 1117
intro 1118
imp 264 83
spec 179 1 278
spec 178 5 1121
imp 115 83
imp 1123 907
spec 170 5 278
spec 1124 1 1125
mp 164 1126 278
mp 168 1122 1127
spec 342 1 343
refl 1
law 1130
subst 264 1 5 278 1131
mp 98 1129 1132
mp 102 278 1133
intro 1134
mp 1120 1128 1135
intro 1136
gen 1137
gen 1138
mp 191 1119 1139
intro 1140
= 141 17
imp 1142 83
all 1143
imp 1144 83
spec 153 5 278
= 209 17
imp 1147 83
all 1148
imp 1149 83
imp 102 419
imp 1150 1151
= 353 17
imp 1153 83
all 1154
imp 1155 83
imp 102 999
imp 1156 1157
all 1158
spec 119 6 278
spec 1159 1 1160
spec 1152 5 1161
imp 341 83
imp 1163 419
imp 115 1164
spec 179 5 278
spec 1165 1 1166
mp 102 1167 278
mp 172 1168 278
mp 176 1162 1169
mp 168 1170 278
mp 1145 1146 1171
intro 1172
dne 1173
intro 1174
intro 1175
gen 1176
gen 1177
mp 184 1141 1178
intro 1179
spec 162 1 278
mp 156 1181 278
spec 1076 1 278
+ 352 5
= 1184 1
+ 106 5
+ 121 17
= 1 1187
refl 1186
law 1189
subst 1188 1186 17 278 1190
subst 346 17 1186 1191 370
= 1184 122
refl 5
law 1194
subst 616 5 157 278 1195
+ 51 541
+ 106 157
+ 121 6
= 1 1199
= 1199 1
+ 106 468
+ 121 439
= 1203 1
+ 121 5
+ 51 1205
= 1206 468
+ 1 121
= 122 1208
spec 15 106 278
spec 1209 1 1210
refl 437
law 1212
subst 1207 107 541 1211 1213
+ 121 468
+ 51 122
= 1215 1216
+ 321 8
+ 321 1
+ 5 1219
= 1218 1220
all 1221
spec 34 106 278
spec 1222 51 1223
spec 1217 1 1224
subst 1204 437 1197 1214 1225
= 1199 122
refl 1198
law 1228
subst 1227 157 468 815 1229
subst 1201 1202 1197 1226 1230
subst 1200 1198 1197 1231 1229
+ 51 121
+ 1233 5
= 1234 1
+ 1233 1
= 1236 1216
spec 443 106 444
spec 1237 1 1238
subst 1235 437 1197 1214 1239
= 1184 13
= 352 1
spec 1209 51 1210
+ 121 51
= 1 1244
= 1244 1
+ 121 0
s 1247
= 1248 157
add0 106
law 1250
refl 550
law 1252
subst 1249 549 106 1251 1253
addS 106 0
law 1255
subst 1246 550 208 1254 1256
refl 422
law 1258
subst 1245 422 208 1257 1259
subst 1242 422 432 1243 1260
refl 209
law 1262
subst 1241 208 432 1261 1263
subst 1185 436 1197 1240 1264
subst 1185 1197 1198 1232 1265
subst 1193 157 5 1196 1266
subst 1185 1186 17 1192 1267
mp 1147 1183 1268
intro 1269
mp 1078 278 1270
intro 1271
gen 1272
mp 160 1182 1273
intro 1274
dne 1275
mp 1150 278 1276
intro 1277
= 106 1
= 106 107
subst 264 1 0 278 1131
= 1 549
refl 547
law 1283
subst 1282 547 17 553 1284
subst 1280 0 1 1281 1285
subst 1279 25 5 278 1286
mp 37 278 1287
intro 1288
dne 1289
mp 1150 278 1290
intro 1291
mp 156 1278 1292
intro 1293
dne 1294
mp 1150 278 1295
intro 1296
gen 1297
mp 101 278 1298
intro 1299
dne 1300
intro 1301
intro 1302
gen 1303
gen 1304
mp 180 1180 1305
intro 1306
= 8 140
imp 1308 83
all 1309
imp 1310 83
imp 192 1311
all 1312
imp 170 1313
all 1314
imp 91 83
= 8 0
imp 1317 83
all 1318
imp 1319 83
imp 1316 1320
all 1321
ind 170
spec 91 1 278
mp 91 278 1324
intro 1325
dne 1326
intro 1327
gen 1328
mp 1322 1323 1329
= 25 208
imp 1331 83
all 1332
imp 1333 83
= 8 352
imp 1335 83
all 1336
imp 1337 83
spec 147 1 278
spec 146 17 1339
= 122 5
imp 1341 83
all 1342
imp 1343 83
imp 1344 83
= 8 121
imp 1346 83
all 1347
imp 1348 83
imp 1345 1349
spec 1350 1 278
= 353 6
imp 1352 83
all 1353
imp 1354 83
imp 1344 1355
spec 147 17 278
spec 1356 1 1357
mp 115 1358 278
subst 999 157 5 1196 1359
mp 1150 278 1360
intro 1361
mp 1123 1351 1362
mp 907 1340 1363
subst 1338 157 5 1196 1364
mp 1334 278 1365
intro 1366
gen 1367
mp 160 1182 1368
intro 1369
dne 1370
mp 1311 278 1371
intro 1372
= 8 208
imp 1374 83
all 1375
imp 1376 83
spec 91 6 278
subst 1377 0 1 1281 1378
mp 1311 278 1379
intro 1380
mp 156 1373 1381
intro 1382
dne 1383
intro 1384
gen 1385
intro 1386
gen 1387
mp 1315 1330 1388
mp 171 1307 1389
intro 1390
= 157 0
imp 1392 83
= 6 157
imp 1394 83
all 1395
imp 1396 83
imp 1393 1397
imp 162 1398
all 1399
= 0 0
imp 1401 83
= 0 157
imp 1403 83
all 1404
imp 1405 83
imp 1402 1406
ind 162
refl 0
law 1409
mp 1401 278 1410
intro 1411
dne 1412
intro 1413
mp 1407 1408 1414
= 157 157
spec 1395 1 278
refl 157
law 1418
mp 1416 1417 1419
intro 1420
intro 1421
intro 1422
gen 1423
mp 1400 1415 1424
mp 163 1391 1425
intro 1426
nz 1
law 1428
+ 5 157
= 1430 801
+ 1 6
= 1432 799
= 6 0
imp 1433 1434
+ 1 140
= 1436 13
= 140 5
imp 1437 1438
all 1439
spec 46 157 278
spec 1440 0 1441
spec 1435 5 1442
+ 17 6
= 1444 1
+ 140 5
= 1446 1
= 1 547
add0 5
law 1449
refl 801
law 1451
subst 1448 801 5 1450 1452
subst 1447 5 801 1453 278
+ 51 13
= 1 1446
+ 430 5
= 1457 1
+ 51 18
= 1459 468
= 25 42
spec 15 5 278
spec 1461 1 1462
refl 441
law 1464
subst 1460 8 13 1463 1465
+ 430 1
+ 51 25
= 1467 1468
spec 443 5 444
spec 1469 1 1470
subst 1458 441 1455 1466 1471
= 1446 13
= 140 1
spec 1461 51 1462
= 1 420
= 420 1
= 548 157
refl 802
law 1479
subst 1478 801 5 1450 1480
addS 5 0
law 1482
subst 1477 802 6 1481 1483
refl 796
law 1485
subst 1476 796 6 1484 1486
subst 1474 796 439 1475 1487
refl 7
law 1489
subst 1473 6 439 1488 1490
subst 1447 440 1455 1472 1491
subst 1456 7 1455 1492 1490
+ 5 468
+ 17 439
= 1495 1
+ 17 468
= 1497 1468
+ 106 8
+ 5 107
= 1499 1500
all 1501
spec 34 5 278
spec 1502 51 1503
spec 1498 1 1504
subst 1496 441 1455 1466 1505
= 1444 25
refl 1430
law 1508
subst 1507 157 468 815 1509
subst 1445 1494 1455 1506 1510
subst 1445 1455 7 1493 1511
subst 1445 7 801 1454 1512
mp 1431 1443 1513
mp 1392 1429 1514
mp 83 278 1515
intro 1516
gen 1517
mp 151 278 1518
intro 1519
dne 1520
intro 1521
gen 1522
mp 154 1427 1523
intro 1524
= 209 140
imp 1526 83
all 1527
imp 1528 83
spec 1527 1 278
+ 208 5
= 1531 157
= 1 1186
refl 25
law 1534
subst 1533 25 5 278 1535
subst 616 5 25 1536 1195
= 1531 1
+ 51 42
s 25
s 1186
= 1 1541
= 1541 1
+ 42 51
+ 5 106
+ 1545 51
= 1546 1
+ 1 430
= 1494 441
spec 34 1 278
spec 33 51 1550
spec 1549 17 1551
+ 1 420
+ 5 422
= 1554 8
refl 1553
law 1556
subst 1555 420 430 544 1557
+ 1545 1
= 1559 1500
spec 23 1 278
spec 22 17 1561
spec 1560 51 1562
subst 1547 1553 1548 1558 1563
subst 1547 1548 1539 1552 1564
s 42
= 1 1546
+ 42 0
s 1568
+ 1545 0
s 1570
= 1571 157
add0 42
law 1573
refl 1569
law 1575
subst 1572 1568 42 1574 1576
addS 42 0
law 1578
subst 1547 1569 1566 1577 1579
refl 1544
law 1581
subst 1567 1544 1566 1580 1582
= 1541 157
spec 542 1 543
refl 1540
law 1586
subst 1584 25 42 1585 1587
subst 1543 1566 1544 1583 1588
subst 1543 1544 1539 1565 1589
subst 1542 1540 1539 1590 1587
+ 432 5
= 1592 1
+ 51 1186
= 1594 468
refl 1468
law 1596
subst 1595 25 42 1585 1597
spec 438 1 445
subst 1593 1468 1539 1598 1599
= 1531 13
refl 141
law 1602
subst 1601 140 430 563 1603
subst 1538 1467 1539 1600 1604
subst 1538 1539 1540 1591 1605
subst 1532 25 5 1537 1606
mp 142 1530 1607
intro 1608
mp 1529 278 1609
intro 1610
gen 1611
mp 101 278 1612
intro 1613
dne 1614
intro 1615
gen 1616
gen 1617
mp 148 1525 1618
intro 1619
* 321 106
+ 1621 1
= 1622 127
imp 1623 83
all 1624
imp 1625 83
v n6
* 1627 121
+ 1628 1
= 1629 1621
imp 1630 83
all 1631
imp 1632 83
* 5 106
+ 1634 475
+ 1621 1635
= 1636 127
spec 1631 1635 278
* 17 121
+ 1639 64
+ 1628 1640
* 1 106
= 1641 1642
+ 321 5
= 1 321
+ 1627 17
= 1 1646
refl 1644
law 1648
subst 1647 1644 121 278 1649
refl 121
law 1651
subst 1645 121 1644 1650 1652
* 1646 5
+ 1639 1654
+ 1628 1655
* 1646 1
= 1656 1657
= 1 1205
refl 107
law 1660
subst 1659 107 17 278 1661
subst 346 17 107 1662 370
= 1656 1
* 1 321
* 106 321
+ 1634 1666
+ 1665 1667
+ 64 1668
* 1644 107
* 1646 1205
= 1 1671
= 1671 1
+ 5 321
* 1674 541
+ 17 1627
+ 5 121
* 1676 1677
= 1678 1
+ 64 1634
+ 1665 1666
+ 1680 1681
* 5 17
+ 1683 1639
* 5 1627
* 121 1627
+ 1685 1686
+ 1684 1687
= 1688 1
+ 1634 1681
+ 64 1690
+ 1639 1687
+ 1683 1692
+ 1683 1
= 1693 1694
+ 1685 1
+ 1639 1696
+ 1639 1
+ 1685 1698
= 1697 1699
+ 1666 8
+ 1666 1
+ 5 1702
= 1701 1703
all 1704
spec 34 1634 278
spec 1705 1665 1706
spec 1700 1666 1707
refl 1691
law 1709
subst 1695 1690 1668 1708 1710
+ 1684 1
+ 1683 1698
= 1712 1713
* 17 106
+ 1715 5
+ 1716 1
+ 1715 8
= 1717 1718
all 1719
spec 23 64 278
spec 1720 1634 1721
spec 1714 1681 1722
subst 1689 1691 1669 1711 1723
* 5 541
* 321 541
+ 1725 1726
* 17 1677
* 1627 1677
+ 1728 1729
= 1730 1
+ 1680 1726
+ 1684 1729
= 1733 1712
= 1729 1
* 321 1
+ 1736 1621
* 1627 5
+ 1738 1628
= 1739 1
+ 1665 1621
+ 1685 1628
= 1742 1696
* 1627 1
* 1 1627
= 1744 1745
spec 66 321 278
spec 1746 106 1747
refl 1741
law 1749
subst 1743 1621 1666 1748 1750
+ 1 1628
= 1739 1752
spec 1746 1 1747
refl 1737
law 1755
subst 1753 1736 1665 1754 1756
subst 1740 1741 1681 1751 1757
* 1627 8
+ 1738 1744
= 1759 1760
v n7
* 1762 8
* 1762 5
* 1762 1
+ 1764 1765
= 1763 1766
all 1767
spec 74 321 278
spec 1768 1 1769
spec 1761 106 1770
subst 1735 1737 1681 1758 1771
refl 1732
law 1773
subst 1734 1726 1681 1772 1774
+ 1 1729
= 1730 1776
= 1728 1
+ 59 1634
+ 69 1639
+ 1 1639
= 1780 1781
* 1 17
= 70 1783
spec 66 5 278
spec 1784 1 1785
refl 1779
law 1787
subst 1782 59 64 1786 1788
* 106 8
+ 129 470
= 1790 1791
all 1792
spec 74 5 278
spec 1793 1 1794
spec 72 106 1795
subst 1778 1779 1680 1789 1796
refl 1727
law 1798
subst 1777 1725 1680 1797 1799
subst 1731 1732 1682 1775 1800
* 1676 1
+ 70 1744
= 1802 1803
* 1186 1
+ 470 59
= 1805 1806
all 1807
spec 80 5 278
spec 1808 321 1809
spec 1804 541 1810
subst 1679 1727 1682 1801 1811
subst 1679 1682 1669 1724 1812
* 1674 107
* 1676 1205
= 1815 1802
refl 1814
law 1817
subst 1816 107 541 1211 1818
* 1 1205
= 1671 1820
+ 1627 1
+ 1 1627
= 1822 1823
spec 15 321 278
spec 1824 5 1825
refl 1670
law 1827
subst 1821 1644 1674 1826 1828
subst 1673 1814 1675 1819 1829
subst 1673 1675 1669 1813 1830
subst 1672 1670 1669 1831 1828
+ 1665 1634
+ 64 1833
+ 1666 1834
+ 1685 1639
+ 1683 1836
+ 1686 1837
= 1838 1
+ 1666 1833
+ 64 1840
+ 1686 1836
+ 1683 1842
= 1843 1694
= 1842 1
+ 1666 1634
+ 1665 1846
+ 1686 1639
+ 1685 1848
= 1849 1696
+ 1686 1
+ 1 1686
= 1851 1852
spec 15 1666 278
spec 1853 1634 1854
refl 1847
law 1856
subst 1850 1846 1667 1855 1857
+ 1686 1696
+ 1685 1851
= 1859 1860
* 321 1762
+ 1862 8
+ 1862 1
+ 5 1864
= 1863 1865
all 1866
spec 34 1666 278
spec 1867 1665 1868
spec 1861 1634 1869
subst 1845 1847 1668 1858 1870
refl 1841
law 1872
subst 1844 1840 1668 1871 1873
+ 1686 1694
+ 1683 1851
= 1875 1876
spec 1867 64 1868
spec 1877 1833 1878
subst 1839 1841 1669 1874 1879
* 1644 1
+ 1634 1881
+ 1666 1882
+ 1686 1655
= 1884 1851
= 1655 1
+ 64 1665
+ 1634 1887
+ 1683 1685
+ 1639 1889
= 1890 1
+ 1634 1665
+ 64 1892
+ 1639 1685
+ 1683 1894
= 1895 1694
= 1698 1781
spec 15 1634 278
spec 1897 1665 1898
refl 1893
law 1900
subst 1896 1892 1833 1899 1901
+ 1639 1694
= 1903 1713
spec 1705 64 1706
spec 1904 1665 1905
subst 1891 1893 1834 1902 1906
= 1655 1698
= 1654 1
* 1674 1
* 1676 5
= 1911 1
+ 59 1736
+ 69 1738
= 1914 1
+ 64 1736
+ 1683 1738
= 1917 1694
refl 1916
law 1919
subst 1918 1736 1665 1754 1920
+ 1 1738
= 1914 1922
refl 1913
law 1924
subst 1923 59 64 1786 1925
subst 1915 1916 1887 1921 1926
spec 1804 1 1810
subst 1912 1913 1887 1927 1928
= 1654 64
refl 1881
law 1931
subst 1930 1644 1674 1826 1932
subst 1909 1910 1887 1929 1933
refl 1882
law 1935
subst 1908 1881 1887 1934 1936
subst 1886 1888 1834 1907 1937
refl 1883
law 1939
subst 1885 1882 1834 1938 1940
+ 1 1655
= 1656 1942
+ 1621 1882
refl 1944
law 1945
subst 1943 1621 1666 1748 1946
subst 1664 1883 1835 1941 1947
subst 1664 1835 1669 1880 1948
subst 1664 1669 1670 1832 1949
subst 1658 107 17 1663 1950
subst 1643 1644 121 1653 1951
mp 1637 1638 1952
intro 1953
mp 1633 278 1954
intro 1955
gen 1956
mp 110 278 1957
intro 1958
dne 1959
mp 1626 278 1960
intro 1961
gen 1962
mp 125 278 1963
intro 1964
dne 1965
intro 1966
intro 1967
gen 1968
gen 1969
gen 1970
gen 1971
mp 139 1620 1972
intro 1973
= 122 17
imp 1975 83
all 1976
imp 1977 83
= 1219 106
imp 1979 83
all 1980
imp 1981 83
+ 121 8
= 1983 17
spec 1980 8 278
+ 321 18
= 1986 1
= 1986 13
= 1 121
+ 321 17
= 1 1990
refl 1205
law 1992
subst 1991 1205 106 278 1993
refl 106
law 1995
subst 1989 106 1205 1994 1996
+ 1 1677
+ 1205 1
+ 1990 5
= 1 2000
= 2000 1
+ 1677 1
+ 17 321
+ 2004 5
= 2005 1
+ 5 1208
spec 1502 1 1503
spec 32 121 2008
+ 5 122
+ 17 1644
= 2011 25
+ 1 321
= 1219 2013
spec 15 121 278
spec 2014 1 2015
refl 2010
law 2017
subst 2012 122 1208 2016 2018
+ 2004 1
+ 17 1219
= 2020 2021
+ 1186 1
= 2023 1499
all 2024
spec 23 5 278
spec 2025 121 2026
spec 2022 1 2027
subst 2006 2010 2007 2019 2028
subst 2006 2007 1998 2009 2029
= 2000 13
spec 2014 5 2015
refl 1999
law 2033
subst 2031 1205 1677 2032 2034
subst 2002 2003 1998 2030 2035
subst 2001 1999 1998 2036 2034
+ 121 13
+ 5 17
+ 321 2039
= 2040 1
+ 1 1205
+ 5 1990
= 2043 8
refl 2042
law 2045
subst 2044 1205 1677 2032 2046
+ 1627 8
+ 5 1822
= 2048 2049
all 2050
spec 34 121 278
spec 2051 1 2052
spec 1221 5 2053
subst 2041 2042 1998 2047 2054
= 1986 1219
refl 1983
law 2057
subst 2056 8 13 1463 2058
subst 1987 2038 1998 2055 2059
subst 1987 1998 1999 2037 2060
subst 1988 1205 106 1997 2061
subst 1987 107 17 1663 2062
mp 1984 1985 2063
intro 2064
mp 1982 278 2065
intro 2066
gen 2067
mp 110 278 2068
intro 2069
dne 2070
mp 1978 278 2071
intro 2072
gen 2073
mp 110 278 2074
intro 2075
dne 2076
intro 2077
intro 2078
gen 2079
gen 2080
gen 2081
mp 120 1974 2082
intro 2083
= 801 1
spec 100 0 278
= 547 1
subst 2087 5 1 278 1450
mp 2085 2086 2088
intro 2089
intro 2090
gen 2091
gen 2092
mp 105 2084 2093
intro 2094
= 793 157
spec 94 51 278
= 1 6
subst 2098 157 468 815 1419
subst 798 468 157 2099 795
mp 2096 2097 2100
intro 2101
gen 2102
mp 97 2095 2103
intro 2104
spec 89 1 278
spec 3 1 278
mp 3 2106 2107
intro 2108
gen 2109
mp 92 2105 2110
intro 2111
= 799 1
spec 84 0 278
mp 2113 2114 805
intro 2115
gen 2116
mp 87 2112 2117
intro 2118
+ 106 17
* 2120 5
= 2121 1
* 1 18
* 5 2120
= 2124 1
+ 1783 64
+ 1634 1683
= 2127 1
+ 70 64
+ 129 1683
+ 129 1
= 2130 2131
spec 66 1 278
spec 65 5 2133
refl 2129
law 2135
subst 2132 64 59 2134 2136
+ 1 1683
= 2127 2138
spec 65 17 2133
refl 2126
law 2141
subst 2139 1783 70 2140 2142
subst 2128 2129 77 2137 2143
* 5 107
+ 1634 59
= 2145 2146
spec 73 17 754
spec 2147 5 2148
subst 2125 2126 77 2144 2149
* 2120 1
* 1 2120
= 2151 2152
spec 66 18 278
spec 2153 1 2154
subst 2122 2123 77 2150 2155
gen 2156
gen 2157
gen 2158
mp 81 2119 2159
intro 2160
* 17 1430
* 17 157
+ 69 2163
= 2162 2164
imp 72 2165
all 2166
* 5 799
* 5 0
+ 59 2169
= 2168 2170
ind 72
* 17 801
= 2173 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 2177 2178
* 17 0
= 1 2180
mul0 5
law 2182
refl 2169
law 2184
subst 2181 2169 0 2183 2185
refl 2176
law 2187
subst 2179 0 2169 2186 2188
= 1 2177
add0 59
law 2191
subst 2190 2176 59 2192 2188
subst 2175 2176 2170 2189 2193
= 2173 70
refl 2168
law 2196
subst 2195 799 1 805 2197
subst 2174 59 2170 2194 2198
mp 2171 2172 2199
* 106 1444
= 2201 1
* 17 9
s 18
* 106 2204
= 2205 1
+ 68 17
* 106 18
+ 2208 106
= 2209 1
+ 71 17
* 106 17
+ 2212 129
+ 2213 106
= 2214 1
+ 70 17
+ 69 2216
+ 129 106
+ 2212 2218
+ 2212 1
= 2219 2220
* 106 6
= 1 2222
mulS 17 1
law 2224
refl 2163
law 2226
subst 2223 2163 2216 2225 2227
refl 2217
law 2229
subst 2221 2216 2163 2228 2230
+ 2213 1
+ 2212 2131
= 2232 2233
* 121 106
+ 2235 5
+ 2236 1
+ 2235 8
= 2237 2238
all 2239
spec 23 69 278
spec 2240 70 2241
spec 2234 17 2242
subst 2215 2217 2164 2231 2243
= 2209 541
refl 2207
law 2246
subst 2245 68 71 278 2247
subst 2210 2211 2164 2244 2248
mulS 17 8
law 2250
subst 2206 2207 2164 2249 2251
= 2201 470
addS 5 1
law 2254
refl 2162
law 2256
subst 2253 1430 9 2255 2257
subst 2202 2203 2164 2252 2258
intro 2259
gen 2260
mp 2167 2200 2261
gen 2262
gen 2263
mp 75 2161 2264
intro 2265
* 5 157
* 157 5
= 2267 2268
imp 65 2269
all 2270
* 1 0
= 2272 48
ind 65
= 2169 1
* 0 5
= 1 2276
spec 49 1 278
refl 48
law 2279
subst 2277 48 0 2278 2280
mul0 1
law 2282
subst 2275 0 48 2281 2283
mp 2273 2274 2284
* 17 6
= 2286 1
+ 59 5
+ 69 17
= 2289 1
+ 64 5
* 6 17
= 1 2292
spec 62 1 278
spec 61 5 2294
refl 2268
law 2296
subst 2293 2268 2291 2295 2297
= 2289 42
refl 2288
law 2300
subst 2299 59 64 278 2301
subst 2290 2291 2268 2298 2302
mulS 5 1
law 2304
subst 2287 2288 2268 2303 2305
intro 2306
gen 2307
mp 2271 2285 2308
gen 2309
mp 67 2266 2310
intro 2311
* 6 157
+ 2267 157
= 2313 2314
imp 61 2315
all 2316
* 157 0
+ 2272 0
= 2318 2319
ind 61
* 6 0
= 2322 1
= 0 1
+ 2169 0
= 1 2325
add0 2272
law 2327
refl 2319
law 2329
subst 2326 2319 2272 2328 2330
= 1 2169
refl 2272
law 2333
subst 2332 2272 0 2283 2334
subst 2324 2272 2319 2331 2335
mul0 157
law 2337
subst 2323 0 2319 2336 2338
mp 2320 2321 2339
* 140 6
= 2341 1
+ 58 6
* 140 5
+ 2344 140
= 2345 1
+ 60 6
+ 69 5
+ 2348 140
= 2349 1
+ 60 5
s 2351
+ 2348 17
s 2353
= 2354 1
+ 2288 1
s 2356
+ 2289 5
s 2358
= 2359 1
+ 2288 157
+ 2289 6
= 2362 1432
= 1 2286
refl 2267
law 2365
subst 2364 2267 2288 2305 2366
refl 2361
law 2368
subst 2363 2288 2267 2367 2369
= 1 2362
addS 2288 1
law 2372
subst 2371 2361 2357 2373 2369
subst 2360 2361 2314 2370 2374
= 2354 157
+ 2348 1
+ 2178 5
= 2377 2378
+ 2212 5
+ 2380 1
+ 2220 5
= 2381 2382
all 2383
spec 29 59 278
spec 2384 1 2385
spec 2379 5 2386
refl 2352
law 2388
subst 2376 2351 2356 2387 2389
subst 2355 2357 2314 2375 2390
addS 60 5
law 2392
subst 2350 2352 2314 2391 2393
= 2345 1436
refl 2343
law 2396
subst 2395 58 60 278 2397
subst 2346 2347 2314 2394 2398
mulS 6 1
law 2400
subst 2342 2343 2314 2399 2401
intro 2402
gen 2403
mp 2317 2340 2404
gen 2405
mp 63 2312 2406
intro 2407
* 51 157
= 2409 157
imp 56 2410
all 2411
* 51 0
= 2413 0
ind 56
mul0 51
law 2416
mp 2414 2415 2417
* 51 6
= 2419 1
+ 55 51
+ 513 51
= 2422 1
+ 55 0
s 2424
+ 513 0
s 2426
= 2427 1
s 55
s 513
= 2430 157
refl 2429
law 2432
subst 2431 55 1 278 2433
= 2427 157
add0 55
law 2436
refl 2425
law 2438
subst 2435 2424 55 2437 2439
subst 2428 2429 157 2434 2440
addS 55 0
law 2442
subst 2423 2425 157 2441 2443
mulS 51 1
law 2445
subst 2420 2421 157 2444 2446
intro 2447
gen 2448
mp 2412 2418 2449
mp 57 2408 2450
intro 2451
= 743 1
+ 2272 1
+ 2169 5
= 2455 1
= 2455 13
refl 2454
law 2458
subst 2457 2272 0 2283 2459
subst 2456 2 1 2107 2460
mulS 1 0
law 2462
subst 2453 2454 1 2461 2463
gen 2464
mp 54 2452 2465
intro 2466
* 0 157
= 2468 0
imp 49 2469
all 2470
* 0 0
= 2472 0
ind 49
mul0 0
law 2475
mp 2473 2474 2476
* 0 6
= 2478 1
+ 48 0
+ 2276 0
= 2481 1
add0 48
law 2483
subst 2482 48 0 278 2484
mulS 0 1
law 2486
subst 2479 2480 0 2485 2487
intro 2488
gen 2489
mp 2471 2477 2490
mp 50 2467 2491
intro 2492
= 107 25
= 106 17
imp 2494 2495
= 122 8
= 121 5
imp 2497 2498
all 2499
spec 40 17 278
spec 2500 5 2501
spec 2496 1 2502
= 1186 1
= 1545 1
spec 14 5 794
subst 2505 13 8 2506 278
subst 2504 42 8 2507 1585
mp 36 2503 2508
intro 2509
gen 2510
gen 2511
gen 2512
mp 47 2493 2513
intro 2514
+ 17 157
= 2516 1430
imp 2517 37
imp 38 2518
all 2519
= 801 799
imp 2521 98
ind 38
subst 2087 799 1 805 278
subst 341 801 1 2524 1453
intro 2525
mp 2522 2523 2526
= 1540 9
inj 25 8
law 2529
+ 106 6
= 2531 1
subst 2532 1430 9 2255 278
= 1 2531
addS 17 1
law 2535
refl 2516
law 2537
subst 2534 2516 1540 2536 2538
subst 1543 2516 9 2533 2539
mp 2528 2530 2540
mp 36 278 2541
intro 2542
intro 2543
gen 2544
mp 2520 2527 2545
gen 2546
gen 2547
mp 41 2515 2548
intro 2549
+ 106 18
= 2551 1
+ 2120 5
= 2553 1
+ 2039 1
+ 17 106
+ 2556 1
+ 17 107
= 2557 2558
spec 2025 17 2026
spec 2559 1 2560
= 2553 13
spec 542 5 543
refl 19
law 2564
subst 2562 18 2039 2563 2565
subst 2554 2555 31 2561 2566
= 1 2553
+ 2120 1
+ 106 25
= 2569 2570
= 1999 1983
all 2572
spec 23 17 278
spec 2573 5 2574
spec 2571 1 2575
subst 2568 19 20 2576 2565
subst 2552 19 31 2567 2577
gen 2578
gen 2579
gen 2580
mp 35 2550 2581
intro 2582
+ 17 13
+ 1186 17
= 1 2585
spec 2573 1 2574
spec 2024 5 2587
refl 26
law 2589
subst 2586 26 2584 2588 2590
= 2551 107
refl 20
law 2593
subst 2592 8 13 1463 2594
subst 2552 2584 26 2591 2595
subst 2554 20 26 2596 2576
gen 2597
gen 2598
gen 2599
mp 30 2583 2600
intro 2601
+ 18 157
+ 17 1430
= 2603 2604
imp 21 2605
all 2606
+ 8 0
+ 5 799
= 2608 2609
ind 21
+ 18 0
= 2612 1
= 18 25
= 1 801
refl 799
law 2616
subst 2615 799 1 805 2617
refl 8
law 2619
subst 2614 1 799 2618 2620
add0 8
law 2622
subst 2613 8 2609 2621 2623
mp 2610 2611 2624
+ 2120 6
= 2626 1
s 19
s 2553
= 2629 1
s 20
s 2551
= 2632 1
+ 17 9
+ 106 2204
= 2635 107
= 1 1444
subst 2637 1430 9 2255 1509
refl 2634
law 2639
subst 2636 9 1430 2638 2640
= 1 2635
addS 17 8
law 2643
subst 2642 2634 2631 2644 2640
subst 2633 2634 2604 2641 2645
= 2629 157
refl 2628
law 2648
subst 2647 19 20 278 2649
subst 2630 2631 2604 2646 2650
addS 18 1
law 2652
subst 2627 2628 2604 2651 2653
intro 2654
gen 2655
mp 2607 2625 2656
gen 2657
gen 2658
mp 24 2602 2659
intro 2660
+ 157 5
= 1430 2662
imp 14 2663
all 2664
= 799 2
ind 14
+ 0 5
= 1 2668
refl 2
law 2670
subst 2669 2 1 2107 2671
subst 2085 1 2 2672 805
mp 2666 2667 2673
= 2204 1
s 13
+ 6 17
= 1 2677
spec 11 1 278
spec 10 5 2679
refl 2662
law 2681
subst 2678 2662 2676 2680 2682
= 2204 157
refl 9
law 2685
subst 2684 8 13 278 2686
subst 2675 2676 2662 2683 2687
subst 1445 9 2662 2688 2255
intro 2689
gen 2690
mp 2665 2674 2691
gen 2692
mp 16 2661 2693
intro 2694
+ 6 157
s 1430
= 2696 2697
imp 10 2698
all 2699
+ 157 0
= 2701 800
ind 10
+ 6 0
= 2704 1
subst 1394 1 799 2618 1419
add0 157
law 2707
subst 2705 157 800 2706 2708
mp 2702 2703 2709
+ 140 6
= 2711 1
s 7
s 1446
= 2714 1
s 9
s 2204
= 2717 157
refl 2716
law 2719
subst 2718 9 1430 2638 2720
= 2714 157
refl 2713
law 2723
subst 2722 7 9 278 2724
subst 2715 2716 2697 2721 2725
addS 6 1
law 2727
subst 2712 2713 2697 2726 2728
intro 2729
gen 2730
mp 2700 2710 2731
gen 2732
mp 12 2695 2733
intro 2734
+ 0 157
= 2736 157
imp 3 2737
all 2738
+ 0 0
= 2740 0
ind 3
add0 0
law 2743
mp 2741 2742 2744
+ 0 6
= 2746 1
s 2
s 2668
= 2749 157
refl 2748
law 2751
subst 2750 2 1 278 2752
addS 0 1
law 2754
subst 2747 2748 157 2753 2755
intro 2756
gen 2757
mp 2739 2745 2758
mp 4 2735 2759"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (n0 * n0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = ((n0 + (Nat.succ 0)) * (n0 + (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n2 * n2) = n1) → False)) → False) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (n0 * n0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = ((n0 + (Nat.succ 0)) * (n0 + (Nat.succ 0))))) → ((∃ n2 : Nat, ((n2 * n2) = n1)) → False))))) :=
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
