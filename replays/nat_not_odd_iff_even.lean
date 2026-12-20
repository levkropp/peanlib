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
s 1
s 2
v n0
* 3 4
+ 5 2
= 0 6
bot
imp 7 8
all 9
imp 10 8
imp 11 8
+ 4 4
= 0 13
imp 14 8
all 15
imp 16 8
imp 12 17
imp 17 12
imp 19 8
imp 18 20
imp 21 8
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
imp 834 862
imp 862 834
imp 864 83
imp 863 865
imp 866 83
all 867
imp 862 83
imp 387 869
imp 869 387
hyp
spec 867 1 872
mp 863 872 872
intro 874
intro 875
mp 866 873 876
intro 877
dne 878
mp 834 879 872
mp 862 872 880
intro 881
dne 882
intro 883
mp 871 872 884
mp 864 872 872
intro 886
intro 887
mp 866 873 888
intro 889
dne 890
mp 862 891 872
mp 387 892 872
intro 893
intro 894
mp 870 885 895
intro 896
gen 897
intro 898
imp 354 190
+ 843 1
= 901 17
imp 902 83
imp 364 903
imp 904 83
imp 905 83
all 906
imp 907 83
imp 360 908
imp 909 83
imp 900 910
imp 911 83
imp 912 83
all 913
spec 305 1 872
spec 304 353 915
= 17 858
imp 917 83
all 918
imp 919 83
imp 354 327
= 366 111
imp 922 83
all 923
imp 924 83
imp 925 83
imp 364 926
imp 927 83
imp 360 928
imp 929 83
imp 921 930
imp 931 83
imp 932 83
all 933
imp 818 83
all 935
imp 936 83
spec 348 5 872
spec 937 353 938
= 111 858
imp 940 83
all 941
imp 942 83
= 17 844
spec 941 5 872
* 353 17
+ 946 51
= 1 947
= 947 1
imp 354 265
+ 946 1
= 951 111
imp 952 83
imp 364 953
imp 954 83
imp 955 83
all 956
imp 957 83
imp 360 958
imp 959 83
imp 950 960
imp 961 83
imp 354 264
* 353 111
+ 964 1
= 965 126
imp 966 83
imp 364 967
imp 968 83
imp 969 83
all 970
imp 971 83
imp 360 972
imp 973 83
imp 963 974
imp 975 83
imp 354 307
= 366 126
imp 978 83
all 979
imp 980 83
imp 981 83
imp 364 982
imp 983 83
imp 360 984
imp 985 83
imp 977 986
imp 987 83
imp 988 952
imp 976 989
= 951 471
imp 991 83
imp 364 992
imp 993 83
imp 994 83
all 995
imp 996 83
imp 360 997
imp 998 83
imp 950 999
imp 1000 83
= 1 126
imp 354 1002
= 366 471
imp 1004 83
all 1005
imp 1006 83
imp 1007 83
imp 364 1008
imp 1009 83
imp 360 1010
imp 1011 83
imp 1003 1012
imp 1013 83
= 901 126
imp 1014 1015
imp 1001 1016
all 1017
= 276 728
imp 1019 83
imp 274 1020
imp 1021 83
imp 1022 83
all 1023
imp 1024 83
imp 270 1025
imp 1026 83
imp 266 1027
imp 1028 83
= 1 471
imp 264 1030
= 310 728
imp 1032 83
all 1033
imp 1034 83
imp 1035 83
imp 249 1036
imp 1037 83
imp 270 1038
imp 1039 83
imp 1031 1040
imp 1041 83
= 250 471
imp 1042 1043
imp 1029 1044
all 1045
all 1046
spec 536 17 872
spec 1047 353 1048
spec 1018 5 1049
spec 990 1 1050
mp 962 1051 872
mp 932 1052 872
= 947 951
imp 988 378
= 111 383
imp 1056 83
all 1057
imp 1058 83
imp 1059 83
all 1055
imp 1060 1061
imp 1061 1060
imp 1063 83
imp 1062 1064
spec 841 17 872
mp 1062 872 872
intro 1067
intro 1068
mp 1065 1066 1069
intro 1070
dne 1071
mp 1060 1072 872
spec 1055 1 1073
mp 932 1074 872
refl 1
law 1076
subst 355 1 51 1075 1077
refl 844
law 1079
subst 1054 51 1 1078 1080
subst 949 901 17 1053 1081
subst 948 844 17 1082 1080
mp 944 945 1083
intro 1084
mp 943 872 1085
intro 1086
gen 1087
mp 934 939 1088
intro 1089
dne 1090
mp 920 872 1091
intro 1092
gen 1093
mp 914 916 1094
intro 1095
dne 1096
intro 1097
mp 863 872 1098
= 17 383
imp 1100 83
all 1101
imp 1102 83
imp 1103 83
refl 5
law 1105
subst 327 5 858 872 1106
spec 856 1 872
subst 834 858 5 1107 1108
mp 1104 872 1109
intro 1110
gen 1111
mp 861 872 1112
intro 1113
dne 1114
intro 1115
mp 864 1099 1116
intro 1117
gen 1118
mp 868 899 1119
intro 1120
spec 850 1 872
imp 855 849
imp 849 855
imp 1124 83
imp 1123 1125
spec 396 858 872
mp 1123 872 872
intro 1128
intro 1129
mp 1126 1127 1130
intro 1131
dne 1132
mp 855 1133 872
mp 849 1122 1134
intro 1135
gen 1136
mp 857 1121 1137
intro 1138
= 365 947
imp 1140 83
spec 847 5 872
spec 1141 1 1142
mp 845 1143 872
mp 83 872 1144
intro 1145
gen 1146
mp 847 872 1147
intro 1148
dne 1149
intro 1150
gen 1151
mp 851 1139 1152
intro 1153
imp 203 83
s 947
+ 1156 1
= 1157 947
imp 1158 83
all 1159
imp 1160 83
spec 180 844 872
+ 947 1
= 1163 947
imp 1164 83
all 1165
imp 1166 83
+ 964 51
s 1168
+ 1169 1
= 1170 1168
imp 1171 83
all 1172
imp 1173 83
+ 1168 1
= 1175 5
imp 1176 83
all 1177
imp 1178 83
= 1170 5
imp 1180 83
all 1181
imp 1182 83
imp 1179 1183
imp 1174 1184
* 353 126
+ 1186 51
s 1187
+ 1188 1
= 1189 17
imp 1190 83
all 1191
imp 1192 83
= 1189 5
imp 1194 83
all 1195
imp 1196 83
imp 107 1197
imp 1193 1198
all 1199
s 844
spec 124 1201 872
spec 1200 844 1202
spec 1185 844 1203
* 353 167
+ 1205 1
= 1206 947
imp 1207 83
all 1208
imp 1209 83
= 1157 1205
imp 1211 83
all 1212
imp 1213 83
* 353 227
= 1170 1215
imp 1216 83
all 1217
imp 1218 83
+ 1215 1
= 1220 5
imp 1221 83
all 1222
imp 1223 83
imp 1224 1183
imp 1219 1225
* 353 6
spec 1200 1227 1202
spec 1226 844 1228
= 1201 1227
= 1156 1
imp 1231 1183
spec 109 1201 872
spec 1232 1227 1233
+ 5 5
+ 51 1235
+ 51 1236
= 1 1205
= 1205 1
+ 51 51
+ 51 5
* 1240 1241
+ 51 17
* 1240 1243
= 1244 1
+ 1241 1241
+ 1243 1243
= 1247 1
+ 5 1241
+ 51 1249
+ 17 1243
+ 51 1251
= 1252 215
+ 17 215
+ 51 25
= 1254 1255
+ 111 8
+ 5 112
= 1257 1258
all 1259
spec 34 5 872
spec 1260 51 1261
spec 1256 5 1262
refl 1250
law 1264
subst 1253 1249 1236 1263 1265
+ 1243 1
= 1267 1255
+ 1241 1
+ 51 8
= 1269 1270
all 1271
spec 23 51 872
spec 1272 5 1273
spec 1268 1241 1274
subst 1248 1250 1237 1266 1275
* 51 1241
+ 1277 1277
* 51 1243
+ 1279 1279
= 1280 1
+ 1241 1277
+ 1243 1279
= 1283 1267
= 1279 1
* 51 51
* 51 5
+ 1286 1287
* 51 17
+ 1286 1289
= 1290 1
+ 51 1287
+ 51 1289
= 1293 215
spec 56 5 872
refl 1292
law 1296
subst 1294 1287 5 1295 1297
+ 1 1289
= 1290 1299
spec 56 51 872
refl 1288
law 1302
subst 1300 1286 51 1301 1303
subst 1291 1292 1241 1298 1304
* 51 215
+ 1286 55
= 1306 1307
* 51 8
+ 1287 55
= 1309 1310
all 1311
spec 74 51 872
spec 1312 51 1313
spec 1308 5 1314
subst 1285 1288 1241 1305 1315
refl 1282
law 1317
subst 1284 1277 1241 1316 1318
+ 1 1279
= 1280 1320
refl 1278
law 1322
subst 1321 1277 1241 1316 1323
subst 1281 1282 1246 1319 1324
* 1240 1
+ 55 55
= 1326 1327
* 1241 1
+ 55 59
= 1329 1330
all 1331
spec 80 51 872
spec 1332 51 1333
spec 1328 1241 1334
subst 1245 1278 1246 1325 1335
subst 1245 1246 1237 1276 1336
* 1240 6
* 1240 167
= 1339 1326
= 167 1
+ 5 51
= 25 42
spec 15 5 872
spec 1343 51 1344
+ 17 51
= 1 1346
= 1346 1
+ 5 0
s 1349
+ 17 0
s 1351
= 1352 192
add0 5
law 1354
refl 1350
law 1356
subst 1353 1349 5 1355 1357
addS 5 0
law 1359
subst 1348 1350 6 1358 1360
refl 1342
law 1362
subst 1347 1342 6 1361 1363
subst 1341 1342 1241 1345 1364
refl 1338
law 1366
subst 1340 6 1241 1365 1367
* 1 167
= 1205 1369
= 1 1240
= 1240 1
+ 51 0
s 1373
= 1374 192
add0 51
law 1376
refl 1374
law 1378
subst 1375 1373 51 1377 1379
addS 51 0
law 1381
subst 1372 1374 353 1380 1382
refl 1240
law 1384
subst 1371 1240 353 1383 1385
refl 1227
law 1387
subst 1370 353 1240 1386 1388
subst 1239 1338 1242 1368 1389
subst 1239 1242 1237 1337 1390
subst 1238 1227 1237 1391 1388
+ 1236 51
+ 17 17
+ 51 1394
+ 1395 51
= 1396 1
+ 1235 51
+ 51 1398
+ 1394 51
+ 51 1400
= 1401 215
= 1400 1
+ 5 1342
+ 17 1346
= 1405 25
refl 1404
law 1407
subst 1406 1342 1241 1345 1408
+ 1394 1
+ 17 25
= 1410 1411
= 158 1257
all 1413
spec 23 5 872
spec 1414 5 1415
spec 1412 51 1416
subst 1403 1404 1249 1409 1417
subst 1403 1249 1236 1263 1418
refl 1399
law 1420
subst 1402 1398 1236 1419 1421
+ 1395 1
+ 51 1410
= 1423 1424
spec 1272 1235 1273
spec 1425 51 1426
subst 1397 1399 1237 1422 1427
s 1236
= 1 1396
+ 1236 0
s 1431
+ 1395 0
s 1433
= 1434 192
add0 1236
law 1436
refl 1432
law 1438
subst 1435 1431 1236 1437 1439
addS 1236 0
law 1441
subst 1397 1432 1429 1440 1442
refl 1393
law 1444
subst 1430 1393 1429 1443 1445
= 1156 192
+ 1 51
= 947 1448
= 946 1
* 1240 5
* 1240 17
= 1452 1
+ 1287 1287
+ 1289 1289
= 1455 1
+ 5 1287
+ 17 1289
= 1458 25
refl 1457
law 1460
subst 1459 1287 5 1295 1461
= 1455 1299
refl 1454
law 1464
subst 1463 1287 5 1295 1465
subst 1456 1457 1235 1462 1466
spec 1328 5 1334
subst 1453 1454 1235 1467 1468
* 1 17
= 946 1470
refl 843
law 1472
subst 1471 353 1240 1386 1473
subst 1450 1451 1235 1469 1474
subst 1449 843 1235 1475 1080
subst 949 1398 1236 1419 1476
refl 1201
law 1478
subst 1447 844 1236 1477 1479
subst 1231 1429 1393 1446 1480
subst 1231 1393 1237 1428 1481
subst 1231 1237 1227 1392 1482
mp 1230 1234 1483
mp 1214 1229 1484
= 901 947
imp 1486 83
all 1487
imp 1488 83
= 1206 843
imp 1490 83
all 1491
imp 1492 83
= 1220 946
imp 1494 83
all 1495
imp 1496 83
= 951 5
imp 1498 83
all 1499
imp 1500 83
imp 1501 1224
imp 1497 1502
* 353 469
+ 1504 1
= 1505 17
imp 1506 83
all 1507
imp 1508 83
= 1505 5
imp 1510 83
all 1511
imp 1512 83
imp 107 1513
imp 1509 1514
all 1515
spec 124 1227 872
spec 1516 365 1517
spec 1503 844 1518
+ 353 1
= 1520 353
imp 1521 83
all 1522
imp 1523 83
= 492 5
imp 1525 83
all 1526
imp 1527 83
= 1220 843
imp 1529 83
all 1530
imp 1531 83
imp 1528 1532
imp 1524 1533
= 951 843
imp 1535 83
all 1536
imp 1537 83
imp 107 1538
imp 1524 1539
all 1540
= 1520 111
imp 1542 83
all 1543
imp 1544 83
= 951 147
imp 1546 83
all 1547
imp 1548 83
imp 107 1549
imp 1545 1550
all 1551
all 1552
spec 156 353 872
spec 1553 353 1554
spec 1541 6 1555
spec 1534 1 1556
spec 91 353 872
mp 1524 1557 1558
spec 467 1 872
spec 466 5 1560
mp 1155 1561 872
mp 185 1559 1562
mp 1493 1519 1563
= 843 1
imp 1565 1501
spec 109 365 872
spec 1566 844 1567
mp 845 1568 872
mp 1489 1564 1569
mp 1210 1485 1570
mp 1161 1204 1571
spec 91 844 872
mp 1167 1572 1573
mp 1161 1162 1574
mp 83 872 1575
intro 1576
s 946
+ 1578 1
= 1579 946
imp 1580 83
all 1581
imp 1582 83
spec 180 843 872
= 951 946
imp 1585 83
all 1586
imp 1587 83
s 964
+ 1589 1
= 1590 964
imp 1591 83
all 1592
imp 1593 83
= 965 5
imp 1595 83
all 1596
imp 1597 83
= 1590 5
imp 1599 83
all 1600
imp 1601 83
imp 1598 1602
imp 1594 1603
s 1186
+ 1605 1
= 1606 17
imp 1607 83
all 1608
imp 1609 83
= 1606 5
imp 1611 83
all 1612
imp 1613 83
imp 107 1614
imp 1610 1615
all 1616
s 843
spec 124 1618 872
spec 1617 843 1619
spec 1604 843 1620
= 901 946
imp 1622 83
all 1623
imp 1624 83
= 1579 843
imp 1626 83
all 1627
imp 1628 83
= 1590 946
imp 1630 83
all 1631
imp 1632 83
imp 1501 1602
imp 1633 1634
spec 1617 365 1619
spec 1635 843 1636
= 1618 365
= 1578 1
imp 1639 1602
spec 109 1618 872
spec 1640 365 1641
= 1 843
refl 365
law 1644
subst 1643 365 844 872 1645
subst 948 844 1236 1477 1080
s 1235
= 1 1400
+ 1235 0
s 1650
+ 1394 0
s 1652
= 1653 192
add0 1235
law 1655
refl 1651
law 1657
subst 1654 1650 1235 1656 1658
addS 1235 0
law 1660
subst 1403 1651 1648 1659 1661
refl 1398
law 1663
subst 1649 1398 1648 1662 1664
= 1578 192
refl 1618
law 1667
subst 1666 843 1235 1475 1668
subst 1639 1648 1398 1665 1669
subst 1639 1398 1236 1419 1670
subst 1639 1236 844 1647 1671
subst 1639 844 365 1646 1672
mp 1638 1642 1673
mp 1629 1637 1674
spec 1541 1 1555
spec 1540 5 1676
mp 1524 1677 1558
mp 203 1678 872
mp 1625 1675 1679
mp 1583 1621 1680
spec 91 843 872
mp 1588 1681 1682
mp 1583 1584 1683
mp 83 872 1684
intro 1685
mp 1155 1577 1686
intro 1687
dne 1688
intro 1689
gen 1690
gen 1691
mp 848 1154 1692
intro 1693
imp 932 379
spec 381 5 872
spec 1695 1 1696
mp 377 1697 872
= 365 17
imp 1699 83
all 1700
imp 1701 83
imp 1103 1702
imp 1702 1103
imp 1704 83
imp 1703 1705
spec 396 5 872
mp 1704 872 872
intro 1708
intro 1709
mp 1706 1707 1710
intro 1711
dne 1712
imp 190 1702
imp 1702 190
imp 1715 83
imp 1714 1716
= 365 111
imp 1718 83
all 1719
imp 1720 83
imp 190 1721
imp 1721 190
imp 1723 83
imp 1722 1724
imp 1725 83
imp 932 1726
= 70 126
imp 1728 83
all 1729
imp 1730 83
imp 190 1731
imp 1731 190
imp 1733 83
imp 1732 1734
imp 1735 83
imp 818 1736
all 1737
spec 796 5 872
spec 1738 353 1739
spec 1727 1 1740
mp 377 1741 872
mp 1714 872 872
intro 1743
intro 1744
mp 1717 1742 1745
intro 1746
dne 1747
mp 190 1748 872
mp 1702 1713 1749
mp 1103 872 1750
intro 1751
mp 191 1698 1752
intro 1753
gen 1754
intro 1755
mp 837 872 1756
imp 377 83
all 1758
spec 348 1 872
spec 347 353 1760
= 0 51
= 215 51
imp 1763 83
all 1764
imp 1765 83
= 0 1
imp 1767 83
imp 219 1768
spec 188 0 872
spec 1769 51 1770
spec 225 0 872
mp 1766 1771 1772
imp 932 378
spec 1774 1 872
mp 377 1775 872
imp 932 190
all 1777
imp 1103 1778
imp 1778 1103
imp 1780 83
imp 1779 1781
spec 832 5 872
mp 1779 872 872
intro 1784
intro 1785
mp 1782 1783 1786
intro 1787
dne 1788
mp 1103 1789 872
spec 1777 1 1790
mp 377 1791 872
subst 355 1 0 1792 1077
subst 1767 1 51 1776 1793
mp 1762 1773 1794
mp 83 872 1795
intro 1796
gen 1797
mp 1759 1761 1798
intro 1799
dne 1800
intro 1801
intro 1802
mp 838 1757 1803
intro 1804
gen 1805
mp 842 1694 1806
intro 1807
+ 17 843
+ 0 365
= 1809 1810
imp 1811 83
all 1812
imp 1813 83
imp 1814 83
all 1815
imp 1816 83
+ 111 69
+ 0 70
= 1818 1819
imp 1820 83
all 1821
imp 1822 83
imp 1823 83
all 1824
imp 1825 83
imp 344 190
all 1827
imp 219 1828
imp 1826 1829
spec 824 1 872
spec 823 0 1831
spec 1830 353 1832
imp 391 1817
spec 594 353 872
spec 1834 1 1835
spec 396 1 872
mp 392 872 872
intro 1838
intro 1839
mp 395 1837 1840
intro 1841
dne 1842
mp 387 1843 872
mp 391 1836 1844
mp 1817 1833 1845
= 1240 353
spec 358 51 872
= 1 353
refl 353
law 1850
subst 1849 353 1240 1386 1851
mp 1847 1848 1852
intro 1853
mp 360 1846 1854
intro 1855
mp 828 872 1856
mp 393 872 872
intro 1858
intro 1859
mp 395 1837 1860
intro 1861
dne 1862
imp 1817 391
spec 440 353 872
spec 1864 1 1865
+ 111 843
= 1867 1810
imp 1868 83
all 1869
imp 1870 83
imp 1871 83
all 1872
imp 1873 83
+ 126 843
+ 17 365
= 1875 1876
imp 1877 83
all 1878
imp 1879 83
imp 1880 83
all 1881
imp 1882 83
spec 1777 1 872
mp 377 1884 872
+ 111 365
= 1809 1886
imp 1887 83
all 1888
imp 1889 83
imp 1890 83
all 1891
imp 1892 83
= 1867 1876
imp 1894 83
all 1895
imp 1896 83
imp 1897 83
all 1898
imp 1899 83
imp 1900 1893
all 1901
spec 464 353 872
spec 1902 1 1903
spec 1901 5 1904
+ 126 365
= 1809 1906
imp 1907 83
all 1908
imp 1909 83
imp 1910 83
all 1911
imp 1912 83
imp 932 1913
+ 471 309
= 426 1915
imp 1916 83
all 1917
imp 1918 83
imp 1919 83
all 1920
imp 1921 83
imp 818 1922
all 1923
spec 548 5 872
spec 1924 353 1925
spec 1914 1 1926
mp 377 1927 872
mp 1893 1905 1928
subst 1883 1 0 1885 1929
mp 1874 872 1930
intro 1931
gen 1932
mp 1759 1761 1933
intro 1934
dne 1935
mp 1817 1866 1936
mp 391 1863 1937
intro 1938
mp 829 1857 1939
intro 1940
gen 1941
mp 833 1808 1942
intro 1943
= 492 17
imp 1945 83
all 1946
imp 1947 83
= 168 126
imp 1949 83
all 1950
imp 1951 83
imp 274 103
imp 1952 1953
imp 651 1954
all 1955
spec 641 5 872
spec 1956 1 1957
spec 639 17 1958
+ 471 147
= 1960 538
imp 1961 83
all 1962
imp 1963 83
imp 1964 83
all 1965
imp 1966 83
+ 728 444
= 443 1968
imp 1969 83
all 1970
imp 1971 83
imp 1972 83
all 1973
imp 1974 83
+ 728 442
= 1976 445
imp 1977 83
all 1978
imp 1979 83
imp 1980 83
all 1981
imp 1982 83
imp 1983 452
imp 1975 1984
+ 126 729
+ 111 731
= 1986 1987
imp 1988 83
all 1989
imp 1990 83
imp 1991 83
all 1992
imp 1993 83
+ 111 729
+ 17 731
= 1995 1996
imp 1997 83
all 1998
imp 1999 83
imp 2000 83
all 2001
imp 2002 83
= 1986 1996
imp 2004 83
all 2005
imp 2006 83
imp 2007 83
all 2008
imp 2009 83
imp 2003 2010
imp 1994 2011
all 2012
all 2013
spec 663 5 872
spec 2014 1 2015
spec 661 111 2016
spec 1985 17 2017
imp 264 1002
= 310 471
imp 2020 83
all 2021
imp 2022 83
imp 2023 83
imp 249 2024
imp 2025 83
imp 270 2026
imp 2027 83
imp 2019 2028
imp 2029 83
= 453 1968
imp 2031 83
all 2032
imp 2033 83
imp 2034 83
all 2035
imp 2036 83
imp 2030 2037
imp 265 1030
= 333 728
imp 2040 83
all 2041
imp 2042 83
imp 2043 83
imp 332 2044
imp 2045 83
imp 297 2046
imp 2047 83
imp 2039 2048
imp 2049 83
v n7
+ 2051 309
= 426 2052
imp 2053 83
all 2054
imp 2055 83
imp 2056 83
all 2057
imp 2058 83
imp 2050 2059
all 2060
spec 548 111 872
spec 2061 5 2062
spec 2038 1 2063
mp 818 2064 872
mp 1922 2018 2065
mp 1967 2066 872
mp 545 1959 2067
mp 815 872 872
intro 2069
intro 2070
mp 817 872 2071
intro 2072
dne 2073
= 215 227
imp 2075 83
all 2076
imp 2077 83
= 215 469
imp 2079 83
all 2080
imp 2081 83
= 470 5
imp 2083 83
all 2084
imp 2085 83
imp 2086 219
imp 2082 2087
imp 107 219
imp 297 2089
all 2090
spec 124 51 872
spec 2091 167 2092
spec 2088 5 2093
= 2 111
imp 2095 83
all 2096
imp 2097 83
imp 96 225
spec 174 0 872
spec 2099 17 2100
spec 96 17 872
mp 2098 2101 2102
mp 2078 2094 2103
mp 1948 2104 872
mp 297 2074 2105
mp 332 872 872
intro 2107
intro 2108
mp 813 2106 2109
intro 2110
dne 2111
mp 332 2068 2112
mp 1948 2113 872
intro 2114
gen 2115
intro 2116
intro 2117
gen 2118
gen 2119
gen 2120
mp 825 1944 2121
intro 2122
+ 126 147
= 2124 427
imp 2125 83
all 2126
imp 2127 83
imp 2128 83
all 2129
imp 2130 83
+ 0 444
= 453 2132
imp 2133 83
all 2134
imp 2135 83
imp 2136 83
all 2137
imp 2138 83
imp 2139 415
spec 440 5 872
spec 2140 17 2141
+ 471 442
= 2143 445
imp 2144 83
all 2145
imp 2146 83
imp 2147 83
all 2148
imp 2149 83
+ 17 562
= 2151 575
imp 2152 83
all 2153
imp 2154 83
imp 2155 83
all 2156
imp 2157 83
imp 651 2158
all 2159
spec 464 5 872
spec 2160 1 2161
spec 462 17 2162
+ 471 444
= 453 2164
imp 2165 83
all 2166
imp 2167 83
imp 2168 83
all 2169
imp 2170 83
imp 321 2171
imp 265 1002
= 333 471
imp 2174 83
all 2175
imp 2176 83
imp 2177 83
imp 332 2178
imp 2179 83
imp 297 2180
imp 2181 83
imp 2173 2182
imp 2183 83
+ 728 309
= 426 2185
imp 2186 83
all 2187
imp 2188 83
imp 2189 83
all 2190
imp 2191 83
imp 2184 2192
all 2193
spec 548 17 872
spec 2194 5 2195
spec 2172 1 2196
mp 344 2197 872
mp 545 2163 2198
subst 2150 1 0 872 2199
mp 2131 2142 2200
intro 2201
mp 789 872 2202
imp 264 190
= 310 0
imp 2205 83
all 2206
imp 2207 83
imp 2208 83
imp 249 2209
imp 2210 83
imp 270 2211
imp 2212 83
imp 2204 2213
imp 2214 83
imp 2215 83
all 2216
imp 781 83
all 2218
imp 2219 83
spec 348 0 872
spec 2220 5 2221
= 111 0
imp 2223 190
= 215 126
imp 2225 83
all 2226
imp 2227 83
+ 444 5
= 2229 0
imp 2230 83
all 2231
imp 2232 83
imp 2233 83
imp 274 2234
imp 2235 83
imp 2228 2236
imp 2237 83
imp 2224 2238
imp 2239 83
imp 2240 190
spec 783 17 872
spec 2241 1 2242
mp 2215 2243 872
= 2143 2132
imp 2245 83
all 2246
imp 2247 83
imp 2248 83
all 2249
imp 2250 83
imp 2251 103
imp 103 2251
imp 2253 83
imp 2252 2254
= 17 126
imp 2223 2256
= 492 126
imp 2258 83
all 2259
imp 2260 83
+ 444 111
= 2262 471
imp 2263 83
all 2264
imp 2265 83
imp 2266 83
imp 2261 2267
imp 2268 83
imp 2228 2269
imp 2270 83
imp 2257 2271
imp 2272 83
+ 728 562
+ 0 565
= 2274 2275
imp 2276 83
all 2277
imp 2278 83
imp 2279 83
all 2280
imp 2281 83
imp 2282 513
imp 513 2282
imp 2284 83
imp 2283 2285
imp 2286 83
imp 2240 2287
imp 2273 2288
= 5 471
imp 692 2290
= 703 728
imp 2292 83
all 2293
imp 2294 83
imp 2295 83
imp 702 2296
imp 2297 83
imp 698 2298
imp 2299 83
imp 2291 2300
imp 2301 83
imp 692 190
= 716 0
imp 2304 83
all 2305
imp 2306 83
imp 2307 83
imp 506 2308
imp 2309 83
imp 698 2310
imp 2311 83
imp 2303 2312
imp 2313 83
+ 2051 729
+ 0 731
= 2315 2316
imp 2317 83
all 2318
imp 2319 83
imp 2320 83
all 2321
imp 2322 83
imp 2323 103
imp 103 2323
imp 2325 83
imp 2324 2326
imp 2327 83
imp 2314 2328
imp 2302 2329
all 2330
= 471 0
= 5 728
imp 2332 2333
= 215 728
imp 2335 83
all 2336
imp 2337 83
= 168 728
imp 2339 83
all 2340
imp 2341 83
+ 731 17
= 2343 2051
imp 2344 83
all 2345
imp 2346 83
imp 2347 83
imp 2342 2348
imp 2349 83
imp 2338 2350
imp 2351 83
imp 2334 2352
imp 2353 83
imp 2332 327
= 7 728
imp 2356 83
all 2357
imp 2358 83
+ 731 5
= 2360 111
imp 2361 83
all 2362
imp 2363 83
imp 2364 83
imp 2359 2365
imp 2366 83
imp 2338 2367
imp 2368 83
imp 2355 2369
imp 2370 83
v n8
* 2051 5
+ 2372 2373
* 2051 1
+ 126 2375
= 2374 2376
imp 2377 83
all 2378
imp 2379 83
imp 2380 83
all 2381
imp 2382 83
imp 2383 103
imp 103 2383
imp 2385 83
imp 2384 2386
imp 2387 83
imp 2371 2388
imp 2354 2389
all 2390
all 2391
= 728 0
imp 2393 693
= 215 2051
imp 2395 83
all 2396
imp 2397 83
= 168 2051
imp 2399 83
all 2400
imp 2401 83
+ 2375 17
= 2403 126
imp 2404 83
all 2405
imp 2406 83
imp 2407 83
imp 2402 2408
imp 2409 83
imp 2398 2410
imp 2411 83
imp 2394 2412
imp 2413 83
imp 2393 327
= 7 2051
imp 2416 83
all 2417
imp 2418 83
+ 2375 5
= 2420 111
imp 2421 83
all 2422
imp 2423 83
imp 2424 83
imp 2419 2425
imp 2426 83
imp 2398 2427
imp 2428 83
imp 2415 2429
imp 2430 83
* 2372 5
+ 471 2432
* 2372 1
+ 126 2434
= 2433 2435
imp 2436 83
all 2437
imp 2438 83
imp 2439 83
all 2440
imp 2441 83
imp 2442 103
imp 103 2442
imp 2444 83
imp 2443 2445
imp 2446 83
imp 2431 2447
imp 2414 2448
all 2449
all 2450
all 2451
spec 750 17 872
spec 2452 111 2453
spec 2392 0 2454
spec 2331 5 2455
spec 2289 1 2456
mp 764 2457 872
mp 2215 2458 872
mp 2252 872 872
intro 2460
intro 2461
mp 2255 2459 2462
intro 2463
dne 2464
= 309 126
imp 2466 83
all 2467
imp 2468 83
= 444 5
imp 2470 83
all 2471
imp 2472 83
= 2151 2275
imp 2474 83
all 2475
imp 2476 83
imp 2477 83
all 2478
imp 2479 83
imp 2473 2480
spec 594 17 872
spec 2481 111 2482
mp 2469 2483 872
mp 2251 2465 2484
subst 513 1 0 2244 2485
mp 265 872 2486
intro 2487
gen 2488
mp 2217 2222 2489
intro 2490
dne 2491
intro 2492
mp 790 2203 2493
intro 2494
intro 2495
gen 2496
gen 2497
gen 2498
mp 797 2123 2499
intro 2500
= 0 0
imp 265 2502
+ 70 0
= 2504 0
imp 2505 83
all 2506
imp 2507 83
imp 2508 83
imp 297 2509
imp 2510 83
imp 297 2511
imp 2512 83
imp 2503 2513
imp 2514 83
= 753 0
imp 2516 83
all 2517
imp 2518 83
imp 2519 83
imp 636 2520
imp 2521 83
imp 270 2522
imp 2523 83
imp 266 2524
imp 2525 83
imp 2215 103
imp 2526 2527
imp 2223 265
+ 444 17
= 2530 0
imp 2531 83
all 2532
imp 2533 83
imp 2534 83
imp 1952 2535
imp 2536 83
imp 2228 2537
imp 2538 83
imp 2529 2539
imp 2540 83
imp 2240 103
imp 2541 2542
all 2543
all 2528
all 2545
spec 769 0 872
spec 2546 5 2547
spec 2544 1 2548
spec 2528 0 2549
mp 781 2550 872
refl 0
law 2552
intro 2553
mp 2503 872 2554
mp 297 872 872
* 5 0
+ 2557 0
= 2558 0
spec 2506 0 872
* 17 0
+ 2561 0
= 2562 1
+ 0 0
add0 0
law 2565
+ 1 0
= 2562 2567
mul0 5
law 2569
refl 2558
law 2571
subst 2568 2557 0 2570 2572
subst 2563 2564 0 2566 2573
mp 2559 2560 2574
intro 2575
mp 2508 2556 2576
intro 2577
intro 2578
mp 2512 2555 2579
intro 2580
mp 2515 2551 2581
intro 2582
gen 2583
gen 2584
mp 784 2501 2585
intro 2586
imp 264 83
imp 2261 755
imp 2589 83
= 2530 471
imp 2591 83
all 2592
imp 2593 83
imp 2594 83
imp 1952 2595
imp 2596 83
= 111 17
imp 496 2592
imp 2599 83
imp 2598 83
imp 103 2601
= 470 471
imp 2603 83
all 2604
imp 2605 83
+ 442 111
= 2607 471
imp 2608 83
imp 2606 2609
imp 2610 83
+ 472 1
= 2612 728
imp 2613 83
all 2614
imp 2615 83
* 471 17
+ 2617 126
= 2618 728
imp 2619 83
imp 2616 2620
imp 2621 83
+ 562 1
= 2623 728
imp 2624 83
imp 2359 2625
imp 2626 83
= 126 1
imp 2628 83
imp 37 2629
imp 2630 83
imp 2627 2631
imp 2622 2632
s 728
+ 2634 1
= 2635 2051
imp 2636 83
all 2637
imp 2638 83
* 728 111
+ 2640 471
= 2641 2051
imp 2642 83
imp 2639 2643
imp 2644 83
+ 729 1
= 2646 2051
imp 2647 83
imp 2419 2648
imp 2649 83
= 471 1
imp 2651 83
imp 512 2652
imp 2653 83
imp 2650 2654
imp 2645 2655
all 2656
= 492 2372
imp 2658 83
all 2659
imp 2660 83
* 2051 126
+ 2662 17
= 2663 2372
imp 2664 83
imp 2661 2665
imp 2666 83
= 7 2372
imp 2668 83
all 2669
imp 2670 83
+ 2373 1
= 2672 2372
imp 2673 83
imp 2671 2674
imp 2675 83
= 126 5
imp 2677 514
imp 2678 83
imp 2676 2679
imp 2667 2680
all 2681
all 2682
v n9
= 492 2684
imp 2685 83
all 2686
imp 2687 83
* 2372 111
+ 2689 17
= 2690 2684
imp 2691 83
imp 2688 2692
imp 2693 83
= 7 2684
imp 2695 83
all 2696
imp 2697 83
+ 2432 1
= 2699 2684
imp 2700 83
imp 2698 2701
imp 2702 83
imp 2703 516
imp 2694 2704
all 2705
all 2706
all 2707
v n10
= 498 2709
imp 2710 83
imp 496 2711
imp 2712 83
= 507 2709
imp 2714 83
imp 506 2715
imp 2716 83
imp 2717 516
imp 2713 2718
all 2719
all 2720
all 2721
all 2722
spec 523 471 872
spec 2723 126 2724
spec 2708 5 2725
spec 2683 111 2726
spec 2657 1 2727
spec 2633 17 2728
mp 2611 2729 872
mp 2600 2730 872
mp 2598 872 872
intro 2732
intro 2733
mp 2602 2731 2734
intro 2735
dne 2736
intro 2737
mp 496 872 872
mp 2591 2739 872
intro 2740
mp 2600 2738 2741
mp 2598 872 2742
intro 2743
gen 2744
mp 2593 872 2745
intro 2746
dne 2747
intro 2748
mp 2594 872 872
intro 2750
intro 2751
mp 2596 872 2752
intro 2753
dne 2754
mp 2594 2749 2755
intro 2756
mp 1952 872 872
intro 2758
intro 2759
mp 2596 872 2760
intro 2761
dne 2762
mp 1952 2757 2763
intro 2764
= 5 126
imp 2223 2766
imp 2228 2597
imp 2768 83
imp 2767 2769
mp 2768 872 872
intro 2771
intro 2772
mp 2770 872 2773
intro 2774
dne 2775
= 0 111
imp 2777 83
= 2 126
imp 2779 83
all 2780
imp 2781 83
imp 1768 219
imp 96 2783
spec 209 0 872
spec 2784 111 2785
spec 96 111 872
mp 2782 2786 2787
subst 190 0 111 872 2553
mp 2223 872 2789
intro 2790
mp 2778 2788 2791
mp 2228 2776 2792
mp 2597 2765 2793
intro 2794
mp 2261 872 872
mp 754 2796 872
intro 2797
mp 2590 2795 2798
mp 37 872 2799
intro 2800
gen 2801
mp 756 872 2802
intro 2803
dne 2804
intro 2805
mp 757 872 872
intro 2807
intro 2808
mp 759 872 2809
intro 2810
dne 2811
mp 757 2806 2812
intro 2813
mp 636 872 872
intro 2815
intro 2816
mp 759 872 2817
intro 2818
dne 2819
mp 636 2814 2820
intro 2821
mp 761 872 872
intro 2823
intro 2824
mp 763 872 2825
intro 2826
dne 2827
= 0 17
imp 2829 83
spec 2784 17 2785
mp 2098 2831 2102
subst 190 0 17 872 2553
mp 264 872 2833
intro 2834
mp 2830 2832 2835
mp 270 2828 2836
mp 760 2822 2837
mp 103 872 2838
intro 2839
mp 308 872 872
intro 2841
intro 2842
mp 320 872 2843
intro 2844
dne 2845
mp 264 2846 872
subst 355 1 111 2847 1077
mp 752 872 872
intro 2849
intro 2850
mp 763 872 2851
intro 2852
dne 2853
mp 264 2854 872
subst 513 111 1 2848 2855
mp 103 872 2856
intro 2857
mp 2588 2840 2858
intro 2859
dne 2860
intro 2861
intro 2862
gen 2863
gen 2864
gen 2865
gen 2866
mp 770 2587 2867
intro 2868
imp 692 83
+ 126 2373
+ 17 2375
= 2871 2872
imp 2873 83
all 2874
imp 2875 83
imp 2876 83
all 2877
imp 2878 83
= 492 728
imp 2880 83
all 2881
imp 2882 83
imp 2359 513
imp 2883 2884
imp 2879 2885
+ 111 2432
+ 17 2434
= 2887 2888
imp 2889 83
all 2890
imp 2891 83
imp 2892 83
all 2893
imp 2894 83
imp 2419 103
imp 2402 2896
imp 2895 2897
all 2898
spec 641 126 872
spec 2899 5 2900
spec 2886 1 2901
= 730 1996
imp 2903 83
all 2904
imp 2905 83
imp 2906 83
all 2907
imp 2908 83
+ 471 731
= 1995 2910
imp 2911 83
all 2912
imp 2913 83
imp 2914 83
all 2915
imp 2916 83
+ 728 2375
= 2871 2918
imp 2919 83
all 2920
imp 2921 83
imp 2922 83
all 2923
imp 2924 83
+ 728 2373
= 2926 2872
imp 2927 83
all 2928
imp 2929 83
imp 2930 83
all 2931
imp 2932 83
imp 2933 2879
imp 2925 2934
+ 111 2434
= 2433 2936
imp 2937 83
all 2938
imp 2939 83
imp 2940 83
all 2941
imp 2942 83
= 2433 2888
imp 2944 83
all 2945
imp 2946 83
imp 2947 83
all 2948
imp 2949 83
imp 2895 2950
imp 2943 2951
all 2952
* 2684 5
+ 126 2954
* 2684 1
+ 111 2956
= 2955 2957
imp 2958 83
all 2959
imp 2960 83
imp 2961 83
all 2962
imp 2963 83
+ 111 2954
+ 17 2956
= 2965 2966
imp 2967 83
all 2968
imp 2969 83
imp 2970 83
all 2971
imp 2972 83
= 2955 2966
imp 2974 83
all 2975
imp 2976 83
imp 2977 83
all 2978
imp 2979 83
imp 2973 2980
imp 2964 2981
all 2982
all 2983
spec 663 126 872
spec 2984 5 2985
spec 2953 111 2986
spec 2935 1 2987
imp 2332 1002
= 2360 471
imp 2990 83
all 2991
imp 2992 83
imp 2993 83
imp 2359 2994
imp 2995 83
imp 2338 2996
imp 2997 83
imp 2989 2998
imp 2999 83
+ 17 2373
= 3001 2918
imp 3002 83
all 3003
imp 3004 83
imp 3005 83
all 3006
imp 3007 83
imp 3000 3008
spec 2061 126 2062
spec 3009 5 3010
mp 714 3011 872
mp 2917 2988 3012
+ 471 2375
= 2926 3014
imp 3015 83
all 3016
imp 3017 83
imp 3018 83
all 3019
imp 3020 83
+ 471 2373
= 3022 2872
imp 3023 83
all 3024
imp 3025 83
imp 3026 83
all 3027
imp 3028 83
imp 3029 2933
imp 3021 3030
+ 2051 2432
= 3032 2936
imp 3033 83
all 3034
imp 3035 83
imp 3036 83
all 3037
imp 3038 83
= 3032 2888
imp 3040 83
all 3041
imp 3042 83
imp 3043 83
all 3044
imp 3045 83
imp 2895 3046
imp 3039 3047
all 3048
spec 2984 111 2985
spec 3049 17 3050
spec 3031 1 3051
mp 739 3052 872
+ 17 729
= 3054 732
imp 3055 83
all 3056
imp 3057 83
imp 3058 83
all 3059
imp 3060 83
+ 111 2373
= 3062 2872
imp 3063 83
all 3064
imp 3065 83
imp 3066 83
all 3067
imp 3068 83
+ 111 2375
= 3001 3070
imp 3071 83
all 3072
imp 3073 83
imp 3074 83
all 3075
imp 3076 83
imp 3069 3077
+ 17 2432
= 3079 2936
imp 3080 83
all 3081
imp 3082 83
imp 3083 83
all 3084
imp 3085 83
imp 2895 3086
all 3087
spec 464 126 872
spec 3088 1 3089
spec 3078 17 3090
imp 2332 307
= 2360 126
imp 3093 83
all 3094
imp 3095 83
imp 3096 83
imp 2359 3097
imp 3098 83
imp 2338 3099
imp 3100 83
imp 3092 3101
imp 3102 83
= 3001 3014
imp 3104 83
all 3105
imp 3106 83
imp 3107 83
all 3108
imp 3109 83
imp 3103 3110
spec 2194 126 2195
spec 3111 1 3112
mp 727 3113 872
mp 3061 3091 3114
mp 2010 3053 3115
mp 2909 3013 3116
mp 2003 2902 3117
mp 711 872 872
intro 3119
intro 3120
mp 713 872 3121
intro 3122
dne 3123
= 0 126
imp 3125 83
= 2 471
imp 3127 83
all 3128
imp 3129 83
spec 2784 126 2785
spec 96 126 872
mp 3130 3131 3132
subst 190 0 126 872 2553
mp 692 872 3134
intro 3135
mp 3126 3133 3136
mp 698 3124 3137
mp 702 872 872
intro 3139
intro 3140
mp 709 3138 3141
intro 3142
dne 3143
mp 702 3118 3144
mp 724 872 872
intro 3146
intro 3147
mp 726 872 3148
intro 3149
dne 3150
mp 698 3151 3137
mp 506 872 872
intro 3153
intro 3154
mp 722 3152 3155
intro 3156
dne 3157
mp 506 3145 3158
mp 103 872 3159
intro 3160
mp 715 872 872
intro 3162
intro 3163
mp 726 872 3164
intro 3165
dne 3166
mp 692 3167 872
subst 355 1 17 3168 1077
+ 471 675
+ 126 48
= 3170 3171
imp 3172 83
all 3173
imp 3174 83
imp 3175 83
all 3176
imp 3177 83
imp 3178 2598
imp 2598 3178
imp 3180 83
imp 3179 3181
+ 728 675
= 3183 677
imp 3184 83
all 3185
imp 3186 83
imp 3187 83
all 3188
imp 3189 83
imp 3190 2628
imp 2628 3190
imp 3192 83
imp 3191 3193
imp 3194 83
spec 690 111 872
spec 3195 17 3196
mp 3179 872 872
intro 3198
intro 3199
mp 3182 3197 3200
intro 3201
dne 3202
+ 728 69
+ 471 70
= 3204 3205
imp 3206 83
all 3207
imp 3208 83
imp 3209 83
all 3210
imp 3211 83
subst 3212 126 0 872 872
mp 3178 3203 3213
subst 2628 17 1 3169 3214
mp 694 872 872
intro 3216
intro 3217
mp 713 872 3218
intro 3219
dne 3220
mp 692 3221 872
subst 513 111 1 3215 3222
mp 103 872 3223
intro 3224
mp 2870 3161 3225
intro 3226
dne 3227
intro 3228
mp 740 872 3229
= 1995 732
imp 3231 83
all 3232
imp 3233 83
imp 3234 83
all 3235
imp 3236 83
= 730 1987
imp 3238 83
all 3239
imp 3240 83
imp 3241 83
all 3242
imp 3243 83
= 2926 2376
imp 3245 83
all 3246
imp 3247 83
imp 3248 83
all 3249
imp 3250 83
imp 2879 2933
imp 3251 3252
spec 3049 5 3050
spec 3253 17 3254
= 3001 2376
imp 3256 83
all 3257
imp 3258 83
imp 3259 83
all 3260
imp 3261 83
imp 2879 3262
spec 3088 5 3089
spec 3263 111 3264
mp 2917 3265 3012
mp 3244 3255 3266
subst 327 5 1 872 1106
subst 3110 1 5 3268 3114
mp 3237 3267 3269
intro 3270
mp 741 3230 3271
intro 3272
intro 3273
intro 3274
gen 3275
gen 3276
gen 3277
gen 3278
gen 3279
mp 751 2869 3280
intro 3281
* 0 17
+ 126 3283
= 3284 1
= 676 1
add0 17
law 3287
= 676 112
spec 49 1 872
refl 677
law 3291
subst 3289 48 0 3290 3292
subst 3286 1351 17 3288 3293
subst 3285 677 17 3294 872
= 1 3284
+ 111 0
add0 111
law 3298
= 3284 127
spec 49 5 872
refl 676
law 3302
subst 3300 675 0 3301 3303
subst 3285 3297 111 3299 3304
subst 3296 676 111 3305 3303
subst 2628 676 17 3295 3306
mp 2598 872 3307
intro 3308
gen 3309
mp 680 872 3310
intro 3311
dne 3312
mp 37 872 3313
intro 3314
gen 3315
mp 683 872 3316
intro 3317
dne 3318
intro 3319
mp 685 872 3320
+ 126 675
= 3322 677
imp 3323 83
all 3324
imp 3325 83
imp 3326 83
all 3327
imp 3328 83
+ 17 675
= 3330 677
imp 3331 83
all 3332
imp 3333 83
imp 3334 83
all 3335
imp 3336 83
spec 673 0 872
spec 3337 5 3338
subst 3329 5 1 872 3339
intro 3340
mp 686 3321 3341
intro 3342
gen 3343
gen 3344
mp 691 3282 3345
intro 3346
+ 5 2561
+ 5 70
= 3348 3349
imp 3350 83
all 3351
imp 3352 83
spec 670 0 872
+ 1 2557
= 3355 3355
spec 3351 0 872
refl 3355
law 3358
mp 3356 3357 3359
intro 3360
mp 3353 3354 3361
intro 3362
gen 3363
gen 3364
mp 674 3347 3365
intro 3366
= 3022 2376
imp 3368 83
all 3369
imp 3370 83
imp 3371 83
all 3372
+ 471 2434
= 3032 3374
imp 3375 83
all 3376
imp 3377 83
imp 3378 83
all 3379
imp 3380 83
+ 2372 2954
+ 728 2956
= 3382 3383
imp 3384 83
all 3385
imp 3386 83
imp 3387 83
all 3388
imp 3389 83
* 2372 132
+ 2051 3391
= 3392 3374
imp 3393 83
all 3394
imp 3395 83
spec 3388 134 872
* 2051 134
+ 728 3398
* 2051 25
+ 126 3400
= 3399 3401
spec 3394 25 872
= 3392 1
* 2051 111
+ 728 3405
+ 3406 2373
* 2372 126
+ 2051 3408
* 2372 17
+ 3409 3410
= 3411 1
* 2051 17
+ 471 3413
+ 3414 2373
+ 728 2689
+ 3416 3410
= 3417 1
+ 3022 3413
+ 728 3410
+ 3420 2689
= 3421 1
+ 2376 3413
+ 2433 2689
= 3424 1
* 1 2051
* 17 2051
+ 3427 126
+ 3426 3428
* 2372 134
+ 471 3430
= 1 3431
= 3431 1
+ 3426 3427
+ 126 3434
* 5 2372
* 111 2372
+ 3436 3437
+ 471 3438
= 3439 1
+ 126 3427
+ 3426 3441
+ 471 3437
+ 3436 3443
+ 3436 1
= 3444 3445
+ 471 1
+ 1 471
= 3447 3448
spec 15 126 872
spec 3449 3427 3450
refl 3442
law 3452
subst 3446 3441 3428 3451 3453
+ 471 3445
+ 3436 3447
= 3455 3456
+ 728 8
+ 728 1
+ 5 3459
= 3458 3460
all 3461
spec 34 126 872
spec 3462 3426 3463
spec 3457 3427 3464
subst 3440 3442 3429 3454 3465
= 3431 3447
= 3430 1
* 2051 42
* 2372 623
= 3470 1
+ 2375 3413
+ 2432 2689
= 3473 1
+ 3426 3413
+ 3436 2689
= 3476 3445
* 1 2372
= 2434 3478
spec 66 2051 872
spec 3479 17 3480
refl 3475
law 3482
subst 3477 3413 3427 3481 3483
+ 1 2689
= 3473 3485
spec 3479 1 3480
refl 3472
law 3488
subst 3486 2375 3426 3487 3489
subst 3474 3475 3434 3484 3490
* 2372 8
+ 2432 2434
= 3492 3493
* 2684 8
+ 2954 2956
= 3495 3496
all 3497
spec 74 2051 872
spec 3498 1 3499
spec 3494 17 3500
subst 3471 3472 3434 3491 3501
= 3430 2434
+ 1 111
= 112 3504
spec 15 17 872
spec 3505 1 3506
refl 3400
law 3508
subst 3503 25 42 3507 3509
subst 3468 3469 3434 3502 3510
refl 3401
law 3512
subst 3467 3400 3434 3511 3513
subst 3433 3435 3429 3466 3514
subst 3432 3401 3429 3515 3513
+ 3426 126
+ 3517 3427
+ 3436 471
+ 3519 3437
= 3520 1
+ 3519 1
= 3522 3456
* 17 2684
+ 3524 5
+ 3525 1
+ 3524 8
= 3526 3527
all 3528
spec 23 3426 872
spec 3529 126 3530
spec 3523 3427 3531
subst 3521 3442 3429 3454 3532
+ 3517 3413
+ 3519 2689
= 3535 3522
refl 3534
law 3537
subst 3536 3413 3427 3481 3538
= 3424 3485
= 2433 1
+ 126 3426
spec 3449 3426 3450
= 2433 3447
refl 2376
law 3545
subst 3544 2375 3426 3487 3546
subst 3541 3542 3517 3543 3547
refl 3423
law 3549
subst 3540 2376 3517 3548 3550
subst 3425 3534 3518 3539 3551
subst 3425 3518 3429 3533 3552
subst 3425 3429 3401 3516 3553
= 3421 3485
refl 3419
law 3556
subst 3555 3022 2376 872 3557
subst 3422 3423 3401 3554 3558
* 5 2051
+ 3427 471
+ 3560 3561
= 1 3421
+ 3560 471
+ 3564 3427
* 17 2372
+ 3566 728
+ 3567 3437
= 3568 1
+ 471 3427
+ 3560 3570
+ 728 3437
+ 3566 3572
+ 3566 1
= 3573 3574
+ 1 728
= 3459 3576
spec 15 471 872
spec 3577 3427 3578
refl 3571
law 3580
subst 3575 3570 3561 3579 3581
+ 3567 1
+ 3566 3459
= 3583 3584
* 111 2684
+ 3586 5
+ 3587 1
+ 3586 8
= 3588 3589
all 3590
spec 23 3560 872
spec 3591 471 3592
spec 3585 3427 3593
subst 3569 3571 3562 3582 3594
+ 3564 3413
+ 3567 2689
= 3597 3583
refl 3596
law 3599
subst 3598 3413 3427 3481 3600
= 3420 1
+ 471 3560
spec 3577 3560 3578
= 3420 3459
spec 3479 5 3480
refl 3022
law 3607
subst 3605 2373 3560 3606 3608
subst 3602 3603 3564 3604 3609
subst 3555 3022 3564 3610 3557
subst 3422 3596 3565 3601 3611
subst 3422 3565 3562 3595 3612
subst 3563 3419 3562 3613 3557
+ 3561 3560
+ 3437 728
+ 3616 3566
= 3617 1
+ 3427 3564
+ 3437 3574
+ 3437 1
+ 3566 3621
= 3620 3622
* 126 2684
+ 3624 8
+ 3624 1
+ 5 3626
= 3625 3627
all 3628
spec 34 3427 872
spec 3629 3560 3630
spec 3623 471 3631
+ 3427 3603
+ 728 3566
+ 3437 3634
= 3635 3621
refl 3633
law 3637
subst 3636 3603 3564 3604 3638
+ 3616 1
+ 3437 3459
= 3640 3641
+ 3624 5
+ 3643 1
= 3644 3625
all 3645
spec 23 3427 872
spec 3646 471 3647
spec 3642 3560 3648
subst 3618 3633 3619 3639 3649
subst 3618 3619 3562 3632 3650
+ 3561 2373
+ 3616 3410
= 3653 3640
refl 3652
law 3655
subst 3654 2373 3560 3606 3656
+ 1 3410
= 3417 3658
= 3416 1
= 3416 3459
refl 3414
law 3662
subst 3661 3413 3427 3481 3663
subst 3660 3570 3561 3579 3664
refl 3415
law 3666
subst 3659 3414 3561 3665 3667
subst 3418 3652 3615 3657 3668
subst 3418 3615 3562 3651 3669
subst 3418 3562 3419 3614 3670
subst 3418 3419 3401 3559 3671
= 3411 3658
refl 3407
law 3674
subst 3673 3406 3414 872 3675
subst 3412 3415 3401 3672 3676
* 111 2051
+ 3678 728
+ 3560 3679
= 1 3411
+ 3679 3560
* 126 2372
+ 3683 2051
+ 3684 3566
= 3685 1
+ 3560 728
+ 3678 3687
+ 3683 3574
+ 3683 1
+ 3566 3690
= 3689 3691
* 471 2684
+ 3693 8
+ 3693 1
+ 5 3695
= 3694 3696
all 3697
spec 34 3678 872
spec 3698 3560 3699
spec 3692 728 3700
+ 728 3560
+ 3678 3702
+ 2051 3566
+ 3683 3704
= 3705 3690
+ 2051 1
+ 1 2051
= 3707 3708
spec 15 728 872
spec 3709 3560 3710
refl 3703
law 3712
subst 3706 3702 3687 3711 3713
+ 3684 1
+ 3683 3707
= 3715 3716
+ 3693 5
+ 3718 1
= 3719 3694
all 3720
spec 23 3678 872
spec 3721 728 3722
spec 3717 3560 3723
subst 3686 3703 3688 3714 3724
subst 3686 3688 3680 3701 3725
+ 3679 2373
+ 3684 3410
= 3728 3715
refl 3727
law 3730
subst 3729 2373 3560 3606 3731
= 3409 1
+ 728 3678
spec 3709 3678 3710
= 3409 3707
spec 3479 111 3480
refl 3406
law 3738
subst 3736 3405 3678 3737 3739
subst 3733 3734 3679 3735 3740
subst 3673 3406 3679 3741 3675
subst 3412 3727 3682 3732 3742
subst 3412 3682 3680 3726 3743
subst 3681 3407 3680 3744 3675
+ 3560 3678
+ 728 3746
+ 3566 3683
+ 2051 3748
= 3749 1
+ 3560 3734
+ 2051 3683
+ 3566 3752
= 3753 3574
refl 3751
law 3755
subst 3754 3734 3679 3735 3756
+ 2051 3574
+ 3566 3707
= 3758 3759
+ 2372 8
+ 2372 1
+ 5 3762
= 3761 3763
all 3764
spec 34 728 872
spec 3765 3560 3766
spec 3760 3678 3767
subst 3750 3751 3680 3757 3768
= 3392 3707
= 3391 1
* 2051 623
* 2372 561
= 3773 1
+ 2373 3405
+ 3410 3408
= 3776 1
+ 3560 3405
+ 3566 3408
= 3779 3574
refl 3778
law 3781
subst 3780 3405 3678 3737 3782
+ 1 3408
= 3776 3784
refl 3775
law 3786
subst 3785 2373 3560 3606 3787
subst 3777 3778 3746 3783 3788
* 2372 25
+ 3410 2434
= 3790 3791
spec 3498 5 3499
spec 3792 111 3793
subst 3774 3775 3746 3789 3794
= 3391 2434
+ 1 126
= 127 3797
spec 15 111 872
spec 3798 5 3799
refl 3398
law 3801
subst 3796 134 623 3800 3802
subst 3771 3772 3746 3795 3803
refl 3399
law 3805
subst 3770 3398 3746 3804 3806
subst 3404 3747 3680 3769 3807
subst 3404 3680 3407 3745 3808
subst 3404 3407 3401 3677 3809
mp 3402 3403 3810
intro 3811
mp 3396 3397 3812
intro 3813
mp 3390 872 3814
intro 3815
gen 3816
mp 3370 872 3817
intro 3818
dne 3819
mp 3381 872 3820
intro 3821
gen 3822
mp 3373 872 3823
intro 3824
dne 3825
mp 3251 872 3826
intro 3827
gen 3828
mp 578 872 3829
intro 3830
dne 3831
mp 3244 872 3832
intro 3833
gen 3834
mp 581 872 3835
intro 3836
dne 3837
intro 3838
intro 3839
gen 3840
gen 3841
gen 3842
gen 3843
mp 664 3367 3844
intro 3845
= 8 111
imp 3847 83
all 3848
imp 3849 83
imp 3850 513
imp 120 3851
spec 213 5 872
spec 3852 1 3853
+ 5 126
= 492 3855
imp 3856 83
all 3857
imp 3858 83
imp 3859 120
imp 658 3860
+ 5 471
= 168 3862
imp 3863 83
all 3864
imp 3865 83
imp 3866 107
imp 2003 3867
all 3868
spec 631 17 872
spec 3869 5 3870
spec 3861 1 3871
mp 452 3872 872
= 112 623
imp 3874 83
all 3875
imp 3876 83
= 127 5
imp 3878 83
all 3879
imp 3880 83
imp 3881 1528
imp 2261 3882
= 470 17
imp 3884 83
all 3885
imp 3886 83
imp 107 2086
imp 3887 3888
all 3889
spec 124 6 872
spec 3890 17 3891
spec 3883 42 3892
mp 636 3893 872
spec 3875 1 872
mp 1343 3895 3507
intro 3896
mp 3877 3894 3897
mp 627 3873 3898
mp 107 3854 3899
= 7 564
imp 3901 83
all 3902
imp 3903 83
= 168 3855
imp 3905 83
all 3906
imp 3907 83
imp 3908 107
imp 651 3909
spec 3869 1 3870
spec 3910 5 3911
+ 126 565
= 2151 3913
imp 3914 83
all 3915
imp 3916 83
imp 3917 83
all 3918
imp 3919 83
imp 658 3920
= 3054 1987
imp 3922 83
all 3923
imp 3924 83
imp 3925 83
all 3926
imp 3927 83
imp 2003 3928
all 3929
spec 464 17 872
spec 3930 5 3931
spec 3921 1 3932
mp 452 3933 872
mp 461 3912 3934
= 112 564
imp 3936 83
all 3937
imp 3938 83
imp 3881 185
imp 1952 3940
+ 5 17
imp 107 1528
imp 1948 3943
all 3944
spec 124 192 872
spec 3945 17 3946
spec 3941 3942 3947
mp 249 3948 872
= 18 3942
spec 3937 5 872
spec 3505 5 3506
mp 3950 3951 3952
intro 3953
mp 3939 3949 3954
mp 3904 3935 3955
mp 203 3900 3956
intro 3957
intro 3958
intro 3959
gen 3960
gen 3961
gen 3962
mp 642 3846 3963
intro 3964
= 168 17
imp 3966 83
all 3967
imp 3968 83
spec 180 5 872
+ 623 1
= 3971 17
imp 3972 83
all 3973
imp 3974 83
= 492 561
imp 3976 83
all 3977
imp 3978 83
+ 561 1
= 3980 5
imp 3981 83
all 3982
imp 3983 83
imp 3984 1528
imp 3979 3985
spec 3890 42 3891
spec 3986 5 3987
mp 627 3988 872
imp 185 3984
imp 651 3990
+ 17 471
+ 3992 1
= 3993 5
imp 3994 83
all 3995
imp 3996 83
imp 185 3997
imp 2003 3998
all 3999
spec 621 17 872
spec 4000 1 4001
spec 3991 5 4002
mp 461 4003 3934
imp 120 83
imp 4005 249
spec 467 5 872
spec 4006 1 4007
mp 199 4008 872
mp 332 4004 4009
mp 3975 3989 4010
mp 3969 3970 4011
intro 4012
dne 4013
intro 4014
intro 4015
gen 4016
gen 4017
gen 4018
mp 632 3965 4019
intro 4020
= 25 167
imp 4022 83
all 4023
imp 4024 83
= 112 227
imp 4026 83
all 4027
imp 4028 83
imp 1528 120
imp 4029 4030
= 127 17
imp 4032 83
all 4033
imp 4034 83
imp 107 3881
imp 4035 4036
all 4037
spec 124 5 872
spec 4038 6 4039
spec 4031 1 4040
spec 101 5 872
mp 4025 4041 4042
mp 185 4043 872
+ 111 126
+ 4045 1
= 4046 17
imp 4047 83
all 4048
imp 4049 83
= 158 17
imp 4051 83
all 4052
imp 4053 83
= 4046 134
imp 4055 83
all 4056
imp 4057 83
+ 126 471
+ 4059 1
= 4060 132
imp 4061 83
all 4062
imp 4063 83
= 133 5
imp 4065 83
all 4066
imp 4067 83
= 4060 5
imp 4069 83
all 4070
imp 4071 83
imp 4068 4072
imp 4064 4073
+ 471 728
+ 4075 1
= 4076 17
imp 4077 83
all 4078
imp 4079 83
= 4076 5
imp 4081 83
all 4082
imp 4083 83
imp 107 4084
imp 4080 4085
all 4086
spec 124 564 872
spec 4087 25 4088
spec 4074 5 4089
= 112 111
imp 4091 83
all 4092
imp 4093 83
= 127 126
imp 4095 83
all 4096
imp 4097 83
= 3447 5
imp 4099 83
all 4100
imp 4101 83
+ 126 5
= 4060 4103
imp 4104 83
all 4105
imp 4106 83
imp 4102 4107
imp 4098 4108
= 3447 471
imp 4110 83
all 4111
imp 4112 83
+ 471 17
+ 4114 1
+ 471 5
= 4115 4116
imp 4117 83
all 4118
imp 4119 83
imp 107 4120
imp 4113 4121
all 4122
= 3459 111
imp 4124 83
all 4125
imp 4126 83
+ 728 17
+ 4128 1
= 4129 134
imp 4130 83
all 4131
imp 4132 83
imp 107 4133
imp 4127 4134
all 4135
all 4136
spec 143 17 872
spec 4137 17 4138
spec 4123 111 4139
spec 4109 1 4140
spec 91 17 872
mp 4094 4141 4142
= 565 5
imp 4144 83
all 4145
imp 4146 83
imp 191 4102
imp 4147 4148
spec 559 111 872
spec 4149 1 4150
+ 132 565
= 574 4152
imp 4153 83
all 4154
imp 4155 83
imp 4156 83
all 4157
imp 4158 83
imp 4159 2473
imp 2473 4159
imp 4161 83
imp 4160 4162
+ 4114 731
= 730 4164
imp 4165 83
all 4166
imp 4167 83
imp 4168 83
all 4169
imp 4170 83
imp 4171 4147
imp 4147 4171
imp 4173 83
imp 4172 4174
imp 4175 83
+ 596 2375
= 3062 4177
imp 4178 83
all 4179
imp 4180 83
imp 4181 83
all 4182
imp 4183 83
= 731 5
imp 4185 83
all 4186
imp 4187 83
imp 4184 4188
imp 4188 4184
imp 4190 83
imp 4189 4191
imp 4192 83
all 4193
spec 611 111 872
spec 4194 17 4195
spec 4176 1 4196
mp 4160 872 872
intro 4198
intro 4199
mp 4163 4197 4200
intro 4201
dne 4202
= 1 134
refl 25
law 4205
subst 4204 25 5 872 4206
subst 2909 5 25 4207 872
mp 4159 4203 4208
mp 2473 4151 4209
mp 191 4210 872
mp 3881 4143 4211
mp 4058 4090 4212
= 134 1
imp 4214 4068
spec 109 25 872
spec 4215 5 4216
mp 104 4217 872
mp 4054 4213 4218
intro 4219
= 111 1
imp 4221 83
imp 2086 4222
spec 188 17 872
spec 4223 5 4224
mp 1948 4225 872
= 3297 1
= 3297 112
subst 355 1 0 872 1077
refl 1351
law 4230
subst 4228 0 1 4229 4231
subst 4227 25 5 872 4232
= 1 3297
subst 4234 1351 17 3288 4231
subst 4221 1351 5 4233 4235
mp 37 4226 4236
intro 4237
mp 191 4220 4238
mp 4050 872 4239
intro 4240
gen 4241
mp 106 4044 4242
intro 4243
dne 4244
intro 4245
intro 4246
gen 4247
gen 4248
gen 4249
mp 622 4021 4250
intro 4251
imp 2480 2473
spec 440 17 872
spec 4253 1 4254
+ 596 442
+ 3297 444
= 4256 4257
imp 4258 83
all 4259
imp 4260 83
imp 4261 83
all 4262
imp 4263 83
+ 564 562
+ 1351 565
= 4265 4266
imp 4267 83
all 4268
imp 4269 83
imp 4270 83
all 4271
imp 4272 83
= 643 2275
imp 4274 83
all 4275
imp 4276 83
imp 4277 83
all 4278
imp 4279 83
imp 4273 4280
+ 561 729
+ 564 731
= 4282 4283
imp 4284 83
all 4285
imp 4286 83
imp 4287 83
all 4288
imp 4289 83
imp 4290 1994
all 4291
+ 561 2373
+ 564 2375
= 4293 4294
imp 4295 83
all 4296
imp 4297 83
imp 4298 83
all 4299
imp 4300 83
= 2871 3070
imp 4302 83
all 4303
imp 4304 83
imp 4305 83
all 4306
imp 4307 83
imp 4301 4308
all 4309
all 4310
spec 586 17 872
spec 4311 1 4312
spec 4292 0 4313
spec 4281 5 4314
+ 126 111
+ 4316 562
= 4317 644
imp 4318 83
all 4319
imp 4320 83
imp 4321 83
all 4322
imp 4323 83
= 1 1351
refl 1349
law 4326
subst 4325 1349 5 1355 4327
refl 8
law 4329
spec 3921 8 3932
mp 604 4331 872
subst 3920 8 8 4330 4332
subst 4324 5 1349 4328 4333
mp 4264 4315 4334
mp 2139 4255 4335
intro 4336
mp 605 872 4337
= 4256 454
imp 4339 83
all 4340
imp 4341 83
imp 4342 83
all 4343
imp 4344 83
+ 4316 565
= 2151 4346
imp 4347 83
all 4348
imp 4349 83
imp 4350 83
all 4351
imp 4352 83
imp 4324 4353
spec 3930 8 3931
spec 4354 5 4355
+ 126 0
+ 4357 565
= 2151 4358
imp 4359 83
all 4360
imp 4361 83
imp 4362 83
all 4363
imp 4364 83
imp 4280 4273
imp 1994 4290
all 4367
imp 4308 4301
all 4369
all 4370
spec 591 17 872
spec 4371 1 4372
spec 4368 0 4373
spec 4366 5 4374
spec 2481 1 2482
mp 415 4376 872
mp 2139 4375 4377
subst 4365 8 8 4330 4378
subst 4324 1349 5 1355 4379
mp 4345 4356 4380
intro 4381
mp 606 4338 4382
intro 4383
gen 4384
gen 4385
gen 4386
mp 612 4252 4387
intro 4388
= 443 2132
imp 4390 83
all 4391
imp 4392 83
imp 4393 83
all 4394
imp 4395 83
* 111 0
+ 17 4397
= 4398 427
imp 4399 83
all 4400
imp 4401 83
spec 4394 0 872
= 3348 1819
spec 4400 1 872
= 4398 1
= 147 1
+ 0 147
= 1 4408
= 4408 1
+ 0 1470
spec 3 1470 872
= 4408 2
* 1 111
= 309 4414
spec 66 17 872
spec 4415 1 4416
refl 1819
law 4418
subst 4413 70 1470 4417 4419
subst 4410 4411 1470 4412 4420
subst 4409 1819 1470 4421 4419
subst 4407 1470 1819 4422 4417
= 1 147
refl 70
law 4425
subst 4424 70 5 872 4426
subst 513 70 1819 4423 4427
= 4398 25
mul0 17
law 4430
refl 3348
law 4432
subst 4429 2561 0 4431 4433
subst 4406 1349 5 1355 4434
subst 4406 5 1819 4428 4435
mp 4404 4405 4436
intro 4437
mp 4402 4403 4438
intro 4439
mp 4396 872 4440
intro 4441
gen 4442
mp 437 872 4443
intro 4444
dne 4445
intro 4446
gen 4447
gen 4448
mp 595 4389 4449
intro 4450
+ 111 471
+ 4452 729
+ 4045 731
= 4453 4454
imp 4455 83
all 4456
imp 4457 83
imp 4458 83
all 4459
imp 4460 83
+ 126 728
+ 4462 2373
+ 4059 2375
= 4463 4464
imp 4465 83
all 4466
imp 4467 83
imp 4468 83
all 4469
imp 4470 83
* 728 17
+ 4452 4472
= 4473 4454
imp 4474 83
all 4475
imp 4476 83
spec 4469 5 872
spec 4475 1 872
= 4473 1
+ 17 574
+ 471 4472
+ 111 4482
= 4483 1
+ 17 575
+ 111 1986
= 4486 1
* 1 471
+ 4488 564
+ 4045 729
= 1 4490
= 4490 1
+ 564 4488
* 5 728
+ 4045 4494
= 4495 1
+ 4488 111
+ 17 4497
+ 4494 1
+ 111 4499
+ 4494 112
= 4500 4501
+ 126 8
+ 5 127
= 4503 4504
all 4505
spec 34 17 872
spec 4506 4488 4507
spec 4502 111 4508
+ 111 4488
+ 17 4510
+ 126 4494
+ 111 4512
= 4513 112
spec 3798 4488 3799
refl 4511
law 4516
subst 4514 4510 4497 4515 4517
+ 111 127
= 4046 4519
+ 4103 1
= 4521 4503
all 4522
spec 23 17 872
spec 4523 111 4524
spec 4520 4488 4525
subst 4496 4511 4498 4518 4526
subst 4496 4498 4489 4509 4527
= 4490 4046
* 1 728
= 731 4530
spec 66 471 872
spec 4531 1 4532
refl 566
law 4534
subst 4529 565 4488 4533 4535
subst 4492 4493 4489 4528 4536
subst 4491 566 4489 4537 4535
= 4486 112
= 1986 1
= 1986 127
refl 575
law 4542
subst 4541 565 4488 4533 4543
subst 4540 4510 4497 4515 4544
refl 4485
law 4546
subst 4539 575 4497 4545 4547
subst 4487 4498 4489 4509 4548
subst 4487 4489 566 4538 4549
= 4483 112
refl 4481
law 4552
subst 4551 574 575 872 4553
subst 4484 4485 566 4550 4554
* 5 471
+ 4556 561
= 1 4483
+ 4556 126
+ 17 4559
* 17 728
+ 4561 1
+ 111 4562
+ 4561 112
= 4563 4564
spec 4506 4556 4507
spec 4565 126 4566
= 4482 1
+ 126 4556
spec 3449 4556 3450
= 4482 3447
spec 4531 5 4532
refl 574
law 4573
subst 4571 562 4556 4572 4574
subst 4568 4569 4559 4570 4575
subst 4551 574 4559 4576 4553
subst 4484 4560 4557 4567 4577
subst 4558 4481 4557 4578 4553
+ 561 4556
+ 4452 4561
= 4581 1
+ 17 4569
+ 471 4561
+ 111 4584
= 4585 112
refl 4583
law 4587
subst 4586 4569 4559 4570 4588
+ 4452 1
+ 111 3447
= 4590 4591
spec 4523 126 4524
spec 4592 4556 4593
subst 4582 4583 4560 4589 4594
subst 4582 4560 4557 4567 4595
= 4473 4590
refl 563
law 4598
subst 4597 562 4556 4572 4599
subst 4480 4580 4557 4596 4600
subst 4480 4557 4481 4579 4601
subst 4480 4481 566 4555 4602
mp 567 4479 4603
intro 4604
mp 4477 4478 4605
intro 4606
mp 4471 872 4607
intro 4608
gen 4609
mp 578 872 4610
intro 4611
dne 4612
mp 4461 872 4613
intro 4614
gen 4615
mp 581 872 4616
intro 4617
dne 4618
intro 4619
gen 4620
gen 4621
gen 4622
gen 4623
mp 592 4451 4624
intro 4625
= 4482 732
imp 4627 83
all 4628
imp 4629 83
spec 3019 5 872
spec 4628 1 872
= 4481 4485
+ 1 4482
+ 1 1986
= 4634 4635
= 4482 1986
imp 4636 4637
+ 1 3406
= 4639 13
= 3406 5
imp 4640 4641
all 4642
spec 46 574 872
spec 4643 575 4644
spec 4638 17 4645
= 1 4486
subst 4647 4485 4489 4549 4547
subst 4492 4489 4485 4648 4537
subst 4480 566 4485 4649 872
= 1 4473
subst 4651 563 4557 4601 4599
subst 4484 4557 563 4652 4578
subst 4484 563 4485 4650 4653
mp 4633 4646 4654
mp 576 4632 4655
intro 4656
mp 4630 4631 4657
intro 4658
mp 3021 872 4659
intro 4660
gen 4661
mp 569 872 4662
intro 4663
dne 4664
mp 739 872 4665
intro 4666
gen 4667
mp 572 872 4668
intro 4669
dne 4670
intro 4671
gen 4672
gen 4673
gen 4674
gen 4675
mp 587 4626 4676
intro 4677
+ 147 1
= 4679 17
imp 4680 83
all 4681
imp 4682 83
= 112 147
imp 4684 83
all 4685
imp 4686 83
= 127 145
imp 4688 83
all 4689
imp 4690 83
= 146 5
imp 4692 83
all 4693
imp 4694 83
imp 4695 3881
imp 4691 4696
= 3447 17
imp 4698 83
all 4699
imp 4700 83
imp 107 4102
imp 4701 4702
all 4703
spec 124 17 872
spec 4704 70 4705
spec 4697 5 4706
= 127 442
imp 4708 83
all 4709
imp 4710 83
imp 219 4711
spec 555 17 872
spec 4712 1 4713
spec 2784 1 2785
spec 96 1 872
mp 96 4715 4716
subst 190 0 1 872 2553
mp 190 872 4718
intro 4719
mp 1768 4717 4720
mp 219 4714 4721
mp 4687 4707 4722
imp 4407 4695
spec 109 70 872
spec 4724 5 4725
mp 435 4726 872
mp 4683 4723 4727
intro 4728
= 147 309
subst 4730 1 0 872 4426
subst 4407 2561 0 4431 4731
subst 513 70 0 4732 4427
mp 265 872 4733
intro 4734
mp 191 4729 4735
mp 116 872 4736
intro 4737
gen 4738
mp 437 872 4739
intro 4740
dne 4741
intro 4742
intro 4743
gen 4744
gen 4745
mp 560 4678 4746
intro 4747
* 17 51
+ 4749 1
= 4750 69
imp 4751 83
all 4752
imp 4753 83
= 25 4749
imp 4755 83
all 4756
imp 4757 83
* 111 51
= 112 4759
imp 4760 83
all 4761
imp 4762 83
+ 4759 1
= 4764 5
imp 4765 83
all 4766
imp 4767 83
imp 4768 120
imp 4763 4769
* 5 51
spec 4038 4771 4039
spec 4770 59 4772
= 5 4771
imp 513 120
spec 109 5 872
spec 4775 4771 4776
= 1 4749
spec 53 5 872
refl 4771
law 4780
subst 4778 4771 5 4779 4781
mp 4774 4777 4782
mp 4758 4773 4783
= 25 17
imp 4785 83
all 4786
imp 4787 83
= 4764 147
imp 4789 83
all 4790
imp 4791 83
imp 219 4792
imp 4094 4793
= 146 442
imp 4795 83
all 4796
imp 4797 83
imp 107 4798
imp 4098 4799
all 4800
= 3447 111
imp 4802 83
all 4803
imp 4804 83
+ 2617 1
= 4806 147
imp 4807 83
all 4808
imp 4809 83
imp 107 4810
imp 4805 4811
all 4812
all 4813
spec 156 5 872
spec 4814 5 4815
spec 4801 51 4816
spec 4794 1 4817
spec 91 5 872
mp 4788 4818 4819
mp 219 4820 872
mp 4754 4784 4821
intro 4822
gen 4823
gen 4824
mp 556 4748 4825
intro 4826
= 4679 126
imp 4828 83
imp 274 4829
imp 4830 83
imp 4831 83
all 4832
imp 4833 83
imp 270 4834
imp 4835 83
imp 2204 4836
imp 4837 83
imp 4838 83
all 4839
imp 1043 83
imp 249 4841
imp 4842 83
imp 4843 83
all 4844
imp 4845 83
imp 297 4846
imp 4847 83
imp 293 4848
imp 4849 83
imp 4850 83
all 4851
imp 4852 83
spec 305 17 872
spec 4853 5 4854
= 443 2164
imp 4856 83
all 4857
imp 4858 83
imp 4859 83
all 4860
imp 4861 83
spec 4860 1 872
+ 111 2561
= 3349 4864
spec 540 0 872
= 426 1
+ 147 17
= 4868 1
+ 126 4397
= 1 4870
= 4870 1
= 4870 127
refl 4864
law 4874
subst 4873 2561 0 4431 4875
subst 4872 3297 111 3299 4876
subst 4871 4864 111 4877 4875
= 146 471
imp 4879 83
imp 506 4880
imp 4881 83
imp 4882 83
all 4883
imp 4884 83
imp 2228 4885
imp 4886 83
imp 2529 4887
imp 4888 83
imp 2223 1002
= 2229 471
imp 4891 83
all 4892
imp 4893 83
imp 4894 83
imp 274 4895
imp 4896 83
imp 2228 4897
imp 4898 83
imp 4890 4899
imp 4900 83
imp 4901 4828
imp 4889 4902
imp 692 265
= 4806 728
imp 4905 83
imp 2359 4906
imp 4907 83
imp 4908 83
all 4909
imp 4910 83
imp 698 4911
imp 4912 83
imp 4904 4913
imp 4914 83
imp 692 1030
= 716 728
imp 4917 83
all 4918
imp 4919 83
imp 4920 83
imp 506 4921
imp 4922 83
imp 698 4923
imp 4924 83
imp 4916 4925
imp 4926 83
imp 4927 508
imp 4915 4928
all 4929
= 276 2051
imp 4931 83
imp 274 4932
imp 4933 83
imp 4934 83
all 4935
imp 4936 83
imp 270 4937
imp 4938 83
imp 266 4939
imp 4940 83
= 1 728
imp 264 4942
= 310 2051
imp 4944 83
all 4945
imp 4946 83
imp 4947 83
imp 249 4948
imp 4949 83
imp 270 4950
imp 4951 83
imp 4943 4952
imp 4953 83
= 250 728
imp 4954 4955
imp 4941 4956
all 4957
all 4958
spec 536 111 872
spec 4959 17 4960
spec 4930 1 4961
spec 4903 5 4962
mp 4838 4963 872
mp 764 4964 872
subst 4869 111 4864 4878 4965
+ 1470 5
= 1 4868
= 4868 42
refl 333
law 4970
subst 4969 70 1470 4417 4971
subst 4968 333 4967 4972 4971
+ 5 1470
spec 1343 1470 1344
= 426 25
refl 3349
law 4977
subst 4976 70 1470 4417 4978
subst 4867 4974 4967 4975 4979
subst 4867 4967 333 4973 4980
subst 4867 333 4864 4966 4981
mp 4865 4866 4982
intro 4983
mp 542 4863 4984
intro 4985
mp 4862 872 4986
intro 4987
gen 4988
mp 4840 4855 4989
intro 4990
dne 4991
intro 4992
gen 4993
gen 4994
gen 4995
mp 549 4827 4996
intro 4997
imp 2223 264
+ 497 1
= 5000 471
imp 5001 83
imp 506 5002
imp 5003 83
imp 5004 83
all 5005
imp 5006 83
imp 2228 5007
imp 5008 83
imp 4999 5009
imp 5010 83
imp 4901 280
imp 5011 5012
imp 2228 5013
imp 4927 511
imp 4915 5015
imp 698 5016
all 5017
imp 4955 83
imp 249 5019
imp 5020 83
imp 4954 5021
imp 4941 5022
imp 270 5023
all 5024
all 5025
spec 530 111 872
spec 5026 17 5027
spec 5018 5 5028
spec 5014 1 5029
mp 270 5030 2836
mp 287 5031 872
mp 321 5032 872
mp 251 872 872
intro 5034
intro 5035
mp 253 5033 5036
intro 5037
dne 5038
mp 251 872 5039
intro 5040
+ 275 5
= 5042 1
spec 3 1 872
= 5042 13
= 275 1
= 275 1470
refl 69
law 5048
subst 5047 17 0 872 5049
subst 5046 675 0 3301 5050
refl 250
law 5052
subst 5045 69 0 5051 5053
subst 5043 2 1 5044 5054
subst 5043 1 111 2847 5055
mp 251 872 5056
intro 5057
mp 2588 5041 5058
intro 5059
dne 5060
intro 5061
intro 5062
gen 5063
gen 5064
gen 5065
gen 5066
mp 537 4998 5067
intro 5068
mp 284 872 872
intro 5070
intro 5071
mp 286 872 5072
intro 5073
dne 5074
mp 270 5075 872
= 5042 126
imp 5077 83
imp 1952 5078
imp 5079 83
* 471 126
+ 5081 1
= 5082 728
imp 5083 83
imp 2359 5084
imp 5085 83
= 5 17
imp 5087 83
imp 4221 5088
+ 497 5
= 5090 471
imp 5091 83
imp 702 5092
imp 5093 83
+ 5081 17
= 5095 728
imp 5096 83
imp 2883 5097
imp 5098 83
imp 2627 2679
imp 5099 5100
= 470 2051
imp 5102 83
all 5103
imp 5104 83
* 728 471
+ 5106 111
= 5107 2051
imp 5108 83
imp 5105 5109
imp 5110 83
= 471 5
imp 5112 4222
imp 5113 83
imp 2650 5114
imp 5111 5115
all 5116
* 2051 728
+ 5118 17
= 5119 2372
imp 5120 83
imp 2661 5121
imp 5122 83
= 728 5
imp 5124 514
imp 5125 83
imp 2676 5126
imp 5123 5127
all 5128
all 5129
spec 2708 111 2725
spec 5130 5 5131
spec 5117 1 5132
spec 5101 17 5133
mp 5094 5134 872
mp 2600 5135 872
mp 5087 872 872
intro 5137
intro 5138
mp 5089 5136 5139
intro 5140
dne 5141
subst 5086 5 17 5142 872
intro 5143
mp 2600 5144 2741
mp 502 872 5145
intro 5146
gen 5147
mp 2593 872 5148
intro 5149
dne 5150
intro 5151
mp 2594 5152 2755
intro 5153
mp 1952 5154 2763
intro 5155
mp 2228 2776 872
mp 2597 5156 5157
intro 5158
mp 277 872 872
intro 5160
intro 5161
mp 279 872 5162
intro 5163
dne 5164
mp 277 5159 5165
intro 5166
mp 274 872 872
intro 5168
intro 5169
mp 279 872 5170
intro 5171
dne 5172
mp 274 5167 5173
intro 5174
mp 280 5175 872
mp 5080 872 5176
intro 5177
gen 5178
mp 282 5076 5179
intro 5180
dne 5181
intro 5182
intro 5183
intro 5184
gen 5185
gen 5186
gen 5187
gen 5188
mp 531 5069 5189
intro 5190
= 471 192
imp 5192 83
all 5193
spec 220 126 872
spec 2088 126 2093
mp 2078 5196 2103
intro 2739
intro 5198
mp 501 872 5199
intro 5200
dne 5201
mp 496 5197 5202
mp 698 5195 5203
= 126 17
imp 512 83
imp 5205 5206
imp 5207 83
= 470 6
imp 5209 83
all 5210
imp 5211 83
* 192 126
+ 5213 111
= 5214 728
imp 5215 83
imp 5212 5216
imp 5217 83
* 192 17
+ 5219 5
= 5220 728
imp 5221 83
imp 172 5222
imp 5223 83
= 112 471
imp 5225 83
all 5226
imp 5227 83
= 3459 5
imp 5229 83
all 5230
imp 5231 83
= 8 728
imp 5233 83
all 5234
imp 5235 83
imp 5236 2651
imp 5232 5237
spec 213 126 872
spec 5238 17 5239
= 492 167
imp 5241 83
all 5242
imp 5243 83
* 6 111
+ 5245 17
= 5246 2051
+ 58 126
= 5248 2051
= 8 126
imp 5250 83
all 5251
imp 5252 83
imp 5249 5253
imp 5247 5254
imp 5244 5255
= 470 227
imp 5257 83
all 5258
imp 5259 83
* 167 5
+ 5261 111
= 5262 2372
* 167 1
+ 5264 471
= 5265 2372
imp 5266 203
imp 5263 5267
imp 5260 5268
all 5269
= 2612 469
imp 5271 83
all 5272
imp 5273 83
* 227 5
+ 5275 126
= 5276 2684
+ 232 17
= 5278 2684
imp 5279 203
imp 5277 5280
imp 5274 5281
all 5282
all 5283
= 478 2709
= 481 2709
imp 5286 203
imp 5285 5287
imp 476 5288
all 5289
all 5290
all 5291
v n11
= 478 5293
= 481 5293
imp 5295 203
imp 5294 5296
imp 476 5297
all 5298
all 5299
all 5300
all 5301
spec 490 728 872
spec 5302 1 5303
spec 5292 5 5304
spec 5284 111 5305
spec 5270 17 5306
spec 5256 126 5307
mp 172 5308 872
mp 5221 5309 872
mp 5215 5310 872
mp 4805 5240 5311
= 2612 167
imp 5313 83
all 5314
imp 5315 83
* 6 471
+ 5317 126
= 5318 2051
+ 58 17
= 5320 2051
imp 5321 5236
imp 5319 5322
imp 5316 5323
= 2635 227
imp 5325 83
all 5326
imp 5327 83
+ 5261 471
= 5329 2372
+ 5264 111
= 5331 2372
imp 5332 203
imp 5330 5333
imp 5328 5334
all 5335
s 2051
+ 5337 1
= 5338 469
imp 5339 83
all 5340
imp 5341 83
+ 5275 728
= 5343 2684
imp 5344 5280
imp 5342 5345
all 5346
all 5347
spec 5292 111 5304
spec 5348 5 5349
spec 5336 126 5350
spec 5324 17 5351
mp 5212 5352 872
mp 5215 5353 872
mp 5221 5354 872
mp 5228 5312 5355
mp 5205 872 5356
+ 5213 5
= 5214 5358
= 3797 42
imp 5360 5205
= 3448 13
imp 5362 5112
all 5363
spec 46 111 872
spec 5364 5 5365
spec 5361 5213 5366
= 5318 1
= 2051 1
= 5246 5320
refl 126
law 5371
subst 1030 126 17 5356 5372
refl 5220
law 5374
subst 5370 17 126 5373 5375
= 1 5246
subst 5377 5220 728 872 5375
subst 5369 5220 5358 5376 5378
subst 5368 728 5358 5379 872
mp 5359 5367 5380
mp 512 5357 5381
intro 5382
intro 5383
mp 5221 872 872
intro 5385
intro 5386
mp 5223 872 5387
intro 5388
dne 5389
mp 5221 5384 5390
intro 5391
mp 172 872 872
intro 5393
intro 5394
mp 5223 872 5395
intro 5396
dne 5397
mp 172 5392 5398
intro 5399
+ 4414 17
= 5401 2051
imp 5402 83
imp 1528 5403
imp 5404 83
subst 5405 471 192 872 872
mp 5224 5400 5406
intro 5407
mp 5215 872 872
intro 5409
intro 5410
mp 5217 872 5411
intro 5412
dne 5413
mp 5215 5408 5414
intro 5415
mp 5212 872 872
intro 5417
intro 5418
mp 5217 872 5419
intro 5420
dne 5421
mp 5212 5416 5422
intro 5423
= 2612 5
imp 5425 83
all 5426
imp 5427 83
+ 4488 126
= 5429 2051
imp 5430 83
imp 5428 5431
imp 5432 83
subst 5433 471 192 872 872
mp 5218 5424 5434
mp 5208 872 5435
intro 5436
gen 5437
mp 5194 5204 5438
intro 5439
dne 5440
intro 5441
intro 5442
gen 5443
gen 5444
gen 5445
gen 5446
gen 5447
gen 5448
mp 524 5191 5449
intro 5450
* 472 17
+ 5452 126
s 5453
+ 5454 1
= 5455 5453
imp 5456 83
all 5457
imp 5458 83
spec 180 478 872
* 472 5
+ 5461 111
+ 5462 1
= 5463 5453
imp 5464 83
all 5465
imp 5466 83
= 5455 5462
imp 5468 83
all 5469
imp 5470 83
* 2634 111
+ 5472 471
s 5473
+ 5474 1
* 2634 17
+ 5476 126
= 5475 5477
imp 5478 83
all 5479
imp 5480 83
+ 5477 1
= 5482 5
imp 5483 83
all 5484
imp 5485 83
= 5475 5
imp 5487 83
all 5488
imp 5489 83
imp 5486 5490
imp 5481 5491
* 5337 126
+ 5493 728
s 5494
+ 5495 1
= 5496 17
imp 5497 83
all 5498
imp 5499 83
= 5496 5
imp 5501 83
all 5502
imp 5503 83
imp 107 5504
imp 5500 5505
all 5506
s 478
spec 124 5508 872
spec 5507 481 5509
spec 5492 478 5510
+ 5452 472
+ 5512 1
= 5513 5462
imp 5514 83
all 5515
imp 5516 83
= 5455 5512
imp 5518 83
all 5519
imp 5520 83
+ 5472 2634
= 5475 5522
imp 5523 83
all 5524
imp 5525 83
+ 5522 1
= 5527 5
imp 5528 83
all 5529
imp 5530 83
imp 5531 5490
imp 5526 5532
+ 477 469
spec 5507 5534 5509
spec 5533 481 5535
+ 5452 469
+ 5537 1
= 5538 5512
imp 5539 83
all 5540
imp 5541 83
= 5455 5537
imp 5543 83
all 5544
imp 5545 83
+ 5472 472
= 5475 5547
imp 5548 83
all 5549
imp 5550 83
+ 5547 1
= 5552 5
imp 5553 83
all 5554
imp 5555 83
imp 5556 5490
imp 5551 5557
+ 477 227
spec 5507 5559 5509
spec 5558 5534 5560
= 5508 5559
= 5454 1
imp 5563 5490
spec 109 5508 872
spec 5564 5559 5565
= 1 5537
addS 477 111
law 5568
refl 5559
law 5570
subst 5567 5559 5508 5569 5571
mp 5562 5566 5572
mp 5546 5561 5573
+ 5452 1
= 5575 5452
imp 5576 83
all 5577
imp 5578 83
+ 5472 1
= 5580 5472
imp 5581 83
all 5582
imp 5583 83
+ 5472 5
= 5552 5585
imp 5586 83
all 5587
imp 5588 83
imp 5428 5589
imp 5584 5590
+ 5493 1
= 5592 5493
imp 5593 83
all 5594
imp 5595 83
+ 5493 17
+ 5597 1
+ 5493 5
= 5598 5599
imp 5600 83
all 5601
imp 5602 83
imp 107 5603
imp 5596 5604
all 5605
s 2372
* 5607 471
+ 5608 1
= 5609 111
imp 5610 83
all 5611
imp 5612 83
+ 5608 17
+ 5614 1
= 5615 134
imp 5616 83
all 5617
imp 5618 83
imp 107 5619
imp 5613 5620
all 5621
all 5622
spec 143 477 872
spec 5623 477 5624
spec 5606 227 5625
spec 5591 469 5626
spec 91 477 872
mp 5579 5627 5628
mp 476 5629 872
mp 5542 5574 5630
mp 5521 5536 5631
+ 5461 1
= 5633 5462
imp 5634 83
all 5635
imp 5636 83
= 5513 5461
imp 5638 83
all 5639
imp 5640 83
= 5527 5476
imp 5642 83
all 5643
imp 5644 83
+ 5476 1
= 5646 5
imp 5647 83
all 5648
imp 5649 83
imp 5650 5531
imp 5645 5651
+ 5493 5337
+ 5653 1
= 5654 17
imp 5655 83
all 5656
imp 5657 83
= 5654 5
imp 5659 83
all 5660
imp 5661 83
imp 107 5662
imp 5658 5663
all 5664
spec 124 5534 872
spec 5665 480 5666
spec 5652 481 5667
* 472 167
+ 5669 1
= 5670 5461
imp 5671 83
all 5672
imp 5673 83
= 5513 5669
imp 5675 83
all 5676
imp 5677 83
* 2634 227
= 5527 5679
imp 5680 83
all 5681
imp 5682 83
+ 5679 1
= 5684 5
imp 5685 83
all 5686
imp 5687 83
imp 5688 5531
imp 5683 5689
* 469 6
spec 5665 5691 5666
spec 5690 480 5692
= 5534 5691
= 5512 1
imp 5695 5531
spec 109 5534 872
spec 5696 5691 5697
= 1 5669
mulS 469 5
law 5700
refl 5691
law 5702
subst 5699 5691 5534 5701 5703
mp 5694 5698 5704
mp 5678 5693 5705
= 2612 472
imp 5707 83
all 5708
imp 5709 83
= 2635 2634
imp 5711 83
all 5712
imp 5713 83
* 2634 5
= 5684 5715
imp 5716 83
all 5717
imp 5718 83
imp 1528 5719
imp 5714 5720
= 5338 5337
imp 5722 83
all 5723
imp 5724 83
* 5337 17
+ 5726 1
* 5337 5
= 5727 5728
imp 5729 83
all 5730
imp 5731 83
imp 107 5732
imp 5725 5733
all 5734
+ 5607 1
= 5736 111
imp 5737 83
all 5738
imp 5739 83
* 5607 17
+ 5741 1
= 5742 147
imp 5743 83
all 5744
imp 5745 83
imp 107 5746
imp 5740 5747
all 5748
all 5749
spec 156 469 872
spec 5750 469 5751
spec 5735 6 5752
spec 5721 1 5753
spec 91 469 872
mp 5710 5754 5755
mp 185 5756 872
mp 5674 5706 5757
mp 5641 5668 5758
= 481 481
spec 5635 17 872
refl 481
law 5762
mp 5760 5761 5763
intro 5764
mp 5637 5759 5765
mp 5517 5632 5766
mp 5471 5511 5767
= 481 478
= 5462 1
imp 5770 5486
spec 109 481 872
spec 5771 478 5772
= 1 5453
refl 478
law 5775
subst 5774 478 471 872 5776
subst 5770 471 478 5777 872
mp 5769 5773 5778
mp 5467 5768 5779
mp 5459 5460 5780
intro 5781
mp 185 5782 1562
intro 5783
dne 5784
intro 5785
intro 5786
intro 5787
gen 5788
gen 5789
gen 5790
gen 5791
gen 5792
gen 5793
mp 491 5451 5794
intro 5795
imp 355 83
spec 209 1 872
spec 208 5 5798
imp 4005 3850
spec 205 5 872
spec 5800 1 5801
mp 199 5802 872
mp 203 5799 5803
spec 4775 1 4776
subst 355 1 5 872 1077
mp 103 5805 5806
mp 107 872 5807
intro 5808
mp 5797 5804 5809
intro 5810
gen 5811
gen 5812
mp 468 5796 5813
intro 5814
= 643 3913
imp 5816 83
all 5817
imp 5818 83
imp 5819 83
all 5820
imp 5821 83
= 1986 2910
imp 5823 83
all 5824
imp 5825 83
imp 5826 83
all 5827
imp 5828 83
spec 5827 1 872
= 445 443
spec 5817 5 872
+ 126 2617
= 1 5833
refl 443
law 5835
subst 5834 443 445 872 5836
mp 5831 5832 5837
intro 5838
mp 5819 5830 5839
intro 5840
mp 5829 872 5841
intro 5842
gen 5843
mp 448 872 5844
intro 5845
dne 5846
mp 5822 872 5847
intro 5848
gen 5849
mp 451 872 5850
intro 5851
dne 5852
intro 5853
gen 5854
gen 5855
gen 5856
mp 465 5815 5857
intro 5858
= 444 111
imp 5860 83
all 5861
imp 5862 83
+ 111 145
= 444 5864
imp 5865 83
all 5866
imp 5867 83
= 444 145
imp 5869 83
all 5870
imp 5871 83
= 565 4103
imp 5873 83
all 5874
imp 5875 83
= 565 126
imp 5877 83
all 5878
imp 5879 83
imp 5876 5880
imp 4147 5881
= 731 18
imp 5883 83
all 5884
imp 5885 83
= 731 17
imp 5887 83
all 5888
imp 5889 83
imp 5886 5890
imp 4188 5891
all 5892
spec 424 111 872
spec 5893 17 5894
spec 5882 147 5895
= 147 147
spec 5870 5 872
refl 147
law 5899
mp 5897 5898 5900
intro 5901
mp 5872 5896 5902
= 309 426
spec 5866 1 872
= 442 1
= 1 5864
refl 426
law 5908
subst 5907 426 427 872 5909
+ 0 442
= 1 5911
= 5911 1
+ 0 4414
spec 3 4414 872
= 5911 2
* 1 126
= 444 5917
spec 66 111 872
spec 5918 1 5919
refl 427
law 5921
subst 5916 309 4414 5920 5922
subst 5913 5914 4414 5915 5923
subst 5912 427 4414 5924 5922
subst 5906 4414 427 5925 5920
subst 5906 427 426 5910 5926
mp 5904 5905 5927
intro 5928
mp 5868 5903 5929
mp 5863 872 5930
intro 5931
gen 5932
mp 430 872 5933
intro 5934
dne 5935
mp 407 872 5936
intro 5937
gen 5938
mp 433 872 5939
intro 5940
dne 5941
intro 5942
gen 5943
gen 5944
mp 441 5859 5945
intro 5946
= 309 3942
imp 5948 83
all 5949
imp 5950 83
= 444 17
imp 5952 83
all 5953
imp 5954 83
= 444 18
imp 5956 83
all 5957
imp 5958 83
imp 5959 2473
imp 5955 5960
= 565 17
imp 5962 83
all 5963
imp 5964 83
= 565 18
imp 5966 83
all 5967
imp 5968 83
imp 5969 4147
imp 5965 5970
all 5971
spec 419 17 872
spec 5972 1 5973
spec 5961 5 5974
mp 415 5975 872
spec 1343 1 1344
subst 2473 8 13 5977 872
mp 5951 5976 5978
intro 5979
intro 5980
gen 5981
gen 5982
gen 5983
mp 425 5947 5984
intro 5985
= 444 596
imp 5987 83
all 5988
= 565 111
imp 5990 83
all 5991
imp 5992 83
+ 4316 1
= 5994 126
imp 5995 83
all 5996
imp 5997 83
refl 17
law 5999
subst 307 17 0 872 6000
spec 86 126 872
subst 4188 0 17 6001 6002
intro 6003
= 112 0
imp 6005 83
all 6006
imp 6007 83
spec 402 17 872
+ 0 126
= 4046 6010
imp 6011 83
all 6012
imp 6013 83
+ 0 5
= 4521 6015
imp 6016 83
all 6017
imp 6018 83
= 127 0
imp 6020 83
all 6021
imp 6022 83
imp 6019 6023
+ 4116 1
= 6025 18
imp 6026 83
all 6027
imp 6028 83
imp 6029 4701
all 6030
spec 165 17 872
spec 6031 0 6032
spec 6024 111 6033
= 5994 6010
imp 6035 83
all 6036
imp 6037 83
= 4046 4316
imp 6039 83
all 6040
imp 6041 83
+ 471 126
= 4060 6043
imp 6044 83
all 6045
imp 6046 83
+ 6043 1
= 6048 5
imp 6049 83
all 6050
imp 6051 83
imp 6052 4072
imp 6047 6053
+ 0 111
spec 4087 596 4088
spec 6054 6055 6056
= 564 596
= 4045 1
imp 6059 4072
spec 109 564 872
spec 6060 596 6061
= 1 4316
spec 3798 17 3799
refl 596
law 6065
subst 6063 596 564 6064 6066
mp 6058 6062 6067
mp 6042 6057 6068
= 127 6010
imp 6070 83
all 6071
imp 6072 83
= 6048 471
imp 6074 83
all 6075
imp 6076 83
imp 4102 6052
imp 6077 6078
+ 728 471
+ 6080 1
= 6081 17
imp 6082 83
all 6083
imp 6084 83
= 6081 5
imp 6086 83
all 6087
imp 6088 83
imp 107 6089
imp 6085 6090
all 6091
spec 124 596 872
spec 6092 111 6093
spec 6079 6055 6094
mp 5998 6095 872
= 111 6055
imp 2628 4102
spec 109 111 872
spec 6098 6055 6099
= 1 6010
spec 3 111 872
refl 6055
law 6103
subst 6101 6055 111 6102 6104
mp 6097 6100 6105
mp 6073 6096 6106
mp 6038 6069 6107
mp 6014 6034 6108
mp 6008 6009 6109
mp 264 6004 6110
intro 6111
= 2623 126
imp 6113 83
all 6114
imp 6115 83
= 5994 562
imp 6117 83
all 6118
imp 6119 83
= 6048 4472
imp 6121 83
all 6122
imp 6123 83
+ 4472 1
= 6125 5
imp 6126 83
all 6127
imp 6128 83
imp 6129 6052
imp 6124 6130
spec 6092 444 6093
spec 6131 111 6132
= 596 444
= 4316 1
imp 6135 6052
spec 109 596 872
spec 6136 444 6137
= 1 562
refl 444
law 6140
subst 6139 444 596 872 6141
mp 6134 6138 6142
mp 6120 6133 6143
= 4806 126
imp 6145 83
all 6146
imp 6147 83
= 2623 2617
imp 6149 83
all 6150
imp 6151 83
= 6125 2640
imp 6153 83
all 6154
imp 6155 83
+ 2640 1
= 6157 5
imp 6158 83
all 6159
imp 6160 83
imp 6161 6129
imp 6156 6162
+ 3405 1
= 6164 17
imp 6165 83
all 6166
imp 6167 83
= 6164 5
imp 6169 83
all 6170
imp 6171 83
imp 107 6172
imp 6168 6173
all 6174
spec 124 444 872
spec 6175 442 6176
spec 6163 111 6177
= 3459 728
imp 6179 83
all 6180
imp 6181 83
= 6125 729
imp 6183 83
all 6184
imp 6185 83
imp 107 6186
imp 6182 6187
= 3707 2051
imp 6189 83
all 6190
imp 6191 83
+ 3413 1
= 6193 2373
imp 6194 83
all 6195
imp 6196 83
imp 107 6197
imp 6192 6198
all 6199
= 3762 111
imp 6201 83
all 6202
imp 6203 83
+ 3410 1
= 6205 147
imp 6206 83
all 6207
imp 6208 83
imp 107 6209
imp 6204 6210
all 6211
all 6212
spec 156 126 872
spec 6213 126 6214
spec 6200 1 6215
spec 6188 5 6216
spec 91 126 872
mp 4113 6217 6218
mp 203 6219 5803
mp 6152 6178 6220
= 442 111
= 2617 1
imp 6223 6161
spec 109 442 872
spec 6224 111 6225
mp 6222 6226 872
mp 6148 6221 6227
mp 6116 6144 6228
mp 5998 6112 6229
mp 5993 872 6230
intro 6231
= 731 126
imp 6233 83
all 6234
imp 6235 83
spec 6234 1 872
= 3913 4316
+ 1 729
= 6239 3797
= 729 126
imp 6240 6241
+ 1 3413
= 6243 13
= 3413 5
imp 6244 6245
all 6246
spec 46 565 872
spec 6247 111 6248
spec 6242 126 6249
= 730 1
+ 2617 565
+ 2640 729
= 6253 1
* 471 25
* 728 134
= 6256 1
= 6256 731
refl 6255
law 6259
subst 6258 25 5 872 6260
subst 6257 562 4316 872 6261
= 1 6256
* 728 112
+ 2640 731
= 6264 6265
* 2051 8
+ 2373 2375
= 6267 6268
all 6269
spec 74 471 872
spec 6270 17 6271
spec 6266 1 6272
subst 6263 6255 6252 6273 6260
subst 6254 6255 4316 6262 6274
= 730 6239
= 1 2640
refl 2617
law 6278
subst 6277 2617 126 872 6279
refl 3913
law 6281
subst 6276 126 2617 6280 6282
subst 6251 6252 4316 6275 6283
mp 6238 6250 6284
mp 5990 6237 6285
intro 6286
mp 6236 872 6287
intro 6288
gen 6289
mp 106 872 6290
intro 6291
dne 6292
mp 5993 872 6293
intro 6294
mp 199 6232 6295
intro 6296
dne 6297
mp 5993 872 6298
intro 6299
gen 6300
mp 5989 872 6301
intro 6302
dne 6303
mp 5955 872 6304
intro 6305
gen 6306
mp 406 872 6307
intro 6308
dne 6309
intro 6310
intro 6311
gen 6312
gen 6313
gen 6314
mp 420 5986 6315
intro 6316
spec 213 1 872
spec 212 0 6318
mp 401 6319 872
mp 96 6320 4716
intro 6321
gen 6322
mp 403 6317 6323
intro 6324
spec 1700 1 872
subst 327 5 383 872 1106
= 1451 1
= 1454 1
+ 1 55
= 1457 8
spec 56 1 872
refl 6330
law 6333
subst 6331 55 1 6332 6334
+ 1 1287
= 1454 6336
refl 1327
law 6338
subst 6337 55 1 6332 6339
subst 6329 6330 383 6335 6340
spec 1328 1 1334
subst 6328 1327 383 6341 6342
= 843 64
subst 6344 353 1240 1386 1645
subst 1565 1326 383 6343 6345
subst 1565 383 5 6327 6346
mp 388 6326 6347
intro 6348
mp 1702 872 6349
intro 6350
gen 6351
mp 386 872 6352
intro 6353
dne 6354
intro 6355
mp 392 872 6356
spec 1101 1 872
subst 1643 365 5 872 1645
subst 513 365 383 6346 6359
mp 384 6358 6360
intro 6361
mp 1103 872 6362
intro 6363
gen 6364
mp 390 872 6365
intro 6366
dne 6367
intro 6368
mp 393 6357 6369
intro 6370
gen 6371
mp 397 6325 6372
intro 6373
= 8 51
imp 6375 83
all 6376
imp 6377 83
spec 212 51 6318
spec 351 1 872
spec 350 51 6380
mp 374 872 872
intro 6382
intro 6383
mp 376 872 6384
intro 6385
dne 6386
spec 225 51 872
mp 360 6387 6388
mp 364 872 872
intro 6390
intro 6391
mp 372 6389 6392
intro 6393
dne 6394
mp 364 6381 6395
mp 6378 6379 6396
mp 219 6397 4721
intro 6398
intro 6399
gen 6400
gen 6401
mp 382 6374 6402
intro 6403
+ 1346 1
= 6405 1342
imp 6406 83
all 6407
imp 6408 83
= 4521 18
imp 6410 83
all 6411
imp 6412 83
imp 6413 4035
all 6414
spec 165 5 872
spec 6415 1 6416
spec 163 51 6417
= 168 1342
imp 6419 83
all 6420
imp 6421 83
= 6405 167
imp 6423 83
all 6424
imp 6425 83
+ 111 51
+ 6427 1
= 6428 227
imp 6429 83
all 6430
imp 6431 83
= 6428 5
imp 6433 83
all 6434
imp 6435 83
imp 1528 6436
imp 6432 6437
+ 126 51
+ 6439 1
= 6440 17
imp 6441 83
all 6442
imp 6443 83
= 6440 5
imp 6445 83
all 6446
imp 6447 83
imp 107 6448
imp 6444 6449
all 6450
spec 124 1342 872
spec 6451 6 6452
spec 6438 1448 6453
= 1342 6
imp 1348 6436
spec 109 1342 872
spec 6456 6 6457
= 1 167
refl 6
law 6460
subst 6459 6 1241 1365 6461
subst 1348 1241 6 6462 1345
mp 6455 6458 6463
mp 6426 6454 6464
= 7 1342
imp 6466 83
all 6467
imp 6468 83
imp 185 1528
imp 5244 6470
spec 3890 192 3891
spec 6471 1448 6472
mp 172 6473 872
= 192 1448
= 6 1
imp 6476 185
spec 109 192 872
spec 6477 1448 6478
= 1 1342
spec 15 1 872
spec 14 51 6481
refl 1448
law 6483
subst 6480 1448 215 6482 6484
= 1342 1
s 2567
= 1350 192
add0 1
law 6489
refl 6487
law 6491
subst 6488 2567 1 6490 6492
addS 1 0
law 6494
subst 6486 6487 192 6493 6495
subst 6480 1448 192 6496 6484
subst 6476 1448 215 6482 6497
subst 6476 215 1448 6485 6498
mp 6475 6479 6499
mp 6469 6474 6500
mp 6422 6465 6501
mp 6409 6418 6502
intro 6503
gen 6504
gen 6505
mp 352 6404 6506
intro 6507
= 250 126
imp 6509 83
imp 249 6510
imp 6511 83
imp 6512 83
all 6513
imp 6514 83
imp 6515 83
all 6516
imp 6517 83
imp 219 6518
spec 262 5 872
spec 6519 1 6520
mp 219 6521 4721
imp 321 83
all 6523
imp 6524 83
imp 4901 83
all 6526
imp 6527 83
spec 6526 1 872
imp 280 4901
imp 511 4927
all 6531
imp 5021 4954
all 6533
all 6534
spec 325 111 872
spec 6535 17 6536
spec 6532 5 6537
spec 6530 1 6538
mp 254 6539 872
mp 321 6529 6540
intro 6541
mp 6528 872 6542
intro 6543
gen 6544
mp 256 872 6545
intro 6546
dne 6547
mp 6525 872 6548
intro 6549
gen 6550
mp 259 6522 6551
intro 6552
dne 6553
mp 347 872 6554
intro 6555
= 5 5
imp 190 6557
+ 59 17
= 6559 17
imp 6560 83
all 6561
imp 6562 83
imp 6563 83
imp 185 6564
imp 6565 83
imp 219 6566
imp 6567 83
imp 6558 6568
imp 6569 83
spec 345 5 872
intro 1106
mp 6558 872 6572
spec 1769 1 1770
mp 219 6574 872
mp 1767 6575 4229
intro 6576
dne 6577
intro 6578
mp 6567 6573 6579
intro 6580
mp 6570 6571 6581
intro 6582
mp 347 872 6583
intro 6584
mp 191 6556 6585
intro 6586
dne 6587
gen 6588
gen 6589
mp 349 6508 6590
intro 6591
spec 1769 17 1770
= 215 167
imp 6594 83
all 6595
imp 6596 83
imp 185 219
imp 6597 6598
spec 2091 192 2092
spec 6599 17 6600
spec 2099 1 2100
mp 96 6602 4716
mp 225 6601 6603
mp 249 872 872
intro 6605
intro 6606
mp 253 872 6607
intro 6608
dne 6609
mp 249 6604 6610
mp 270 6593 6611
mp 2829 6612 6001
intro 6613
dne 6614
intro 6615
mp 308 872 6616
mp 249 872 6610
spec 312 5 872
mp 253 872 5036
intro 6620
dne 6621
mp 251 6619 6622
intro 6623
mp 314 6618 6624
intro 6625
intro 6626
mp 318 6617 6627
intro 6628
intro 6629
gen 6630
gen 6631
gen 6632
gen 6633
mp 326 6592 6634
intro 6635
imp 4840 83
imp 511 83
all 6638
imp 6639 83
imp 2228 6640
imp 6641 83
imp 2224 6642
imp 6643 83
imp 6644 83
all 6645
imp 6646 83
spec 6645 5 872
imp 280 5011
imp 511 4915
all 6650
imp 5021 4941
all 6652
all 6653
spec 291 111 872
spec 6654 17 6655
spec 6651 5 6656
spec 6649 1 6657
mp 254 6658 872
mp 287 6648 6659
intro 6660
mp 6647 872 6661
intro 6662
gen 6663
mp 256 872 6664
intro 6665
dne 6666
mp 6637 872 6667
intro 6668
gen 6669
mp 259 6522 6670
intro 6671
dne 6672
mp 304 872 6673
intro 6674
imp 190 2502
+ 2557 1
= 6677 17
imp 6678 83
imp 332 6679
imp 6680 83
imp 6681 83
all 6682
imp 6683 83
imp 219 6684
imp 6685 83
imp 6676 6686
imp 6687 83
spec 302 0 872
mp 6676 872 2554
mp 6685 6690 6579
intro 6691
mp 6688 6689 6692
intro 6693
mp 304 872 6694
intro 6695
mp 191 6675 6696
intro 6697
dne 6698
gen 6699
gen 6700
mp 306 6636 6701
intro 6702
mp 266 872 6616
spec 281 1 872
mp 254 6705 872
intro 6706
intro 6707
mp 284 6704 6708
intro 6709
intro 6710
gen 6711
gen 6712
gen 6713
gen 6714
mp 292 6703 6715
intro 6716
spec 220 1 872
mp 219 6718 872
imp 4834 83
all 6720
imp 6721 83
imp 4846 83
all 6723
imp 6724 83
subst 327 5 192 872 1106
= 7 167
imp 6727 83
all 6728
imp 6729 83
+ 5264 5
= 6731 126
imp 6732 83
all 6733
imp 6734 83
imp 6735 83
imp 6730 6736
imp 6737 83
imp 6738 83
all 6739
spec 244 1 872
spec 243 17 6741
= 7 469
imp 6743 83
all 6744
imp 6745 83
+ 5275 1
= 6747 471
imp 6748 83
imp 6746 6749
imp 6750 83
imp 6751 83
all 6752
imp 6753 83
imp 6754 83
all 6755
imp 6756 83
= 7 472
imp 6758 83
all 6759
imp 6760 83
+ 477 1
= 6762 728
imp 6763 83
imp 6761 6764
imp 6765 83
imp 6766 83
all 6767
imp 6768 83
imp 6769 83
all 6770
imp 6771 83
spec 6770 1 872
= 168 227
imp 6774 83
all 6775
imp 6776 83
imp 6777 6733
imp 6778 83
spec 6752 5 872
mp 6777 872 872
mp 6732 6781 872
intro 6782
mp 6779 6780 6783
intro 6784
mp 6754 6773 6785
intro 6786
mp 6772 872 6787
intro 6788
gen 6789
mp 6734 872 6790
intro 6791
dne 6792
intro 6793
mp 6735 872 872
intro 6795
intro 6796
mp 6737 872 6797
intro 6798
dne 6799
mp 6735 6794 6800
intro 6801
mp 6730 872 872
intro 6803
intro 6804
mp 6737 872 6805
intro 6806
dne 6807
mp 6730 6802 6808
intro 6809
mp 6738 6810 872
mp 6757 872 6811
intro 6812
gen 6813
mp 6740 6742 6814
intro 6815
dne 6816
subst 6725 192 5 6726 6817
mp 6722 872 6818
intro 6819
gen 6820
mp 195 6719 6821
intro 6822
dne 6823
intro 6824
gen 6825
gen 6826
mp 263 6717 6827
intro 6828
= 233 167
imp 6830 83
all 6831
imp 6832 83
imp 6833 83
imp 231 6834
imp 6835 83
imp 6836 83
all 6837
imp 6838 83
imp 243 6839
all 6840
= 6731 0
imp 6842 83
all 6843
imp 6844 83
imp 6845 83
imp 6730 6846
imp 6847 83
imp 6848 83
all 6849
imp 6850 83
ind 243
+ 58 0
= 6853 0
imp 6854 83
all 6855
imp 6856 83
imp 6857 83
imp 225 6858
imp 6859 83
spec 6849 0 872
spec 225 1 872
mp 225 872 6862
* 192 0
+ 6864 0
= 6865 0
spec 6855 0 872
* 6 0
+ 6868 0
= 6869 1
mul0 192
law 6871
add0 6864
law 6873
subst 6870 6864 0 6872 6874
mp 6866 6867 6875
intro 6876
mp 6857 6863 6877
intro 6878
mp 6860 6861 6879
intro 6880
mp 6851 6852 6881
+ 480 5
= 6883 227
imp 6884 83
all 6885
imp 6886 83
imp 6887 83
imp 6746 6888
imp 6889 83
imp 6890 83
all 6891
imp 6892 83
mp 237 872 872
intro 6894
intro 6895
mp 239 872 6896
intro 6897
dne 6898
* 472 1
+ 6900 5
= 6901 469
imp 6902 83
all 6903
imp 6904 83
imp 6905 83
imp 6761 6906
imp 6907 83
imp 6908 83
all 6909
imp 6910 83
= 6 227
imp 6912 83
s 167
+ 6914 1
= 6915 469
imp 6916 83
all 6917
imp 6918 83
+ 480 167
= 6920 227
imp 6921 83
all 6922
imp 6923 83
imp 6924 83
imp 6919 6925
imp 6926 83
spec 6909 6 872
= 168 469
imp 6929 83
all 6930
imp 6931 83
imp 1341 83
s 227
+ 6934 1
= 6935 5
imp 6936 83
all 6937
imp 6938 83
imp 6933 6939
imp 1528 6940
spec 209 6 872
spec 6941 227 6942
mp 6932 6943 872
mp 6913 6944 872
mp 6919 872 6945
+ 232 6
= 6947 167
spec 6922 1 872
+ 477 167
= 6950 1
s 233
+ 477 17
s 6953
= 6954 192
refl 6952
law 6956
subst 6955 233 17 872 6957
addS 232 5
law 6959
subst 6951 6952 167 6958 6960
mp 6948 6949 6961
intro 6962
mp 6924 6946 6963
intro 6964
mp 6927 6928 6965
intro 6966
mp 6911 872 6967
intro 6968
+ 480 0
= 6970 227
imp 6971 83
all 6972
imp 6973 83
imp 6974 83
imp 2082 6975
imp 6976 83
spec 6909 0 872
spec 225 111 872
mp 2082 872 6979
* 227 192
+ 6981 0
= 6982 167
spec 6972 192 872
+ 5691 0
= 6985 1
+ 232 227
= 5534 1
+ 64 1
+ 64 167
= 6989 6990
= 1 469
subst 6459 6 227 872 6461
refl 227
law 6994
subst 6992 227 6 6993 6995
+ 58 6
refl 6997
law 6998
subst 6991 6 227 6996 6999
subst 6988 6947 167 6961 7000
mulS 227 1
law 7002
add0 6981
law 7004
subst 6986 6981 6987 7003 7005
subst 6986 6987 167 7001 7006
mp 6983 6984 7007
intro 7008
mp 6974 6980 7009
intro 7010
mp 6977 6978 7011
intro 7012
mp 6911 872 7013
intro 7014
mp 6913 6969 7015
intro 7016
dne 7017
mp 6911 872 7018
intro 7019
gen 7020
mp 236 6899 7021
intro 7022
dne 7023
intro 7024
mp 231 872 872
intro 7026
intro 7027
mp 239 872 7028
intro 7029
dne 7030
mp 231 7025 7031
mp 6893 872 7032
intro 7033
gen 7034
mp 242 872 7035
intro 7036
dne 7037
intro 7038
gen 7039
mp 6841 6882 7040
gen 7041
mp 245 6829 7042
intro 7043
gen 6603
mp 226 7044 7045
intro 7046
spec 197 1 872
mp 191 7048 6577
intro 7049
gen 7050
mp 221 7047 7051
intro 7052
spec 3890 1 3891
spec 3944 5 7054
imp 514 1528
imp 120 7056
spec 209 5 872
spec 7057 1 7058
mp 107 7059 872
mp 186 7060 872
mp 185 7055 7061
mp 203 7062 872
mp 3969 3970 7063
intro 7064
dne 7065
intro 7066
intro 7067
gen 7068
gen 7069
mp 214 7053 7070
intro 7071
mp 191 7048 872
= 470 111
imp 7074 83
all 7075
imp 7076 83
spec 7075 1 872
+ 469 5
= 7079 1
= 1 132
refl 134
law 7082
subst 7081 134 17 872 7083
subst 307 17 134 7084 6000
= 7079 127
+ 51 3504
+ 111 192
+ 126 6
= 1 7089
= 7089 1
+ 111 215
+ 126 1241
= 7093 1
+ 51 112
+ 51 4103
= 7096 215
spec 3798 1 3799
refl 7095
law 7099
subst 7097 112 3504 7098 7100
+ 126 215
+ 51 127
= 7102 7103
+ 471 8
+ 5 3447
= 7105 7106
all 7107
spec 34 111 872
spec 7108 51 7109
spec 7104 1 7110
subst 7094 7095 7087 7101 7111
= 7089 127
refl 7088
law 7114
subst 7113 192 215 6498 7115
subst 7091 7092 7087 7112 7116
subst 7090 7088 7087 7117 7115
+ 51 111
+ 7119 1
+ 51 126
+ 7121 5
= 7122 1
+ 7121 1
= 7124 7103
spec 1272 111 1273
spec 7125 1 7126
subst 7123 7095 7087 7101 7127
= 7079 13
= 469 1
spec 3798 51 3799
= 1 6439
= 6439 1
s 3297
s 4357
= 7135 192
refl 7134
law 7137
subst 7136 3297 111 3299 7138
addS 111 0
law 7140
subst 7133 7134 227 7139 7141
refl 6427
law 7143
subst 7132 6427 227 7142 7144
subst 7130 6427 7119 7131 7145
refl 492
law 7147
subst 7129 227 7119 7146 7148
subst 7080 7120 7087 7128 7149
subst 7080 7087 7088 7118 7150
subst 7086 192 5 6726 7151
subst 7080 134 17 7085 7152
mp 1945 7078 7153
intro 7154
mp 7077 872 7155
intro 7156
gen 7157
mp 195 7073 7158
intro 7159
dne 7160
mp 1948 872 7161
intro 7162
= 111 112
subst 7164 0 1 4229 4235
subst 4221 25 5 872 7165
mp 37 872 7166
intro 7167
dne 7168
mp 1948 872 7169
intro 7170
mp 191 7163 7171
intro 7172
dne 7173
mp 1948 872 7174
intro 7175
gen 7176
mp 106 872 7177
intro 7178
dne 7179
intro 7180
intro 7181
gen 7182
gen 7183
mp 210 7072 7184
intro 7185
imp 185 83
= 8 167
imp 7188 83
all 7189
imp 7190 83
imp 7187 7191
all 7192
imp 205 7193
all 7194
imp 96 83
imp 7196 401
all 7197
ind 205
mp 96 872 4716
intro 7200
dne 7201
intro 7202
gen 7203
mp 7198 7199 7204
= 25 227
imp 7206 83
all 7207
imp 7208 83
= 8 469
imp 7210 83
all 7211
imp 7212 83
spec 174 1 872
spec 173 17 7214
imp 3881 83
imp 7216 5253
spec 7217 1 872
imp 3881 5212
spec 174 17 872
spec 7219 1 7220
mp 120 7221 872
subst 2086 192 5 6726 7222
mp 1948 872 7223
intro 7224
mp 4005 7218 7225
mp 3850 7215 7226
subst 7213 192 5 6726 7227
mp 7209 872 7228
intro 7229
gen 7230
mp 195 7073 7231
intro 7232
dne 7233
mp 7191 872 7234
intro 7235
= 8 227
imp 7237 83
all 7238
imp 7239 83
spec 96 6 872
subst 7240 0 1 4229 7241
mp 7191 872 7242
intro 7243
mp 191 7236 7244
intro 7245
dne 7246
intro 7247
gen 7248
intro 7249
gen 7250
mp 7195 7205 7251
mp 206 7186 7252
intro 7253
= 192 0
imp 7255 83
= 6 192
imp 7257 83
all 7258
imp 7259 83
imp 7256 7260
imp 197 7261
all 7262
imp 2502 83
= 0 192
imp 7265 83
all 7266
imp 7267 83
imp 7264 7268
ind 197
mp 2502 872 2553
intro 7271
dne 7272
intro 7273
mp 7269 7270 7274
= 192 192
spec 7258 1 872
refl 192
law 7278
mp 7276 7277 7279
intro 7280
intro 7281
intro 7282
gen 7283
mp 7263 7275 7284
mp 198 7254 7285
intro 7286
mp 185 7055 872
spec 109 1 872
spec 108 5 7289
mp 355 7290 3268
mp 203 7288 7291
mp 3969 3970 7292
intro 7293
intro 7294
gen 7295
gen 7296
mp 189 7287 7297
intro 7298
nz 1
law 7300
+ 5 192
= 7302 1349
+ 1 6
= 7304 2567
= 6 0
imp 7305 7306
+ 1 167
= 7308 13
= 167 5
imp 7309 7310
all 7311
spec 46 192 872
spec 7312 0 7313
spec 7307 5 7314
+ 17 6
= 7316 1
+ 167 5
= 7318 1
subst 7319 5 1349 4328 872
+ 51 13
= 1 7318
+ 1243 5
= 7323 1
+ 51 18
= 7325 215
refl 1270
law 7327
subst 7326 8 13 5977 7328
spec 1268 1 1274
subst 7324 1270 7321 7329 7330
= 7318 13
refl 7
law 7333
subst 7332 6 1241 1365 7334
subst 7319 1269 7321 7331 7335
subst 7322 7 7321 7336 7334
+ 5 215
+ 17 1241
= 7339 1
spec 1256 1 1262
subst 7340 1270 7321 7329 7341
= 7316 25
refl 7302
law 7344
subst 7343 192 215 6498 7345
subst 7317 7338 7321 7342 7346
subst 7317 7321 7 7337 7347
subst 7317 7 1349 7320 7348
mp 7303 7315 7349
mp 7255 7301 7350
mp 83 872 7351
intro 7352
gen 7353
mp 178 872 7354
intro 7355
dne 7356
intro 7357
gen 7358
mp 181 7299 7359
intro 7360
spec 5242 1 872
+ 227 5
= 7363 192
subst 327 5 25 4207 1106
= 7363 1
+ 51 42
s 25
s 134
= 1 7369
= 7369 1
+ 42 51
+ 623 51
= 7373 1
+ 1 1243
= 7338 1270
spec 34 1 872
spec 33 51 7377
spec 7376 17 7378
+ 1 1346
+ 5 6427
= 7381 8
spec 3505 51 3506
refl 7380
law 7384
subst 7382 1346 1243 7383 7385
= 3971 1258
spec 23 1 872
spec 22 17 7388
spec 7387 51 7389
subst 7374 7380 7375 7386 7390
subst 7374 7375 7367 7379 7391
s 42
= 1 7373
+ 42 0
s 7395
+ 623 0
s 7397
= 7398 192
add0 42
law 7400
refl 7396
law 7402
subst 7399 7395 42 7401 7403
addS 42 0
law 7405
subst 7374 7396 7393 7404 7406
refl 7372
law 7408
subst 7394 7372 7393 7407 7409
= 7369 192
refl 7368
law 7412
subst 7411 25 42 3507 7413
subst 7371 7393 7372 7410 7414
subst 7371 7372 7367 7392 7415
subst 7370 7368 7367 7416 7413
+ 7119 5
= 7418 1
+ 51 134
= 7420 215
refl 1255
law 7422
subst 7421 25 42 3507 7423
= 7120 7095
spec 1272 17 1273
spec 7425 1 7426
subst 7419 1255 7367 7424 7427
= 7363 13
= 227 1
= 1 6427
= 6427 1
= 7134 192
refl 1352
law 7434
subst 7433 1351 17 3288 7435
addS 17 0
law 7437
subst 7432 1352 167 7436 7438
refl 1346
law 7440
subst 7431 1346 167 7439 7441
subst 7430 1346 1243 7383 7442
refl 168
law 7444
subst 7429 167 1243 7443 7445
subst 7366 1267 7367 7428 7446
subst 7366 7367 7368 7417 7447
subst 7364 25 5 7365 7448
mp 169 7362 7449
intro 7450
mp 5244 872 7451
intro 7452
gen 7453
mp 106 872 7454
intro 7455
dne 7456
intro 7457
gen 7458
gen 7459
mp 175 7361 7460
intro 7461
spec 129 1 872
+ 112 5
= 7464 18
= 4521 112
= 4103 111
imp 7466 7467
= 4115 8
= 4114 5
imp 7469 7470
all 7471
spec 40 112 872
spec 7472 17 7473
spec 7468 5 7474
+ 4103 17
= 7476 1
+ 1 623
+ 132 5
= 1 7479
= 7479 1
+ 561 5
= 7482 1
+ 5 3504
spec 1260 1 1261
spec 32 111 7485
+ 17 4103
= 7487 25
refl 1258
law 7489
subst 7488 112 3504 7098 7490
+ 17 127
= 3980 7492
spec 1414 111 1415
spec 7493 1 7494
subst 7483 1258 7484 7491 7495
subst 7483 7484 7478 7486 7496
= 7479 13
refl 158
law 7499
subst 7498 134 623 3800 7500
subst 7481 3971 7478 7497 7501
subst 7480 158 7478 7502 7500
+ 3504 5
+ 3855 17
= 7505 1
+ 1 134
+ 5 132
= 7508 8
refl 7507
law 7510
subst 7509 134 623 3800 7511
+ 3855 1
= 7513 4504
spec 22 111 7388
spec 7514 5 7515
subst 7506 7507 7478 7512 7516
= 7476 42
refl 7464
law 7519
subst 7518 112 3504 7098 7520
subst 7477 7504 7478 7517 7521
subst 7477 7478 158 7503 7522
subst 7477 158 18 872 7523
mp 7465 7475 7524
mp 113 7463 7525
intro 7526
mp 131 872 7527
intro 7528
gen 7529
mp 161 872 7530
intro 7531
dne 7532
intro 7533
gen 7534
gen 7535
gen 7536
mp 166 7462 7537
intro 7538
* 471 111
+ 7540 1
= 7541 145
imp 7542 83
all 7543
imp 7544 83
* 728 126
+ 7546 1
= 7547 7540
imp 7548 83
all 7549
imp 7550 83
* 5 111
+ 7552 444
+ 7540 7553
= 7554 145
spec 7549 7553 872
* 17 126
+ 7557 64
+ 7546 7558
= 7559 4414
= 1 4128
refl 4116
law 7562
subst 7561 4116 126 872 7563
subst 1030 126 4116 7564 5372
* 4128 5
+ 7557 7566
+ 7546 7567
* 4128 1
= 7568 7569
= 1 4103
refl 112
law 7572
subst 7571 112 17 872 7573
subst 307 17 112 7574 6000
= 7568 1
* 111 471
+ 7552 7577
+ 4488 7578
+ 64 7579
* 4116 112
* 4128 4103
= 1 7582
= 7582 1
* 3862 3504
+ 17 728
* 7586 3855
= 7587 1
+ 64 7552
+ 4488 7577
+ 7589 7590
* 5 17
+ 7592 7557
* 126 728
+ 4494 7594
+ 7593 7595
= 7596 1
+ 7552 7590
+ 64 7598
+ 7557 7595
+ 7592 7600
+ 7592 1
= 7601 7602
+ 7557 4499
+ 7557 1
+ 4494 7605
= 7604 7606
+ 7577 8
+ 7577 1
+ 5 7609
= 7608 7610
all 7611
spec 34 7552 872
spec 7612 4488 7613
spec 7607 7577 7614
refl 7599
law 7616
subst 7603 7598 7579 7615 7617
+ 7593 1
+ 7592 7605
= 7619 7620
* 17 111
+ 7622 5
+ 7623 1
+ 7622 8
= 7624 7625
all 7626
spec 23 64 872
spec 7627 7552 7628
spec 7621 7590 7629
subst 7597 7599 7580 7618 7630
* 5 3504
* 471 3504
+ 7632 7633
* 17 3855
* 728 3855
+ 7635 7636
= 7637 1
+ 7589 7633
+ 7593 7636
= 7640 7619
= 7636 1
+ 565 7540
+ 729 7546
= 7644 1
+ 4488 7540
+ 4494 7546
= 7647 4499
spec 4531 111 4532
refl 7646
law 7650
subst 7648 7540 7577 7649 7651
+ 1 7546
= 7644 7653
refl 7643
law 7655
subst 7654 565 4488 4533 7656
subst 7645 7646 7590 7652 7657
* 728 8
+ 729 731
= 7659 7660
spec 6270 1 6271
spec 7661 111 7662
subst 7642 7643 7590 7658 7663
refl 7639
law 7665
subst 7641 7633 7590 7664 7666
+ 1 7636
= 7637 7668
= 7635 1
+ 59 7552
+ 69 7557
+ 1 7557
= 7672 7673
= 70 1470
spec 66 5 872
spec 7675 1 7676
refl 7671
law 7678
subst 7674 59 64 7677 7679
* 111 8
+ 147 309
= 7681 7682
all 7683
spec 74 5 872
spec 7684 1 7685
spec 72 111 7686
subst 7670 7671 7589 7680 7687
refl 7634
law 7689
subst 7669 7632 7589 7688 7690
subst 7638 7639 7591 7667 7691
* 7586 1
+ 70 731
= 7693 7694
* 134 1
+ 309 59
= 7696 7697
all 7698
spec 80 5 872
spec 7699 471 7700
spec 7695 3504 7701
subst 7588 7634 7591 7692 7702
subst 7588 7591 7580 7631 7703
* 3862 112
* 7586 4103
= 7706 7693
refl 7705
law 7708
subst 7707 112 3504 7098 7709
* 1 4103
= 7582 7711
spec 3577 5 3578
refl 7581
law 7714
subst 7712 4116 3862 7713 7715
subst 7584 7705 7585 7710 7716
subst 7584 7585 7580 7704 7717
subst 7583 7581 7580 7718 7715
+ 4488 7552
+ 64 7720
+ 7577 7721
+ 4494 7557
+ 7592 7723
+ 7594 7724
= 7725 1
+ 7577 7720
+ 64 7727
+ 7594 7723
+ 7592 7729
= 7730 7602
= 7729 1
+ 7577 7552
+ 4488 7733
+ 7594 7557
+ 4494 7735
= 7736 4499
+ 7594 1
+ 1 7594
= 7738 7739
spec 15 7577 872
spec 7740 7552 7741
refl 7734
law 7743
subst 7737 7733 7578 7742 7744
+ 7594 4499
+ 4494 7738
= 7746 7747
* 471 2051
+ 7749 8
+ 7749 1
+ 5 7751
= 7750 7752
all 7753
spec 34 7577 872
spec 7754 4488 7755
spec 7748 7552 7756
subst 7732 7734 7579 7745 7757
refl 7728
law 7759
subst 7731 7727 7579 7758 7760
+ 7594 7602
+ 7592 7738
= 7762 7763
spec 7754 64 7755
spec 7764 7720 7765
subst 7726 7728 7580 7761 7766
* 4116 1
+ 7552 7768
+ 7577 7769
+ 7594 7567
= 7771 7738
= 7567 1
+ 64 4488
+ 7552 7774
+ 7592 4494
+ 7557 7776
= 7777 1
+ 7552 4488
+ 64 7779
+ 7557 4494
+ 7592 7781
= 7782 7602
= 7605 7673
spec 15 7552 872
spec 7784 4488 7785
refl 7780
law 7787
subst 7783 7779 7720 7786 7788
+ 7557 7602
= 7790 7620
spec 7612 64 7613
spec 7791 4488 7792
subst 7778 7780 7721 7789 7793
= 7567 7605
= 7566 1
* 3862 1
* 7586 5
= 7798 1
+ 59 565
+ 69 729
= 7801 1
+ 64 565
+ 7592 729
= 7804 7602
refl 7803
law 7806
subst 7805 565 4488 4533 7807
= 7801 6239
refl 7800
law 7810
subst 7809 59 64 7677 7811
subst 7802 7803 7774 7808 7812
spec 7695 1 7701
subst 7799 7800 7774 7813 7814
= 7566 64
refl 7768
law 7817
subst 7816 4116 3862 7713 7818
subst 7796 7797 7774 7815 7819
refl 7769
law 7821
subst 7795 7768 7774 7820 7822
subst 7773 7775 7721 7794 7823
refl 7770
law 7825
subst 7772 7769 7721 7824 7826
+ 1 7567
= 7568 7828
+ 7540 7769
refl 7830
law 7831
subst 7829 7540 7577 7649 7832
subst 7576 7770 7722 7827 7833
subst 7576 7722 7580 7767 7834
subst 7576 7580 7581 7719 7835
subst 7570 112 17 7575 7836
subst 7560 4116 126 7565 7837
mp 7555 7556 7838
intro 7839
mp 7551 872 7840
intro 7841
gen 7842
mp 115 872 7843
intro 7844
dne 7845
mp 7545 872 7846
intro 7847
gen 7848
mp 130 872 7849
intro 7850
dne 7851
intro 7852
intro 7853
gen 7854
gen 7855
gen 7856
gen 7857
mp 157 7539 7858
intro 7859
+ 471 111
+ 7861 1
= 7862 132
imp 7863 83
all 7864
imp 7865 83
+ 728 126
+ 7867 1
= 7868 7861
imp 7869 83
all 7870
imp 7871 83
+ 7861 8
= 7873 132
spec 7870 8 872
+ 7867 18
= 7876 3504
= 7876 4129
= 7876 1
+ 5 4452
+ 1 7880
+ 4116 112
+ 4128 4103
= 1 7883
= 7883 1
+ 3862 3504
+ 7586 3855
= 7887 1
+ 1 4452
+ 5 7889
spec 32 4452 7485
+ 471 3504
+ 5 7892
+ 728 3855
+ 17 7894
= 7895 25
= 7894 1
+ 1 7861
+ 5 7867
= 7899 8
spec 3577 111 3578
refl 7898
law 7902
subst 7900 7861 4452 7901 7903
+ 2051 8
+ 5 3707
= 7905 7906
all 7907
spec 34 471 872
spec 7908 1 7909
spec 3461 111 7910
subst 7897 7898 7889 7904 7911
refl 7893
law 7913
subst 7896 7892 7889 7912 7914
+ 7586 1
+ 17 3459
= 7916 7917
spec 1414 471 1415
spec 7918 3504 7919
subst 7888 7893 7890 7915 7920
subst 7888 7890 7881 7891 7921
+ 3862 112
+ 7586 4103
= 7924 7916
refl 7923
law 7926
subst 7925 112 3504 7098 7927
+ 1 4103
= 7883 7929
refl 7882
law 7931
subst 7930 4116 3862 7713 7932
subst 7885 7923 7886 7928 7933
subst 7885 7886 7881 7922 7934
subst 7884 7882 7881 7935 7932
+ 4452 13
+ 4462 3942
= 7938 1
+ 1 3862
+ 111 7940
+ 5 7586
+ 126 7942
= 7943 1
+ 111 3862
+ 1 7945
+ 126 7586
+ 5 7947
= 7948 8
+ 126 25
= 7950 7492
spec 7108 5 7109
spec 7951 471 7952
refl 7946
law 7954
subst 7949 7945 7880 7953 7955
spec 7108 1 7109
spec 4505 3862 7957
subst 7944 7946 7881 7956 7958
+ 471 13
+ 111 7960
+ 728 3942
+ 126 7962
= 7963 127
= 7962 1
+ 1 4116
+ 5 4128
= 7967 8
refl 7966
law 7969
subst 7968 4116 3862 7713 7970
spec 3461 5 7910
subst 7965 7966 7940 7971 7972
refl 7961
law 7974
subst 7964 7960 7940 7973 7975
+ 4462 1
+ 126 3459
= 7977 7978
= 6025 7105
all 7980
spec 23 111 872
spec 7981 471 7982
spec 7979 13 7983
subst 7939 7961 7941 7976 7984
subst 7939 7941 7881 7959 7985
+ 4452 8
+ 4462 18
= 7988 7977
refl 7987
law 7990
subst 7989 8 13 5977 7991
+ 1 18
= 7876 7993
refl 7873
law 7995
subst 7994 7861 4452 7901 7996
subst 7879 7987 7937 7992 7997
subst 7879 7937 7881 7986 7998
subst 7879 7881 7882 7936 7999
subst 7878 112 17 7575 8000
subst 7877 4116 126 7565 8001
mp 7874 7875 8002
intro 8003
mp 7872 872 8004
intro 8005
gen 8006
mp 115 872 8007
intro 8008
dne 8009
mp 7866 872 8010
intro 8011
gen 8012
mp 130 872 8013
intro 8014
dne 8015
intro 8016
intro 8017
gen 8018
gen 8019
gen 8020
gen 8021
mp 144 7860 8022
intro 8023
= 4503 17
spec 4803 8 872
+ 471 18
= 8027 1
= 8027 13
= 1 4114
refl 4103
law 8031
subst 8030 4103 111 872 8032
refl 111
law 8034
subst 1002 111 4103 8033 8035
+ 1 3855
+ 4114 5
= 1 8038
= 8038 1
+ 3992 5
= 8041 1
+ 5 3797
spec 32 126 7485
+ 17 4116
= 8045 25
spec 3449 1 3450
refl 4504
law 8048
subst 8046 127 3797 8047 8049
+ 17 3447
= 3993 8051
spec 1414 126 1415
spec 8052 1 8053
subst 8042 4504 8043 8050 8054
subst 8042 8043 8037 8044 8055
= 8038 13
spec 3449 5 3450
refl 4521
law 8059
subst 8057 4103 3855 8058 8060
subst 8040 7513 8037 8056 8061
subst 8039 4521 8037 8062 8060
+ 126 13
+ 471 3942
= 8065 1
+ 5 4114
= 8067 8
refl 7929
law 8069
subst 8068 4103 3855 8058 8070
spec 3462 1 3463
spec 7107 5 8072
subst 8066 7929 8037 8071 8073
= 8027 3447
refl 4503
law 8076
subst 8075 8 13 5977 8077
subst 8028 8064 8037 8074 8078
subst 8028 8037 4521 8063 8079
subst 8029 4103 111 8036 8080
subst 8028 112 17 7575 8081
mp 8025 8026 8082
intro 8083
mp 4805 872 8084
intro 8085
gen 8086
mp 115 872 8087
intro 8088
dne 8089
mp 4035 872 8090
intro 8091
gen 8092
mp 115 872 8093
intro 8094
dne 8095
intro 8096
intro 8097
gen 8098
gen 8099
gen 8100
mp 125 8024 8101
intro 8102
= 1349 1
spec 105 0 872
= 1351 1
subst 8106 5 1 872 1355
mp 8104 8105 8107
intro 8108
intro 8109
gen 8110
gen 8111
mp 110 8103 8112
intro 8113
= 1448 192
spec 99 51 872
= 1 6
subst 8117 192 215 6498 7279
subst 6486 215 192 8118 6482
mp 8115 8116 8119
intro 8120
gen 8121
mp 102 8114 8122
intro 8123
spec 94 1 872
mp 3 8125 5044
intro 8126
gen 8127
mp 97 8124 8128
intro 8129
= 2567 1
spec 89 0 872
mp 8131 8132 6490
intro 8133
gen 8134
mp 92 8130 8135
intro 8136
* 1 0
= 8138 0
spec 84 0 872
mul0 1
law 8141
mp 8139 8140 8142
intro 8143
gen 8144
mp 87 8137 8145
intro 8146
* 596 5
= 8148 1
* 1 18
* 5 596
= 8151 1
+ 1470 64
+ 7552 7592
= 8154 1
+ 70 64
+ 147 7592
= 8157 4679
spec 66 1 872
spec 65 5 8159
refl 8156
law 8161
subst 8158 64 59 8160 8162
+ 1 7592
= 8154 8164
spec 65 17 8159
refl 8153
law 8167
subst 8165 1470 70 8166 8168
subst 8155 8156 77 8163 8169
* 5 112
+ 7552 59
= 8171 8172
spec 74 1 872
spec 73 17 8174
spec 8173 5 8175
subst 8152 8153 77 8170 8176
* 596 1
* 1 596
= 8178 8179
spec 66 18 872
spec 8180 1 8181
subst 8149 8150 77 8177 8182
gen 8183
gen 8184
gen 8185
mp 81 8147 8186
intro 8187
* 17 7302
* 17 192
+ 69 8190
= 8189 8191
imp 72 8192
all 8193
* 5 2567
+ 59 2557
= 8195 8196
ind 72
* 17 1349
= 8199 1
= 69 1
+ 59 0
+ 69 0
= 8203 250
= 1 2561
refl 2557
law 8206
subst 8205 2557 0 2570 8207
refl 8202
law 8209
subst 8204 0 2557 8208 8210
= 1 8203
add0 59
law 8213
subst 8212 8202 59 8214 8210
subst 8201 8202 8196 8211 8215
= 8199 70
refl 8195
law 8218
subst 8217 2567 1 6490 8219
subst 8200 59 8196 8216 8220
mp 8197 8198 8221
* 111 7316
= 8223 1
* 17 9
s 18
* 111 8226
= 8227 1
+ 68 17
* 111 18
+ 8230 111
= 8231 1
+ 71 17
+ 275 147
+ 8234 111
= 8235 1
+ 70 17
+ 69 8237
+ 147 111
+ 275 8239
= 8240 276
* 111 6
= 1 8242
mulS 17 1
law 8244
refl 8190
law 8246
subst 8243 8190 8237 8245 8247
refl 8238
law 8249
subst 8241 8237 8190 8248 8250
+ 8234 1
+ 275 4679
= 8252 8253
+ 5090 1
+ 497 8
= 8255 8256
all 8257
spec 23 69 872
spec 8258 70 8259
spec 8254 17 8260
subst 8236 8238 8191 8251 8261
= 8231 3504
refl 8229
law 8264
subst 8263 68 71 872 8265
subst 8232 8233 8191 8262 8266
mulS 17 8
law 8268
subst 8228 8229 8191 8267 8269
= 8223 309
addS 5 1
law 8272
refl 8189
law 8274
subst 8271 7302 9 8273 8275
subst 8224 8225 8191 8270 8276
intro 8277
gen 8278
mp 8194 8222 8279
gen 8280
gen 8281
mp 75 8188 8282
intro 8283
* 5 192
* 192 5
= 8285 8286
imp 65 8287
all 8288
= 8138 48
ind 65
= 2557 1
= 1 675
refl 48
law 8294
subst 8293 48 0 3290 8295
subst 8292 0 48 8296 8142
mp 8290 8291 8297
* 17 6
= 8299 1
+ 59 5
+ 69 17
= 8302 1
+ 64 5
* 6 17
= 1 8305
spec 62 1 872
spec 61 5 8307
refl 8286
law 8309
subst 8306 8286 8304 8308 8310
= 8302 42
refl 8301
law 8313
subst 8312 59 64 872 8314
subst 8303 8304 8286 8311 8315
mulS 5 1
law 8317
subst 8300 8301 8286 8316 8318
intro 8319
gen 8320
mp 8289 8298 8321
gen 8322
mp 67 8284 8323
intro 8324
* 6 192
+ 8285 192
= 8326 8327
imp 61 8328
all 8329
+ 8138 0
= 6864 8331
ind 61
= 6868 1
= 1 2558
add0 8138
law 8336
refl 8331
law 8338
subst 8335 8331 8138 8337 8339
= 1 2557
refl 8138
law 8342
subst 8341 8138 0 8142 8343
subst 1767 8138 8331 8340 8344
subst 8334 0 8331 8345 6872
mp 8332 8333 8346
* 167 6
= 8348 1
+ 5261 167
= 8350 1
+ 60 6
+ 69 5
+ 8353 167
= 8354 1
+ 60 5
s 8356
+ 8353 17
s 8358
= 8359 1
+ 8301 1
s 8361
+ 8302 5
s 8363
= 8364 1
+ 8301 192
+ 8302 6
= 8367 7304
= 1 8299
refl 8285
law 8370
subst 8369 8285 8301 8318 8371
refl 8366
law 8373
subst 8368 8301 8285 8372 8374
= 1 8367
addS 8301 1
law 8377
subst 8376 8366 8362 8378 8374
subst 8365 8366 8327 8375 8379
= 8359 192
+ 8353 1
+ 250 5
= 8382 8383
+ 5042 1
+ 276 5
= 8385 8386
all 8387
spec 29 59 872
spec 8388 1 8389
spec 8384 5 8390
refl 8357
law 8392
subst 8381 8356 8361 8391 8393
subst 8360 8362 8327 8380 8394
addS 60 5
law 8396
subst 8355 8357 8327 8395 8397
= 8350 7308
subst 8399 58 60 872 6999
subst 8351 8352 8327 8398 8400
mulS 6 1
law 8402
subst 8349 6997 8327 8401 8403
intro 8404
gen 8405
mp 8330 8347 8406
gen 8407
mp 63 8325 8408
intro 8409
* 51 192
= 8411 192
imp 56 8412
all 8413
* 51 0
= 8415 0
ind 56
mul0 51
law 8418
mp 8416 8417 8419
* 51 6
= 8421 1
+ 55 51
+ 1287 51
= 8424 1
+ 55 0
s 8426
+ 1287 0
s 8428
= 8429 1
s 55
s 1287
= 8432 192
refl 8431
law 8434
subst 8433 55 1 872 8435
= 8429 192
add0 55
law 8438
refl 8427
law 8440
subst 8437 8426 55 8439 8441
subst 8430 8431 192 8436 8442
addS 55 0
law 8444
subst 8425 8427 192 8443 8445
mulS 51 1
law 8447
subst 8422 8423 192 8446 8448
intro 8449
gen 8450
mp 8414 8420 8451
mp 57 8410 8452
intro 8453
= 4771 1
+ 8138 1
+ 2557 5
= 8457 1
= 8457 13
refl 8456
law 8460
subst 8459 8138 0 8142 8461
subst 8458 2 1 5044 8462
mulS 1 0
law 8464
subst 8455 8456 1 8463 8465
gen 8466
mp 54 8454 8467
intro 8468
* 0 192
= 8470 0
imp 49 8471
all 8472
* 0 0
= 8474 0
ind 49
mul0 0
law 8477
mp 8475 8476 8478
* 0 6
= 8480 1
+ 48 0
+ 675 0
= 8483 1
add0 48
law 8485
subst 8484 48 0 872 8486
mulS 0 1
law 8488
subst 8481 8482 0 8487 8489
intro 8490
gen 8491
mp 8473 8479 8492
mp 50 8469 8493
intro 8494
= 112 25
imp 8496 2598
= 127 8
imp 8498 2677
all 8499
spec 40 17 872
spec 8500 5 8501
spec 8497 1 8502
= 623 1
spec 14 5 6481
subst 8504 13 8 8505 872
subst 4214 42 8 8506 3507
mp 36 8503 8507
intro 8508
gen 8509
gen 8510
gen 8511
mp 47 8495 8512
intro 8513
+ 17 192
= 8515 7302
imp 8516 37
imp 38 8517
all 8518
= 1349 2567
imp 8520 103
ind 38
subst 8106 2567 1 6490 872
subst 513 1349 1 8523 4328
intro 8524
mp 8521 8522 8525
= 7368 9
inj 25 8
law 8528
+ 111 6
= 8530 1
subst 8531 7302 9 8273 872
= 1 8530
addS 17 1
law 8534
refl 8515
law 8536
subst 8533 8515 7368 8535 8537
subst 7371 8515 9 8532 8538
mp 8527 8529 8539
mp 36 872 8540
intro 8541
intro 8542
gen 8543
mp 8519 8526 8544
gen 8545
gen 8546
mp 41 8514 8547
intro 8548
+ 111 18
= 8550 1
+ 596 5
= 8552 1
+ 3942 1
+ 17 112
= 613 8555
spec 1414 17 1415
spec 8556 1 8557
= 8552 13
refl 19
law 8560
subst 8559 18 3942 3952 8561
subst 8553 8554 31 8558 8562
= 1 8552
+ 596 1
+ 111 25
= 8565 8566
spec 4523 5 4524
spec 8567 1 8568
subst 8564 19 20 8569 8561
subst 8551 19 31 8563 8570
gen 8571
gen 8572
gen 8573
mp 35 8549 8574
intro 8575
+ 17 13
+ 134 17
= 1 8578
spec 4523 1 4524
spec 1413 5 8580
refl 26
law 8582
subst 8579 26 8577 8581 8583
= 8550 112
refl 20
law 8586
subst 8585 8 13 5977 8587
subst 8551 8577 26 8584 8588
subst 8553 20 26 8589 8569
gen 8590
gen 8591
gen 8592
mp 30 8576 8593
intro 8594
+ 18 192
+ 17 7302
= 8596 8597
imp 21 8598
all 8599
+ 8 0
+ 5 2567
= 8601 8602
ind 21
+ 18 0
= 8605 1
= 18 25
= 1 1349
refl 2567
law 8609
subst 8608 2567 1 6490 8610
subst 8607 1 2567 8611 4330
add0 8
law 8613
subst 8606 8 8602 8612 8614
mp 8603 8604 8615
+ 596 6
= 8617 1
s 19
s 8552
= 8620 1
s 20
s 8550
= 8623 1
+ 17 9
+ 111 8226
= 8626 112
= 1 7316
subst 8628 7302 9 8273 7345
refl 8625
law 8630
subst 8627 9 7302 8629 8631
= 1 8626
addS 17 8
law 8634
subst 8633 8625 8622 8635 8631
subst 8624 8625 8597 8632 8636
= 8620 192
refl 8619
law 8639
subst 8638 19 20 872 8640
subst 8621 8622 8597 8637 8641
addS 18 1
law 8643
subst 8618 8619 8597 8642 8644
intro 8645
gen 8646
mp 8600 8616 8647
gen 8648
gen 8649
mp 24 8595 8650
intro 8651
+ 192 5
= 7302 8653
imp 14 8654
all 8655
= 2567 2
ind 14
= 1 6015
refl 2
law 8660
subst 8659 2 1 5044 8661
subst 8104 1 2 8662 6490
mp 8657 8658 8663
= 8226 1
s 13
+ 6 17
= 1 8667
spec 11 1 872
spec 10 5 8669
refl 8653
law 8671
subst 8668 8653 8666 8670 8672
= 8226 192
refl 9
law 8675
subst 8674 8 13 872 8676
subst 8665 8666 8653 8673 8677
subst 7317 9 8653 8678 8273
intro 8679
gen 8680
mp 8656 8664 8681
gen 8682
mp 16 8652 8683
intro 8684
+ 6 192
s 7302
= 8686 8687
imp 10 8688
all 8689
+ 192 0
= 8691 6487
ind 10
+ 6 0
= 8694 1
subst 7257 1 2567 8611 7279
add0 192
law 8697
subst 8695 192 6487 8696 8698
mp 8692 8693 8699
+ 167 6
= 8701 1
s 7
s 7318
= 8704 1
s 9
s 8226
= 8707 192
refl 8706
law 8709
subst 8708 9 7302 8629 8710
= 8704 192
refl 8703
law 8713
subst 8712 7 9 872 8714
subst 8705 8706 8687 8711 8715
addS 6 1
law 8717
subst 8702 8703 8687 8716 8718
intro 8719
gen 8720
mp 8690 8700 8721
gen 8722
mp 12 8685 8723
intro 8724
+ 0 192
= 8726 192
imp 3 8727
all 8728
= 2564 0
ind 3
mp 8730 8731 2566
+ 0 6
= 8733 1
s 2
s 6015
= 8736 192
refl 8735
law 8738
subst 8737 2 1 872 8739
addS 0 1
law 8741
subst 8734 8735 192 8740 8742
intro 8743
gen 8744
mp 8729 8732 8745
mp 4 8725 8746"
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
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
    (link Peanis.Theory.pa target part5.rest 4 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((((((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → False) → ((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False)) → ((((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False) → (((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((((∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → False) → (∃ n1 : Nat, (n0 = (n1 + n1)))) → ((∃ n1 : Nat, (n0 = (n1 + n1))) ∧ (∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → False)) :=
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
