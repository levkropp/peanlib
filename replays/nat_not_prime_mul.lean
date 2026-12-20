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
= 0 2
bot
imp 3 4
v n0
= 6 2
imp 7 4
s 2
+ 9 6
v n2
* 11 0
= 10 12
imp 13 4
all 14
imp 15 4
* 0 6
v n3
* 18 11
= 17 19
imp 20 4
all 21
imp 22 4
= 6 12
imp 8 24
imp 23 25
all 26
imp 27 4
imp 16 28
imp 29 4
imp 30 4
imp 8 31
imp 5 32
all 33
all 34"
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
= 2 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 6
imp 88 83
all 89
imp 90 83
all 91
= 5 1
= 25 5
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 1
= 102 17
imp 103 83
all 104
imp 105 83
= 102 5
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
s 17
+ 116 1
= 117 6
imp 118 83
all 119
imp 120 83
imp 97 121
all 122
all 123
= 7 5
imp 125 83
all 126
imp 127 83
imp 128 83
all 129
= 117 5
imp 131 83
all 132
imp 133 83
imp 93 83
imp 134 135
all 136
all 137
= 1 0
imp 139 83
s 1
= 5 141
imp 142 83
all 143
imp 144 83
imp 140 145
all 146
imp 97 83
= 8 17
imp 149 83
all 150
imp 151 83
imp 148 152
all 153
all 154
= 8 0
imp 156 139
all 157
all 158
* 17 141
* 5 141
= 160 161
imp 162 37
imp 106 163
all 164
all 165
all 166
all 163
all 168
all 169
= 48 5
imp 171 83
all 172
imp 173 83
imp 174 139
all 175
= 70 5
imp 177 83
all 178
imp 179 83
= 5 0
imp 181 83
imp 140 182
imp 180 183
all 184
all 185
= 1 51
hyp
= 17 141
imp 189 83
all 190
spec 146 5 188
= 59 0
imp 193 83
= 70 69
imp 195 83
all 196
imp 197 83
* 101 1
= 199 5
imp 200 83
all 201
imp 202 83
= 17 0
imp 204 83
imp 140 205
imp 203 206
spec 185 5 188
spec 207 59 208
= 59 59
spec 196 1 188
refl 59
law 212
mp 210 211 213
intro 214
mp 198 209 215
= 0 59
+ 51 1
= 218 69
imp 219 83
all 220
imp 221 83
= 218 5
imp 223 83
all 224
imp 225 83
= 0 1
imp 227 83
imp 226 228
spec 137 0 188
spec 229 59 230
s 51
+ 232 1
= 233 69
imp 234 83
all 235
imp 236 83
= 218 232
imp 238 83
all 239
imp 240 83
= 233 5
imp 242 83
all 243
imp 244 83
imp 245 226
imp 241 246
= 218 17
imp 248 83
all 249
imp 250 83
imp 97 226
imp 251 252
all 253
spec 114 51 188
spec 254 232 255
spec 247 59 256
spec 91 51 188
mp 241 257 258
* 101 17
= 59 260
imp 261 83
all 262
imp 263 83
imp 187 83
= 1 69
imp 265 266
imp 264 267
all 268
imp 269 83
imp 237 270
mp 237 188 188
intro 272
intro 273
mp 271 188 274
intro 275
dne 276
mp 237 259 277
mp 222 231 278
subst 266 59 0 188 213
mp 217 279 280
intro 281
mp 194 216 282
mp 182 192 283
= 5 51
* 51 141
= 161 286
= 160 286
= 17 51
imp 288 289
* 101 141
= 291 161
= 101 5
imp 292 293
all 294
spec 169 5 188
spec 295 51 296
spec 290 1 297
= 70 55
* 17 101
= 300 1
* 51 17
= 260 1
* 51 101
= 1 304
spec 56 17 188
refl 302
law 307
subst 305 302 17 306 308
= 1 101
imp 289 83
= 199 260
imp 312 83
all 313
imp 314 83
v n4
* 316 101
= 59 317
imp 318 83
all 319
imp 320 83
= 1 260
imp 265 322
imp 321 323
= 233 260
imp 325 83
all 326
imp 327 83
all 324
imp 329 83
imp 328 330
mp 329 188 188
intro 332
intro 333
mp 331 188 334
intro 335
dne 336
spec 324 17 337
= 69 69
spec 313 5 188
refl 69
law 341
mp 339 340 342
intro 343
mp 315 338 344
mp 311 345 188
refl 17
law 347
subst 310 17 69 346 348
subst 303 17 302 309 349
* 5 17
* 1 101
= 199 352
spec 66 17 188
spec 353 5 354
subst 322 69 351 355 342
subst 301 69 302 350 356
subst 299 17 141 188 357
mp 287 298 358
mp 285 188 359
intro 360
gen 361
mp 191 284 362
intro 363
dne 364
mp 187 188 365
intro 366
intro 367
intro 368
gen 369
gen 370
intro 371
spec 175 1 188
= 59 17
imp 374 83
all 375
imp 376 83
subst 377 5 0 188 188
mp 174 373 378
mp 139 188 379
intro 380
intro 381
intro 382
gen 383
gen 384
mp 186 372 385
intro 386
= 17 1
spec 49 1 188
* 0 5
= 1 390
refl 48
law 392
subst 391 48 5 188 393
subst 388 48 0 389 394
mp 181 188 395
intro 396
gen 397
mp 173 188 398
intro 399
dne 400
intro 401
gen 402
mp 176 387 403
intro 404
imp 106 83
= 1 17
= 161 160
= 25 101
imp 409 83
all 410
imp 411 83
= 102 316
imp 413 83
all 414
imp 415 83
= 160 291
= 17 101
imp 417 418
imp 416 419
+ 316 1
= 421 17
imp 422 83
all 423
imp 424 83
imp 425 294
all 426
spec 166 5 188
spec 427 17 428
spec 420 1 429
= 421 5
imp 431 83
all 432
imp 433 83
imp 434 83
= 8 316
imp 436 83
all 437
imp 438 83
imp 435 439
spec 154 17 188
spec 440 5 441
mp 406 442 188
mp 412 430 443
* 101 6
= 1 445
refl 160
law 447
subst 446 160 161 188 448
mp 408 444 449
refl 5
law 451
subst 407 5 17 450 452
mp 37 188 453
intro 454
= 421 101
imp 456 83
all 457
imp 458 83
= 291 160
= 101 17
imp 460 461
imp 459 462
v n5
+ 464 1
= 465 17
imp 466 83
all 467
imp 468 83
* 316 141
= 470 161
= 316 5
imp 471 472
imp 469 473
all 474
spec 166 17 188
spec 475 5 476
spec 463 1 477
mp 106 478 188
mp 162 479 188
mp 37 188 480
intro 481
mp 406 455 482
intro 483
dne 484
intro 485
gen 486
gen 487
gen 488
mp 170 405 489
intro 490
* 1 6
= 492 0
= 316 1
= 316 421
= 1 5
refl 1
law 497
subst 496 1 0 188 498
+ 316 0
= 1 500
+ 101 0
add0 101
law 503
refl 502
law 505
subst 501 502 101 504 506
subst 495 0 1 499 507
subst 494 102 17 188 508
intro 509
+ 64 1
= 511 0
+ 351 1
= 513 0
imp 514 139
spec 158 64 188
spec 515 1 516
+ 351 5
= 518 1
* 5 116
= 1 520
mulS 1 5
law 522
refl 492
law 524
subst 521 492 511 523 525
subst 519 492 0 188 526
mp 512 517 527
mp 139 510 528
intro 529
+ 445 492
+ 445 0
= 531 532
+ 1 520
+ 1 0
= 534 535
= 520 0
imp 536 537
s 101
* 17 539
+ 1 540
= 541 13
= 540 5
imp 542 543
all 544
spec 46 492 188
spec 545 0 546
spec 538 445 547
* 316 116
+ 549 520
= 550 1
* 102 6
+ 316 5
* 553 116
= 554 1
* 17 6
* 101 116
= 557 1
+ 549 0
= 1 559
add0 445
law 561
refl 532
law 563
subst 560 532 445 562 564
= 1 549
refl 445
law 567
subst 566 445 556 188 568
subst 558 445 532 565 569
* 1 116
= 554 571
refl 552
law 573
subst 572 102 17 188 574
subst 555 556 532 570 575
* 5 101
+ 577 101
+ 64 578
+ 1 579
= 1 554
+ 1 101
+ 51 5
* 582 583
+ 5 316
+ 51 17
* 585 586
= 587 1
+ 1 64
+ 589 578
+ 5 351
+ 591 1
+ 5 513
= 592 593
spec 23 1 188
spec 22 64 595
spec 594 578 596
* 1 583
* 101 583
+ 598 599
* 5 586
* 316 586
+ 601 602
= 603 1
+ 589 599
+ 591 602
= 606 592
= 602 1
+ 101 577
+ 1 316
= 421 610
spec 15 101 188
spec 611 577 612
* 101 51
* 101 5
+ 614 615
* 316 51
* 316 17
+ 617 618
= 619 1
+ 101 615
+ 316 618
= 622 421
* 316 1
* 1 316
= 624 625
spec 66 101 188
spec 626 5 627
refl 621
law 629
subst 623 615 577 628 630
+ 1 618
= 619 632
spec 53 101 188
refl 616
law 635
subst 633 614 101 634 636
subst 620 621 609 631 637
* 316 218
+ 617 624
= 639 640
* 464 8
* 464 5
* 464 1
+ 643 644
= 642 645
all 646
spec 74 101 188
spec 647 51 648
spec 641 5 649
subst 608 616 609 638 650
subst 608 609 578 613 651
refl 605
law 653
subst 607 599 578 652 654
+ 1 602
= 603 656
= 601 1
+ 52 64
* 5 51
+ 660 351
+ 1 351
= 661 662
spec 53 1 188
refl 659
law 665
subst 663 52 1 664 666
* 5 218
+ 660 59
= 668 669
spec 74 1 188
spec 73 51 671
spec 670 5 672
subst 658 659 589 667 673
refl 600
law 675
subst 657 598 589 674 676
subst 604 605 590 655 677
* 585 1
+ 59 624
= 679 680
spec 80 1 188
spec 79 101 682
spec 681 583 683
subst 588 600 590 678 684
subst 588 590 580 597 685
* 582 6
* 585 116
= 688 679
= 116 1
+ 5 51
= 25 42
spec 15 5 188
spec 692 51 693
+ 17 51
= 1 695
= 695 1
+ 5 0
s 698
+ 17 0
s 700
= 701 141
add0 5
law 703
refl 699
law 705
subst 702 698 5 704 706
addS 5 0
law 708
subst 697 699 6 707 709
refl 691
law 711
subst 696 691 6 710 712
subst 690 691 583 694 713
refl 687
law 715
subst 689 6 583 714 716
spec 611 1 612
subst 572 102 582 718 574
subst 555 687 584 717 719
subst 555 584 580 686 720
subst 581 552 580 721 574
+ 578 589
* 17 316
+ 724 316
+ 725 591
= 726 1
+ 64 101
+ 1 728
+ 577 729
+ 351 316
+ 5 731
+ 724 732
= 733 1
+ 577 728
+ 1 735
+ 724 731
+ 5 737
= 738 8
+ 724 513
+ 724 1
+ 351 741
= 740 742
* 101 464
+ 744 8
+ 744 1
+ 5 746
= 745 747
all 748
spec 34 577 188
spec 749 64 750
spec 743 101 751
refl 736
law 753
subst 739 735 579 752 754
+ 724 8
+ 5 741
= 756 757
spec 749 1 750
spec 758 728 759
subst 734 736 580 755 760
+ 101 589
+ 577 762
+ 316 591
+ 724 764
= 765 741
= 764 1
+ 101 64
+ 1 768
+ 316 351
+ 5 770
= 771 8
spec 611 64 612
refl 769
law 774
subst 772 768 728 773 775
+ 316 8
+ 5 421
= 777 778
+ 464 8
+ 5 465
= 780 781
all 782
spec 34 101 188
spec 783 1 784
spec 779 64 785
subst 767 769 729 776 786
refl 763
law 788
subst 766 762 729 787 789
+ 725 1
+ 724 421
= 791 792
+ 744 5
+ 794 1
= 795 745
all 796
spec 23 577 188
spec 797 101 798
spec 793 589 799
subst 727 763 730 790 800
subst 727 730 580 761 801
+ 578 492
+ 725 520
= 804 791
= 520 1
= 520 59
subst 807 6 583 714 525
subst 806 598 589 674 808
refl 803
law 810
subst 805 492 589 809 811
= 550 534
= 549 1
= 549 624
subst 815 6 583 714 568
subst 814 599 578 652 816
refl 531
law 818
subst 813 445 578 817 819
subst 551 803 723 812 820
subst 551 723 580 802 821
subst 551 580 552 722 822
subst 551 552 532 576 823
mp 533 548 824
mp 493 530 825
mp 461 188 826
intro 827
gen 828
mp 105 188 829
intro 830
dne 831
intro 832
intro 833
gen 834
gen 835
gen 836
mp 167 491 837
intro 838
+ 5 141
= 840 0
= 141 0
imp 841 842
imp 157 843
all 844
= 535 0
= 0 0
imp 846 847
ind 157
refl 0
law 850
intro 851
mp 848 849 852
= 9 0
nz 8
law 855
s 18
= 857 1
+ 17 6
= 1 859
addS 5 1
law 861
refl 840
law 863
subst 860 840 9 862 864
subst 858 840 0 188 865
mp 854 856 866
intro 867
dne 868
intro 869
intro 870
gen 871
mp 845 853 872
gen 873
mp 159 839 874
intro 875
imp 134 83
= 8 116
imp 878 83
all 879
imp 880 83
imp 877 881
all 882
imp 154 883
all 884
imp 86 83
imp 156 83
all 887
imp 888 83
imp 886 889
all 890
ind 154
spec 86 1 188
mp 86 188 893
intro 894
dne 895
intro 896
gen 897
mp 891 892 898
spec 146 1 188
mp 140 900 188
= 25 539
imp 902 83
all 903
imp 904 83
s 316
= 8 906
imp 907 83
all 908
imp 909 83
subst 407 5 141 188 452
= 8 101
imp 912 83
all 913
imp 914 83
spec 123 1 188
spec 122 17 916
imp 110 83
spec 440 1 188
+ 539 1
= 920 17
imp 921 83
all 922
imp 923 83
+ 906 1
= 925 5
imp 926 83
all 927
imp 928 83
= 925 6
imp 930 83
all 931
imp 932 83
imp 434 933
spec 123 17 188
spec 934 1 935
mp 110 936 188
subst 929 141 5 911 937
mp 924 188 938
intro 939
mp 918 919 940
mp 915 917 941
subst 910 141 5 911 942
mp 905 188 943
intro 944
gen 945
mp 144 901 946
intro 947
dne 948
mp 881 188 949
intro 950
= 8 539
imp 952 83
all 953
imp 954 83
spec 86 6 188
subst 955 0 1 499 956
mp 881 188 957
intro 958
mp 140 951 959
intro 960
dne 961
intro 962
gen 963
intro 964
gen 965
mp 885 899 966
mp 155 876 967
intro 968
imp 842 83
= 6 141
imp 971 83
all 972
imp 973 83
imp 970 974
imp 146 975
all 976
imp 847 83
= 0 141
imp 979 83
all 980
imp 981 83
imp 978 982
ind 146
mp 847 188 851
intro 985
dne 986
intro 987
mp 983 984 988
= 141 141
spec 972 1 188
refl 141
law 992
mp 990 991 993
intro 994
intro 995
intro 996
gen 997
mp 977 989 998
mp 147 969 999
intro 1000
= 117 17
imp 1002 83
all 1003
imp 1004 83
spec 129 5 188
= 920 5
imp 1007 83
all 1008
imp 1009 83
imp 97 1010
imp 924 1011
= 925 17
imp 1013 83
all 1014
imp 1015 83
imp 97 929
imp 1016 1017
all 1018
spec 114 6 188
spec 1019 1 1020
spec 1012 5 1021
mp 134 1022 188
spec 99 1 188
spec 98 5 1024
subst 407 5 1 188 452
mp 496 1025 1026
mp 152 1023 1027
mp 1005 1006 1028
intro 1029
intro 1030
gen 1031
gen 1032
mp 138 1001 1033
intro 1034
nz 1
law 1036
= 840 698
+ 1 6
= 1039 535
= 6 0
imp 1040 1041
+ 1 116
= 1043 13
= 116 5
imp 1044 1045
all 1046
spec 46 141 188
spec 1047 0 1048
spec 1042 5 1049
= 859 1
+ 116 5
= 1052 1
= 1 700
refl 698
law 1055
subst 1054 698 5 704 1056
subst 1053 5 698 1057 188
+ 51 13
= 1 1052
+ 583 1
+ 586 5
= 1062 1
+ 51 8
+ 51 18
= 1065 218
spec 692 1 693
refl 1064
law 1068
subst 1066 8 13 1067 1069
+ 586 1
+ 51 25
= 1071 1072
= 1061 1064
all 1074
spec 23 51 188
spec 1075 5 1076
spec 1073 1 1077
subst 1063 1064 1059 1070 1078
= 1052 13
refl 7
law 1081
subst 1080 6 583 714 1082
subst 1053 1061 1059 1079 1083
subst 1060 7 1059 1084 1082
+ 5 218
+ 17 583
= 1087 1
+ 17 218
= 1089 1072
+ 101 8
+ 5 102
= 1091 1092
all 1093
spec 34 5 188
spec 1094 51 1095
spec 1090 1 1096
subst 1088 1064 1059 1070 1097
= 859 25
= 6 1
+ 1 51
spec 15 1 188
spec 14 51 1102
= 1 691
= 691 1
s 535
= 699 141
add0 1
law 1108
refl 1106
law 1110
subst 1107 535 1 1109 1111
addS 1 0
law 1113
subst 1105 1106 141 1112 1114
refl 1101
law 1116
subst 1104 1101 141 1115 1117
subst 1100 1101 218 1103 1118
subst 1099 141 218 1119 864
subst 1051 1086 1059 1098 1120
subst 1051 1059 7 1085 1121
subst 1051 7 698 1058 1122
mp 1038 1050 1123
mp 842 1037 1124
mp 83 188 1125
intro 1126
gen 1127
mp 127 188 1128
intro 1129
dne 1130
intro 1131
gen 1132
mp 130 1035 1133
intro 1134
= 920 116
imp 1136 83
all 1137
imp 1138 83
spec 1137 1 188
+ 539 5
= 1141 141
+ 101 5
= 1 1143
refl 25
law 1145
subst 1144 25 5 188 1146
subst 407 5 25 1147 452
= 1141 1
+ 51 42
s 25
s 1143
= 1 1152
= 1152 1
+ 42 51
+ 5 101
+ 1156 51
= 1157 1
+ 1 586
= 1086 1064
spec 34 1 188
spec 33 51 1161
spec 1160 17 1162
+ 1 695
+ 101 51
+ 5 1165
= 1166 8
= 102 582
spec 15 17 188
spec 1168 51 1169
refl 1164
law 1171
subst 1167 695 586 1170 1172
+ 1156 1
= 1174 1092
spec 22 17 595
spec 1175 51 1176
subst 1158 1164 1159 1173 1177
subst 1158 1159 1150 1163 1178
s 42
= 1 1157
+ 42 0
s 1182
+ 1156 0
s 1184
= 1185 141
add0 42
law 1187
refl 1183
law 1189
subst 1186 1182 42 1188 1190
addS 42 0
law 1192
subst 1158 1183 1180 1191 1193
refl 1155
law 1195
subst 1181 1155 1180 1194 1196
= 1152 141
spec 1168 1 1169
refl 1151
law 1200
subst 1198 25 42 1199 1201
subst 1154 1180 1155 1197 1202
subst 1154 1155 1150 1179 1203
subst 1153 1151 1150 1204 1201
+ 51 101
+ 1206 5
= 1207 1
+ 51 1143
= 1209 218
refl 1072
law 1211
subst 1210 25 42 1199 1212
+ 1206 1
+ 51 102
= 1214 1215
spec 1075 17 1076
spec 1216 1 1217
subst 1208 1072 1150 1213 1218
= 1141 13
= 539 1
= 1 1165
= 1165 1
s 502
= 1224 141
add0 17
law 1226
refl 701
law 1228
subst 1225 700 17 1227 1229
addS 17 0
law 1231
subst 1223 701 116 1230 1232
refl 695
law 1234
subst 1222 695 116 1233 1235
subst 1221 695 586 1170 1236
refl 117
law 1238
subst 1220 116 586 1237 1239
subst 1149 1071 1150 1219 1240
subst 1149 1150 1151 1205 1241
subst 1142 25 5 1148 1242
mp 118 1140 1243
intro 1244
mp 1139 188 1245
intro 1246
gen 1247
mp 96 188 1248
intro 1249
dne 1250
intro 1251
gen 1252
gen 1253
mp 124 1135 1254
intro 1255
= 465 101
imp 1257 83
all 1258
imp 1259 83
= 777 17
spec 1258 8 188
+ 464 18
= 1263 1
= 1 553
refl 102
law 1266
subst 1265 102 17 188 1267
subst 310 17 102 1268 348
= 1263 13
= 1 316
+ 464 17
= 1 1272
refl 553
law 1274
subst 1273 553 101 188 1275
refl 101
law 1277
subst 1271 101 553 1276 1278
+ 1 585
+ 553 1
+ 1272 5
= 1 1282
= 1282 1
+ 585 1
+ 17 464
+ 1286 5
= 1287 1
+ 5 610
spec 1094 1 1095
spec 32 316 1290
+ 464 5
+ 17 1292
= 1293 25
+ 1 464
= 465 1295
spec 15 316 188
spec 1296 1 1297
refl 778
law 1299
subst 1294 421 610 1298 1300
+ 1286 1
+ 17 465
= 1302 1303
+ 1143 1
= 1305 1091
all 1306
spec 23 5 188
spec 1307 316 1308
spec 1304 1 1309
subst 1288 778 1289 1301 1310
subst 1288 1289 1280 1291 1311
= 1282 13
spec 1296 5 1297
refl 1281
law 1315
subst 1313 553 585 1314 1316
subst 1284 1285 1280 1312 1317
subst 1283 1281 1280 1318 1316
+ 316 13
+ 5 17
+ 464 1321
= 1322 1
+ 1 553
+ 5 1272
= 1325 8
refl 1324
law 1327
subst 1326 553 585 1314 1328
v n6
+ 1330 8
+ 1330 1
+ 5 1332
= 1331 1333
all 1334
spec 34 316 188
spec 1335 1 1336
spec 782 5 1337
subst 1323 1324 1280 1329 1338
= 1263 465
refl 777
law 1341
subst 1340 8 13 1067 1342
subst 1264 1320 1280 1339 1343
subst 1264 1280 1281 1319 1344
subst 1270 553 101 1279 1345
subst 1264 102 17 1269 1346
mp 1261 1262 1347
intro 1348
mp 1260 188 1349
intro 1350
gen 1351
mp 105 188 1352
intro 1353
dne 1354
mp 425 188 1355
intro 1356
gen 1357
mp 105 188 1358
intro 1359
dne 1360
intro 1361
intro 1362
gen 1363
gen 1364
gen 1365
mp 115 1256 1366
intro 1367
= 698 1
spec 95 0 188
= 700 1
subst 1371 5 1 188 704
mp 1369 1370 1372
intro 1373
intro 1374
gen 1375
gen 1376
mp 100 1368 1377
intro 1378
= 1101 141
spec 89 51 188
= 1 6
subst 1382 141 218 1119 993
subst 1105 218 141 1383 1103
mp 1380 1381 1384
intro 1385
gen 1386
mp 92 1379 1387
intro 1388
spec 84 1 188
spec 3 1 188
mp 3 1390 1391
intro 1392
gen 1393
mp 87 1389 1394
intro 1395
+ 101 17
* 1397 5
= 1398 1
* 1 18
* 5 1397
= 1401 1
* 1 17
+ 1403 64
+ 577 351
= 1405 1
+ 70 64
+ 615 351
+ 615 1
= 1408 1409
spec 66 1 188
spec 65 5 1411
refl 1407
law 1413
subst 1410 64 59 1412 1414
= 1405 662
spec 65 17 1411
refl 1404
law 1418
subst 1416 1403 70 1417 1419
subst 1406 1407 77 1415 1420
* 5 102
+ 577 59
= 1422 1423
spec 73 17 671
spec 1424 5 1425
subst 1402 1404 77 1421 1426
* 1397 1
* 1 1397
= 1428 1429
spec 66 18 188
spec 1430 1 1431
subst 1399 1400 77 1427 1432
gen 1433
gen 1434
gen 1435
mp 81 1396 1436
intro 1437
* 17 840
+ 69 160
= 1439 1440
imp 72 1441
all 1442
* 5 535
* 5 0
+ 59 1445
= 1444 1446
ind 72
* 17 698
= 1449 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 1453 1454
* 17 0
= 1 1456
mul0 5
law 1458
refl 1445
law 1460
subst 1457 1445 0 1459 1461
refl 1452
law 1463
subst 1455 0 1445 1462 1464
= 1 1453
add0 59
law 1467
subst 1466 1452 59 1468 1464
subst 1451 1452 1446 1465 1469
= 1449 70
refl 1444
law 1472
subst 1471 535 1 1109 1473
subst 1450 59 1446 1470 1474
mp 1447 1448 1475
* 101 859
= 1477 1
* 17 9
* 101 857
= 1480 1
+ 68 17
* 101 18
+ 1483 101
= 1484 1
+ 71 17
+ 260 615
+ 1487 101
= 1488 1
+ 70 17
+ 69 1490
+ 615 101
+ 260 1492
+ 260 1
= 1493 1494
mulS 17 1
law 1496
subst 446 160 1490 1497 448
refl 1491
law 1499
subst 1495 1490 160 1498 1500
+ 1487 1
+ 260 1409
= 1502 1503
+ 317 5
+ 1505 1
+ 317 8
= 1506 1507
all 1508
spec 23 69 188
spec 1509 70 1510
spec 1504 17 1511
subst 1489 1491 1440 1501 1512
= 1484 582
refl 1482
law 1515
subst 1514 68 71 188 1516
subst 1485 1486 1440 1513 1517
mulS 17 8
law 1519
subst 1481 1482 1440 1518 1520
= 1477 199
refl 1439
law 1523
subst 1522 840 9 862 1524
subst 1478 1479 1440 1521 1525
intro 1526
gen 1527
mp 1443 1476 1528
gen 1529
gen 1530
mp 75 1438 1531
intro 1532
* 141 5
= 161 1534
imp 65 1535
all 1536
* 1 0
= 1538 48
ind 65
= 1445 1
subst 391 48 0 389 393
mul0 1
law 1543
subst 1541 0 48 1542 1544
mp 1539 1540 1545
= 556 1
+ 59 5
+ 69 17
= 1549 1
+ 64 5
* 6 17
= 1 1552
spec 62 1 188
spec 61 5 1554
refl 1534
law 1556
subst 1553 1534 1551 1555 1557
= 1549 42
refl 1548
law 1560
subst 1559 59 64 188 1561
subst 1550 1551 1534 1558 1562
mulS 5 1
law 1564
subst 1547 1548 1534 1563 1565
intro 1566
gen 1567
mp 1537 1546 1568
gen 1569
mp 67 1533 1570
intro 1571
* 6 141
+ 161 141
= 1573 1574
imp 61 1575
all 1576
* 141 0
+ 1538 0
= 1578 1579
ind 61
* 6 0
= 1582 1
+ 1445 0
= 1 1584
add0 1538
law 1586
refl 1579
law 1588
subst 1585 1579 1538 1587 1589
= 1 1445
refl 1538
law 1592
subst 1591 1538 0 1544 1593
subst 227 1538 1579 1590 1594
mul0 141
law 1596
subst 1583 0 1579 1595 1597
mp 1580 1581 1598
* 116 6
= 1600 1
+ 58 6
* 116 5
+ 1603 116
= 1604 1
+ 60 6
+ 69 5
+ 1607 116
= 1608 1
+ 60 5
s 1610
+ 1607 17
s 1612
= 1613 1
+ 1548 1
s 1615
+ 1549 5
s 1617
= 1618 1
+ 1548 141
+ 1549 6
= 1621 1039
= 1 556
refl 161
law 1624
subst 1623 161 1548 1565 1625
refl 1620
law 1627
subst 1622 1548 161 1626 1628
= 1 1621
addS 1548 1
law 1631
subst 1630 1620 1616 1632 1628
subst 1619 1620 1574 1629 1633
= 1613 141
+ 1607 1
+ 1454 5
= 1636 1637
+ 260 5
+ 1639 1
+ 1494 5
= 1640 1641
all 1642
spec 29 59 188
spec 1643 1 1644
spec 1638 5 1645
refl 1611
law 1647
subst 1635 1610 1615 1646 1648
subst 1614 1616 1574 1634 1649
addS 60 5
law 1651
subst 1609 1611 1574 1650 1652
= 1604 1043
refl 1602
law 1655
subst 1654 58 60 188 1656
subst 1605 1606 1574 1653 1657
mulS 6 1
law 1659
subst 1601 1602 1574 1658 1660
intro 1661
gen 1662
mp 1577 1599 1663
gen 1664
mp 63 1572 1665
intro 1666
= 286 141
imp 56 1668
all 1669
* 51 0
= 1671 0
ind 56
mul0 51
law 1674
mp 1672 1673 1675
* 51 6
= 1677 1
+ 55 51
* 51 5
+ 1680 51
= 1681 1
+ 55 0
s 1683
+ 1680 0
s 1685
= 1686 1
s 55
s 1680
= 1689 141
refl 1688
law 1691
subst 1690 55 1 188 1692
= 1686 141
add0 55
law 1695
refl 1684
law 1697
subst 1694 1683 55 1696 1698
subst 1687 1688 141 1693 1699
addS 55 0
law 1701
subst 1682 1684 141 1700 1702
mulS 51 1
law 1704
subst 1678 1679 141 1703 1705
intro 1706
gen 1707
mp 1670 1676 1708
mp 57 1667 1709
intro 1710
= 660 1
+ 1538 1
+ 1445 5
= 1714 1
= 1714 13
refl 1713
law 1717
subst 1716 1538 0 1544 1718
subst 1715 2 1 1391 1719
mulS 1 0
law 1721
subst 1712 1713 1 1720 1722
gen 1723
mp 54 1711 1724
intro 1725
* 0 141
= 1727 0
imp 49 1728
all 1729
* 0 0
= 1731 0
ind 49
mul0 0
law 1734
mp 1732 1733 1735
* 0 6
= 1737 1
+ 48 0
+ 390 0
= 1740 1
add0 48
law 1742
subst 1741 48 0 188 1743
mulS 0 1
law 1745
subst 1738 1739 0 1744 1746
intro 1747
gen 1748
mp 1730 1736 1749
mp 50 1726 1750
intro 1751
= 102 25
imp 1753 461
= 421 8
imp 1755 472
all 1756
spec 40 17 188
spec 1757 5 1758
spec 1754 1 1759
= 1143 1
= 1156 1
spec 14 5 1102
subst 1762 13 8 1763 188
subst 1761 42 8 1764 1199
mp 36 1760 1765
intro 1766
gen 1767
gen 1768
gen 1769
mp 47 1752 1770
intro 1771
+ 17 141
= 1773 840
imp 1774 37
imp 38 1775
all 1776
= 698 535
imp 1778 93
ind 38
subst 1371 535 1 1109 188
subst 388 698 1 1781 1057
intro 1782
mp 1779 1780 1783
= 1151 9
inj 25 8
law 1786
+ 101 6
= 1788 1
subst 1789 840 9 862 188
= 1 1788
addS 17 1
law 1792
refl 1773
law 1794
subst 1791 1773 1151 1793 1795
subst 1154 1773 9 1790 1796
mp 1785 1787 1797
mp 36 188 1798
intro 1799
intro 1800
gen 1801
mp 1777 1784 1802
gen 1803
gen 1804
mp 41 1772 1805
intro 1806
+ 101 18
= 1808 1
+ 1397 5
= 1810 1
+ 1321 1
+ 17 101
+ 1813 1
+ 17 102
= 1814 1815
spec 1307 17 1308
spec 1816 1 1817
= 1810 13
spec 1168 5 1169
refl 19
law 1821
subst 1819 18 1321 1820 1822
subst 1811 1812 31 1818 1823
= 1 1810
+ 1397 1
+ 101 25
= 1826 1827
= 1281 777
all 1829
spec 23 17 188
spec 1830 5 1831
spec 1828 1 1832
subst 1825 19 20 1833 1822
subst 1809 19 31 1824 1834
gen 1835
gen 1836
gen 1837
mp 35 1807 1838
intro 1839
+ 17 13
+ 1143 17
= 1 1842
spec 1830 1 1831
spec 1306 5 1844
refl 26
law 1846
subst 1843 26 1841 1845 1847
= 1808 102
refl 20
law 1850
subst 1849 8 13 1067 1851
subst 1809 1841 26 1848 1852
subst 1811 20 26 1853 1833
gen 1854
gen 1855
gen 1856
mp 30 1840 1857
intro 1858
+ 18 141
+ 17 840
= 1860 1861
imp 21 1862
all 1863
+ 8 0
+ 5 535
= 1865 1866
ind 21
+ 18 0
= 1869 1
= 18 25
= 1 698
refl 535
law 1873
subst 1872 535 1 1109 1874
refl 8
law 1876
subst 1871 1 535 1875 1877
add0 8
law 1879
subst 1870 8 1866 1878 1880
mp 1867 1868 1881
+ 1397 6
= 1883 1
s 19
s 1810
= 1886 1
s 20
s 1808
= 1889 1
+ 17 9
+ 101 857
= 1892 102
refl 1891
law 1894
subst 1893 9 840 865 1895
= 1 1892
addS 17 8
law 1898
subst 1897 1891 1888 1899 1895
subst 1890 1891 1861 1896 1900
= 1886 141
refl 1885
law 1903
subst 1902 19 20 188 1904
subst 1887 1888 1861 1901 1905
addS 18 1
law 1907
subst 1884 1885 1861 1906 1908
intro 1909
gen 1910
mp 1864 1882 1911
gen 1912
gen 1913
mp 24 1859 1914
intro 1915
+ 141 5
= 840 1917
imp 14 1918
all 1919
= 535 2
ind 14
+ 0 5
= 1 1923
refl 2
law 1925
subst 1924 2 1 1391 1926
subst 1369 1 2 1927 1109
mp 1921 1922 1928
s 13
+ 6 17
= 1 1931
spec 11 1 188
spec 10 5 1933
refl 1917
law 1935
subst 1932 1917 1930 1934 1936
= 857 141
refl 9
law 1939
subst 1938 8 13 188 1940
subst 858 1930 1917 1937 1941
subst 1051 9 1917 1942 862
intro 1943
gen 1944
mp 1920 1929 1945
gen 1946
mp 16 1916 1947
intro 1948
+ 6 141
s 840
= 1950 1951
imp 10 1952
all 1953
+ 141 0
= 1955 1106
ind 10
+ 6 0
= 1958 1
subst 971 1 535 1875 993
add0 141
law 1961
subst 1959 141 1106 1960 1962
mp 1956 1957 1963
+ 116 6
= 1965 1
s 7
s 1052
= 1968 1
s 9
s 857
= 1971 141
refl 1970
law 1973
subst 1972 9 840 865 1974
= 1968 141
refl 1967
law 1977
subst 1976 7 9 188 1978
subst 1969 1970 1951 1975 1979
addS 6 1
law 1981
subst 1966 1967 1951 1980 1982
intro 1983
gen 1984
mp 1954 1964 1985
gen 1986
mp 12 1949 1987
intro 1988
+ 0 141
= 1990 141
imp 3 1991
all 1992
+ 0 0
= 1994 0
ind 3
add0 0
law 1997
mp 1995 1996 1998
+ 0 6
= 2000 1
s 2
s 1923
= 2003 141
refl 2002
law 2005
subst 2004 2 1 188 2006
addS 0 1
law 2008
subst 2001 2002 141 2007 2009
intro 2010
gen 2011
mp 1993 1999 2012
mp 4 1989 2013"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 5
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 5 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = (Nat.succ 0)) → False) → (((n1 = (Nat.succ 0)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = (n0 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = (n0 * n1)) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = (n0 * n1))))) → False)) → False) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = (Nat.succ 0)) → False) → (((n1 = (Nat.succ 0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = (n0 * n1))) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = (n0 * n1))) → (((n2 = (Nat.succ 0)) → False) → (n2 = (n0 * n1)))))) → False))))) :=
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
