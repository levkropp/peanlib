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
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
= 4 0
bot
imp 5 6
all 7
imp 8 6
v n1
* 10 3
= 11 0
imp 12 6
all 13
imp 14 6
= 3 1
imp 16 6
= 3 0
imp 17 18
imp 15 19
all 20
imp 21 6
imp 9 22
imp 23 6
imp 24 6"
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
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
v n3
+ 94 1
= 95 17
imp 96 89
all 97
imp 98 89
= 25 5
imp 100 89
all 101
imp 102 89
= 95 5
imp 104 89
all 105
imp 106 89
imp 103 107
imp 99 108
all 109
all 110
all 111
= 7 5
imp 113 89
all 114
imp 115 89
imp 116 89
all 117
s 51
+ 119 1
= 120 51
imp 121 89
all 122
imp 123 89
hyp
spec 117 51 125
= 2 51
imp 127 89
all 128
imp 129 89
= 120 0
imp 131 89
all 132
imp 133 89
= 120 5
imp 135 89
all 136
imp 137 89
imp 92 138
imp 134 139
= 120 17
imp 141 89
all 142
imp 143 89
imp 103 138
imp 144 145
all 146
spec 111 119 125
spec 147 0 148
spec 140 51 149
= 59 0
imp 151 89
all 152
imp 153 89
= 1 51
imp 155 89
= 1 0
imp 156 157
imp 154 158
all 159
imp 160 89
imp 134 161
mp 134 125 125
intro 163
intro 164
mp 162 125 165
intro 166
dne 167
mp 134 150 168
spec 92 51 125
mp 130 169 170
mp 124 126 171
intro 172
intro 173
s 1
= 175 0
nz 1
law 177
+ 5 175
+ 5 0
= 179 180
+ 1 6
+ 1 0
= 182 183
= 6 0
imp 184 185
s 17
+ 1 187
= 188 13
= 187 5
imp 189 190
all 191
spec 46 175 125
spec 192 0 193
spec 186 5 194
+ 17 6
= 196 1
+ 187 5
= 198 1
+ 17 0
= 1 200
add0 5
law 202
refl 180
law 204
subst 201 180 5 203 205
subst 199 5 180 206 125
+ 51 13
= 1 198
+ 51 5
+ 210 1
+ 51 17
+ 212 5
= 213 1
+ 51 8
+ 51 18
+ 51 1
= 216 217
= 25 42
spec 15 5 125
spec 219 1 220
refl 215
law 222
subst 218 8 13 221 223
+ 212 1
+ 51 25
= 225 226
= 211 215
all 228
spec 23 51 125
spec 229 5 230
spec 227 1 231
subst 214 215 208 224 232
= 198 13
= 187 1
+ 5 51
spec 219 51 220
+ 17 51
= 1 238
= 238 1
s 180
s 200
= 242 175
refl 241
law 244
subst 243 180 5 203 245
addS 5 0
law 247
subst 240 241 6 246 248
refl 236
law 250
subst 239 236 6 249 251
subst 235 236 210 237 252
refl 7
law 254
subst 234 6 210 253 255
subst 199 211 208 233 256
subst 209 7 208 257 255
+ 5 217
+ 17 210
= 260 1
+ 17 217
= 262 226
+ 94 8
+ 5 95
= 264 265
all 266
spec 34 5 125
spec 267 51 268
spec 263 1 269
subst 261 215 208 224 270
= 196 25
= 6 1
+ 1 51
spec 15 1 125
spec 14 51 275
= 1 236
= 236 1
s 183
= 241 175
add0 1
law 281
refl 279
law 283
subst 280 183 1 282 284
addS 1 0
law 286
subst 278 279 175 285 287
refl 274
law 289
subst 277 274 175 288 290
subst 273 274 217 276 291
refl 179
law 293
subst 272 175 217 292 294
subst 197 259 208 271 295
subst 197 208 7 258 296
subst 197 7 180 207 297
mp 181 195 298
mp 176 178 299
mp 89 125 300
intro 301
gen 302
mp 115 125 303
intro 304
dne 305
intro 306
gen 307
mp 118 174 308
intro 309
v n4
+ 311 1
= 312 17
imp 313 89
all 314
imp 315 89
v n5
+ 317 1
= 318 94
imp 319 89
all 320
imp 321 89
+ 311 8
= 323 17
spec 320 8 125
+ 317 18
= 326 1
= 1 94
+ 311 5
= 1 329
refl 95
law 331
subst 330 95 17 125 332
refl 17
law 334
subst 328 17 95 333 335
= 326 13
= 1 311
+ 317 17
= 1 339
refl 329
law 341
subst 340 329 94 125 342
refl 94
law 344
subst 338 94 329 343 345
+ 5 311
+ 1 347
+ 329 1
+ 339 5
= 1 350
= 350 1
+ 347 1
+ 17 317
+ 354 5
= 355 1
+ 1 311
+ 5 357
spec 267 1 268
spec 32 311 359
+ 5 312
+ 317 5
+ 17 362
= 363 25
+ 1 317
= 318 365
spec 15 311 125
spec 366 1 367
refl 361
law 369
subst 364 312 357 368 370
+ 354 1
+ 17 318
= 372 373
+ 94 5
+ 375 1
= 376 264
all 377
spec 23 5 125
spec 378 311 379
spec 374 1 380
subst 356 361 358 371 381
subst 356 358 348 360 382
= 350 13
spec 366 5 367
refl 349
law 386
subst 384 329 347 385 387
subst 352 353 348 383 388
subst 351 349 348 389 387
+ 311 13
+ 5 17
+ 317 392
= 393 1
+ 1 329
+ 5 339
= 396 8
refl 395
law 398
subst 397 329 347 385 399
+ 317 8
+ 5 318
= 401 402
v n6
+ 404 8
+ 404 1
+ 5 406
= 405 407
all 408
spec 34 311 125
spec 409 1 410
spec 403 5 411
subst 394 395 348 400 412
= 326 318
refl 323
law 415
subst 414 8 13 221 416
subst 327 391 348 413 417
subst 327 348 349 390 418
subst 337 329 94 346 419
subst 327 95 17 336 420
mp 324 325 421
intro 422
mp 322 125 423
intro 424
gen 425
mp 98 125 426
intro 427
dne 428
mp 316 125 429
intro 430
gen 431
mp 98 125 432
intro 433
dne 434
intro 435
intro 436
gen 437
gen 438
gen 439
mp 112 310 440
intro 441
spec 90 1 125
spec 3 1 125
mp 3 443 444
intro 445
gen 446
mp 93 442 447
intro 448
* 69 175
* 5 175
* 17 451
= 450 452
imp 84 453
all 454
* 59 0
* 1 0
* 5 457
= 456 458
ind 84
* 69 0
= 461 1
= 0 1
* 5 0
* 17 0
= 465 70
= 1 464
mul0 1
law 468
refl 457
law 470
subst 467 457 0 469 471
refl 464
law 473
subst 466 0 457 472 474
= 1 465
mul0 5
law 477
subst 476 464 0 478 474
subst 463 464 458 475 479
mul0 59
law 481
subst 462 0 458 480 482
mp 459 460 483
* 94 17
* 485 6
= 486 1
+ 82 69
* 485 5
+ 489 485
= 490 1
+ 83 69
* 94 69
+ 493 485
= 494 1
+ 59 5
* 17 496
+ 69 17
* 94 498
* 94 1
= 499 500
* 17 6
= 1 502
mulS 5 1
law 504
refl 451
law 506
subst 503 451 496 505 507
refl 497
law 509
subst 501 496 451 508 510
= 1 499
+ 69 1
* 94 513
+ 493 500
= 514 515
* 311 8
* 311 5
* 311 1
+ 518 519
= 517 520
all 521
spec 74 17 125
spec 522 59 523
spec 516 5 524
subst 512 497 492 525 510
subst 495 497 452 511 526
+ 1 485
= 490 528
refl 488
law 530
subst 529 82 83 125 531
subst 491 492 452 527 532
mulS 69 1
law 534
subst 487 488 452 533 535
intro 536
gen 537
mp 455 484 538
gen 539
gen 540
mp 87 449 541
intro 542
+ 94 17
* 544 5
= 545 1
* 1 18
* 5 544
= 548 1
* 1 17
+ 550 64
* 5 94
* 5 17
+ 552 553
= 554 1
+ 70 64
* 94 5
+ 557 553
+ 557 1
= 558 559
spec 66 1 125
spec 65 5 561
refl 556
law 563
subst 560 64 59 562 564
+ 1 553
= 554 566
spec 65 17 561
refl 551
law 569
subst 567 550 70 568 570
subst 555 556 77 565 571
* 5 95
+ 552 59
= 573 574
spec 74 1 125
spec 73 17 576
spec 575 5 577
subst 549 551 77 572 578
* 544 1
* 1 544
= 580 581
spec 66 18 125
spec 582 1 583
subst 546 547 77 579 584
gen 585
gen 586
gen 587
mp 81 543 588
intro 589
* 17 179
* 17 175
+ 69 592
= 591 593
imp 72 594
all 595
* 5 183
+ 59 464
= 597 598
ind 72
* 17 180
= 601 1
= 69 1
+ 59 0
+ 69 0
= 605 513
refl 604
law 607
subst 606 0 464 479 608
= 1 605
add0 59
law 611
subst 610 604 59 612 608
subst 603 604 598 609 613
= 601 70
refl 597
law 616
subst 615 183 1 282 617
subst 602 59 598 614 618
mp 599 600 619
* 94 196
= 621 1
* 17 9
s 18
* 94 624
= 625 1
+ 68 17
* 94 18
+ 628 94
= 629 1
+ 71 17
+ 485 557
+ 632 94
= 633 1
+ 70 17
+ 69 635
+ 557 94
+ 485 637
+ 485 1
= 638 639
* 94 6
= 1 641
mulS 17 1
law 643
refl 592
law 645
subst 642 592 635 644 646
refl 636
law 648
subst 640 635 592 647 649
+ 632 1
+ 485 559
= 651 652
* 311 94
+ 654 5
+ 655 1
+ 654 8
= 656 657
all 658
spec 23 69 125
spec 659 70 660
spec 653 17 661
subst 634 636 593 650 662
+ 1 94
= 629 664
refl 627
law 666
subst 665 68 71 125 667
subst 630 631 593 663 668
mulS 17 8
law 670
subst 626 627 593 669 671
= 621 500
addS 5 1
law 674
refl 591
law 676
subst 673 179 9 675 677
subst 622 623 593 672 678
intro 679
gen 680
mp 596 620 681
gen 682
gen 683
mp 75 590 684
intro 685
* 175 5
= 451 687
imp 65 688
all 689
= 457 48
ind 65
= 464 1
* 0 5
= 1 694
spec 49 1 125
refl 48
law 697
subst 695 48 0 696 698
subst 693 0 48 699 469
mp 691 692 700
= 502 1
= 498 1
+ 64 5
* 6 17
= 1 705
spec 62 1 125
spec 61 5 707
refl 687
law 709
subst 706 687 704 708 710
= 498 42
refl 496
law 713
subst 712 59 64 125 714
subst 703 704 687 711 715
subst 702 496 687 716 505
intro 717
gen 718
mp 690 701 719
gen 720
mp 67 686 721
intro 722
* 6 175
+ 451 175
= 724 725
imp 61 726
all 727
* 175 0
+ 457 0
= 729 730
ind 61
* 6 0
= 733 1
+ 464 0
= 1 735
add0 457
law 737
refl 730
law 739
subst 736 730 457 738 740
subst 463 457 730 741 472
mul0 175
law 743
subst 734 0 730 742 744
mp 731 732 745
* 187 6
= 747 1
+ 58 6
* 187 5
+ 750 187
= 751 1
+ 60 6
+ 69 5
+ 754 187
= 755 1
+ 60 5
s 757
+ 754 17
s 759
= 760 1
+ 496 1
s 762
+ 498 5
s 764
= 765 1
+ 496 175
+ 498 6
= 768 182
refl 767
law 770
subst 769 496 451 508 771
= 1 768
addS 496 1
law 774
subst 773 767 763 775 771
subst 766 767 725 772 776
= 760 175
+ 754 1
+ 513 5
= 779 780
+ 485 5
+ 782 1
+ 639 5
= 783 784
all 785
spec 29 59 125
spec 786 1 787
spec 781 5 788
refl 758
law 790
subst 778 757 762 789 791
subst 761 763 725 777 792
addS 60 5
law 794
subst 756 758 725 793 795
= 751 188
refl 749
law 798
subst 797 58 60 125 799
subst 752 753 725 796 800
mulS 6 1
law 802
subst 748 749 725 801 803
intro 804
gen 805
mp 728 746 806
gen 807
mp 63 723 808
intro 809
* 51 175
= 811 175
imp 56 812
all 813
* 51 0
= 815 0
ind 56
mul0 51
law 818
mp 816 817 819
* 51 6
= 821 1
+ 55 51
* 51 5
+ 824 51
= 825 1
+ 55 0
s 827
+ 824 0
s 829
= 830 1
s 55
s 824
= 833 175
refl 832
law 835
subst 834 55 1 125 836
= 830 175
add0 55
law 839
refl 828
law 841
subst 838 827 55 840 842
subst 831 832 175 837 843
addS 55 0
law 845
subst 826 828 175 844 846
mulS 51 1
law 848
subst 822 823 175 847 849
intro 850
gen 851
mp 814 820 852
mp 57 810 853
intro 854
* 5 51
= 856 1
+ 457 1
+ 464 5
= 859 1
= 859 13
refl 858
law 862
subst 861 457 0 469 863
subst 860 2 1 444 864
mulS 1 0
law 866
subst 857 858 1 865 867
gen 868
mp 54 855 869
intro 870
* 0 175
= 872 0
imp 49 873
all 874
* 0 0
= 876 0
ind 49
mul0 0
law 879
mp 877 878 880
* 0 6
= 882 1
+ 48 0
+ 694 0
= 885 1
add0 48
law 887
subst 886 48 0 125 888
mulS 0 1
law 890
subst 883 884 0 889 891
intro 892
gen 893
mp 875 881 894
mp 50 871 895
intro 896
= 95 25
= 94 17
imp 898 899
= 312 8
= 311 5
imp 901 902
all 903
spec 40 17 125
spec 904 5 905
spec 900 1 906
= 375 1
+ 5 94
= 909 1
spec 14 5 275
subst 910 13 8 911 125
= 95 664
spec 15 17 125
spec 913 1 914
subst 908 42 8 912 915
mp 36 907 916
intro 917
gen 918
gen 919
gen 920
mp 47 897 921
intro 922
+ 17 175
= 924 179
imp 925 37
imp 38 926
all 927
= 180 183
= 5 1
imp 929 930
ind 38
= 17 1
= 200 1
subst 934 183 1 282 125
subst 933 180 1 935 206
intro 936
mp 931 932 937
s 25
= 939 9
inj 25 8
law 941
s 375
= 943 1
+ 94 6
= 945 1
subst 946 179 9 675 125
= 1 945
addS 17 1
law 949
refl 924
law 951
subst 948 924 939 950 952
subst 944 924 9 947 953
mp 940 942 954
mp 36 125 955
intro 956
intro 957
gen 958
mp 928 938 959
gen 960
gen 961
mp 41 923 962
intro 963
+ 94 18
= 965 1
+ 544 5
= 967 1
+ 392 1
+ 17 94
+ 970 1
+ 17 95
= 971 972
spec 378 17 379
spec 973 1 974
= 967 13
spec 913 5 914
refl 19
law 978
subst 976 18 392 977 979
subst 968 969 31 975 980
= 1 967
+ 544 1
+ 94 25
= 983 984
= 349 323
all 986
spec 23 17 125
spec 987 5 988
spec 985 1 989
subst 982 19 20 990 979
subst 966 19 31 981 991
gen 992
gen 993
gen 994
mp 35 964 995
intro 996
+ 17 13
+ 375 17
= 1 999
spec 987 1 988
spec 377 5 1001
refl 26
law 1003
subst 1000 26 998 1002 1004
= 965 95
refl 20
law 1007
subst 1006 8 13 221 1008
subst 966 998 26 1005 1009
subst 968 20 26 1010 990
gen 1011
gen 1012
gen 1013
mp 30 997 1014
intro 1015
+ 18 175
+ 17 179
= 1017 1018
imp 21 1019
all 1020
+ 8 0
+ 5 183
= 1022 1023
ind 21
+ 18 0
= 1026 1
= 18 25
= 1 180
refl 183
law 1030
subst 1029 183 1 282 1031
refl 8
law 1033
subst 1028 1 183 1032 1034
add0 8
law 1036
subst 1027 8 1023 1035 1037
mp 1024 1025 1038
+ 544 6
= 1040 1
s 19
s 967
= 1043 1
s 20
s 965
= 1046 1
+ 17 9
+ 94 624
= 1049 95
= 1 196
subst 1051 179 9 675 294
refl 1048
law 1053
subst 1050 9 179 1052 1054
= 1 1049
addS 17 8
law 1057
subst 1056 1048 1045 1058 1054
subst 1047 1048 1018 1055 1059
= 1043 175
refl 1042
law 1062
subst 1061 19 20 125 1063
subst 1044 1045 1018 1060 1064
addS 18 1
law 1066
subst 1041 1042 1018 1065 1067
intro 1068
gen 1069
mp 1021 1039 1070
gen 1071
gen 1072
mp 24 1016 1073
intro 1074
+ 175 5
= 179 1076
imp 14 1077
all 1078
= 183 2
ind 14
= 180 1
+ 0 5
= 1 1083
refl 2
law 1085
subst 1084 2 1 444 1086
subst 1082 1 2 1087 282
mp 1080 1081 1088
= 624 1
s 13
+ 6 17
= 1 1092
spec 11 1 125
spec 10 5 1094
refl 1076
law 1096
subst 1093 1076 1091 1095 1097
= 624 175
refl 9
law 1100
subst 1099 8 13 125 1101
subst 1090 1091 1076 1098 1102
subst 197 9 1076 1103 675
intro 1104
gen 1105
mp 1079 1089 1106
gen 1107
mp 16 1075 1108
intro 1109
+ 6 175
s 179
= 1111 1112
imp 10 1113
all 1114
+ 175 0
= 1116 279
ind 10
+ 6 0
= 1119 1
= 6 175
refl 175
law 1122
subst 1121 1 183 1032 1123
add0 175
law 1125
subst 1120 175 279 1124 1126
mp 1117 1118 1127
+ 187 6
= 1129 1
s 7
s 198
= 1132 1
s 9
s 624
= 1135 175
refl 1134
law 1137
subst 1136 9 179 1052 1138
= 1132 175
refl 1131
law 1141
subst 1140 7 9 125 1142
subst 1133 1134 1112 1139 1143
addS 6 1
law 1145
subst 1130 1131 1112 1144 1146
intro 1147
gen 1148
mp 1115 1128 1149
gen 1150
mp 12 1110 1151
intro 1152
+ 0 175
= 1154 175
imp 3 1155
all 1156
+ 0 0
= 1158 0
ind 3
add0 0
law 1161
mp 1159 1160 1162
+ 0 6
= 1164 1
s 2
s 1083
= 1167 175
refl 1166
law 1169
subst 1168 2 1 125 1170
addS 0 1
law 1172
subst 1165 1166 175 1171 1173
intro 1174
gen 1175
mp 1157 1163 1176
mp 4 1153 1177"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = 0) → False)) → False) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 * n1) = 0) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = 0)))) → False)) → False) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = 0)) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = 0)) → (((n0 = (Nat.succ 0)) → False) → (n0 = 0))))) → False) :=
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
