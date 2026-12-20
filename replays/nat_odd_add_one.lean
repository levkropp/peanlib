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
+ 0 2
s 2
v n0
* 4 5
+ 6 2
= 3 7
bot
imp 8 9
all 10
imp 11 9
= 0 7
imp 13 9
all 14
imp 15 9
imp 16 9
imp 12 17
imp 17 12
imp 19 9
imp 18 20
imp 21 9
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
= 51 383
imp 869 83
all 870
imp 871 83
imp 872 83
+ 111 843
+ 17 365
= 874 875
imp 876 83
all 877
imp 878 83
imp 879 83
all 880
imp 881 83
= 17 383
imp 883 83
all 884
imp 885 83
imp 886 387
imp 387 886
imp 888 83
imp 887 889
imp 890 83
imp 882 891
imp 891 882
imp 893 83
imp 892 894
imp 895 83
all 896
all 897
+ 132 562
+ 596 565
= 899 900
imp 901 83
all 902
imp 903 83
imp 904 83
all 905
imp 906 83
imp 907 582
all 908
all 909
all 910
all 911
imp 582 907
all 913
all 914
all 915
all 916
= 18 383
imp 918 83
all 919
imp 920 83
imp 921 891
imp 891 921
imp 923 83
imp 922 924
imp 925 83
all 926
all 927
+ 5 51
= 929 383
imp 930 83
all 931
imp 932 83
imp 933 834
imp 834 933
imp 935 83
imp 934 936
imp 937 83
all 938
imp 862 83
imp 940 387
imp 387 940
imp 942 83
imp 941 943
imp 944 83
all 945
= 929 858
imp 947 83
all 948
imp 949 83
imp 940 950
imp 950 940
hyp
spec 867 1 953
mp 864 953 953
intro 955
intro 956
mp 866 954 957
intro 958
dne 959
mp 862 960 953
imp 933 83
imp 962 950
imp 950 962
imp 964 83
imp 963 965
+ 1 51
spec 867 967 953
mp 964 953 953
intro 969
intro 970
mp 966 968 971
intro 972
dne 973
mp 950 974 953
spec 938 1 953
mp 935 953 953
intro 977
intro 978
mp 937 976 979
intro 980
dne 981
mp 834 982 953
mp 933 975 983
intro 984
dne 985
mp 387 961 986
intro 987
intro 988
mp 952 953 989
mp 963 953 953
intro 991
intro 992
mp 966 968 993
intro 994
dne 995
mp 934 953 953
intro 997
intro 998
mp 937 976 999
intro 1000
dne 1001
mp 933 1002 953
spec 945 1 953
mp 941 953 953
intro 1005
intro 1006
mp 944 1004 1007
intro 1008
dne 1009
mp 940 1010 953
mp 387 1003 1011
intro 1012
mp 962 996 1013
intro 1014
mp 951 990 1015
intro 1016
gen 1017
intro 1018
mp 863 953 953
intro 1020
intro 1021
mp 866 954 1022
intro 1023
dne 1024
mp 834 1025 953
mp 862 953 1026
intro 1027
dne 1028
intro 1029
mp 941 953 1030
mp 387 961 953
intro 1032
intro 1033
mp 942 1031 1034
intro 1035
gen 1036
mp 946 1019 1037
intro 1038
imp 387 872
imp 872 387
imp 1041 83
imp 1040 1042
imp 1043 83
imp 933 1044
imp 1044 933
imp 1046 83
imp 1045 1047
spec 927 1 953
spec 926 51 1049
mp 1045 953 953
intro 1051
intro 1052
mp 1048 1050 1053
intro 1054
dne 1055
mp 933 1056 953
mp 1040 953 953
intro 1058
intro 1059
mp 1043 1057 1060
intro 1061
dne 1062
mp 387 1063 953
mp 872 953 1064
intro 1065
intro 1066
mp 934 953 1067
mp 1046 953 953
intro 1069
intro 1070
mp 1048 1050 1071
intro 1072
dne 1073
mp 387 953 953
intro 1075
dne 1076
intro 1077
mp 1040 953 1078
mp 872 953 953
intro 1080
dne 1081
intro 1082
mp 1041 1079 1083
intro 1084
mp 1044 1074 1085
intro 1086
mp 935 1068 1087
intro 1088
gen 1089
mp 939 1039 1090
intro 1091
+ 126 843
= 1093 875
imp 1094 83
all 1095
imp 1096 83
imp 1097 83
all 1098
imp 1099 83
= 111 383
imp 1101 83
all 1102
imp 1103 83
imp 1104 387
imp 387 1104
imp 1106 83
imp 1105 1107
imp 1108 83
imp 1100 1109
imp 1109 1100
imp 1111 83
imp 1110 1112
imp 1113 83
spec 897 5 953
spec 1114 1 1115
mp 892 953 953
intro 1117
intro 1118
mp 895 1116 1119
intro 1120
dne 1121
+ 596 843
+ 17 17
+ 1124 365
= 1123 1125
imp 1126 83
all 1127
imp 1128 83
imp 1129 83
all 1130
imp 1131 83
+ 132 843
+ 596 365
= 1133 1134
imp 1135 83
all 1136
imp 1137 83
imp 1138 83
all 1139
imp 1140 83
+ 111 365
= 1093 1142
imp 1143 83
all 1144
imp 1145 83
imp 1146 83
all 1147
imp 1148 83
imp 1141 1149
+ 471 17
+ 1151 843
= 1152 1134
imp 1153 83
all 1154
imp 1155 83
imp 1156 83
all 1157
imp 1158 83
+ 471 843
= 1160 1142
imp 1161 83
all 1162
imp 1163 83
imp 1164 83
all 1165
imp 1166 83
imp 1159 1167
all 1168
all 1150
all 1170
spec 911 353 953
spec 1171 5 1172
spec 1169 1 1173
spec 1150 1 1174
+ 0 843
= 1176 1125
imp 1177 83
all 1178
imp 1179 83
imp 1180 83
all 1181
imp 1182 83
+ 0 365
= 1123 1184
imp 1185 83
all 1186
imp 1187 83
imp 1188 83
all 1189
imp 1190 83
+ 126 111
+ 1192 843
= 1193 1184
imp 1194 83
all 1195
imp 1196 83
imp 1197 83
all 1198
imp 1199 83
= 1176 875
imp 1201 83
all 1202
imp 1203 83
imp 1204 83
all 1205
imp 1206 83
= 1193 875
imp 1208 83
all 1209
imp 1210 83
imp 1211 83
all 1212
imp 1213 83
imp 1207 1214
imp 1200 1215
+ 471 126
+ 1217 843
= 1218 1142
imp 1219 83
all 1220
imp 1221 83
imp 1222 83
all 1223
imp 1224 83
= 1218 875
imp 1226 83
all 1227
imp 1228 83
imp 1229 83
all 1230
imp 1231 83
imp 882 1232
imp 1225 1233
all 1234
imp 882 1100
imp 1149 1236
all 1237
all 1238
spec 663 353 953
spec 1239 8 1240
spec 1235 0 1241
spec 1216 383 1242
= 365 18
imp 1244 83
all 1245
imp 1246 83
+ 17 843
= 1248 1184
imp 1249 83
all 1250
imp 1251 83
imp 1252 83
all 1253
imp 1254 83
imp 391 1255
spec 594 353 953
spec 1256 8 1257
imp 921 1247
imp 1247 921
imp 1260 83
imp 1259 1261
spec 396 8 953
mp 1259 953 953
intro 1264
intro 1265
mp 1262 1263 1266
intro 1267
dne 1268
mp 921 1269 953
mp 1247 1258 1270
mp 1191 1243 1271
+ 1124 843
= 1273 1184
imp 1274 83
all 1275
imp 1276 83
imp 1277 83
all 1278
imp 1279 83
+ 111 111
+ 1281 843
= 1282 875
imp 1283 83
all 1284
imp 1285 83
imp 1286 83
all 1287
imp 1288 83
+ 1281 365
= 1248 1290
imp 1291 83
all 1292
imp 1293 83
imp 1294 83
all 1295
imp 1296 83
imp 1289 1297
= 1248 1142
imp 1299 83
all 1300
imp 1301 83
imp 1302 83
all 1303
imp 1304 83
imp 882 1305
all 1306
spec 464 353 953
spec 1307 383 1308
spec 1298 0 1309
+ 5 5
= 365 1311
imp 1312 83
all 1313
imp 1314 83
spec 1256 383 1257
= 1311 383
imp 1317 83
all 1318
imp 1319 83
imp 1320 1315
imp 1315 1320
imp 1322 83
imp 1321 1323
spec 396 383 953
mp 1321 953 953
intro 1326
intro 1327
mp 1324 1325 1328
intro 1329
dne 1330
= 383 383
spec 1318 1 953
refl 383
law 1334
mp 1332 1333 1335
intro 1336
mp 1320 1331 1337
mp 1315 1316 1338
mp 1280 1310 1339
mp 1183 1272 1340
mp 1132 1175 1341
mp 882 1122 1342
intro 1343
mp 922 953 1344
mp 1260 953 953
intro 1346
intro 1347
mp 1262 1263 1348
intro 1349
dne 1350
imp 1255 391
spec 440 353 953
spec 1352 8 1353
= 1193 1290
imp 1355 83
all 1356
imp 1357 83
imp 1358 83
all 1359
imp 1360 83
imp 1289 1214
imp 1361 1362
spec 1235 383 1241
spec 1363 0 1364
imp 1149 1141
imp 1167 1159
all 1367
all 1366
all 1369
spec 916 353 953
spec 1370 5 1371
spec 1368 1 1372
spec 1366 1 1373
mp 893 953 953
intro 1375
intro 1376
mp 895 1116 1377
intro 1378
dne 1379
mp 891 1380 953
mp 882 1374 1381
mp 1132 1365 1382
mp 1280 1383 1339
mp 1191 1354 1384
mp 1247 1351 1385
intro 1386
mp 923 1345 1387
intro 1388
gen 1389
gen 1390
mp 928 1092 1391
intro 1392
+ 471 111
+ 1394 729
+ 1192 731
= 1395 1396
imp 1397 83
all 1398
imp 1399 83
imp 1400 83
all 1401
imp 1402 83
+ 728 126
v n7
* 1405 5
+ 1404 1406
* 1405 1
+ 1217 1408
= 1407 1409
imp 1410 83
all 1411
imp 1412 83
imp 1413 83
all 1414
imp 1415 83
* 728 17
+ 1394 1417
= 1418 1396
imp 1419 83
all 1420
imp 1421 83
spec 1414 5 953
spec 1420 1 953
= 1418 1
+ 574 17
+ 471 1417
+ 1427 111
= 1428 1
+ 575 17
+ 126 729
+ 1431 111
= 1432 1
* 1 471
+ 1434 564
+ 1192 729
= 1 1436
= 1436 1
+ 564 1434
+ 111 126
* 5 728
+ 1440 1441
= 1442 1
+ 1434 111
+ 17 1444
+ 1441 1
+ 111 1446
+ 1441 112
= 1447 1448
+ 126 8
+ 5 127
= 1450 1451
all 1452
spec 34 17 953
spec 1453 1434 1454
spec 1449 111 1455
+ 111 1434
+ 17 1457
+ 126 1441
+ 111 1459
= 1460 112
+ 1 126
= 127 1462
spec 15 111 953
spec 1463 1434 1464
refl 1458
law 1466
subst 1461 1457 1444 1465 1467
+ 1440 1
+ 111 127
= 1469 1470
+ 126 5
+ 1472 1
= 1473 1450
all 1474
spec 23 17 953
spec 1475 111 1476
spec 1471 1434 1477
subst 1443 1458 1445 1468 1478
subst 1443 1445 1435 1456 1479
+ 1440 729
= 1481 1469
* 1 728
= 731 1483
spec 66 471 953
spec 1484 1 1485
refl 566
law 1487
subst 1482 565 1434 1486 1488
+ 1 729
= 1436 1490
spec 1463 17 1464
refl 900
law 1493
subst 1491 596 564 1492 1494
subst 1438 566 1439 1489 1495
subst 1438 1439 1435 1480 1496
subst 1437 900 1435 1497 1494
+ 1444 17
+ 1441 126
+ 1500 111
= 1501 1
+ 1434 596
+ 1441 1192
= 1504 1446
refl 1503
law 1506
subst 1505 596 564 1492 1507
+ 1500 1
+ 1441 127
= 1509 1510
* 17 1405
+ 1512 5
+ 1513 1
+ 1512 8
= 1514 1515
all 1516
spec 23 1434 953
spec 1517 111 1518
spec 1511 17 1519
subst 1502 1503 1435 1508 1520
+ 1 111
= 1432 1522
= 1431 1
= 1431 127
refl 575
law 1526
subst 1525 565 1434 1486 1527
subst 1524 1457 1444 1465 1528
refl 1430
law 1530
subst 1523 575 1444 1529 1531
subst 1433 1499 1435 1521 1532
subst 1433 1435 900 1498 1533
= 1428 1522
refl 1426
law 1536
subst 1535 574 575 953 1537
subst 1429 1430 900 1534 1538
* 5 471
+ 1540 561
= 1 1428
+ 1540 126
+ 1543 17
* 17 728
+ 1545 471
+ 1546 111
= 1547 1
+ 1540 132
+ 1545 1394
+ 1545 1
= 1550 1551
+ 471 1
+ 1 471
= 1553 1554
spec 15 126 953
spec 1555 17 1556
refl 1549
law 1558
subst 1552 132 561 1557 1559
+ 1546 1
+ 1545 1553
= 1561 1562
* 111 1405
+ 1564 5
+ 1565 1
+ 1564 8
= 1566 1567
all 1568
spec 23 1540 953
spec 1569 126 1570
spec 1563 17 1571
subst 1548 1549 1541 1560 1572
= 1427 1
+ 126 1540
spec 1555 1540 1556
= 1427 1553
spec 1484 5 1485
refl 574
law 1579
subst 1577 562 1540 1578 1580
subst 1574 1575 1543 1576 1581
subst 1535 574 1543 1582 1537
subst 1429 1544 1541 1573 1583
subst 1542 1426 1541 1584 1537
+ 561 1540
+ 111 471
+ 1587 1545
= 1588 1
+ 17 1543
+ 111 1551
+ 1545 112
= 1591 1592
spec 1453 1540 1454
spec 1593 126 1594
+ 17 1575
+ 471 1545
+ 111 1597
= 1598 112
refl 1596
law 1600
subst 1599 1575 1543 1576 1601
+ 1587 1
+ 111 1553
= 1603 1604
spec 1475 126 1476
spec 1605 1540 1606
subst 1589 1596 1590 1602 1607
subst 1589 1590 1541 1595 1608
+ 1587 1417
= 1610 1603
refl 563
law 1612
subst 1611 562 1540 1578 1613
+ 1 1417
= 1418 1615
refl 899
law 1617
subst 1616 132 561 1557 1618
subst 1425 563 1586 1614 1619
subst 1425 1586 1541 1609 1620
subst 1425 1541 1426 1585 1621
subst 1425 1426 900 1539 1622
mp 901 1424 1623
intro 1624
mp 1422 1423 1625
intro 1626
mp 1416 953 1627
intro 1628
gen 1629
mp 578 953 1630
intro 1631
dne 1632
mp 1403 953 1633
intro 1634
gen 1635
mp 581 953 1636
intro 1637
dne 1638
intro 1639
gen 1640
gen 1641
gen 1642
gen 1643
mp 917 1393 1644
intro 1645
+ 728 1406
+ 471 1408
= 1647 1648
imp 1649 83
all 1650
imp 1651 83
imp 1652 83
all 1653
imp 1654 83
= 1427 732
imp 1656 83
all 1657
imp 1658 83
spec 1653 5 953
spec 1657 1 953
+ 17 574
+ 17 575
= 1662 1663
+ 1 1427
+ 1 1431
= 1665 1666
= 1427 1431
imp 1667 1668
* 1405 111
+ 728 1670
+ 1 1671
= 1672 13
= 1671 5
imp 1673 1674
all 1675
spec 46 574 953
spec 1676 575 1677
spec 1669 17 1678
+ 111 1427
= 1680 1
+ 111 1431
= 1 1682
= 1682 1
= 1682 112
refl 1663
law 1686
subst 1685 575 1444 1529 1687
subst 1684 1445 1435 1456 1688
subst 1683 1663 1435 1689 1687
subst 1438 1435 1663 1690 1497
subst 1425 900 1663 1691 953
= 1 1418
subst 1693 899 1541 1621 1618
= 1680 112
refl 1662
law 1696
subst 1695 574 1543 1582 1697
subst 1681 1590 1541 1595 1698
subst 1681 1541 899 1694 1699
subst 1681 899 1663 1692 1700
mp 1664 1679 1701
mp 576 1661 1702
intro 1703
mp 1659 1660 1704
intro 1705
mp 1655 953 1706
intro 1707
gen 1708
mp 903 953 1709
intro 1710
dne 1711
mp 739 953 1712
intro 1713
gen 1714
mp 906 953 1715
intro 1716
dne 1717
intro 1718
gen 1719
gen 1720
gen 1721
gen 1722
mp 912 1646 1723
intro 1724
spec 396 1 953
mp 393 953 953
intro 1727
intro 1728
mp 395 1726 1729
intro 1730
dne 1731
spec 1352 1 1353
= 874 1184
imp 1734 83
all 1735
imp 1736 83
imp 1737 83
all 1738
imp 1739 83
+ 126 365
= 874 1741
imp 1742 83
all 1743
imp 1744 83
imp 1745 83
all 1746
imp 1747 83
imp 1100 882
imp 1748 1749
spec 1239 1 1240
spec 1238 5 1751
spec 1750 0 1752
= 1248 1741
imp 1754 83
all 1755
imp 1756 83
imp 1757 83
all 1758
imp 1759 83
imp 1100 1760
spec 1307 5 1308
spec 1761 1 1762
mp 882 1763 953
mp 1305 1753 1764
= 365 17
imp 1766 83
all 1767
imp 1768 83
spec 1256 5 1257
imp 886 1769
imp 1769 886
imp 1772 83
imp 1771 1773
spec 396 5 953
mp 1771 953 953
intro 1776
intro 1777
mp 1774 1775 1778
intro 1779
dne 1780
mp 886 1781 953
mp 1769 1770 1782
mp 1740 1765 1783
mp 1255 1733 1784
mp 391 1732 1785
intro 1786
mp 887 953 1787
mp 1772 953 953
intro 1789
intro 1790
mp 1774 1775 1791
intro 1792
dne 1793
spec 1352 5 1353
= 1160 875
imp 1796 83
all 1797
imp 1798 83
imp 1799 83
all 1800
imp 1801 83
imp 882 1802
imp 1167 1803
all 1804
spec 1239 5 1240
spec 1805 1 1806
spec 1237 0 1807
spec 1307 1 1308
spec 1306 5 1809
mp 1305 1810 1764
mp 882 1808 1811
spec 1256 1 1257
mp 392 953 953
intro 1814
intro 1815
mp 395 1726 1816
intro 1817
dne 1818
mp 387 1819 953
mp 391 1813 1820
mp 1255 1812 1821
mp 1740 1795 1822
mp 1769 1794 1823
intro 1824
mp 888 1788 1825
intro 1826
intro 1827
mp 892 953 1828
imp 886 83
+ 51 843
= 1831 875
imp 1832 83
all 1833
imp 1834 83
imp 1835 83
all 1836
imp 1837 83
+ 51 365
= 874 1839
imp 1840 83
all 1841
imp 1842 83
imp 1843 83
all 1844
imp 1845 83
= 1093 1839
imp 1847 83
all 1848
imp 1849 83
imp 1850 83
all 1851
imp 1852 83
imp 1838 1100
imp 1853 1854
spec 1805 51 1806
spec 1855 1 1856
imp 354 327
= 366 111
imp 1859 83
all 1860
imp 1861 83
imp 1862 83
imp 364 1863
imp 1864 83
imp 360 1865
imp 1866 83
imp 1858 1867
imp 1868 83
imp 1869 83
all 1870
imp 818 83
all 1872
imp 1873 83
spec 348 5 953
spec 1874 353 1875
imp 354 307
= 366 126
imp 1878 83
all 1879
imp 1880 83
imp 1881 83
imp 364 1882
imp 1883 83
imp 360 1884
imp 1885 83
imp 1877 1886
imp 1887 83
imp 1888 378
imp 1104 83
all 1889
imp 1890 1891
imp 1891 1890
imp 1893 83
imp 1892 1894
spec 841 17 953
mp 1892 953 953
intro 1897
intro 1898
mp 1895 1896 1899
intro 1900
dne 1901
mp 1890 1902 953
spec 1889 1 1903
mp 1869 1904 953
spec 1306 17 1809
+ 471 365
= 1248 1907
imp 1908 83
all 1909
imp 1910 83
imp 1911 83
all 1912
imp 1913 83
imp 1888 1914
= 1 126
imp 265 1916
= 333 471
imp 1918 83
all 1919
imp 1920 83
imp 1921 83
imp 332 1922
imp 1923 83
imp 297 1924
imp 1925 83
imp 1917 1926
imp 1927 83
+ 728 309
= 426 1929
imp 1930 83
all 1931
imp 1932 83
imp 1933 83
all 1934
imp 1935 83
imp 1928 1936
all 1937
spec 548 17 953
spec 1938 353 1939
spec 1915 1 1940
mp 1869 1941 953
mp 1760 1906 1942
subst 1802 1 51 1905 1943
mp 1853 953 1944
intro 1945
gen 1946
mp 1871 1876 1947
intro 1948
dne 1949
mp 1846 1857 1950
= 1248 1839
imp 1952 83
all 1953
imp 1954 83
imp 1955 83
all 1956
imp 1957 83
spec 1306 51 1809
imp 377 83
all 1960
spec 348 1 953
spec 347 353 1962
imp 1869 378
all 1964
imp 1830 1965
imp 1965 1830
imp 1967 83
imp 1966 1968
spec 841 5 953
mp 1966 953 953
intro 1971
intro 1972
mp 1969 1970 1973
intro 1974
dne 1975
imp 1104 886
imp 886 1104
imp 1978 83
imp 1977 1979
mp 1978 953 953
intro 1981
intro 1982
mp 1980 953 1983
intro 1984
dne 1985
mp 886 1986 953
mp 1104 953 1987
intro 1988
mp 1830 1976 1989
spec 1964 1 1990
mp 377 1991 953
imp 1869 1760
+ 471 309
= 426 1994
imp 1995 83
all 1996
imp 1997 83
imp 1998 83
all 1999
imp 2000 83
imp 818 2001
all 2002
spec 548 5 953
spec 2003 353 2004
spec 1993 1 2005
mp 377 2006 953
mp 1305 1810 2007
subst 1100 1 51 1992 2008
mp 1846 953 2009
intro 2010
gen 2011
mp 1961 1963 2012
intro 2013
dne 2014
mp 1958 1959 2015
mp 1838 1951 2016
mp 882 953 2017
intro 2018
= 1093 1184
imp 2020 83
all 2021
imp 2022 83
imp 2023 83
all 2024
imp 2025 83
imp 1207 1100
imp 2026 2027
spec 1805 0 1806
spec 2028 1 2029
mp 1740 2030 1783
spec 1306 0 1809
mp 887 953 953
intro 2033
intro 2034
mp 890 953 2035
intro 2036
dne 2037
mp 886 2038 953
mp 387 1819 2039
mp 391 1813 2040
mp 1255 2032 2041
mp 1207 2031 2042
mp 882 953 2043
intro 2044
mp 1830 2019 2045
intro 2046
dne 2047
intro 2048
mp 893 1829 2049
intro 2050
gen 2051
gen 2052
mp 898 1725 2053
intro 2054
imp 354 378
= 366 51
imp 2057 83
all 2058
imp 2059 83
imp 2060 83
imp 364 2061
imp 2062 83
imp 360 2063
imp 2064 83
imp 2056 2065
imp 2066 83
imp 2067 378
all 2068
imp 873 2069
imp 2069 873
imp 2071 83
imp 2070 2072
spec 841 51 953
mp 2071 953 953
intro 2075
intro 2076
mp 2073 2074 2077
intro 2078
dne 2079
+ 353 1
= 2081 353
imp 2082 83
all 2083
imp 2084 83
= 1831 1839
imp 2086 83
all 2087
imp 2088 83
imp 2089 83
all 2090
imp 2091 83
+ 51 69
+ 51 70
= 2093 2094
imp 2095 83
all 2096
imp 2097 83
imp 2098 83
all 2099
imp 2100 83
= 2081 5
imp 2102 83
all 2103
imp 2104 83
imp 265 378
= 333 51
imp 2107 83
all 2108
imp 2109 83
imp 2110 83
imp 332 2111
imp 2112 83
imp 297 2113
imp 2114 83
imp 2106 2115
imp 2116 83
imp 2117 378
all 2118
imp 2105 2119
imp 2101 2120
= 2093 799
imp 2122 83
all 2123
imp 2124 83
imp 2125 83
all 2126
imp 2127 83
imp 2117 327
all 2129
imp 185 2130
imp 2128 2131
all 2132
spec 824 51 953
spec 2133 51 2134
spec 2121 353 2135
= 1248 875
imp 2137 83
all 2138
imp 2139 83
imp 2140 83
all 2141
imp 2142 83
spec 673 353 953
spec 2143 51 2144
mp 2092 2136 2145
+ 353 0
= 2147 353
spec 2083 0 953
= 2147 1
+ 51 51
= 1 353
= 1 2151
= 2151 1
+ 51 0
s 2155
= 2156 192
add0 51
law 2158
refl 2156
law 2160
subst 2157 2155 51 2159 2161
addS 51 0
law 2163
subst 2154 2156 353 2162 2164
refl 2151
law 2166
subst 2153 2151 353 2165 2167
refl 353
law 2169
subst 2152 353 2151 2168 2170
+ 2151 0
add0 2151
law 2173
+ 1 0
= 2147 2175
refl 2147
law 2177
subst 2176 353 2151 2168 2178
subst 2150 2172 2151 2174 2179
subst 2150 2151 353 2171 2180
mp 2148 2149 2181
intro 2182
mp 2085 2146 2183
mp 2069 2080 2184
mp 873 2055 2185
intro 2186
imp 354 190
+ 843 1
= 2189 17
imp 2190 83
imp 364 2191
imp 2192 83
imp 2193 83
all 2194
imp 2195 83
imp 360 2196
imp 2197 83
imp 2188 2198
imp 2199 83
imp 2200 83
all 2201
spec 305 1 953
spec 304 353 2203
= 17 858
imp 2205 83
all 2206
imp 2207 83
= 111 858
imp 2209 83
all 2210
imp 2211 83
= 17 844
spec 2210 5 953
* 353 17
+ 2215 51
= 1 2216
= 2216 1
imp 354 265
+ 2215 1
= 2220 111
imp 2221 83
imp 364 2222
imp 2223 83
imp 2224 83
all 2225
imp 2226 83
imp 360 2227
imp 2228 83
imp 2219 2229
imp 2230 83
imp 354 264
* 353 111
+ 2233 1
= 2234 126
imp 2235 83
imp 364 2236
imp 2237 83
imp 2238 83
all 2239
imp 2240 83
imp 360 2241
imp 2242 83
imp 2232 2243
imp 2244 83
imp 1888 2221
imp 2245 2246
= 2220 471
imp 2248 83
imp 364 2249
imp 2250 83
imp 2251 83
all 2252
imp 2253 83
imp 360 2254
imp 2255 83
imp 2219 2256
imp 2257 83
imp 354 1916
= 366 471
imp 2260 83
all 2261
imp 2262 83
imp 2263 83
imp 364 2264
imp 2265 83
imp 360 2266
imp 2267 83
imp 2259 2268
imp 2269 83
= 2189 126
imp 2270 2271
imp 2258 2272
all 2273
= 276 728
imp 2275 83
imp 274 2276
imp 2277 83
imp 2278 83
all 2279
imp 2280 83
imp 270 2281
imp 2282 83
imp 266 2283
imp 2284 83
= 1 471
imp 264 2286
= 310 728
imp 2288 83
all 2289
imp 2290 83
imp 2291 83
imp 249 2292
imp 2293 83
imp 270 2294
imp 2295 83
imp 2287 2296
imp 2297 83
= 250 471
imp 2298 2299
imp 2285 2300
all 2301
all 2302
spec 536 17 953
spec 2303 353 2304
spec 2274 5 2305
spec 2247 1 2306
mp 2231 2307 953
mp 1869 2308 953
= 2216 2220
refl 1
law 2311
subst 355 1 51 1905 2312
refl 844
law 2314
subst 2310 51 1 2313 2315
subst 2218 2189 17 2309 2316
subst 2217 844 17 2317 2315
mp 2213 2214 2318
intro 2319
mp 2212 953 2320
intro 2321
gen 2322
mp 1871 1876 2323
intro 2324
dne 2325
mp 2208 953 2326
intro 2327
gen 2328
mp 2202 2204 2329
intro 2330
dne 2331
intro 2332
mp 863 953 2333
refl 5
law 2335
subst 327 5 858 953 2336
spec 856 1 953
subst 834 858 5 2337 2338
mp 1830 953 2339
intro 2340
gen 2341
mp 861 953 2342
intro 2343
dne 2344
intro 2345
mp 864 2334 2346
intro 2347
gen 2348
mp 868 2187 2349
intro 2350
spec 850 1 953
imp 855 849
imp 849 855
imp 2354 83
imp 2353 2355
spec 396 858 953
mp 2353 953 953
intro 2358
intro 2359
mp 2356 2357 2360
intro 2361
dne 2362
mp 855 2363 953
mp 849 2352 2364
intro 2365
gen 2366
mp 857 2351 2367
intro 2368
= 365 2216
imp 2370 83
spec 847 5 953
spec 2371 1 2372
mp 845 2373 953
mp 83 953 2374
intro 2375
gen 2376
mp 847 953 2377
intro 2378
dne 2379
intro 2380
gen 2381
mp 851 2369 2382
intro 2383
imp 203 83
s 2216
+ 2386 1
= 2387 2216
imp 2388 83
all 2389
imp 2390 83
spec 180 844 953
+ 2216 1
= 2393 2216
imp 2394 83
all 2395
imp 2396 83
+ 2233 51
s 2398
+ 2399 1
= 2400 2398
imp 2401 83
all 2402
imp 2403 83
+ 2398 1
= 2405 5
imp 2406 83
all 2407
imp 2408 83
= 2400 5
imp 2410 83
all 2411
imp 2412 83
imp 2409 2413
imp 2404 2414
* 353 126
+ 2416 51
s 2417
+ 2418 1
= 2419 17
imp 2420 83
all 2421
imp 2422 83
= 2419 5
imp 2424 83
all 2425
imp 2426 83
imp 107 2427
imp 2423 2428
all 2429
s 844
spec 124 2431 953
spec 2430 844 2432
spec 2415 844 2433
* 353 167
+ 2435 1
= 2436 2216
imp 2437 83
all 2438
imp 2439 83
= 2387 2435
imp 2441 83
all 2442
imp 2443 83
* 353 227
= 2400 2445
imp 2446 83
all 2447
imp 2448 83
+ 2445 1
= 2450 5
imp 2451 83
all 2452
imp 2453 83
imp 2454 2413
imp 2449 2455
* 353 6
spec 2430 2457 2432
spec 2456 844 2458
= 2431 2457
= 2386 1
imp 2461 2413
spec 109 2431 953
spec 2462 2457 2463
+ 51 1311
+ 51 2465
= 1 2435
= 2435 1
+ 51 5
* 2151 2469
+ 51 17
* 2151 2471
= 2472 1
+ 2469 2469
+ 2471 2471
= 2475 1
+ 5 2469
+ 51 2477
+ 17 2471
+ 51 2479
= 2480 215
+ 17 215
+ 51 25
= 2482 2483
+ 111 8
+ 5 112
= 2485 2486
all 2487
spec 34 5 953
spec 2488 51 2489
spec 2484 5 2490
refl 2478
law 2492
subst 2481 2477 2465 2491 2493
+ 2471 1
= 2495 2483
+ 2469 1
+ 51 8
= 2497 2498
all 2499
spec 23 51 953
spec 2500 5 2501
spec 2496 2469 2502
subst 2476 2478 2466 2494 2503
* 51 2469
+ 2505 2505
* 51 2471
+ 2507 2507
= 2508 1
+ 2469 2505
+ 2471 2507
= 2511 2495
= 2507 1
* 51 51
* 51 5
+ 2514 2515
* 51 17
+ 2514 2517
= 2518 1
+ 51 2515
+ 51 2517
= 2521 215
spec 56 5 953
refl 2520
law 2524
subst 2522 2515 5 2523 2525
+ 1 2517
= 2518 2527
spec 56 51 953
refl 2516
law 2530
subst 2528 2514 51 2529 2531
subst 2519 2520 2469 2526 2532
* 51 215
+ 2514 55
= 2534 2535
* 51 8
+ 2515 55
= 2537 2538
all 2539
spec 74 51 953
spec 2540 51 2541
spec 2536 5 2542
subst 2513 2516 2469 2533 2543
refl 2510
law 2545
subst 2512 2505 2469 2544 2546
+ 1 2507
= 2508 2548
refl 2506
law 2550
subst 2549 2505 2469 2544 2551
subst 2509 2510 2474 2547 2552
* 2151 1
+ 55 55
= 2554 2555
* 2469 1
+ 55 59
= 2557 2558
all 2559
spec 80 51 953
spec 2560 51 2561
spec 2556 2469 2562
subst 2473 2506 2474 2553 2563
subst 2473 2474 2466 2504 2564
* 2151 6
* 2151 167
= 2567 2554
= 167 1
= 25 42
spec 15 5 953
spec 2570 51 2571
+ 17 51
= 1 2573
= 2573 1
+ 5 0
s 2576
+ 17 0
s 2578
= 2579 192
add0 5
law 2581
refl 2577
law 2583
subst 2580 2576 5 2582 2584
addS 5 0
law 2586
subst 2575 2577 6 2585 2587
refl 929
law 2589
subst 2574 929 6 2588 2590
subst 2569 929 2469 2572 2591
refl 2566
law 2593
subst 2568 6 2469 2592 2594
* 1 167
= 2435 2596
refl 2457
law 2598
subst 2597 353 2151 2168 2599
subst 2468 2566 2470 2595 2600
subst 2468 2470 2466 2565 2601
subst 2467 2457 2466 2602 2599
+ 2465 51
+ 51 1124
+ 2605 51
= 2606 1
+ 1311 51
+ 51 2608
+ 1124 51
+ 51 2610
= 2611 215
= 2610 1
+ 5 929
+ 17 2573
= 2615 25
refl 2614
law 2617
subst 2616 929 2469 2572 2618
+ 1124 1
+ 17 25
= 2620 2621
= 158 2485
all 2623
spec 23 5 953
spec 2624 5 2625
spec 2622 51 2626
subst 2613 2614 2477 2619 2627
subst 2613 2477 2465 2491 2628
refl 2609
law 2630
subst 2612 2608 2465 2629 2631
+ 2605 1
+ 51 2620
= 2633 2634
spec 2500 1311 2501
spec 2635 51 2636
subst 2607 2609 2466 2632 2637
s 2465
= 1 2606
+ 2465 0
s 2641
+ 2605 0
s 2643
= 2644 192
add0 2465
law 2646
refl 2642
law 2648
subst 2645 2641 2465 2647 2649
addS 2465 0
law 2651
subst 2607 2642 2639 2650 2652
refl 2604
law 2654
subst 2640 2604 2639 2653 2655
= 2386 192
= 2216 967
= 2215 1
* 2151 5
* 2151 17
= 2661 1
+ 2515 2515
+ 2517 2517
= 2664 1
+ 5 2515
+ 17 2517
= 2667 25
refl 2666
law 2669
subst 2668 2515 5 2523 2670
= 2664 2527
refl 2663
law 2673
subst 2672 2515 5 2523 2674
subst 2665 2666 1311 2671 2675
spec 2556 5 2562
subst 2662 2663 1311 2676 2677
* 1 17
= 2215 2679
refl 843
law 2681
subst 2680 353 2151 2168 2682
subst 2659 2660 1311 2678 2683
subst 2658 843 1311 2684 2315
subst 2218 2608 2465 2629 2685
refl 2431
law 2687
subst 2657 844 2465 2686 2688
subst 2461 2639 2604 2656 2689
subst 2461 2604 2466 2638 2690
subst 2461 2466 2457 2603 2691
mp 2460 2464 2692
mp 2444 2459 2693
= 2189 2216
imp 2695 83
all 2696
imp 2697 83
= 2436 843
imp 2699 83
all 2700
imp 2701 83
= 2450 2215
imp 2703 83
all 2704
imp 2705 83
= 2220 5
imp 2707 83
all 2708
imp 2709 83
imp 2710 2454
imp 2706 2711
* 353 469
+ 2713 1
= 2714 17
imp 2715 83
all 2716
imp 2717 83
= 2714 5
imp 2719 83
all 2720
imp 2721 83
imp 107 2722
imp 2718 2723
all 2724
spec 124 2457 953
spec 2725 365 2726
spec 2712 844 2727
= 492 5
imp 2729 83
all 2730
imp 2731 83
= 2450 843
imp 2733 83
all 2734
imp 2735 83
imp 2732 2736
imp 2085 2737
= 2220 843
imp 2739 83
all 2740
imp 2741 83
imp 107 2742
imp 2085 2743
all 2744
= 2081 111
imp 2746 83
all 2747
imp 2748 83
= 2220 147
imp 2750 83
all 2751
imp 2752 83
imp 107 2753
imp 2749 2754
all 2755
all 2756
spec 156 353 953
spec 2757 353 2758
spec 2745 6 2759
spec 2738 1 2760
spec 91 353 953
mp 2085 2761 2762
spec 467 1 953
spec 466 5 2764
mp 2385 2765 953
mp 185 2763 2766
mp 2702 2728 2767
= 843 1
imp 2769 2710
spec 109 365 953
spec 2770 844 2771
mp 845 2772 953
mp 2698 2768 2773
mp 2440 2694 2774
mp 2391 2434 2775
spec 91 844 953
mp 2397 2776 2777
mp 2391 2392 2778
mp 83 953 2779
intro 2780
s 2215
+ 2782 1
= 2783 2215
imp 2784 83
all 2785
imp 2786 83
spec 180 843 953
= 2220 2215
imp 2789 83
all 2790
imp 2791 83
s 2233
+ 2793 1
= 2794 2233
imp 2795 83
all 2796
imp 2797 83
= 2234 5
imp 2799 83
all 2800
imp 2801 83
= 2794 5
imp 2803 83
all 2804
imp 2805 83
imp 2802 2806
imp 2798 2807
s 2416
+ 2809 1
= 2810 17
imp 2811 83
all 2812
imp 2813 83
= 2810 5
imp 2815 83
all 2816
imp 2817 83
imp 107 2818
imp 2814 2819
all 2820
s 843
spec 124 2822 953
spec 2821 843 2823
spec 2808 843 2824
= 2189 2215
imp 2826 83
all 2827
imp 2828 83
= 2783 843
imp 2830 83
all 2831
imp 2832 83
= 2794 2215
imp 2834 83
all 2835
imp 2836 83
imp 2710 2806
imp 2837 2838
spec 2821 365 2823
spec 2839 843 2840
= 2822 365
= 2782 1
imp 2843 2806
spec 109 2822 953
spec 2844 365 2845
= 1 843
refl 365
law 2848
subst 2847 365 844 953 2849
subst 2217 844 2465 2686 2315
s 1311
= 1 2610
+ 1311 0
s 2854
+ 1124 0
s 2856
= 2857 192
add0 1311
law 2859
refl 2855
law 2861
subst 2858 2854 1311 2860 2862
addS 1311 0
law 2864
subst 2613 2855 2852 2863 2865
refl 2608
law 2867
subst 2853 2608 2852 2866 2868
= 2782 192
refl 2822
law 2871
subst 2870 843 1311 2684 2872
subst 2843 2852 2608 2869 2873
subst 2843 2608 2465 2629 2874
subst 2843 2465 844 2851 2875
subst 2843 844 365 2850 2876
mp 2842 2846 2877
mp 2833 2841 2878
spec 2745 1 2759
spec 2744 5 2880
mp 2085 2881 2762
mp 203 2882 953
mp 2829 2879 2883
mp 2787 2825 2884
spec 91 843 953
mp 2792 2885 2886
mp 2787 2788 2887
mp 83 953 2888
intro 2889
mp 2385 2781 2890
intro 2891
dne 2892
intro 2893
gen 2894
gen 2895
mp 848 2384 2896
intro 2897
imp 1869 379
spec 381 5 953
spec 2899 1 2900
mp 377 2901 953
imp 190 1769
imp 1769 190
imp 2904 83
imp 2903 2905
= 365 111
imp 2907 83
all 2908
imp 2909 83
imp 190 2910
imp 2910 190
imp 2912 83
imp 2911 2913
imp 2914 83
imp 1869 2915
= 70 126
imp 2917 83
all 2918
imp 2919 83
imp 190 2920
imp 2920 190
imp 2922 83
imp 2921 2923
imp 2924 83
imp 818 2925
all 2926
spec 796 5 953
spec 2927 353 2928
spec 2916 1 2929
mp 377 2930 953
mp 2903 953 953
intro 2932
intro 2933
mp 2906 2931 2934
intro 2935
dne 2936
mp 190 2937 953
mp 1769 1794 2938
mp 886 953 2939
intro 2940
mp 191 2902 2941
intro 2942
gen 2943
intro 2944
mp 837 953 2945
= 0 51
= 215 51
imp 2948 83
all 2949
imp 2950 83
= 0 1
imp 2952 83
imp 219 2953
spec 188 0 953
spec 2954 51 2955
spec 225 0 953
mp 2951 2956 2957
spec 1964 1 953
mp 377 2959 953
imp 1869 190
all 2961
imp 886 2962
imp 2962 886
imp 2964 83
imp 2963 2965
spec 832 5 953
mp 2963 953 953
intro 2968
intro 2969
mp 2966 2967 2970
intro 2971
dne 2972
mp 886 2973 953
spec 2961 1 2974
mp 377 2975 953
subst 355 1 0 2976 2312
subst 2952 1 51 2960 2977
mp 2947 2958 2978
mp 83 953 2979
intro 2980
gen 2981
mp 1961 1963 2982
intro 2983
dne 2984
intro 2985
intro 2986
mp 838 2946 2987
intro 2988
gen 2989
mp 842 2898 2990
intro 2991
+ 111 69
+ 0 70
= 2993 2994
imp 2995 83
all 2996
imp 2997 83
imp 2998 83
all 2999
imp 3000 83
imp 344 190
all 3002
imp 219 3003
imp 3001 3004
spec 824 1 953
spec 823 0 3006
spec 3005 353 3007
mp 1255 3008 1821
= 2151 353
spec 358 51 953
mp 3010 3011 2171
intro 3012
mp 360 3009 3013
intro 3014
mp 828 953 3015
spec 2961 1 953
mp 377 3017 953
subst 1100 1 0 3018 2008
mp 1740 953 3019
intro 3020
gen 3021
mp 1961 1963 3022
intro 3023
dne 3024
mp 1255 1733 3025
mp 391 1732 3026
intro 3027
mp 829 3016 3028
intro 3029
gen 3030
mp 833 2992 3031
intro 3032
= 492 17
imp 3034 83
all 3035
imp 3036 83
= 168 126
imp 3038 83
all 3039
imp 3040 83
imp 274 103
imp 3041 3042
imp 651 3043
all 3044
spec 641 5 953
spec 3045 1 3046
spec 639 17 3047
+ 471 147
= 3049 538
imp 3050 83
all 3051
imp 3052 83
imp 3053 83
all 3054
imp 3055 83
+ 728 444
= 443 3057
imp 3058 83
all 3059
imp 3060 83
imp 3061 83
all 3062
imp 3063 83
+ 728 442
= 3065 445
imp 3066 83
all 3067
imp 3068 83
imp 3069 83
all 3070
imp 3071 83
imp 3072 452
imp 3064 3073
+ 111 731
= 1431 3075
imp 3076 83
all 3077
imp 3078 83
imp 3079 83
all 3080
imp 3081 83
+ 111 729
+ 17 731
= 3083 3084
imp 3085 83
all 3086
imp 3087 83
imp 3088 83
all 3089
imp 3090 83
= 1431 3084
imp 3092 83
all 3093
imp 3094 83
imp 3095 83
all 3096
imp 3097 83
imp 3091 3098
imp 3082 3099
all 3100
all 3101
spec 663 5 953
spec 3102 1 3103
spec 661 111 3104
spec 3074 17 3105
imp 264 1916
= 310 471
imp 3108 83
all 3109
imp 3110 83
imp 3111 83
imp 249 3112
imp 3113 83
imp 270 3114
imp 3115 83
imp 3107 3116
imp 3117 83
= 453 3057
imp 3119 83
all 3120
imp 3121 83
imp 3122 83
all 3123
imp 3124 83
imp 3118 3125
imp 265 2286
= 333 728
imp 3128 83
all 3129
imp 3130 83
imp 3131 83
imp 332 3132
imp 3133 83
imp 297 3134
imp 3135 83
imp 3127 3136
imp 3137 83
+ 1405 309
= 426 3139
imp 3140 83
all 3141
imp 3142 83
imp 3143 83
all 3144
imp 3145 83
imp 3138 3146
all 3147
spec 548 111 953
spec 3148 5 3149
spec 3126 1 3150
mp 818 3151 953
mp 2001 3106 3152
mp 3056 3153 953
mp 545 3048 3154
mp 815 953 953
intro 3156
intro 3157
mp 817 953 3158
intro 3159
dne 3160
= 215 227
imp 3162 83
all 3163
imp 3164 83
= 215 469
imp 3166 83
all 3167
imp 3168 83
= 470 5
imp 3170 83
all 3171
imp 3172 83
imp 3173 219
imp 3169 3174
imp 107 219
imp 297 3176
all 3177
spec 124 51 953
spec 3178 167 3179
spec 3175 5 3180
= 2 111
imp 3182 83
all 3183
imp 3184 83
imp 96 225
spec 174 0 953
spec 3186 17 3187
spec 96 17 953
mp 3185 3188 3189
mp 3165 3181 3190
mp 3037 3191 953
mp 297 3161 3192
mp 332 953 953
intro 3194
intro 3195
mp 813 3193 3196
intro 3197
dne 3198
mp 332 3155 3199
mp 3037 3200 953
intro 3201
gen 3202
intro 3203
intro 3204
gen 3205
gen 3206
gen 3207
mp 825 3033 3208
intro 3209
+ 126 147
= 3211 427
imp 3212 83
all 3213
imp 3214 83
imp 3215 83
all 3216
imp 3217 83
+ 0 444
= 453 3219
imp 3220 83
all 3221
imp 3222 83
imp 3223 83
all 3224
imp 3225 83
imp 3226 415
spec 440 5 953
spec 3227 17 3228
+ 471 442
= 3230 445
imp 3231 83
all 3232
imp 3233 83
imp 3234 83
all 3235
imp 3236 83
+ 17 562
= 3238 575
imp 3239 83
all 3240
imp 3241 83
imp 3242 83
all 3243
imp 3244 83
imp 651 3245
all 3246
spec 464 5 953
spec 3247 1 3248
spec 462 17 3249
+ 471 444
= 453 3251
imp 3252 83
all 3253
imp 3254 83
imp 3255 83
all 3256
imp 3257 83
imp 321 3258
spec 1938 5 1939
spec 3259 1 3260
mp 344 3261 953
mp 545 3250 3262
subst 3237 1 0 953 3263
mp 3218 3229 3264
intro 3265
mp 789 953 3266
imp 264 190
= 310 0
imp 3269 83
all 3270
imp 3271 83
imp 3272 83
imp 249 3273
imp 3274 83
imp 270 3275
imp 3276 83
imp 3268 3277
imp 3278 83
imp 3279 83
all 3280
imp 781 83
all 3282
imp 3283 83
spec 348 0 953
spec 3284 5 3285
= 111 0
imp 3287 190
= 215 126
imp 3289 83
all 3290
imp 3291 83
+ 444 5
= 3293 0
imp 3294 83
all 3295
imp 3296 83
imp 3297 83
imp 274 3298
imp 3299 83
imp 3292 3300
imp 3301 83
imp 3288 3302
imp 3303 83
imp 3304 190
spec 783 17 953
spec 3305 1 3306
mp 3279 3307 953
= 3230 3219
imp 3309 83
all 3310
imp 3311 83
imp 3312 83
all 3313
imp 3314 83
imp 3315 103
imp 103 3315
imp 3317 83
imp 3316 3318
= 17 126
imp 3287 3320
= 492 126
imp 3322 83
all 3323
imp 3324 83
+ 444 111
= 3326 471
imp 3327 83
all 3328
imp 3329 83
imp 3330 83
imp 3325 3331
imp 3332 83
imp 3292 3333
imp 3334 83
imp 3321 3335
imp 3336 83
+ 728 562
+ 0 565
= 3338 3339
imp 3340 83
all 3341
imp 3342 83
imp 3343 83
all 3344
imp 3345 83
imp 3346 513
imp 513 3346
imp 3348 83
imp 3347 3349
imp 3350 83
imp 3304 3351
imp 3337 3352
= 5 471
imp 692 3354
= 703 728
imp 3356 83
all 3357
imp 3358 83
imp 3359 83
imp 702 3360
imp 3361 83
imp 698 3362
imp 3363 83
imp 3355 3364
imp 3365 83
imp 692 190
= 716 0
imp 3368 83
all 3369
imp 3370 83
imp 3371 83
imp 506 3372
imp 3373 83
imp 698 3374
imp 3375 83
imp 3367 3376
imp 3377 83
+ 1405 729
+ 0 731
= 3379 3380
imp 3381 83
all 3382
imp 3383 83
imp 3384 83
all 3385
imp 3386 83
imp 3387 103
imp 103 3387
imp 3389 83
imp 3388 3390
imp 3391 83
imp 3378 3392
imp 3366 3393
all 3394
= 471 0
= 5 728
imp 3396 3397
= 215 728
imp 3399 83
all 3400
imp 3401 83
= 168 728
imp 3403 83
all 3404
imp 3405 83
+ 731 17
= 3407 1405
imp 3408 83
all 3409
imp 3410 83
imp 3411 83
imp 3406 3412
imp 3413 83
imp 3402 3414
imp 3415 83
imp 3398 3416
imp 3417 83
imp 3396 327
= 7 728
imp 3420 83
all 3421
imp 3422 83
+ 731 5
= 3424 111
imp 3425 83
all 3426
imp 3427 83
imp 3428 83
imp 3423 3429
imp 3430 83
imp 3402 3431
imp 3432 83
imp 3419 3433
imp 3434 83
v n8
+ 3436 1406
+ 126 1408
= 3437 3438
imp 3439 83
all 3440
imp 3441 83
imp 3442 83
all 3443
imp 3444 83
imp 3445 103
imp 103 3445
imp 3447 83
imp 3446 3448
imp 3449 83
imp 3435 3450
imp 3418 3451
all 3452
all 3453
= 728 0
imp 3455 693
= 215 1405
imp 3457 83
all 3458
imp 3459 83
= 168 1405
imp 3461 83
all 3462
imp 3463 83
+ 1408 17
= 3465 126
imp 3466 83
all 3467
imp 3468 83
imp 3469 83
imp 3464 3470
imp 3471 83
imp 3460 3472
imp 3473 83
imp 3456 3474
imp 3475 83
imp 3455 327
= 7 1405
imp 3478 83
all 3479
imp 3480 83
+ 1408 5
= 3482 111
imp 3483 83
all 3484
imp 3485 83
imp 3486 83
imp 3481 3487
imp 3488 83
imp 3460 3489
imp 3490 83
imp 3477 3491
imp 3492 83
* 3436 5
+ 471 3494
* 3436 1
+ 126 3496
= 3495 3497
imp 3498 83
all 3499
imp 3500 83
imp 3501 83
all 3502
imp 3503 83
imp 3504 103
imp 103 3504
imp 3506 83
imp 3505 3507
imp 3508 83
imp 3493 3509
imp 3476 3510
all 3511
all 3512
all 3513
spec 750 17 953
spec 3514 111 3515
spec 3454 0 3516
spec 3395 5 3517
spec 3353 1 3518
mp 764 3519 953
mp 3279 3520 953
mp 3316 953 953
intro 3522
intro 3523
mp 3319 3521 3524
intro 3525
dne 3526
= 309 126
imp 3528 83
all 3529
imp 3530 83
= 444 5
imp 3532 83
all 3533
imp 3534 83
= 3238 3339
imp 3536 83
all 3537
imp 3538 83
imp 3539 83
all 3540
imp 3541 83
imp 3535 3542
spec 594 17 953
spec 3543 111 3544
mp 3531 3545 953
mp 3315 3527 3546
subst 513 1 0 3308 3547
mp 265 953 3548
intro 3549
gen 3550
mp 3281 3286 3551
intro 3552
dne 3553
intro 3554
mp 790 3267 3555
intro 3556
intro 3557
gen 3558
gen 3559
gen 3560
mp 797 3210 3561
intro 3562
= 0 0
imp 265 3564
+ 70 0
= 3566 0
imp 3567 83
all 3568
imp 3569 83
imp 3570 83
imp 297 3571
imp 3572 83
imp 297 3573
imp 3574 83
imp 3565 3575
imp 3576 83
= 753 0
imp 3578 83
all 3579
imp 3580 83
imp 3581 83
imp 636 3582
imp 3583 83
imp 270 3584
imp 3585 83
imp 266 3586
imp 3587 83
imp 3279 103
imp 3588 3589
imp 3287 265
+ 444 17
= 3592 0
imp 3593 83
all 3594
imp 3595 83
imp 3596 83
imp 3041 3597
imp 3598 83
imp 3292 3599
imp 3600 83
imp 3591 3601
imp 3602 83
imp 3304 103
imp 3603 3604
all 3605
all 3590
all 3607
spec 769 0 953
spec 3608 5 3609
spec 3606 1 3610
spec 3590 0 3611
mp 781 3612 953
refl 0
law 3614
intro 3615
mp 3565 953 3616
mp 297 953 953
* 5 0
+ 3619 0
= 3620 0
spec 3568 0 953
* 17 0
+ 3623 0
= 3624 1
+ 0 0
add0 0
law 3627
= 3624 2175
mul0 5
law 3630
refl 3620
law 3632
subst 3629 3619 0 3631 3633
subst 3625 3626 0 3628 3634
mp 3621 3622 3635
intro 3636
mp 3570 3618 3637
intro 3638
intro 3639
mp 3574 3617 3640
intro 3641
mp 3577 3613 3642
intro 3643
gen 3644
gen 3645
mp 784 3563 3646
intro 3647
imp 264 83
imp 3325 755
imp 3650 83
= 3592 471
imp 3652 83
all 3653
imp 3654 83
imp 3655 83
imp 3041 3656
imp 3657 83
= 111 17
imp 496 3653
imp 3660 83
imp 3659 83
imp 103 3662
= 470 471
imp 3664 83
all 3665
imp 3666 83
+ 442 111
= 3668 471
imp 3669 83
imp 3667 3670
imp 3671 83
+ 472 1
= 3673 728
imp 3674 83
all 3675
imp 3676 83
* 471 17
+ 3678 126
= 3679 728
imp 3680 83
imp 3677 3681
imp 3682 83
+ 562 1
= 3684 728
imp 3685 83
imp 3423 3686
imp 3687 83
= 126 1
imp 3689 83
imp 37 3690
imp 3691 83
imp 3688 3692
imp 3683 3693
s 728
+ 3695 1
= 3696 1405
imp 3697 83
all 3698
imp 3699 83
* 728 111
+ 3701 471
= 3702 1405
imp 3703 83
imp 3700 3704
imp 3705 83
+ 729 1
= 3707 1405
imp 3708 83
imp 3481 3709
imp 3710 83
= 471 1
imp 3712 83
imp 512 3713
imp 3714 83
imp 3711 3715
imp 3706 3716
all 3717
= 492 3436
imp 3719 83
all 3720
imp 3721 83
* 1405 126
+ 3723 17
= 3724 3436
imp 3725 83
imp 3722 3726
imp 3727 83
= 7 3436
imp 3729 83
all 3730
imp 3731 83
+ 1406 1
= 3733 3436
imp 3734 83
imp 3732 3735
imp 3736 83
= 126 5
imp 3738 514
imp 3739 83
imp 3737 3740
imp 3728 3741
all 3742
all 3743
v n9
= 492 3745
imp 3746 83
all 3747
imp 3748 83
* 3436 111
+ 3750 17
= 3751 3745
imp 3752 83
imp 3749 3753
imp 3754 83
= 7 3745
imp 3756 83
all 3757
imp 3758 83
+ 3494 1
= 3760 3745
imp 3761 83
imp 3759 3762
imp 3763 83
imp 3764 516
imp 3755 3765
all 3766
all 3767
all 3768
v n10
= 498 3770
imp 3771 83
imp 496 3772
imp 3773 83
= 507 3770
imp 3775 83
imp 506 3776
imp 3777 83
imp 3778 516
imp 3774 3779
all 3780
all 3781
all 3782
all 3783
spec 523 471 953
spec 3784 126 3785
spec 3769 5 3786
spec 3744 111 3787
spec 3718 1 3788
spec 3694 17 3789
mp 3672 3790 953
mp 3661 3791 953
mp 3659 953 953
intro 3793
intro 3794
mp 3663 3792 3795
intro 3796
dne 3797
intro 3798
mp 496 953 953
mp 3652 3800 953
intro 3801
mp 3661 3799 3802
mp 3659 953 3803
intro 3804
gen 3805
mp 3654 953 3806
intro 3807
dne 3808
intro 3809
mp 3655 953 953
intro 3811
intro 3812
mp 3657 953 3813
intro 3814
dne 3815
mp 3655 3810 3816
intro 3817
mp 3041 953 953
intro 3819
intro 3820
mp 3657 953 3821
intro 3822
dne 3823
mp 3041 3818 3824
intro 3825
= 5 126
imp 3287 3827
imp 3292 3658
imp 3829 83
imp 3828 3830
mp 3829 953 953
intro 3832
intro 3833
mp 3831 953 3834
intro 3835
dne 3836
= 0 111
imp 3838 83
= 2 126
imp 3840 83
all 3841
imp 3842 83
imp 2953 219
imp 96 3844
spec 209 0 953
spec 3845 111 3846
spec 96 111 953
mp 3843 3847 3848
subst 190 0 111 953 3615
mp 3287 953 3850
intro 3851
mp 3839 3849 3852
mp 3292 3837 3853
mp 3658 3826 3854
intro 3855
mp 3325 953 953
mp 754 3857 953
intro 3858
mp 3651 3856 3859
mp 37 953 3860
intro 3861
gen 3862
mp 756 953 3863
intro 3864
dne 3865
intro 3866
mp 757 953 953
intro 3868
intro 3869
mp 759 953 3870
intro 3871
dne 3872
mp 757 3867 3873
intro 3874
mp 636 953 953
intro 3876
intro 3877
mp 759 953 3878
intro 3879
dne 3880
mp 636 3875 3881
intro 3882
mp 761 953 953
intro 3884
intro 3885
mp 763 953 3886
intro 3887
dne 3888
= 0 17
imp 3890 83
spec 3845 17 3846
mp 3185 3892 3189
subst 190 0 17 953 3615
mp 264 953 3894
intro 3895
mp 3891 3893 3896
mp 270 3889 3897
mp 760 3883 3898
mp 103 953 3899
intro 3900
mp 308 953 953
intro 3902
intro 3903
mp 320 953 3904
intro 3905
dne 3906
mp 264 3907 953
subst 355 1 111 3908 2312
mp 752 953 953
intro 3910
intro 3911
mp 763 953 3912
intro 3913
dne 3914
mp 264 3915 953
subst 513 111 1 3909 3916
mp 103 953 3917
intro 3918
mp 3649 3901 3919
intro 3920
dne 3921
intro 3922
intro 3923
gen 3924
gen 3925
gen 3926
gen 3927
mp 770 3648 3928
intro 3929
imp 692 83
+ 126 1406
+ 17 1408
= 3932 3933
imp 3934 83
all 3935
imp 3936 83
imp 3937 83
all 3938
imp 3939 83
= 492 728
imp 3941 83
all 3942
imp 3943 83
imp 3423 513
imp 3944 3945
imp 3940 3946
+ 111 3494
+ 17 3496
= 3948 3949
imp 3950 83
all 3951
imp 3952 83
imp 3953 83
all 3954
imp 3955 83
imp 3481 103
imp 3464 3957
imp 3956 3958
all 3959
spec 641 126 953
spec 3960 5 3961
spec 3947 1 3962
= 730 3084
imp 3964 83
all 3965
imp 3966 83
imp 3967 83
all 3968
imp 3969 83
+ 471 731
= 3083 3971
imp 3972 83
all 3973
imp 3974 83
imp 3975 83
all 3976
imp 3977 83
+ 728 1408
= 3932 3979
imp 3980 83
all 3981
imp 3982 83
imp 3983 83
all 3984
imp 3985 83
= 1647 3933
imp 3987 83
all 3988
imp 3989 83
imp 3990 83
all 3991
imp 3992 83
imp 3993 3940
imp 3986 3994
+ 111 3496
= 3495 3996
imp 3997 83
all 3998
imp 3999 83
imp 4000 83
all 4001
imp 4002 83
= 3495 3949
imp 4004 83
all 4005
imp 4006 83
imp 4007 83
all 4008
imp 4009 83
imp 3956 4010
imp 4003 4011
all 4012
* 3745 5
+ 126 4014
* 3745 1
+ 111 4016
= 4015 4017
imp 4018 83
all 4019
imp 4020 83
imp 4021 83
all 4022
imp 4023 83
+ 111 4014
+ 17 4016
= 4025 4026
imp 4027 83
all 4028
imp 4029 83
imp 4030 83
all 4031
imp 4032 83
= 4015 4026
imp 4034 83
all 4035
imp 4036 83
imp 4037 83
all 4038
imp 4039 83
imp 4033 4040
imp 4024 4041
all 4042
all 4043
spec 663 126 953
spec 4044 5 4045
spec 4013 111 4046
spec 3995 1 4047
imp 3396 1916
= 3424 471
imp 4050 83
all 4051
imp 4052 83
imp 4053 83
imp 3423 4054
imp 4055 83
imp 3402 4056
imp 4057 83
imp 4049 4058
imp 4059 83
+ 17 1406
= 4061 3979
imp 4062 83
all 4063
imp 4064 83
imp 4065 83
all 4066
imp 4067 83
imp 4060 4068
spec 3148 126 3149
spec 4069 5 4070
mp 714 4071 953
mp 3978 4048 4072
+ 471 1406
= 4074 3933
imp 4075 83
all 4076
imp 4077 83
imp 4078 83
all 4079
imp 4080 83
imp 4081 3993
imp 1655 4082
+ 1405 3494
= 4084 3996
imp 4085 83
all 4086
imp 4087 83
imp 4088 83
all 4089
imp 4090 83
= 4084 3949
imp 4092 83
all 4093
imp 4094 83
imp 4095 83
all 4096
imp 4097 83
imp 3956 4098
imp 4091 4099
all 4100
spec 4044 111 4045
spec 4101 17 4102
spec 4083 1 4103
mp 739 4104 953
+ 17 729
= 4106 732
imp 4107 83
all 4108
imp 4109 83
imp 4110 83
all 4111
imp 4112 83
+ 111 1406
= 4114 3933
imp 4115 83
all 4116
imp 4117 83
imp 4118 83
all 4119
imp 4120 83
+ 111 1408
= 4061 4122
imp 4123 83
all 4124
imp 4125 83
imp 4126 83
all 4127
imp 4128 83
imp 4121 4129
+ 17 3494
= 4131 3996
imp 4132 83
all 4133
imp 4134 83
imp 4135 83
all 4136
imp 4137 83
imp 3956 4138
all 4139
spec 464 126 953
spec 4140 1 4141
spec 4130 17 4142
imp 3396 307
= 3424 126
imp 4145 83
all 4146
imp 4147 83
imp 4148 83
imp 3423 4149
imp 4150 83
imp 3402 4151
imp 4152 83
imp 4144 4153
imp 4154 83
= 4061 1648
imp 4156 83
all 4157
imp 4158 83
imp 4159 83
all 4160
imp 4161 83
imp 4155 4162
spec 1938 126 1939
spec 4163 1 4164
mp 727 4165 953
mp 4113 4143 4166
mp 3098 4105 4167
mp 3970 4073 4168
mp 3091 3963 4169
mp 711 953 953
intro 4171
intro 4172
mp 713 953 4173
intro 4174
dne 4175
= 0 126
imp 4177 83
= 2 471
imp 4179 83
all 4180
imp 4181 83
spec 3845 126 3846
spec 96 126 953
mp 4182 4183 4184
subst 190 0 126 953 3615
mp 692 953 4186
intro 4187
mp 4178 4185 4188
mp 698 4176 4189
mp 702 953 953
intro 4191
intro 4192
mp 709 4190 4193
intro 4194
dne 4195
mp 702 4170 4196
mp 724 953 953
intro 4198
intro 4199
mp 726 953 4200
intro 4201
dne 4202
mp 698 4203 4189
mp 506 953 953
intro 4205
intro 4206
mp 722 4204 4207
intro 4208
dne 4209
mp 506 4197 4210
mp 103 953 4211
intro 4212
mp 715 953 953
intro 4214
intro 4215
mp 726 953 4216
intro 4217
dne 4218
mp 692 4219 953
subst 355 1 17 4220 2312
+ 471 675
+ 126 48
= 4222 4223
imp 4224 83
all 4225
imp 4226 83
imp 4227 83
all 4228
imp 4229 83
imp 4230 3659
imp 3659 4230
imp 4232 83
imp 4231 4233
+ 728 675
= 4235 677
imp 4236 83
all 4237
imp 4238 83
imp 4239 83
all 4240
imp 4241 83
imp 4242 3689
imp 3689 4242
imp 4244 83
imp 4243 4245
imp 4246 83
spec 690 111 953
spec 4247 17 4248
mp 4231 953 953
intro 4250
intro 4251
mp 4234 4249 4252
intro 4253
dne 4254
+ 728 69
+ 471 70
= 4256 4257
imp 4258 83
all 4259
imp 4260 83
imp 4261 83
all 4262
imp 4263 83
subst 4264 126 0 953 953
mp 4230 4255 4265
subst 3689 17 1 4221 4266
mp 694 953 953
intro 4268
intro 4269
mp 713 953 4270
intro 4271
dne 4272
mp 692 4273 953
subst 513 111 1 4267 4274
mp 103 953 4275
intro 4276
mp 3931 4213 4277
intro 4278
dne 4279
intro 4280
mp 740 953 4281
= 3083 732
imp 4283 83
all 4284
imp 4285 83
imp 4286 83
all 4287
imp 4288 83
= 730 3075
imp 4290 83
all 4291
imp 4292 83
imp 4293 83
all 4294
imp 4295 83
= 1647 3438
imp 4297 83
all 4298
imp 4299 83
imp 4300 83
all 4301
imp 4302 83
imp 3940 3993
imp 4303 4304
spec 4101 5 4102
spec 4305 17 4306
= 4061 3438
imp 4308 83
all 4309
imp 4310 83
imp 4311 83
all 4312
imp 4313 83
imp 3940 4314
spec 4140 5 4141
spec 4315 111 4316
mp 3978 4317 4072
mp 4296 4307 4318
subst 327 5 1 953 2336
subst 4162 1 5 4320 4166
mp 4289 4319 4321
intro 4322
mp 741 4282 4323
intro 4324
intro 4325
intro 4326
gen 4327
gen 4328
gen 4329
gen 4330
gen 4331
mp 751 3930 4332
intro 4333
* 0 17
+ 126 4335
= 4336 1
= 676 1
add0 17
law 4339
= 676 112
spec 49 1 953
refl 677
law 4343
subst 4341 48 0 4342 4344
subst 4338 2578 17 4340 4345
subst 4337 677 17 4346 953
= 1 4336
+ 111 0
add0 111
law 4350
= 4336 127
spec 49 5 953
refl 676
law 4354
subst 4352 675 0 4353 4355
subst 4337 4349 111 4351 4356
subst 4348 676 111 4357 4355
subst 3689 676 17 4347 4358
mp 3659 953 4359
intro 4360
gen 4361
mp 680 953 4362
intro 4363
dne 4364
mp 37 953 4365
intro 4366
gen 4367
mp 683 953 4368
intro 4369
dne 4370
intro 4371
mp 685 953 4372
+ 126 675
= 4374 677
imp 4375 83
all 4376
imp 4377 83
imp 4378 83
all 4379
imp 4380 83
+ 17 675
= 4382 677
imp 4383 83
all 4384
imp 4385 83
imp 4386 83
all 4387
imp 4388 83
spec 673 0 953
spec 4389 5 4390
subst 4381 5 1 953 4391
intro 4392
mp 686 4373 4393
intro 4394
gen 4395
gen 4396
mp 691 4334 4397
intro 4398
+ 5 3623
+ 5 70
= 4400 4401
imp 4402 83
all 4403
imp 4404 83
spec 670 0 953
+ 1 3619
= 4407 4407
spec 4403 0 953
refl 4407
law 4410
mp 4408 4409 4411
intro 4412
mp 4405 4406 4413
intro 4414
gen 4415
gen 4416
mp 674 4399 4417
intro 4418
= 4074 3438
imp 4420 83
all 4421
imp 4422 83
imp 4423 83
all 4424
+ 471 3496
= 4084 4426
imp 4427 83
all 4428
imp 4429 83
imp 4430 83
all 4431
imp 4432 83
+ 3436 4014
+ 728 4016
= 4434 4435
imp 4436 83
all 4437
imp 4438 83
imp 4439 83
all 4440
imp 4441 83
* 3436 132
+ 1405 4443
= 4444 4426
imp 4445 83
all 4446
imp 4447 83
spec 4440 134 953
* 1405 134
+ 728 4450
* 1405 25
+ 126 4452
= 4451 4453
spec 4446 25 953
= 4444 1
+ 1671 1406
* 3436 126
+ 1405 4458
* 3436 17
+ 4459 4460
= 4461 1
* 1405 17
+ 471 4463
+ 4464 1406
+ 728 3750
+ 4466 4460
= 4467 1
+ 4074 4463
+ 728 4460
+ 4470 3750
= 4471 1
+ 3438 4463
+ 3495 3750
= 4474 1
* 1 1405
+ 1512 126
+ 4476 4477
* 3436 134
+ 471 4479
= 1 4480
= 4480 1
+ 4476 1512
+ 126 4483
* 5 3436
* 111 3436
+ 4485 4486
+ 471 4487
= 4488 1
+ 126 1512
+ 4476 4490
+ 471 4486
+ 4485 4492
+ 4485 1
= 4493 4494
spec 1555 1512 1556
refl 4491
law 4497
subst 4495 4490 4477 4496 4498
+ 471 4494
+ 4485 1553
= 4500 4501
+ 728 8
+ 728 1
+ 5 4504
= 4503 4505
all 4506
spec 34 126 953
spec 4507 4476 4508
spec 4502 1512 4509
subst 4489 4491 4478 4499 4510
= 4480 1553
= 4479 1
* 1405 42
* 3436 623
= 4515 1
+ 1408 4463
+ 3494 3750
= 4518 1
+ 4476 4463
+ 4485 3750
= 4521 4494
* 1 3436
= 3496 4523
spec 66 1405 953
spec 4524 17 4525
refl 4520
law 4527
subst 4522 4463 1512 4526 4528
+ 1 3750
= 4518 4530
spec 4524 1 4525
refl 4517
law 4533
subst 4531 1408 4476 4532 4534
subst 4519 4520 4483 4529 4535
* 3436 8
+ 3494 3496
= 4537 4538
* 3745 8
+ 4014 4016
= 4540 4541
all 4542
spec 74 1405 953
spec 4543 1 4544
spec 4539 17 4545
subst 4516 4517 4483 4536 4546
= 4479 3496
= 112 1522
spec 15 17 953
spec 4549 1 4550
refl 4452
law 4552
subst 4548 25 42 4551 4553
subst 4513 4514 4483 4547 4554
refl 4453
law 4556
subst 4512 4452 4483 4555 4557
subst 4482 4484 4478 4511 4558
subst 4481 4453 4478 4559 4557
+ 4476 126
+ 4561 1512
+ 4485 471
+ 4563 4486
= 4564 1
+ 4563 1
= 4566 4501
* 17 3745
+ 4568 5
+ 4569 1
+ 4568 8
= 4570 4571
all 4572
spec 23 4476 953
spec 4573 126 4574
spec 4567 1512 4575
subst 4565 4491 4478 4499 4576
+ 4561 4463
+ 4563 3750
= 4579 4566
refl 4578
law 4581
subst 4580 4463 1512 4526 4582
= 4474 4530
= 3495 1
+ 126 4476
spec 1555 4476 1556
= 3495 1553
refl 3438
law 4589
subst 4588 1408 4476 4532 4590
subst 4585 4586 4561 4587 4591
refl 4473
law 4593
subst 4584 3438 4561 4592 4594
subst 4475 4578 4562 4583 4595
subst 4475 4562 4478 4577 4596
subst 4475 4478 4453 4560 4597
= 4471 4530
refl 4469
law 4600
subst 4599 4074 3438 953 4601
subst 4472 4473 4453 4598 4602
* 5 1405
+ 1512 471
+ 4604 4605
= 1 4471
+ 4604 471
+ 4608 1512
* 17 3436
+ 4610 728
+ 4611 4486
= 4612 1
+ 471 1512
+ 4604 4614
+ 728 4486
+ 4610 4616
+ 4610 1
= 4617 4618
+ 1 728
= 4504 4620
spec 15 471 953
spec 4621 1512 4622
refl 4615
law 4624
subst 4619 4614 4605 4623 4625
+ 4611 1
+ 4610 4504
= 4627 4628
* 111 3745
+ 4630 5
+ 4631 1
+ 4630 8
= 4632 4633
all 4634
spec 23 4604 953
spec 4635 471 4636
spec 4629 1512 4637
subst 4613 4615 4606 4626 4638
+ 4608 4463
+ 4611 3750
= 4641 4627
refl 4640
law 4643
subst 4642 4463 1512 4526 4644
= 4470 1
+ 471 4604
spec 4621 4604 4622
= 4470 4504
spec 4524 5 4525
refl 4074
law 4651
subst 4649 1406 4604 4650 4652
subst 4646 4647 4608 4648 4653
subst 4599 4074 4608 4654 4601
subst 4472 4640 4609 4645 4655
subst 4472 4609 4606 4639 4656
subst 4607 4469 4606 4657 4601
+ 4605 4604
+ 4486 728
+ 4660 4610
= 4661 1
+ 1512 4608
+ 4486 4618
+ 4486 1
+ 4610 4665
= 4664 4666
* 126 3745
+ 4668 8
+ 4668 1
+ 5 4670
= 4669 4671
all 4672
spec 34 1512 953
spec 4673 4604 4674
spec 4667 471 4675
+ 1512 4647
+ 728 4610
+ 4486 4678
= 4679 4665
refl 4677
law 4681
subst 4680 4647 4608 4648 4682
+ 4660 1
+ 4486 4504
= 4684 4685
+ 4668 5
+ 4687 1
= 4688 4669
all 4689
spec 23 1512 953
spec 4690 471 4691
spec 4686 4604 4692
subst 4662 4677 4663 4683 4693
subst 4662 4663 4606 4676 4694
+ 4605 1406
+ 4660 4460
= 4697 4684
refl 4696
law 4699
subst 4698 1406 4604 4650 4700
+ 1 4460
= 4467 4702
= 4466 1
= 4466 4504
refl 4464
law 4706
subst 4705 4463 1512 4526 4707
subst 4704 4614 4605 4623 4708
refl 4465
law 4710
subst 4703 4464 4605 4709 4711
subst 4468 4696 4659 4701 4712
subst 4468 4659 4606 4695 4713
subst 4468 4606 4469 4658 4714
subst 4468 4469 4453 4603 4715
= 4461 4702
refl 4457
law 4718
subst 4717 1671 4464 953 4719
subst 4462 4465 4453 4716 4720
+ 1564 728
+ 4604 4722
= 1 4461
+ 4722 4604
* 126 3436
+ 4726 1405
+ 4727 4610
= 4728 1
+ 4604 728
+ 1564 4730
+ 4726 4618
+ 4726 1
+ 4610 4733
= 4732 4734
* 471 3745
+ 4736 8
+ 4736 1
+ 5 4738
= 4737 4739
all 4740
spec 34 1564 953
spec 4741 4604 4742
spec 4735 728 4743
+ 728 4604
+ 1564 4745
+ 1405 4610
+ 4726 4747
= 4748 4733
+ 1405 1
+ 1 1405
= 4750 4751
spec 15 728 953
spec 4752 4604 4753
refl 4746
law 4755
subst 4749 4745 4730 4754 4756
+ 4727 1
+ 4726 4750
= 4758 4759
+ 4736 5
+ 4761 1
= 4762 4737
all 4763
spec 23 1564 953
spec 4764 728 4765
spec 4760 4604 4766
subst 4729 4746 4731 4757 4767
subst 4729 4731 4723 4744 4768
+ 4722 1406
+ 4727 4460
= 4771 4758
refl 4770
law 4773
subst 4772 1406 4604 4650 4774
= 4459 1
+ 728 1564
spec 4752 1564 4753
= 4459 4750
spec 4524 111 4525
refl 1671
law 4781
subst 4779 1670 1564 4780 4782
subst 4776 4777 4722 4778 4783
subst 4717 1671 4722 4784 4719
subst 4462 4770 4725 4775 4785
subst 4462 4725 4723 4769 4786
subst 4724 4457 4723 4787 4719
+ 4604 1564
+ 728 4789
+ 4610 4726
+ 1405 4791
= 4792 1
+ 4604 4777
+ 1405 4726
+ 4610 4795
= 4796 4618
refl 4794
law 4798
subst 4797 4777 4722 4778 4799
+ 1405 4618
+ 4610 4750
= 4801 4802
+ 3436 8
+ 3436 1
+ 5 4805
= 4804 4806
all 4807
spec 34 728 953
spec 4808 4604 4809
spec 4803 1564 4810
subst 4793 4794 4723 4800 4811
= 4444 4750
= 4443 1
* 1405 623
* 3436 561
= 4816 1
+ 1406 1670
+ 4460 4458
= 4819 1
+ 4604 1670
+ 4610 4458
= 4822 4618
refl 4821
law 4824
subst 4823 1670 1564 4780 4825
+ 1 4458
= 4819 4827
refl 4818
law 4829
subst 4828 1406 4604 4650 4830
subst 4820 4821 4789 4826 4831
* 3436 25
+ 4460 3496
= 4833 4834
spec 4543 5 4544
spec 4835 111 4836
subst 4817 4818 4789 4832 4837
= 4443 3496
spec 1463 5 1464
refl 4450
law 4841
subst 4839 134 623 4840 4842
subst 4814 4815 4789 4838 4843
refl 4451
law 4845
subst 4813 4450 4789 4844 4846
subst 4456 4790 4723 4812 4847
subst 4456 4723 4457 4788 4848
subst 4456 4457 4453 4721 4849
mp 4454 4455 4850
intro 4851
mp 4448 4449 4852
intro 4853
mp 4442 953 4854
intro 4855
gen 4856
mp 4422 953 4857
intro 4858
dne 4859
mp 4433 953 4860
intro 4861
gen 4862
mp 4425 953 4863
intro 4864
dne 4865
mp 4303 953 4866
intro 4867
gen 4868
mp 578 953 4869
intro 4870
dne 4871
mp 4296 953 4872
intro 4873
gen 4874
mp 581 953 4875
intro 4876
dne 4877
intro 4878
intro 4879
gen 4880
gen 4881
gen 4882
gen 4883
mp 664 4419 4884
intro 4885
= 8 111
imp 4887 83
all 4888
imp 4889 83
imp 4890 513
imp 120 4891
spec 213 5 953
spec 4892 1 4893
+ 5 126
= 492 4895
imp 4896 83
all 4897
imp 4898 83
imp 4899 120
imp 658 4900
+ 5 471
= 168 4902
imp 4903 83
all 4904
imp 4905 83
imp 4906 107
imp 3091 4907
all 4908
spec 631 17 953
spec 4909 5 4910
spec 4901 1 4911
mp 452 4912 953
= 112 623
imp 4914 83
all 4915
imp 4916 83
= 127 5
imp 4918 83
all 4919
imp 4920 83
imp 4921 2732
imp 3325 4922
= 470 17
imp 4924 83
all 4925
imp 4926 83
imp 107 3173
imp 4927 4928
all 4929
spec 124 6 953
spec 4930 17 4931
spec 4923 42 4932
mp 636 4933 953
spec 4915 1 953
mp 2570 4935 4551
intro 4936
mp 4917 4934 4937
mp 627 4913 4938
mp 107 4894 4939
= 7 564
imp 4941 83
all 4942
imp 4943 83
= 168 4895
imp 4945 83
all 4946
imp 4947 83
imp 4948 107
imp 651 4949
spec 4909 1 4910
spec 4950 5 4951
+ 126 565
= 3238 4953
imp 4954 83
all 4955
imp 4956 83
imp 4957 83
all 4958
imp 4959 83
imp 658 4960
= 4106 3075
imp 4962 83
all 4963
imp 4964 83
imp 4965 83
all 4966
imp 4967 83
imp 3091 4968
all 4969
spec 464 17 953
spec 4970 5 4971
spec 4961 1 4972
mp 452 4973 953
mp 461 4952 4974
= 112 564
imp 4976 83
all 4977
imp 4978 83
imp 4921 185
imp 3041 4980
+ 5 17
imp 107 2732
imp 3037 4983
all 4984
spec 124 192 953
spec 4985 17 4986
spec 4981 4982 4987
mp 249 4988 953
= 18 4982
spec 4977 5 953
spec 4549 5 4550
mp 4990 4991 4992
intro 4993
mp 4979 4989 4994
mp 4944 4975 4995
mp 203 4940 4996
intro 4997
intro 4998
intro 4999
gen 5000
gen 5001
gen 5002
mp 642 4886 5003
intro 5004
= 168 17
imp 5006 83
all 5007
imp 5008 83
spec 180 5 953
+ 623 1
= 5011 17
imp 5012 83
all 5013
imp 5014 83
= 492 561
imp 5016 83
all 5017
imp 5018 83
+ 561 1
= 5020 5
imp 5021 83
all 5022
imp 5023 83
imp 5024 2732
imp 5019 5025
spec 4930 42 4931
spec 5026 5 5027
mp 627 5028 953
imp 185 5024
imp 651 5030
+ 17 471
+ 5032 1
= 5033 5
imp 5034 83
all 5035
imp 5036 83
imp 185 5037
imp 3091 5038
all 5039
spec 621 17 953
spec 5040 1 5041
spec 5031 5 5042
mp 461 5043 4974
imp 120 83
imp 5045 249
spec 467 5 953
spec 5046 1 5047
mp 199 5048 953
mp 332 5044 5049
mp 5015 5029 5050
mp 5009 5010 5051
intro 5052
dne 5053
intro 5054
intro 5055
gen 5056
gen 5057
gen 5058
mp 632 5005 5059
intro 5060
= 25 167
imp 5062 83
all 5063
imp 5064 83
= 112 227
imp 5066 83
all 5067
imp 5068 83
imp 2732 120
imp 5069 5070
= 127 17
imp 5072 83
all 5073
imp 5074 83
imp 107 4921
imp 5075 5076
all 5077
spec 124 5 953
spec 5078 6 5079
spec 5071 1 5080
spec 101 5 953
mp 5065 5081 5082
mp 185 5083 953
= 1469 17
imp 5085 83
all 5086
imp 5087 83
= 158 17
imp 5089 83
all 5090
imp 5091 83
= 1469 134
imp 5093 83
all 5094
imp 5095 83
+ 126 471
+ 5097 1
= 5098 132
imp 5099 83
all 5100
imp 5101 83
= 133 5
imp 5103 83
all 5104
imp 5105 83
= 5098 5
imp 5107 83
all 5108
imp 5109 83
imp 5106 5110
imp 5102 5111
+ 471 728
+ 5113 1
= 5114 17
imp 5115 83
all 5116
imp 5117 83
= 5114 5
imp 5119 83
all 5120
imp 5121 83
imp 107 5122
imp 5118 5123
all 5124
spec 124 564 953
spec 5125 25 5126
spec 5112 5 5127
= 112 111
imp 5129 83
all 5130
imp 5131 83
= 127 126
imp 5133 83
all 5134
imp 5135 83
= 1553 5
imp 5137 83
all 5138
imp 5139 83
= 5098 1472
imp 5141 83
all 5142
imp 5143 83
imp 5140 5144
imp 5136 5145
= 1553 471
imp 5147 83
all 5148
imp 5149 83
+ 1151 1
+ 471 5
= 5151 5152
imp 5153 83
all 5154
imp 5155 83
imp 107 5156
imp 5150 5157
all 5158
= 4504 111
imp 5160 83
all 5161
imp 5162 83
+ 728 17
+ 5164 1
= 5165 134
imp 5166 83
all 5167
imp 5168 83
imp 107 5169
imp 5163 5170
all 5171
all 5172
spec 143 17 953
spec 5173 17 5174
spec 5159 111 5175
spec 5146 1 5176
spec 91 17 953
mp 5132 5177 5178
= 565 5
imp 5180 83
all 5181
imp 5182 83
imp 191 5140
imp 5183 5184
spec 559 111 953
spec 5185 1 5186
+ 132 565
= 574 5188
imp 5189 83
all 5190
imp 5191 83
imp 5192 83
all 5193
imp 5194 83
imp 5195 3535
imp 3535 5195
imp 5197 83
imp 5196 5198
+ 1151 731
= 730 5200
imp 5201 83
all 5202
imp 5203 83
imp 5204 83
all 5205
imp 5206 83
imp 5207 5183
imp 5183 5207
imp 5209 83
imp 5208 5210
imp 5211 83
+ 596 1408
= 4114 5213
imp 5214 83
all 5215
imp 5216 83
imp 5217 83
all 5218
imp 5219 83
= 731 5
imp 5221 83
all 5222
imp 5223 83
imp 5220 5224
imp 5224 5220
imp 5226 83
imp 5225 5227
imp 5228 83
all 5229
spec 611 111 953
spec 5230 17 5231
spec 5212 1 5232
mp 5196 953 953
intro 5234
intro 5235
mp 5199 5233 5236
intro 5237
dne 5238
= 1 134
refl 25
law 5241
subst 5240 25 5 953 5242
subst 3970 5 25 5243 953
mp 5195 5239 5244
mp 3535 5187 5245
mp 191 5246 953
mp 4921 5179 5247
mp 5096 5128 5248
= 134 1
imp 5250 5106
spec 109 25 953
spec 5251 5 5252
mp 104 5253 953
mp 5092 5249 5254
intro 5255
= 111 1
imp 5257 83
imp 3173 5258
spec 188 17 953
spec 5259 5 5260
mp 3037 5261 953
= 4349 1
= 4349 112
subst 355 1 0 953 2312
refl 2578
law 5266
subst 5264 0 1 5265 5267
subst 5263 25 5 953 5268
= 1 4349
subst 5270 2578 17 4340 5267
subst 5257 2578 5 5269 5271
mp 37 5262 5272
intro 5273
mp 191 5256 5274
mp 5088 953 5275
intro 5276
gen 5277
mp 106 5084 5278
intro 5279
dne 5280
intro 5281
intro 5282
gen 5283
gen 5284
gen 5285
mp 622 5061 5286
intro 5287
imp 3542 3535
spec 440 17 953
spec 5289 1 5290
+ 596 442
+ 4349 444
= 5292 5293
imp 5294 83
all 5295
imp 5296 83
imp 5297 83
all 5298
imp 5299 83
+ 564 562
+ 2578 565
= 5301 5302
imp 5303 83
all 5304
imp 5305 83
imp 5306 83
all 5307
imp 5308 83
= 643 3339
imp 5310 83
all 5311
imp 5312 83
imp 5313 83
all 5314
imp 5315 83
imp 5309 5316
+ 561 729
+ 564 731
= 5318 5319
imp 5320 83
all 5321
imp 5322 83
imp 5323 83
all 5324
imp 5325 83
imp 5326 3082
all 5327
+ 561 1406
+ 564 1408
= 5329 5330
imp 5331 83
all 5332
imp 5333 83
imp 5334 83
all 5335
imp 5336 83
= 3932 4122
imp 5338 83
all 5339
imp 5340 83
imp 5341 83
all 5342
imp 5343 83
imp 5337 5344
all 5345
all 5346
spec 586 17 953
spec 5347 1 5348
spec 5328 0 5349
spec 5317 5 5350
+ 1192 562
= 5352 644
imp 5353 83
all 5354
imp 5355 83
imp 5356 83
all 5357
imp 5358 83
= 1 2578
refl 2576
law 5361
subst 5360 2576 5 2582 5362
refl 8
law 5364
spec 4961 8 4972
mp 604 5366 953
subst 4960 8 8 5365 5367
subst 5359 5 2576 5363 5368
mp 5300 5351 5369
mp 3226 5291 5370
intro 5371
mp 605 953 5372
= 5292 454
imp 5374 83
all 5375
imp 5376 83
imp 5377 83
all 5378
imp 5379 83
+ 1192 565
= 3238 5381
imp 5382 83
all 5383
imp 5384 83
imp 5385 83
all 5386
imp 5387 83
imp 5359 5388
spec 4970 8 4971
spec 5389 5 5390
+ 126 0
+ 5392 565
= 3238 5393
imp 5394 83
all 5395
imp 5396 83
imp 5397 83
all 5398
imp 5399 83
imp 5316 5309
imp 3082 5326
all 5402
imp 5344 5337
all 5404
all 5405
spec 591 17 953
spec 5406 1 5407
spec 5403 0 5408
spec 5401 5 5409
spec 3543 1 3544
mp 415 5411 953
mp 3226 5410 5412
subst 5400 8 8 5365 5413
subst 5359 2576 5 2582 5414
mp 5380 5391 5415
intro 5416
mp 606 5373 5417
intro 5418
gen 5419
gen 5420
gen 5421
mp 612 5288 5422
intro 5423
= 443 3219
imp 5425 83
all 5426
imp 5427 83
imp 5428 83
all 5429
imp 5430 83
* 111 0
+ 17 5432
= 5433 427
imp 5434 83
all 5435
imp 5436 83
spec 5429 0 953
= 4400 2994
spec 5435 1 953
= 5433 1
= 147 1
+ 0 147
= 1 5443
= 5443 1
+ 0 2679
spec 3 2679 953
= 5443 2
* 1 111
= 309 5449
spec 66 17 953
spec 5450 1 5451
refl 2994
law 5453
subst 5448 70 2679 5452 5454
subst 5445 5446 2679 5447 5455
subst 5444 2994 2679 5456 5454
subst 5442 2679 2994 5457 5452
= 1 147
refl 70
law 5460
subst 5459 70 5 953 5461
subst 513 70 2994 5458 5462
= 5433 25
mul0 17
law 5465
refl 4400
law 5467
subst 5464 3623 0 5466 5468
subst 5441 2576 5 2582 5469
subst 5441 5 2994 5463 5470
mp 5439 5440 5471
intro 5472
mp 5437 5438 5473
intro 5474
mp 5431 953 5475
intro 5476
gen 5477
mp 437 953 5478
intro 5479
dne 5480
intro 5481
gen 5482
gen 5483
mp 595 5424 5484
intro 5485
+ 1587 729
+ 1440 731
= 5487 5488
imp 5489 83
all 5490
imp 5491 83
imp 5492 83
all 5493
imp 5494 83
+ 126 728
+ 5496 1406
+ 5097 1408
= 5497 5498
imp 5499 83
all 5500
imp 5501 83
imp 5502 83
all 5503
imp 5504 83
= 1610 5488
imp 5506 83
all 5507
imp 5508 83
spec 5503 5 953
spec 5507 1 953
= 1610 1
= 1 1481
= 1481 1
subst 5514 1439 1435 1480 1489
subst 5513 566 1435 5515 1488
subst 1684 1435 566 5516 1689
subst 1695 574 575 953 1697
subst 1681 1663 566 5517 5518
= 1 1680
subst 5520 1662 1541 1699 1697
subst 5512 1586 1541 1609 1614
subst 5512 1541 1662 5521 5522
subst 5512 1662 566 5519 5523
mp 567 5511 5524
intro 5525
mp 5509 5510 5526
intro 5527
mp 5505 953 5528
intro 5529
gen 5530
mp 578 953 5531
intro 5532
dne 5533
mp 5495 953 5534
intro 5535
gen 5536
mp 581 953 5537
intro 5538
dne 5539
intro 5540
gen 5541
gen 5542
gen 5543
gen 5544
mp 592 5486 5545
intro 5546
subst 5514 1435 1663 1690 5515
subst 5512 566 1663 5548 953
= 1 1610
subst 5550 563 1541 5522 1613
subst 1681 1541 563 5551 1699
subst 1681 563 1663 5549 5552
mp 1664 1679 5553
mp 576 1661 5554
intro 5555
mp 1659 1660 5556
intro 5557
mp 1655 953 5558
intro 5559
gen 5560
mp 569 953 5561
intro 5562
dne 5563
mp 739 953 5564
intro 5565
gen 5566
mp 572 953 5567
intro 5568
dne 5569
intro 5570
gen 5571
gen 5572
gen 5573
gen 5574
mp 587 5547 5575
intro 5576
+ 147 1
= 5578 17
imp 5579 83
all 5580
imp 5581 83
= 112 147
imp 5583 83
all 5584
imp 5585 83
= 127 145
imp 5587 83
all 5588
imp 5589 83
= 146 5
imp 5591 83
all 5592
imp 5593 83
imp 5594 4921
imp 5590 5595
= 1553 17
imp 5597 83
all 5598
imp 5599 83
imp 107 5140
imp 5600 5601
all 5602
spec 124 17 953
spec 5603 70 5604
spec 5596 5 5605
= 127 442
imp 5607 83
all 5608
imp 5609 83
imp 219 5610
spec 555 17 953
spec 5611 1 5612
spec 3845 1 3846
spec 96 1 953
mp 96 5614 5615
subst 190 0 1 953 3615
mp 190 953 5617
intro 5618
mp 2953 5616 5619
mp 219 5613 5620
mp 5586 5606 5621
imp 5442 5594
spec 109 70 953
spec 5623 5 5624
mp 435 5625 953
mp 5582 5622 5626
intro 5627
= 147 309
subst 5629 1 0 953 5461
subst 5442 3623 0 5466 5630
subst 513 70 0 5631 5462
mp 265 953 5632
intro 5633
mp 191 5628 5634
mp 116 953 5635
intro 5636
gen 5637
mp 437 953 5638
intro 5639
dne 5640
intro 5641
intro 5642
gen 5643
gen 5644
mp 560 5577 5645
intro 5646
* 17 51
+ 5648 1
= 5649 69
imp 5650 83
all 5651
imp 5652 83
= 25 5648
imp 5654 83
all 5655
imp 5656 83
* 111 51
= 112 5658
imp 5659 83
all 5660
imp 5661 83
+ 5658 1
= 5663 5
imp 5664 83
all 5665
imp 5666 83
imp 5667 120
imp 5662 5668
* 5 51
spec 5078 5670 5079
spec 5669 59 5671
= 5 5670
imp 513 120
spec 109 5 953
spec 5674 5670 5675
= 1 5648
spec 53 5 953
refl 5670
law 5679
subst 5677 5670 5 5678 5680
mp 5673 5676 5681
mp 5657 5672 5682
= 25 17
imp 5684 83
all 5685
imp 5686 83
= 5663 147
imp 5688 83
all 5689
imp 5690 83
imp 219 5691
imp 5132 5692
= 146 442
imp 5694 83
all 5695
imp 5696 83
imp 107 5697
imp 5136 5698
all 5699
= 1553 111
imp 5701 83
all 5702
imp 5703 83
+ 3678 1
= 5705 147
imp 5706 83
all 5707
imp 5708 83
imp 107 5709
imp 5704 5710
all 5711
all 5712
spec 156 5 953
spec 5713 5 5714
spec 5700 51 5715
spec 5693 1 5716
spec 91 5 953
mp 5687 5717 5718
mp 219 5719 953
mp 5653 5683 5720
intro 5721
gen 5722
gen 5723
mp 556 5647 5724
intro 5725
= 5578 126
imp 5727 83
imp 274 5728
imp 5729 83
imp 5730 83
all 5731
imp 5732 83
imp 270 5733
imp 5734 83
imp 3268 5735
imp 5736 83
imp 5737 83
all 5738
imp 2299 83
imp 249 5740
imp 5741 83
imp 5742 83
all 5743
imp 5744 83
imp 297 5745
imp 5746 83
imp 293 5747
imp 5748 83
imp 5749 83
all 5750
imp 5751 83
spec 305 17 953
spec 5752 5 5753
= 443 3251
imp 5755 83
all 5756
imp 5757 83
imp 5758 83
all 5759
imp 5760 83
spec 5759 1 953
+ 111 3623
= 4401 5763
spec 540 0 953
= 426 1
+ 147 17
= 5767 1
+ 126 5432
= 1 5769
= 5769 1
= 5769 127
refl 5763
law 5773
subst 5772 3623 0 5466 5774
subst 5771 4349 111 4351 5775
subst 5770 5763 111 5776 5774
= 146 471
imp 5778 83
imp 506 5779
imp 5780 83
imp 5781 83
all 5782
imp 5783 83
imp 3292 5784
imp 5785 83
imp 3591 5786
imp 5787 83
imp 3287 1916
= 3293 471
imp 5790 83
all 5791
imp 5792 83
imp 5793 83
imp 274 5794
imp 5795 83
imp 3292 5796
imp 5797 83
imp 5789 5798
imp 5799 83
imp 5800 5727
imp 5788 5801
imp 692 265
= 5705 728
imp 5804 83
imp 3423 5805
imp 5806 83
imp 5807 83
all 5808
imp 5809 83
imp 698 5810
imp 5811 83
imp 5803 5812
imp 5813 83
imp 692 2286
= 716 728
imp 5816 83
all 5817
imp 5818 83
imp 5819 83
imp 506 5820
imp 5821 83
imp 698 5822
imp 5823 83
imp 5815 5824
imp 5825 83
imp 5826 508
imp 5814 5827
all 5828
= 276 1405
imp 5830 83
imp 274 5831
imp 5832 83
imp 5833 83
all 5834
imp 5835 83
imp 270 5836
imp 5837 83
imp 266 5838
imp 5839 83
= 1 728
imp 264 5841
= 310 1405
imp 5843 83
all 5844
imp 5845 83
imp 5846 83
imp 249 5847
imp 5848 83
imp 270 5849
imp 5850 83
imp 5842 5851
imp 5852 83
= 250 728
imp 5853 5854
imp 5840 5855
all 5856
all 5857
spec 536 111 953
spec 5858 17 5859
spec 5829 1 5860
spec 5802 5 5861
mp 5737 5862 953
mp 764 5863 953
subst 5768 111 5763 5777 5864
+ 2679 5
= 1 5767
= 5767 42
refl 333
law 5869
subst 5868 70 2679 5452 5870
subst 5867 333 5866 5871 5870
+ 5 2679
spec 2570 2679 2571
= 426 25
refl 4401
law 5876
subst 5875 70 2679 5452 5877
subst 5766 5873 5866 5874 5878
subst 5766 5866 333 5872 5879
subst 5766 333 5763 5865 5880
mp 5764 5765 5881
intro 5882
mp 542 5762 5883
intro 5884
mp 5761 953 5885
intro 5886
gen 5887
mp 5739 5754 5888
intro 5889
dne 5890
intro 5891
gen 5892
gen 5893
gen 5894
mp 549 5726 5895
intro 5896
imp 3287 264
+ 497 1
= 5899 471
imp 5900 83
imp 506 5901
imp 5902 83
imp 5903 83
all 5904
imp 5905 83
imp 3292 5906
imp 5907 83
imp 5898 5908
imp 5909 83
imp 5800 280
imp 5910 5911
imp 3292 5912
imp 5826 511
imp 5814 5914
imp 698 5915
all 5916
imp 5854 83
imp 249 5918
imp 5919 83
imp 5853 5920
imp 5840 5921
imp 270 5922
all 5923
all 5924
spec 530 111 953
spec 5925 17 5926
spec 5917 5 5927
spec 5913 1 5928
mp 270 5929 3897
mp 287 5930 953
mp 321 5931 953
mp 251 953 953
intro 5933
intro 5934
mp 253 5932 5935
intro 5936
dne 5937
mp 251 953 5938
intro 5939
+ 275 5
= 5941 1
spec 3 1 953
= 5941 13
= 275 1
= 275 2679
refl 69
law 5947
subst 5946 17 0 953 5948
subst 5945 675 0 4353 5949
refl 250
law 5951
subst 5944 69 0 5950 5952
subst 5942 2 1 5943 5953
subst 5942 1 111 3908 5954
mp 251 953 5955
intro 5956
mp 3649 5940 5957
intro 5958
dne 5959
intro 5960
intro 5961
gen 5962
gen 5963
gen 5964
gen 5965
mp 537 5897 5966
intro 5967
mp 284 953 953
intro 5969
intro 5970
mp 286 953 5971
intro 5972
dne 5973
mp 270 5974 953
= 5941 126
imp 5976 83
imp 3041 5977
imp 5978 83
* 471 126
+ 5980 1
= 5981 728
imp 5982 83
imp 3423 5983
imp 5984 83
= 5 17
imp 5986 83
imp 5257 5987
+ 497 5
= 5989 471
imp 5990 83
imp 702 5991
imp 5992 83
+ 5980 17
= 5994 728
imp 5995 83
imp 3944 5996
imp 5997 83
imp 3688 3740
imp 5998 5999
= 470 1405
imp 6001 83
all 6002
imp 6003 83
* 728 471
+ 6005 111
= 6006 1405
imp 6007 83
imp 6004 6008
imp 6009 83
= 471 5
imp 6011 5258
imp 6012 83
imp 3711 6013
imp 6010 6014
all 6015
* 1405 728
+ 6017 17
= 6018 3436
imp 6019 83
imp 3722 6020
imp 6021 83
= 728 5
imp 6023 514
imp 6024 83
imp 3737 6025
imp 6022 6026
all 6027
all 6028
spec 3769 111 3786
spec 6029 5 6030
spec 6016 1 6031
spec 6000 17 6032
mp 5993 6033 953
mp 3661 6034 953
mp 5986 953 953
intro 6036
intro 6037
mp 5988 6035 6038
intro 6039
dne 6040
subst 5985 5 17 6041 953
intro 6042
mp 3661 6043 3802
mp 502 953 6044
intro 6045
gen 6046
mp 3654 953 6047
intro 6048
dne 6049
intro 6050
mp 3655 6051 3816
intro 6052
mp 3041 6053 3824
intro 6054
mp 3292 3837 953
mp 3658 6055 6056
intro 6057
mp 277 953 953
intro 6059
intro 6060
mp 279 953 6061
intro 6062
dne 6063
mp 277 6058 6064
intro 6065
mp 274 953 953
intro 6067
intro 6068
mp 279 953 6069
intro 6070
dne 6071
mp 274 6066 6072
intro 6073
mp 280 6074 953
mp 5979 953 6075
intro 6076
gen 6077
mp 282 5975 6078
intro 6079
dne 6080
intro 6081
intro 6082
intro 6083
gen 6084
gen 6085
gen 6086
gen 6087
mp 531 5968 6088
intro 6089
= 471 192
imp 6091 83
all 6092
spec 220 126 953
spec 3175 126 3180
mp 3165 6095 3190
intro 3800
intro 6097
mp 501 953 6098
intro 6099
dne 6100
mp 496 6096 6101
mp 698 6094 6102
= 126 17
imp 512 83
imp 6104 6105
imp 6106 83
= 470 6
imp 6108 83
all 6109
imp 6110 83
* 192 126
+ 6112 111
= 6113 728
imp 6114 83
imp 6111 6115
imp 6116 83
* 192 17
+ 6118 5
= 6119 728
imp 6120 83
imp 172 6121
imp 6122 83
= 112 471
imp 6124 83
all 6125
imp 6126 83
= 4504 5
imp 6128 83
all 6129
imp 6130 83
= 8 728
imp 6132 83
all 6133
imp 6134 83
imp 6135 3712
imp 6131 6136
spec 213 126 953
spec 6137 17 6138
= 492 167
imp 6140 83
all 6141
imp 6142 83
* 6 111
+ 6144 17
= 6145 1405
+ 58 126
= 6147 1405
= 8 126
imp 6149 83
all 6150
imp 6151 83
imp 6148 6152
imp 6146 6153
imp 6143 6154
= 470 227
imp 6156 83
all 6157
imp 6158 83
* 167 5
+ 6160 111
= 6161 3436
* 167 1
+ 6163 471
= 6164 3436
imp 6165 203
imp 6162 6166
imp 6159 6167
all 6168
= 3673 469
imp 6170 83
all 6171
imp 6172 83
* 227 5
+ 6174 126
= 6175 3745
+ 232 17
= 6177 3745
imp 6178 203
imp 6176 6179
imp 6173 6180
all 6181
all 6182
= 478 3770
= 481 3770
imp 6185 203
imp 6184 6186
imp 476 6187
all 6188
all 6189
all 6190
v n11
= 478 6192
= 481 6192
imp 6194 203
imp 6193 6195
imp 476 6196
all 6197
all 6198
all 6199
all 6200
spec 490 728 953
spec 6201 1 6202
spec 6191 5 6203
spec 6183 111 6204
spec 6169 17 6205
spec 6155 126 6206
mp 172 6207 953
mp 6120 6208 953
mp 6114 6209 953
mp 5704 6139 6210
= 3673 167
imp 6212 83
all 6213
imp 6214 83
* 6 471
+ 6216 126
= 6217 1405
+ 58 17
= 6219 1405
imp 6220 6135
imp 6218 6221
imp 6215 6222
= 3696 227
imp 6224 83
all 6225
imp 6226 83
+ 6160 471
= 6228 3436
+ 6163 111
= 6230 3436
imp 6231 203
imp 6229 6232
imp 6227 6233
all 6234
s 1405
+ 6236 1
= 6237 469
imp 6238 83
all 6239
imp 6240 83
+ 6174 728
= 6242 3745
imp 6243 6179
imp 6241 6244
all 6245
all 6246
spec 6191 111 6203
spec 6247 5 6248
spec 6235 126 6249
spec 6223 17 6250
mp 6111 6251 953
mp 6114 6252 953
mp 6120 6253 953
mp 6127 6211 6254
mp 6104 953 6255
+ 6112 5
= 6113 6257
= 1462 42
imp 6259 6104
= 1554 13
imp 6261 6011
all 6262
spec 46 111 953
spec 6263 5 6264
spec 6260 6112 6265
= 6217 1
= 1405 1
= 6145 6219
refl 126
law 6270
subst 2286 126 17 6255 6271
refl 6119
law 6273
subst 6269 17 126 6272 6274
= 1 6145
subst 6276 6119 728 953 6274
subst 6268 6119 6257 6275 6277
subst 6267 728 6257 6278 953
mp 6258 6266 6279
mp 512 6256 6280
intro 6281
intro 6282
mp 6120 953 953
intro 6284
intro 6285
mp 6122 953 6286
intro 6287
dne 6288
mp 6120 6283 6289
intro 6290
mp 172 953 953
intro 6292
intro 6293
mp 6122 953 6294
intro 6295
dne 6296
mp 172 6291 6297
intro 6298
+ 5449 17
= 6300 1405
imp 6301 83
imp 2732 6302
imp 6303 83
subst 6304 471 192 953 953
mp 6123 6299 6305
intro 6306
mp 6114 953 953
intro 6308
intro 6309
mp 6116 953 6310
intro 6311
dne 6312
mp 6114 6307 6313
intro 6314
mp 6111 953 953
intro 6316
intro 6317
mp 6116 953 6318
intro 6319
dne 6320
mp 6111 6315 6321
intro 6322
= 3673 5
imp 6324 83
all 6325
imp 6326 83
+ 1434 126
= 6328 1405
imp 6329 83
imp 6327 6330
imp 6331 83
subst 6332 471 192 953 953
mp 6117 6323 6333
mp 6107 953 6334
intro 6335
gen 6336
mp 6093 6103 6337
intro 6338
dne 6339
intro 6340
intro 6341
gen 6342
gen 6343
gen 6344
gen 6345
gen 6346
gen 6347
mp 524 6090 6348
intro 6349
* 472 17
+ 6351 126
s 6352
+ 6353 1
= 6354 6352
imp 6355 83
all 6356
imp 6357 83
spec 180 478 953
* 472 5
+ 6360 111
+ 6361 1
= 6362 6352
imp 6363 83
all 6364
imp 6365 83
= 6354 6361
imp 6367 83
all 6368
imp 6369 83
* 3695 111
+ 6371 471
s 6372
+ 6373 1
* 3695 17
+ 6375 126
= 6374 6376
imp 6377 83
all 6378
imp 6379 83
+ 6376 1
= 6381 5
imp 6382 83
all 6383
imp 6384 83
= 6374 5
imp 6386 83
all 6387
imp 6388 83
imp 6385 6389
imp 6380 6390
* 6236 126
+ 6392 728
s 6393
+ 6394 1
= 6395 17
imp 6396 83
all 6397
imp 6398 83
= 6395 5
imp 6400 83
all 6401
imp 6402 83
imp 107 6403
imp 6399 6404
all 6405
s 478
spec 124 6407 953
spec 6406 481 6408
spec 6391 478 6409
+ 6351 472
+ 6411 1
= 6412 6361
imp 6413 83
all 6414
imp 6415 83
= 6354 6411
imp 6417 83
all 6418
imp 6419 83
+ 6371 3695
= 6374 6421
imp 6422 83
all 6423
imp 6424 83
+ 6421 1
= 6426 5
imp 6427 83
all 6428
imp 6429 83
imp 6430 6389
imp 6425 6431
+ 477 469
spec 6406 6433 6408
spec 6432 481 6434
+ 6351 469
+ 6436 1
= 6437 6411
imp 6438 83
all 6439
imp 6440 83
= 6354 6436
imp 6442 83
all 6443
imp 6444 83
+ 6371 472
= 6374 6446
imp 6447 83
all 6448
imp 6449 83
+ 6446 1
= 6451 5
imp 6452 83
all 6453
imp 6454 83
imp 6455 6389
imp 6450 6456
+ 477 227
spec 6406 6458 6408
spec 6457 6433 6459
= 6407 6458
= 6353 1
imp 6462 6389
spec 109 6407 953
spec 6463 6458 6464
= 1 6436
addS 477 111
law 6467
refl 6458
law 6469
subst 6466 6458 6407 6468 6470
mp 6461 6465 6471
mp 6445 6460 6472
+ 6351 1
= 6474 6351
imp 6475 83
all 6476
imp 6477 83
+ 6371 1
= 6479 6371
imp 6480 83
all 6481
imp 6482 83
+ 6371 5
= 6451 6484
imp 6485 83
all 6486
imp 6487 83
imp 6327 6488
imp 6483 6489
+ 6392 1
= 6491 6392
imp 6492 83
all 6493
imp 6494 83
+ 6392 17
+ 6496 1
+ 6392 5
= 6497 6498
imp 6499 83
all 6500
imp 6501 83
imp 107 6502
imp 6495 6503
all 6504
s 3436
* 6506 471
+ 6507 1
= 6508 111
imp 6509 83
all 6510
imp 6511 83
+ 6507 17
+ 6513 1
= 6514 134
imp 6515 83
all 6516
imp 6517 83
imp 107 6518
imp 6512 6519
all 6520
all 6521
spec 143 477 953
spec 6522 477 6523
spec 6505 227 6524
spec 6490 469 6525
spec 91 477 953
mp 6478 6526 6527
mp 476 6528 953
mp 6441 6473 6529
mp 6420 6435 6530
+ 6360 1
= 6532 6361
imp 6533 83
all 6534
imp 6535 83
= 6412 6360
imp 6537 83
all 6538
imp 6539 83
= 6426 6375
imp 6541 83
all 6542
imp 6543 83
+ 6375 1
= 6545 5
imp 6546 83
all 6547
imp 6548 83
imp 6549 6430
imp 6544 6550
+ 6392 6236
+ 6552 1
= 6553 17
imp 6554 83
all 6555
imp 6556 83
= 6553 5
imp 6558 83
all 6559
imp 6560 83
imp 107 6561
imp 6557 6562
all 6563
spec 124 6433 953
spec 6564 480 6565
spec 6551 481 6566
* 472 167
+ 6568 1
= 6569 6360
imp 6570 83
all 6571
imp 6572 83
= 6412 6568
imp 6574 83
all 6575
imp 6576 83
* 3695 227
= 6426 6578
imp 6579 83
all 6580
imp 6581 83
+ 6578 1
= 6583 5
imp 6584 83
all 6585
imp 6586 83
imp 6587 6430
imp 6582 6588
* 469 6
spec 6564 6590 6565
spec 6589 480 6591
= 6433 6590
= 6411 1
imp 6594 6430
spec 109 6433 953
spec 6595 6590 6596
= 1 6568
mulS 469 5
law 6599
refl 6590
law 6601
subst 6598 6590 6433 6600 6602
mp 6593 6597 6603
mp 6577 6592 6604
= 3673 472
imp 6606 83
all 6607
imp 6608 83
= 3696 3695
imp 6610 83
all 6611
imp 6612 83
* 3695 5
= 6583 6614
imp 6615 83
all 6616
imp 6617 83
imp 2732 6618
imp 6613 6619
= 6237 6236
imp 6621 83
all 6622
imp 6623 83
* 6236 17
+ 6625 1
* 6236 5
= 6626 6627
imp 6628 83
all 6629
imp 6630 83
imp 107 6631
imp 6624 6632
all 6633
+ 6506 1
= 6635 111
imp 6636 83
all 6637
imp 6638 83
* 6506 17
+ 6640 1
= 6641 147
imp 6642 83
all 6643
imp 6644 83
imp 107 6645
imp 6639 6646
all 6647
all 6648
spec 156 469 953
spec 6649 469 6650
spec 6634 6 6651
spec 6620 1 6652
spec 91 469 953
mp 6609 6653 6654
mp 185 6655 953
mp 6573 6605 6656
mp 6540 6567 6657
= 481 481
spec 6534 17 953
refl 481
law 6661
mp 6659 6660 6662
intro 6663
mp 6536 6658 6664
mp 6416 6531 6665
mp 6370 6410 6666
= 481 478
= 6361 1
imp 6669 6385
spec 109 481 953
spec 6670 478 6671
= 1 6352
refl 478
law 6674
subst 6673 478 471 953 6675
subst 6669 471 478 6676 953
mp 6668 6672 6677
mp 6366 6667 6678
mp 6358 6359 6679
intro 6680
mp 185 6681 2766
intro 6682
dne 6683
intro 6684
intro 6685
intro 6686
gen 6687
gen 6688
gen 6689
gen 6690
gen 6691
gen 6692
mp 491 6350 6693
intro 6694
imp 355 83
spec 209 1 953
spec 208 5 6697
imp 5045 4890
spec 205 5 953
spec 6699 1 6700
mp 199 6701 953
mp 203 6698 6702
spec 5674 1 5675
subst 355 1 5 953 2312
mp 103 6704 6705
mp 107 953 6706
intro 6707
mp 6696 6703 6708
intro 6709
gen 6710
gen 6711
mp 468 6695 6712
intro 6713
= 643 4953
imp 6715 83
all 6716
imp 6717 83
imp 6718 83
all 6719
imp 6720 83
= 1431 3971
imp 6722 83
all 6723
imp 6724 83
imp 6725 83
all 6726
imp 6727 83
spec 6726 1 953
= 445 443
spec 6716 5 953
+ 126 3678
= 1 6732
refl 443
law 6734
subst 6733 443 445 953 6735
mp 6730 6731 6736
intro 6737
mp 6718 6729 6738
intro 6739
mp 6728 953 6740
intro 6741
gen 6742
mp 448 953 6743
intro 6744
dne 6745
mp 6721 953 6746
intro 6747
gen 6748
mp 451 953 6749
intro 6750
dne 6751
intro 6752
gen 6753
gen 6754
gen 6755
mp 465 6714 6756
intro 6757
= 444 111
imp 6759 83
all 6760
imp 6761 83
+ 111 145
= 444 6763
imp 6764 83
all 6765
imp 6766 83
= 444 145
imp 6768 83
all 6769
imp 6770 83
= 565 1472
imp 6772 83
all 6773
imp 6774 83
= 565 126
imp 6776 83
all 6777
imp 6778 83
imp 6775 6779
imp 5183 6780
= 731 18
imp 6782 83
all 6783
imp 6784 83
= 731 17
imp 6786 83
all 6787
imp 6788 83
imp 6785 6789
imp 5224 6790
all 6791
spec 424 111 953
spec 6792 17 6793
spec 6781 147 6794
= 147 147
spec 6769 5 953
refl 147
law 6798
mp 6796 6797 6799
intro 6800
mp 6771 6795 6801
= 309 426
spec 6765 1 953
= 442 1
= 1 6763
refl 426
law 6807
subst 6806 426 427 953 6808
+ 0 442
= 1 6810
= 6810 1
+ 0 5449
spec 3 5449 953
= 6810 2
* 1 126
= 444 6816
spec 66 111 953
spec 6817 1 6818
refl 427
law 6820
subst 6815 309 5449 6819 6821
subst 6812 6813 5449 6814 6822
subst 6811 427 5449 6823 6821
subst 6805 5449 427 6824 6819
subst 6805 427 426 6809 6825
mp 6803 6804 6826
intro 6827
mp 6767 6802 6828
mp 6762 953 6829
intro 6830
gen 6831
mp 430 953 6832
intro 6833
dne 6834
mp 407 953 6835
intro 6836
gen 6837
mp 433 953 6838
intro 6839
dne 6840
intro 6841
gen 6842
gen 6843
mp 441 6758 6844
intro 6845
= 309 4982
imp 6847 83
all 6848
imp 6849 83
= 444 17
imp 6851 83
all 6852
imp 6853 83
= 444 18
imp 6855 83
all 6856
imp 6857 83
imp 6858 3535
imp 6854 6859
= 565 17
imp 6861 83
all 6862
imp 6863 83
= 565 18
imp 6865 83
all 6866
imp 6867 83
imp 6868 5183
imp 6864 6869
all 6870
spec 419 17 953
spec 6871 1 6872
spec 6860 5 6873
mp 415 6874 953
spec 2570 1 2571
subst 3535 8 13 6876 953
mp 6850 6875 6877
intro 6878
intro 6879
gen 6880
gen 6881
gen 6882
mp 425 6846 6883
intro 6884
= 444 596
imp 6886 83
all 6887
= 565 111
imp 6889 83
all 6890
imp 6891 83
+ 1192 1
= 6893 126
imp 6894 83
all 6895
imp 6896 83
refl 17
law 6898
subst 307 17 0 953 6899
spec 86 126 953
subst 5224 0 17 6900 6901
intro 6902
= 112 0
imp 6904 83
all 6905
imp 6906 83
spec 402 17 953
+ 0 126
= 1469 6909
imp 6910 83
all 6911
imp 6912 83
+ 0 5
= 1473 6914
imp 6915 83
all 6916
imp 6917 83
= 127 0
imp 6919 83
all 6920
imp 6921 83
imp 6918 6922
+ 5152 1
= 6924 18
imp 6925 83
all 6926
imp 6927 83
imp 6928 5600
all 6929
spec 165 17 953
spec 6930 0 6931
spec 6923 111 6932
= 6893 6909
imp 6934 83
all 6935
imp 6936 83
= 1469 1192
imp 6938 83
all 6939
imp 6940 83
= 5098 1217
imp 6942 83
all 6943
imp 6944 83
+ 1217 1
= 6946 5
imp 6947 83
all 6948
imp 6949 83
imp 6950 5110
imp 6945 6951
+ 0 111
spec 5125 596 5126
spec 6952 6953 6954
= 564 596
= 1440 1
imp 6957 5110
spec 109 564 953
spec 6958 596 6959
= 1 1192
refl 596
law 6962
subst 6961 596 564 1492 6963
mp 6956 6960 6964
mp 6941 6955 6965
= 127 6909
imp 6967 83
all 6968
imp 6969 83
= 6946 471
imp 6971 83
all 6972
imp 6973 83
imp 5140 6950
imp 6974 6975
+ 728 471
+ 6977 1
= 6978 17
imp 6979 83
all 6980
imp 6981 83
= 6978 5
imp 6983 83
all 6984
imp 6985 83
imp 107 6986
imp 6982 6987
all 6988
spec 124 596 953
spec 6989 111 6990
spec 6976 6953 6991
mp 6897 6992 953
= 111 6953
imp 3689 5140
spec 109 111 953
spec 6995 6953 6996
= 1 6909
spec 3 111 953
refl 6953
law 7000
subst 6998 6953 111 6999 7001
mp 6994 6997 7002
mp 6970 6993 7003
mp 6937 6966 7004
mp 6913 6933 7005
mp 6907 6908 7006
mp 264 6903 7007
intro 7008
= 3684 126
imp 7010 83
all 7011
imp 7012 83
= 6893 562
imp 7014 83
all 7015
imp 7016 83
= 6946 1417
imp 7018 83
all 7019
imp 7020 83
+ 1417 1
= 7022 5
imp 7023 83
all 7024
imp 7025 83
imp 7026 6950
imp 7021 7027
spec 6989 444 6990
spec 7028 111 7029
= 596 444
= 1192 1
imp 7032 6950
spec 109 596 953
spec 7033 444 7034
= 1 562
refl 444
law 7037
subst 7036 444 596 953 7038
mp 7031 7035 7039
mp 7017 7030 7040
= 5705 126
imp 7042 83
all 7043
imp 7044 83
= 3684 3678
imp 7046 83
all 7047
imp 7048 83
= 7022 3701
imp 7050 83
all 7051
imp 7052 83
+ 3701 1
= 7054 5
imp 7055 83
all 7056
imp 7057 83
imp 7058 7026
imp 7053 7059
+ 1670 1
= 7061 17
imp 7062 83
all 7063
imp 7064 83
= 7061 5
imp 7066 83
all 7067
imp 7068 83
imp 107 7069
imp 7065 7070
all 7071
spec 124 444 953
spec 7072 442 7073
spec 7060 111 7074
= 4504 728
imp 7076 83
all 7077
imp 7078 83
= 7022 729
imp 7080 83
all 7081
imp 7082 83
imp 107 7083
imp 7079 7084
= 4750 1405
imp 7086 83
all 7087
imp 7088 83
+ 4463 1
= 7090 1406
imp 7091 83
all 7092
imp 7093 83
imp 107 7094
imp 7089 7095
all 7096
= 4805 111
imp 7098 83
all 7099
imp 7100 83
+ 4460 1
= 7102 147
imp 7103 83
all 7104
imp 7105 83
imp 107 7106
imp 7101 7107
all 7108
all 7109
spec 156 126 953
spec 7110 126 7111
spec 7097 1 7112
spec 7085 5 7113
spec 91 126 953
mp 5150 7114 7115
mp 203 7116 6702
mp 7049 7075 7117
= 442 111
= 3678 1
imp 7120 7058
spec 109 442 953
spec 7121 111 7122
mp 7119 7123 953
mp 7045 7118 7124
mp 7013 7041 7125
mp 6897 7009 7126
mp 6892 953 7127
intro 7128
= 731 126
imp 7130 83
all 7131
imp 7132 83
spec 7131 1 953
= 4953 1192
= 1490 1462
= 729 126
imp 7136 7137
+ 1 4463
= 7139 13
= 4463 5
imp 7140 7141
all 7142
spec 46 565 953
spec 7143 111 7144
spec 7138 126 7145
= 730 1
+ 3678 565
+ 3701 729
= 7149 1
* 471 25
* 728 134
= 7152 1
= 7152 731
refl 7151
law 7155
subst 7154 25 5 953 7156
subst 7153 562 1192 953 7157
= 1 7152
* 728 112
+ 3701 731
= 7160 7161
* 1405 8
+ 1406 1408
= 7163 7164
all 7165
spec 74 471 953
spec 7166 17 7167
spec 7162 1 7168
subst 7159 7151 7148 7169 7156
subst 7150 7151 1192 7158 7170
= 730 1490
= 1 3701
refl 3678
law 7174
subst 7173 3678 126 953 7175
refl 4953
law 7177
subst 7172 126 3678 7176 7178
subst 7147 7148 1192 7171 7179
mp 7135 7146 7180
mp 6889 7134 7181
intro 7182
mp 7133 953 7183
intro 7184
gen 7185
mp 106 953 7186
intro 7187
dne 7188
mp 6892 953 7189
intro 7190
mp 199 7129 7191
intro 7192
dne 7193
mp 6892 953 7194
intro 7195
gen 7196
mp 6888 953 7197
intro 7198
dne 7199
mp 6854 953 7200
intro 7201
gen 7202
mp 406 953 7203
intro 7204
dne 7205
intro 7206
intro 7207
gen 7208
gen 7209
gen 7210
mp 420 6885 7211
intro 7212
spec 213 1 953
spec 212 0 7214
mp 401 7215 953
mp 96 7216 5615
intro 7217
gen 7218
mp 403 7213 7219
intro 7220
spec 1767 1 953
subst 327 5 383 953 2336
= 2660 1
= 2663 1
+ 1 55
= 2666 8
spec 56 1 953
refl 7226
law 7229
subst 7227 55 1 7228 7230
+ 1 2515
= 2663 7232
refl 2555
law 7234
subst 7233 55 1 7228 7235
subst 7225 7226 383 7231 7236
spec 2556 1 2562
subst 7224 2555 383 7237 7238
= 843 64
subst 7240 353 2151 2168 2849
subst 2769 2554 383 7239 7241
subst 2769 383 5 7223 7242
mp 388 7222 7243
intro 7244
mp 1769 953 7245
intro 7246
gen 7247
mp 386 953 7248
intro 7249
dne 7250
intro 7251
mp 392 953 7252
spec 884 1 953
subst 2847 365 5 953 2849
subst 513 365 383 7242 7255
mp 384 7254 7256
intro 7257
mp 886 953 7258
intro 7259
gen 7260
mp 390 953 7261
intro 7262
dne 7263
intro 7264
mp 393 7253 7265
intro 7266
gen 7267
mp 397 7221 7268
intro 7269
= 8 51
imp 7271 83
all 7272
imp 7273 83
spec 212 51 7214
spec 351 1 953
spec 350 51 7276
mp 374 953 953
intro 7278
intro 7279
mp 376 953 7280
intro 7281
dne 7282
spec 225 51 953
mp 360 7283 7284
mp 364 953 953
intro 7286
intro 7287
mp 372 7285 7288
intro 7289
dne 7290
mp 364 7277 7291
mp 7274 7275 7292
mp 219 7293 5620
intro 7294
intro 7295
gen 7296
gen 7297
mp 382 7270 7298
intro 7299
+ 2573 1
= 7301 929
imp 7302 83
all 7303
imp 7304 83
= 1473 18
imp 7306 83
all 7307
imp 7308 83
imp 7309 5075
all 7310
spec 165 5 953
spec 7311 1 7312
spec 163 51 7313
= 168 929
imp 7315 83
all 7316
imp 7317 83
= 7301 167
imp 7319 83
all 7320
imp 7321 83
+ 111 51
+ 7323 1
= 7324 227
imp 7325 83
all 7326
imp 7327 83
= 7324 5
imp 7329 83
all 7330
imp 7331 83
imp 2732 7332
imp 7328 7333
+ 126 51
+ 7335 1
= 7336 17
imp 7337 83
all 7338
imp 7339 83
= 7336 5
imp 7341 83
all 7342
imp 7343 83
imp 107 7344
imp 7340 7345
all 7346
spec 124 929 953
spec 7347 6 7348
spec 7334 967 7349
= 929 6
imp 2575 7332
spec 109 929 953
spec 7352 6 7353
= 1 167
refl 6
law 7356
subst 7355 6 2469 2592 7357
subst 2575 2469 6 7358 2572
mp 7351 7354 7359
mp 7322 7350 7360
= 7 929
imp 7362 83
all 7363
imp 7364 83
imp 185 2732
imp 6143 7366
spec 4930 192 4931
spec 7367 967 7368
mp 172 7369 953
= 192 967
= 6 1
imp 7372 185
spec 109 192 953
spec 7373 967 7374
= 1 929
spec 15 1 953
spec 14 51 7377
refl 967
law 7379
subst 7376 967 215 7378 7380
= 929 1
s 2175
= 2577 192
add0 1
law 7385
refl 7383
law 7387
subst 7384 2175 1 7386 7388
addS 1 0
law 7390
subst 7382 7383 192 7389 7391
subst 7376 967 192 7392 7380
subst 7372 967 215 7378 7393
subst 7372 215 967 7381 7394
mp 7371 7375 7395
mp 7365 7370 7396
mp 7318 7361 7397
mp 7305 7314 7398
intro 7399
gen 7400
gen 7401
mp 352 7300 7402
intro 7403
= 250 126
imp 7405 83
imp 249 7406
imp 7407 83
imp 7408 83
all 7409
imp 7410 83
imp 7411 83
all 7412
imp 7413 83
imp 219 7414
spec 262 5 953
spec 7415 1 7416
mp 219 7417 5620
imp 321 83
all 7419
imp 7420 83
imp 5800 83
all 7422
imp 7423 83
spec 7422 1 953
imp 280 5800
imp 511 5826
all 7427
imp 5920 5853
all 7429
all 7430
spec 325 111 953
spec 7431 17 7432
spec 7428 5 7433
spec 7426 1 7434
mp 254 7435 953
mp 321 7425 7436
intro 7437
mp 7424 953 7438
intro 7439
gen 7440
mp 256 953 7441
intro 7442
dne 7443
mp 7421 953 7444
intro 7445
gen 7446
mp 259 7418 7447
intro 7448
dne 7449
mp 347 953 7450
intro 7451
= 5 5
imp 190 7453
+ 59 17
= 7455 17
imp 7456 83
all 7457
imp 7458 83
imp 7459 83
imp 185 7460
imp 7461 83
imp 219 7462
imp 7463 83
imp 7454 7464
imp 7465 83
spec 345 5 953
intro 2336
mp 7454 953 7468
spec 2954 1 2955
mp 219 7470 953
mp 2952 7471 5265
intro 7472
dne 7473
intro 7474
mp 7463 7469 7475
intro 7476
mp 7466 7467 7477
intro 7478
mp 347 953 7479
intro 7480
mp 191 7452 7481
intro 7482
dne 7483
gen 7484
gen 7485
mp 349 7404 7486
intro 7487
spec 2954 17 2955
= 215 167
imp 7490 83
all 7491
imp 7492 83
imp 185 219
imp 7493 7494
spec 3178 192 3179
spec 7495 17 7496
spec 3186 1 3187
mp 96 7498 5615
mp 225 7497 7499
mp 249 953 953
intro 7501
intro 7502
mp 253 953 7503
intro 7504
dne 7505
mp 249 7500 7506
mp 270 7489 7507
mp 3890 7508 6900
intro 7509
dne 7510
intro 7511
mp 308 953 7512
mp 249 953 7506
spec 312 5 953
mp 253 953 5935
intro 7516
dne 7517
mp 251 7515 7518
intro 7519
mp 314 7514 7520
intro 7521
intro 7522
mp 318 7513 7523
intro 7524
intro 7525
gen 7526
gen 7527
gen 7528
gen 7529
mp 326 7488 7530
intro 7531
imp 5739 83
imp 511 83
all 7534
imp 7535 83
imp 3292 7536
imp 7537 83
imp 3288 7538
imp 7539 83
imp 7540 83
all 7541
imp 7542 83
spec 7541 5 953
imp 280 5910
imp 511 5814
all 7546
imp 5920 5840
all 7548
all 7549
spec 291 111 953
spec 7550 17 7551
spec 7547 5 7552
spec 7545 1 7553
mp 254 7554 953
mp 287 7544 7555
intro 7556
mp 7543 953 7557
intro 7558
gen 7559
mp 256 953 7560
intro 7561
dne 7562
mp 7533 953 7563
intro 7564
gen 7565
mp 259 7418 7566
intro 7567
dne 7568
mp 304 953 7569
intro 7570
imp 190 3564
+ 3619 1
= 7573 17
imp 7574 83
imp 332 7575
imp 7576 83
imp 7577 83
all 7578
imp 7579 83
imp 219 7580
imp 7581 83
imp 7572 7582
imp 7583 83
spec 302 0 953
mp 7572 953 3616
mp 7581 7586 7475
intro 7587
mp 7584 7585 7588
intro 7589
mp 304 953 7590
intro 7591
mp 191 7571 7592
intro 7593
dne 7594
gen 7595
gen 7596
mp 306 7532 7597
intro 7598
mp 266 953 7512
spec 281 1 953
mp 254 7601 953
intro 7602
intro 7603
mp 284 7600 7604
intro 7605
intro 7606
gen 7607
gen 7608
gen 7609
gen 7610
mp 292 7599 7611
intro 7612
spec 220 1 953
mp 219 7614 953
imp 5733 83
all 7616
imp 7617 83
imp 5745 83
all 7619
imp 7620 83
subst 327 5 192 953 2336
= 7 167
imp 7623 83
all 7624
imp 7625 83
+ 6163 5
= 7627 126
imp 7628 83
all 7629
imp 7630 83
imp 7631 83
imp 7626 7632
imp 7633 83
imp 7634 83
all 7635
spec 244 1 953
spec 243 17 7637
= 7 469
imp 7639 83
all 7640
imp 7641 83
+ 6174 1
= 7643 471
imp 7644 83
imp 7642 7645
imp 7646 83
imp 7647 83
all 7648
imp 7649 83
imp 7650 83
all 7651
imp 7652 83
= 7 472
imp 7654 83
all 7655
imp 7656 83
+ 477 1
= 7658 728
imp 7659 83
imp 7657 7660
imp 7661 83
imp 7662 83
all 7663
imp 7664 83
imp 7665 83
all 7666
imp 7667 83
spec 7666 1 953
= 168 227
imp 7670 83
all 7671
imp 7672 83
imp 7673 7629
imp 7674 83
spec 7648 5 953
mp 7673 953 953
mp 7628 7677 953
intro 7678
mp 7675 7676 7679
intro 7680
mp 7650 7669 7681
intro 7682
mp 7668 953 7683
intro 7684
gen 7685
mp 7630 953 7686
intro 7687
dne 7688
intro 7689
mp 7631 953 953
intro 7691
intro 7692
mp 7633 953 7693
intro 7694
dne 7695
mp 7631 7690 7696
intro 7697
mp 7626 953 953
intro 7699
intro 7700
mp 7633 953 7701
intro 7702
dne 7703
mp 7626 7698 7704
intro 7705
mp 7634 7706 953
mp 7653 953 7707
intro 7708
gen 7709
mp 7636 7638 7710
intro 7711
dne 7712
subst 7621 192 5 7622 7713
mp 7618 953 7714
intro 7715
gen 7716
mp 195 7615 7717
intro 7718
dne 7719
intro 7720
gen 7721
gen 7722
mp 263 7613 7723
intro 7724
= 233 167
imp 7726 83
all 7727
imp 7728 83
imp 7729 83
imp 231 7730
imp 7731 83
imp 7732 83
all 7733
imp 7734 83
imp 243 7735
all 7736
= 7627 0
imp 7738 83
all 7739
imp 7740 83
imp 7741 83
imp 7626 7742
imp 7743 83
imp 7744 83
all 7745
imp 7746 83
ind 243
+ 58 0
= 7749 0
imp 7750 83
all 7751
imp 7752 83
imp 7753 83
imp 225 7754
imp 7755 83
spec 7745 0 953
spec 225 1 953
mp 225 953 7758
* 192 0
+ 7760 0
= 7761 0
spec 7751 0 953
* 6 0
+ 7764 0
= 7765 1
mul0 192
law 7767
add0 7760
law 7769
subst 7766 7760 0 7768 7770
mp 7762 7763 7771
intro 7772
mp 7753 7759 7773
intro 7774
mp 7756 7757 7775
intro 7776
mp 7747 7748 7777
+ 480 5
= 7779 227
imp 7780 83
all 7781
imp 7782 83
imp 7783 83
imp 7642 7784
imp 7785 83
imp 7786 83
all 7787
imp 7788 83
mp 237 953 953
intro 7790
intro 7791
mp 239 953 7792
intro 7793
dne 7794
* 472 1
+ 7796 5
= 7797 469
imp 7798 83
all 7799
imp 7800 83
imp 7801 83
imp 7657 7802
imp 7803 83
imp 7804 83
all 7805
imp 7806 83
= 6 227
imp 7808 83
s 167
+ 7810 1
= 7811 469
imp 7812 83
all 7813
imp 7814 83
+ 480 167
= 7816 227
imp 7817 83
all 7818
imp 7819 83
imp 7820 83
imp 7815 7821
imp 7822 83
spec 7805 6 953
= 168 469
imp 7825 83
all 7826
imp 7827 83
imp 2569 83
s 227
+ 7830 1
= 7831 5
imp 7832 83
all 7833
imp 7834 83
imp 7829 7835
imp 2732 7836
spec 209 6 953
spec 7837 227 7838
mp 7828 7839 953
mp 7809 7840 953
mp 7815 953 7841
+ 232 6
= 7843 167
spec 7818 1 953
+ 477 167
= 7846 1
s 233
+ 477 17
s 7849
= 7850 192
refl 7848
law 7852
subst 7851 233 17 953 7853
addS 232 5
law 7855
subst 7847 7848 167 7854 7856
mp 7844 7845 7857
intro 7858
mp 7820 7842 7859
intro 7860
mp 7823 7824 7861
intro 7862
mp 7807 953 7863
intro 7864
+ 480 0
= 7866 227
imp 7867 83
all 7868
imp 7869 83
imp 7870 83
imp 3169 7871
imp 7872 83
spec 7805 0 953
spec 225 111 953
mp 3169 953 7875
* 227 192
+ 7877 0
= 7878 167
spec 7868 192 953
+ 6590 0
= 7881 1
+ 232 227
= 6433 1
+ 64 1
+ 64 167
= 7885 7886
= 1 469
subst 7355 6 227 953 7357
refl 227
law 7890
subst 7888 227 6 7889 7891
+ 58 6
refl 7893
law 7894
subst 7887 6 227 7892 7895
subst 7884 7843 167 7857 7896
mulS 227 1
law 7898
add0 7877
law 7900
subst 7882 7877 7883 7899 7901
subst 7882 7883 167 7897 7902
mp 7879 7880 7903
intro 7904
mp 7870 7876 7905
intro 7906
mp 7873 7874 7907
intro 7908
mp 7807 953 7909
intro 7910
mp 7809 7865 7911
intro 7912
dne 7913
mp 7807 953 7914
intro 7915
gen 7916
mp 236 7795 7917
intro 7918
dne 7919
intro 7920
mp 231 953 953
intro 7922
intro 7923
mp 239 953 7924
intro 7925
dne 7926
mp 231 7921 7927
mp 7789 953 7928
intro 7929
gen 7930
mp 242 953 7931
intro 7932
dne 7933
intro 7934
gen 7935
mp 7737 7778 7936
gen 7937
mp 245 7725 7938
intro 7939
gen 7499
mp 226 7940 7941
intro 7942
spec 197 1 953
mp 191 7944 7473
intro 7945
gen 7946
mp 221 7943 7947
intro 7948
spec 4930 1 4931
spec 4984 5 7950
imp 514 2732
imp 120 7952
spec 209 5 953
spec 7953 1 7954
mp 107 7955 953
mp 186 7956 953
mp 185 7951 7957
mp 203 7958 953
mp 5009 5010 7959
intro 7960
dne 7961
intro 7962
intro 7963
gen 7964
gen 7965
mp 214 7949 7966
intro 7967
mp 191 7944 953
= 470 111
imp 7970 83
all 7971
imp 7972 83
spec 7971 1 953
+ 469 5
= 7975 1
= 1 132
refl 134
law 7978
subst 7977 134 17 953 7979
subst 307 17 134 7980 6899
= 7975 127
+ 51 1522
+ 111 192
+ 126 6
= 1 7985
= 7985 1
+ 111 215
+ 126 2469
= 7989 1
+ 51 112
+ 51 1472
= 7992 215
spec 1463 1 1464
refl 7991
law 7995
subst 7993 112 1522 7994 7996
+ 126 215
+ 51 127
= 7998 7999
+ 471 8
+ 5 1553
= 8001 8002
all 8003
spec 34 111 953
spec 8004 51 8005
spec 8000 1 8006
subst 7990 7991 7983 7997 8007
= 7985 127
refl 7984
law 8010
subst 8009 192 215 7394 8011
subst 7987 7988 7983 8008 8012
subst 7986 7984 7983 8013 8011
+ 51 111
+ 8015 1
+ 51 126
+ 8017 5
= 8018 1
+ 8017 1
= 8020 7999
spec 2500 111 2501
spec 8021 1 8022
subst 8019 7991 7983 7997 8023
= 7975 13
= 469 1
spec 1463 51 1464
= 1 7335
= 7335 1
s 4349
s 5392
= 8031 192
refl 8030
law 8033
subst 8032 4349 111 4351 8034
addS 111 0
law 8036
subst 8029 8030 227 8035 8037
refl 7323
law 8039
subst 8028 7323 227 8038 8040
subst 8026 7323 8015 8027 8041
refl 492
law 8043
subst 8025 227 8015 8042 8044
subst 7976 8016 7983 8024 8045
subst 7976 7983 7984 8014 8046
subst 7982 192 5 7622 8047
subst 7976 134 17 7981 8048
mp 3034 7974 8049
intro 8050
mp 7973 953 8051
intro 8052
gen 8053
mp 195 7969 8054
intro 8055
dne 8056
mp 3037 953 8057
intro 8058
= 111 112
subst 8060 0 1 5265 5271
subst 5257 25 5 953 8061
mp 37 953 8062
intro 8063
dne 8064
mp 3037 953 8065
intro 8066
mp 191 8059 8067
intro 8068
dne 8069
mp 3037 953 8070
intro 8071
gen 8072
mp 106 953 8073
intro 8074
dne 8075
intro 8076
intro 8077
gen 8078
gen 8079
mp 210 7968 8080
intro 8081
imp 185 83
= 8 167
imp 8084 83
all 8085
imp 8086 83
imp 8083 8087
all 8088
imp 205 8089
all 8090
imp 96 83
imp 8092 401
all 8093
ind 205
mp 96 953 5615
intro 8096
dne 8097
intro 8098
gen 8099
mp 8094 8095 8100
= 25 227
imp 8102 83
all 8103
imp 8104 83
= 8 469
imp 8106 83
all 8107
imp 8108 83
spec 174 1 953
spec 173 17 8110
imp 4921 83
imp 8112 6152
spec 8113 1 953
imp 4921 6111
spec 174 17 953
spec 8115 1 8116
mp 120 8117 953
subst 3173 192 5 7622 8118
mp 3037 953 8119
intro 8120
mp 5045 8114 8121
mp 4890 8111 8122
subst 8109 192 5 7622 8123
mp 8105 953 8124
intro 8125
gen 8126
mp 195 7969 8127
intro 8128
dne 8129
mp 8087 953 8130
intro 8131
= 8 227
imp 8133 83
all 8134
imp 8135 83
spec 96 6 953
subst 8136 0 1 5265 8137
mp 8087 953 8138
intro 8139
mp 191 8132 8140
intro 8141
dne 8142
intro 8143
gen 8144
intro 8145
gen 8146
mp 8091 8101 8147
mp 206 8082 8148
intro 8149
= 192 0
imp 8151 83
= 6 192
imp 8153 83
all 8154
imp 8155 83
imp 8152 8156
imp 197 8157
all 8158
imp 3564 83
= 0 192
imp 8161 83
all 8162
imp 8163 83
imp 8160 8164
ind 197
mp 3564 953 3615
intro 8167
dne 8168
intro 8169
mp 8165 8166 8170
= 192 192
spec 8154 1 953
refl 192
law 8174
mp 8172 8173 8175
intro 8176
intro 8177
intro 8178
gen 8179
mp 8159 8171 8180
mp 198 8150 8181
intro 8182
mp 185 7951 953
spec 109 1 953
spec 108 5 8185
mp 355 8186 4320
mp 203 8184 8187
mp 5009 5010 8188
intro 8189
intro 8190
gen 8191
gen 8192
mp 189 8183 8193
intro 8194
nz 1
law 8196
+ 5 192
= 8198 2576
+ 1 6
= 8200 2175
= 6 0
imp 8201 8202
+ 1 167
= 8204 13
= 167 5
imp 8205 8206
all 8207
spec 46 192 953
spec 8208 0 8209
spec 8203 5 8210
+ 17 6
= 8212 1
+ 167 5
= 8214 1
subst 8215 5 2576 5363 953
+ 51 13
= 1 8214
+ 2471 5
= 8219 1
+ 51 18
= 8221 215
refl 2498
law 8223
subst 8222 8 13 6876 8224
spec 2496 1 2502
subst 8220 2498 8217 8225 8226
= 8214 13
refl 7
law 8229
subst 8228 6 2469 2592 8230
subst 8215 2497 8217 8227 8231
subst 8218 7 8217 8232 8230
+ 5 215
+ 17 2469
= 8235 1
spec 2484 1 2490
subst 8236 2498 8217 8225 8237
= 8212 25
refl 8198
law 8240
subst 8239 192 215 7394 8241
subst 8213 8234 8217 8238 8242
subst 8213 8217 7 8233 8243
subst 8213 7 2576 8216 8244
mp 8199 8211 8245
mp 8151 8197 8246
mp 83 953 8247
intro 8248
gen 8249
mp 178 953 8250
intro 8251
dne 8252
intro 8253
gen 8254
mp 181 8195 8255
intro 8256
spec 6141 1 953
+ 227 5
= 8259 192
subst 327 5 25 5243 2336
= 8259 1
+ 51 42
s 25
s 134
= 1 8265
= 8265 1
+ 42 51
+ 623 51
= 8269 1
+ 1 2471
= 8234 2498
spec 34 1 953
spec 33 51 8273
spec 8272 17 8274
+ 1 2573
+ 5 7323
= 8277 8
spec 4549 51 4550
refl 8276
law 8280
subst 8278 2573 2471 8279 8281
= 5011 2486
spec 23 1 953
spec 22 17 8284
spec 8283 51 8285
subst 8270 8276 8271 8282 8286
subst 8270 8271 8263 8275 8287
s 42
= 1 8269
+ 42 0
s 8291
+ 623 0
s 8293
= 8294 192
add0 42
law 8296
refl 8292
law 8298
subst 8295 8291 42 8297 8299
addS 42 0
law 8301
subst 8270 8292 8289 8300 8302
refl 8268
law 8304
subst 8290 8268 8289 8303 8305
= 8265 192
refl 8264
law 8308
subst 8307 25 42 4551 8309
subst 8267 8289 8268 8306 8310
subst 8267 8268 8263 8288 8311
subst 8266 8264 8263 8312 8309
+ 8015 5
= 8314 1
+ 51 134
= 8316 215
refl 2483
law 8318
subst 8317 25 42 4551 8319
= 8016 7991
spec 2500 17 2501
spec 8321 1 8322
subst 8315 2483 8263 8320 8323
= 8259 13
= 227 1
= 1 7323
= 7323 1
= 8030 192
refl 2579
law 8330
subst 8329 2578 17 4340 8331
addS 17 0
law 8333
subst 8328 2579 167 8332 8334
refl 2573
law 8336
subst 8327 2573 167 8335 8337
subst 8326 2573 2471 8279 8338
refl 168
law 8340
subst 8325 167 2471 8339 8341
subst 8262 2495 8263 8324 8342
subst 8262 8263 8264 8313 8343
subst 8260 25 5 8261 8344
mp 169 8258 8345
intro 8346
mp 6143 953 8347
intro 8348
gen 8349
mp 106 953 8350
intro 8351
dne 8352
intro 8353
gen 8354
gen 8355
mp 175 8257 8356
intro 8357
spec 129 1 953
+ 112 5
= 8360 18
= 1473 112
= 1472 111
imp 8362 8363
= 5151 8
= 1151 5
imp 8365 8366
all 8367
spec 40 112 953
spec 8368 17 8369
spec 8364 5 8370
+ 1472 17
= 8372 1
+ 1 623
+ 132 5
= 1 8375
= 8375 1
+ 561 5
= 8378 1
+ 5 1522
spec 2488 1 2489
spec 32 111 8381
+ 17 1472
= 8383 25
refl 2486
law 8385
subst 8384 112 1522 7994 8386
+ 17 127
= 5020 8388
spec 2624 111 2625
spec 8389 1 8390
subst 8379 2486 8380 8387 8391
subst 8379 8380 8374 8382 8392
= 8375 13
refl 158
law 8395
subst 8394 134 623 4840 8396
subst 8377 5011 8374 8393 8397
subst 8376 158 8374 8398 8396
+ 1522 5
+ 4895 17
= 8401 1
+ 1 134
+ 5 132
= 8404 8
refl 8403
law 8406
subst 8405 134 623 4840 8407
+ 4895 1
= 8409 1451
spec 22 111 8284
spec 8410 5 8411
subst 8402 8403 8374 8408 8412
= 8372 42
refl 8360
law 8415
subst 8414 112 1522 7994 8416
subst 8373 8400 8374 8413 8417
subst 8373 8374 158 8399 8418
subst 8373 158 18 953 8419
mp 8361 8371 8420
mp 113 8359 8421
intro 8422
mp 131 953 8423
intro 8424
gen 8425
mp 161 953 8426
intro 8427
dne 8428
intro 8429
gen 8430
gen 8431
gen 8432
mp 166 8358 8433
intro 8434
* 471 111
+ 8436 1
= 8437 145
imp 8438 83
all 8439
imp 8440 83
* 728 126
+ 8442 1
= 8443 8436
imp 8444 83
all 8445
imp 8446 83
* 5 111
+ 8448 444
+ 8436 8449
= 8450 145
spec 8445 8449 953
* 17 126
+ 8453 64
+ 8442 8454
= 8455 5449
= 1 5164
refl 5152
law 8458
subst 8457 5152 126 953 8459
subst 2286 126 5152 8460 6271
* 5164 5
+ 8453 8462
+ 8442 8463
* 5164 1
= 8464 8465
= 1 1472
refl 112
law 8468
subst 8467 112 17 953 8469
subst 307 17 112 8470 6899
= 8464 1
* 111 471
+ 8448 8473
+ 1434 8474
+ 64 8475
* 5152 112
* 5164 1472
= 1 8478
= 8478 1
* 4902 1522
+ 17 728
* 8482 4895
= 8483 1
+ 64 8448
+ 1434 8473
+ 8485 8486
* 5 17
+ 8488 8453
* 126 728
+ 1441 8490
+ 8489 8491
= 8492 1
+ 8448 8486
+ 64 8494
+ 8453 8491
+ 8488 8496
+ 8488 1
= 8497 8498
+ 8453 1446
+ 8453 1
+ 1441 8501
= 8500 8502
+ 8473 8
+ 8473 1
+ 5 8505
= 8504 8506
all 8507
spec 34 8448 953
spec 8508 1434 8509
spec 8503 8473 8510
refl 8495
law 8512
subst 8499 8494 8475 8511 8513
+ 8489 1
+ 8488 8501
= 8515 8516
* 17 111
+ 8518 5
+ 8519 1
+ 8518 8
= 8520 8521
all 8522
spec 23 64 953
spec 8523 8448 8524
spec 8517 8486 8525
subst 8493 8495 8476 8514 8526
* 5 1522
* 471 1522
+ 8528 8529
* 17 4895
* 728 4895
+ 8531 8532
= 8533 1
+ 8485 8529
+ 8489 8532
= 8536 8515
= 8532 1
+ 565 8436
+ 729 8442
= 8540 1
+ 1434 8436
+ 1441 8442
= 8543 1446
spec 1484 111 1485
refl 8542
law 8546
subst 8544 8436 8473 8545 8547
+ 1 8442
= 8540 8549
refl 8539
law 8551
subst 8550 565 1434 1486 8552
subst 8541 8542 8486 8548 8553
* 728 8
+ 729 731
= 8555 8556
spec 7166 1 7167
spec 8557 111 8558
subst 8538 8539 8486 8554 8559
refl 8535
law 8561
subst 8537 8529 8486 8560 8562
+ 1 8532
= 8533 8564
= 8531 1
+ 59 8448
+ 69 8453
+ 1 8453
= 8568 8569
= 70 2679
spec 66 5 953
spec 8571 1 8572
refl 8567
law 8574
subst 8570 59 64 8573 8575
* 111 8
+ 147 309
= 8577 8578
all 8579
spec 74 5 953
spec 8580 1 8581
spec 72 111 8582
subst 8566 8567 8485 8576 8583
refl 8530
law 8585
subst 8565 8528 8485 8584 8586
subst 8534 8535 8487 8563 8587
* 8482 1
+ 70 731
= 8589 8590
* 134 1
+ 309 59
= 8592 8593
all 8594
spec 80 5 953
spec 8595 471 8596
spec 8591 1522 8597
subst 8484 8530 8487 8588 8598
subst 8484 8487 8476 8527 8599
* 4902 112
* 8482 1472
= 8602 8589
refl 8601
law 8604
subst 8603 112 1522 7994 8605
* 1 1472
= 8478 8607
spec 4621 5 4622
refl 8477
law 8610
subst 8608 5152 4902 8609 8611
subst 8480 8601 8481 8606 8612
subst 8480 8481 8476 8600 8613
subst 8479 8477 8476 8614 8611
+ 1434 8448
+ 64 8616
+ 8473 8617
+ 1441 8453
+ 8488 8619
+ 8490 8620
= 8621 1
+ 8473 8616
+ 64 8623
+ 8490 8619
+ 8488 8625
= 8626 8498
= 8625 1
+ 8473 8448
+ 1434 8629
+ 8490 8453
+ 1441 8631
= 8632 1446
+ 8490 1
+ 1 8490
= 8634 8635
spec 15 8473 953
spec 8636 8448 8637
refl 8630
law 8639
subst 8633 8629 8474 8638 8640
+ 8490 1446
+ 1441 8634
= 8642 8643
* 471 1405
+ 8645 8
+ 8645 1
+ 5 8647
= 8646 8648
all 8649
spec 34 8473 953
spec 8650 1434 8651
spec 8644 8448 8652
subst 8628 8630 8475 8641 8653
refl 8624
law 8655
subst 8627 8623 8475 8654 8656
+ 8490 8498
+ 8488 8634
= 8658 8659
spec 8650 64 8651
spec 8660 8616 8661
subst 8622 8624 8476 8657 8662
* 5152 1
+ 8448 8664
+ 8473 8665
+ 8490 8463
= 8667 8634
= 8463 1
+ 64 1434
+ 8448 8670
+ 8488 1441
+ 8453 8672
= 8673 1
+ 8448 1434
+ 64 8675
+ 8453 1441
+ 8488 8677
= 8678 8498
= 8501 8569
spec 15 8448 953
spec 8680 1434 8681
refl 8676
law 8683
subst 8679 8675 8616 8682 8684
+ 8453 8498
= 8686 8516
spec 8508 64 8509
spec 8687 1434 8688
subst 8674 8676 8617 8685 8689
= 8463 8501
= 8462 1
* 4902 1
* 8482 5
= 8694 1
+ 59 565
+ 69 729
= 8697 1
+ 64 565
+ 8488 729
= 8700 8498
refl 8699
law 8702
subst 8701 565 1434 1486 8703
= 8697 1490
refl 8696
law 8706
subst 8705 59 64 8573 8707
subst 8698 8699 8670 8704 8708
spec 8591 1 8597
subst 8695 8696 8670 8709 8710
= 8462 64
refl 8664
law 8713
subst 8712 5152 4902 8609 8714
subst 8692 8693 8670 8711 8715
refl 8665
law 8717
subst 8691 8664 8670 8716 8718
subst 8669 8671 8617 8690 8719
refl 8666
law 8721
subst 8668 8665 8617 8720 8722
+ 1 8463
= 8464 8724
+ 8436 8665
refl 8726
law 8727
subst 8725 8436 8473 8545 8728
subst 8472 8666 8618 8723 8729
subst 8472 8618 8476 8663 8730
subst 8472 8476 8477 8615 8731
subst 8466 112 17 8471 8732
subst 8456 5152 126 8461 8733
mp 8451 8452 8734
intro 8735
mp 8447 953 8736
intro 8737
gen 8738
mp 115 953 8739
intro 8740
dne 8741
mp 8441 953 8742
intro 8743
gen 8744
mp 130 953 8745
intro 8746
dne 8747
intro 8748
intro 8749
gen 8750
gen 8751
gen 8752
gen 8753
mp 157 8435 8754
intro 8755
+ 1394 1
= 8757 132
imp 8758 83
all 8759
imp 8760 83
+ 1404 1
= 8762 1394
imp 8763 83
all 8764
imp 8765 83
+ 1394 8
= 8767 132
spec 8764 8 953
+ 1404 18
= 8770 1522
= 8770 5165
= 8770 1
+ 5 1587
+ 1 8774
+ 5152 112
+ 5164 1472
= 1 8777
= 8777 1
+ 4902 1522
+ 8482 4895
= 8781 1
+ 1 1587
+ 5 8783
spec 32 1587 8381
+ 471 1522
+ 5 8786
+ 728 4895
+ 17 8788
= 8789 25
= 8788 1
+ 1 1394
+ 5 1404
= 8793 8
spec 4621 111 4622
refl 8792
law 8796
subst 8794 1394 1587 8795 8797
+ 1405 8
+ 5 4750
= 8799 8800
all 8801
spec 34 471 953
spec 8802 1 8803
spec 4506 111 8804
subst 8791 8792 8783 8798 8805
refl 8787
law 8807
subst 8790 8786 8783 8806 8808
+ 8482 1
+ 17 4504
= 8810 8811
spec 2624 471 2625
spec 8812 1522 8813
subst 8782 8787 8784 8809 8814
subst 8782 8784 8775 8785 8815
+ 4902 112
+ 8482 1472
= 8818 8810
refl 8817
law 8820
subst 8819 112 1522 7994 8821
+ 1 1472
= 8777 8823
refl 8776
law 8825
subst 8824 5152 4902 8609 8826
subst 8779 8817 8780 8822 8827
subst 8779 8780 8775 8816 8828
subst 8778 8776 8775 8829 8826
+ 1587 13
+ 5496 4982
= 8832 1
+ 1 4902
+ 111 8834
+ 5 8482
+ 126 8836
= 8837 1
+ 111 4902
+ 1 8839
+ 126 8482
+ 5 8841
= 8842 8
+ 126 25
= 8844 8388
spec 8004 5 8005
spec 8845 471 8846
refl 8840
law 8848
subst 8843 8839 8774 8847 8849
spec 8004 1 8005
spec 1452 4902 8851
subst 8838 8840 8775 8850 8852
+ 471 13
+ 111 8854
+ 728 4982
+ 126 8856
= 8857 127
= 8856 1
+ 1 5152
+ 5 5164
= 8861 8
refl 8860
law 8863
subst 8862 5152 4902 8609 8864
spec 4506 5 8804
subst 8859 8860 8834 8865 8866
refl 8855
law 8868
subst 8858 8854 8834 8867 8869
+ 5496 1
+ 126 4504
= 8871 8872
= 6924 8001
all 8874
spec 23 111 953
spec 8875 471 8876
spec 8873 13 8877
subst 8833 8855 8835 8870 8878
subst 8833 8835 8775 8853 8879
+ 1587 8
+ 5496 18
= 8882 8871
refl 8881
law 8884
subst 8883 8 13 6876 8885
+ 1 18
= 8770 8887
refl 8767
law 8889
subst 8888 1394 1587 8795 8890
subst 8773 8881 8831 8886 8891
subst 8773 8831 8775 8880 8892
subst 8773 8775 8776 8830 8893
subst 8772 112 17 8471 8894
subst 8771 5152 126 8461 8895
mp 8768 8769 8896
intro 8897
mp 8766 953 8898
intro 8899
gen 8900
mp 115 953 8901
intro 8902
dne 8903
mp 8761 953 8904
intro 8905
gen 8906
mp 130 953 8907
intro 8908
dne 8909
intro 8910
intro 8911
gen 8912
gen 8913
gen 8914
gen 8915
mp 144 8756 8916
intro 8917
= 1450 17
spec 5702 8 953
+ 471 18
= 8921 1
= 8921 13
= 1 1151
refl 1472
law 8925
subst 8924 1472 111 953 8926
refl 111
law 8928
subst 1916 111 1472 8927 8929
+ 1 4895
+ 1151 5
= 1 8932
= 8932 1
+ 5032 5
= 8935 1
+ 5 1462
spec 32 126 8381
+ 17 5152
= 8939 25
spec 1555 1 1556
refl 1451
law 8942
subst 8940 127 1462 8941 8943
+ 17 1553
= 5033 8945
spec 2624 126 2625
spec 8946 1 8947
subst 8936 1451 8937 8944 8948
subst 8936 8937 8931 8938 8949
= 8932 13
spec 1555 5 1556
refl 1473
law 8953
subst 8951 1472 4895 8952 8954
subst 8934 8409 8931 8950 8955
subst 8933 1473 8931 8956 8954
+ 126 13
+ 471 4982
= 8959 1
+ 5 1151
= 8961 8
refl 8823
law 8963
subst 8962 1472 4895 8952 8964
spec 4507 1 4508
spec 8003 5 8966
subst 8960 8823 8931 8965 8967
= 8921 1553
refl 1450
law 8970
subst 8969 8 13 6876 8971
subst 8922 8958 8931 8968 8972
subst 8922 8931 1473 8957 8973
subst 8923 1472 111 8930 8974
subst 8922 112 17 8471 8975
mp 8919 8920 8976
intro 8977
mp 5704 953 8978
intro 8979
gen 8980
mp 115 953 8981
intro 8982
dne 8983
mp 5075 953 8984
intro 8985
gen 8986
mp 115 953 8987
intro 8988
dne 8989
intro 8990
intro 8991
gen 8992
gen 8993
gen 8994
mp 125 8918 8995
intro 8996
= 2576 1
spec 105 0 953
= 2578 1
subst 9000 5 1 953 2582
mp 8998 8999 9001
intro 9002
intro 9003
gen 9004
gen 9005
mp 110 8997 9006
intro 9007
= 967 192
spec 99 51 953
= 1 6
subst 9011 192 215 7394 8175
subst 7382 215 192 9012 7378
mp 9009 9010 9013
intro 9014
gen 9015
mp 102 9008 9016
intro 9017
spec 94 1 953
mp 3 9019 5943
intro 9020
gen 9021
mp 97 9018 9022
intro 9023
= 2175 1
spec 89 0 953
mp 9025 9026 7386
intro 9027
gen 9028
mp 92 9024 9029
intro 9030
* 1 0
= 9032 0
spec 84 0 953
mul0 1
law 9035
mp 9033 9034 9036
intro 9037
gen 9038
mp 87 9031 9039
intro 9040
* 596 5
= 9042 1
* 1 18
* 5 596
= 9045 1
+ 2679 64
+ 8448 8488
= 9048 1
+ 70 64
+ 147 8488
= 9051 5578
spec 66 1 953
spec 65 5 9053
refl 9050
law 9055
subst 9052 64 59 9054 9056
+ 1 8488
= 9048 9058
spec 65 17 9053
refl 9047
law 9061
subst 9059 2679 70 9060 9062
subst 9049 9050 77 9057 9063
* 5 112
+ 8448 59
= 9065 9066
spec 74 1 953
spec 73 17 9068
spec 9067 5 9069
subst 9046 9047 77 9064 9070
* 596 1
* 1 596
= 9072 9073
spec 66 18 953
spec 9074 1 9075
subst 9043 9044 77 9071 9076
gen 9077
gen 9078
gen 9079
mp 81 9041 9080
intro 9081
* 17 8198
* 17 192
+ 69 9084
= 9083 9085
imp 72 9086
all 9087
* 5 2175
+ 59 3619
= 9089 9090
ind 72
* 17 2576
= 9093 1
= 69 1
+ 59 0
+ 69 0
= 9097 250
= 1 3623
refl 3619
law 9100
subst 9099 3619 0 3631 9101
refl 9096
law 9103
subst 9098 0 3619 9102 9104
= 1 9097
add0 59
law 9107
subst 9106 9096 59 9108 9104
subst 9095 9096 9090 9105 9109
= 9093 70
refl 9089
law 9112
subst 9111 2175 1 7386 9113
subst 9094 59 9090 9110 9114
mp 9091 9092 9115
* 111 8212
= 9117 1
* 17 9
s 18
* 111 9120
= 9121 1
+ 68 17
* 111 18
+ 9124 111
= 9125 1
+ 71 17
+ 275 147
+ 9128 111
= 9129 1
+ 70 17
+ 69 9131
+ 147 111
+ 275 9133
= 9134 276
* 111 6
= 1 9136
mulS 17 1
law 9138
refl 9084
law 9140
subst 9137 9084 9131 9139 9141
refl 9132
law 9143
subst 9135 9131 9084 9142 9144
+ 9128 1
+ 275 5578
= 9146 9147
+ 5989 1
+ 497 8
= 9149 9150
all 9151
spec 23 69 953
spec 9152 70 9153
spec 9148 17 9154
subst 9130 9132 9085 9145 9155
= 9125 1522
refl 9123
law 9158
subst 9157 68 71 953 9159
subst 9126 9127 9085 9156 9160
mulS 17 8
law 9162
subst 9122 9123 9085 9161 9163
= 9117 309
addS 5 1
law 9166
refl 9083
law 9168
subst 9165 8198 9 9167 9169
subst 9118 9119 9085 9164 9170
intro 9171
gen 9172
mp 9088 9116 9173
gen 9174
gen 9175
mp 75 9082 9176
intro 9177
* 5 192
* 192 5
= 9179 9180
imp 65 9181
all 9182
= 9032 48
ind 65
= 3619 1
= 1 675
refl 48
law 9188
subst 9187 48 0 4342 9189
subst 9186 0 48 9190 9036
mp 9184 9185 9191
* 17 6
= 9193 1
+ 59 5
+ 69 17
= 9196 1
+ 64 5
* 6 17
= 1 9199
spec 62 1 953
spec 61 5 9201
refl 9180
law 9203
subst 9200 9180 9198 9202 9204
= 9196 42
refl 9195
law 9207
subst 9206 59 64 953 9208
subst 9197 9198 9180 9205 9209
mulS 5 1
law 9211
subst 9194 9195 9180 9210 9212
intro 9213
gen 9214
mp 9183 9192 9215
gen 9216
mp 67 9178 9217
intro 9218
* 6 192
+ 9179 192
= 9220 9221
imp 61 9222
all 9223
+ 9032 0
= 7760 9225
ind 61
= 7764 1
= 1 3620
add0 9032
law 9230
refl 9225
law 9232
subst 9229 9225 9032 9231 9233
= 1 3619
refl 9032
law 9236
subst 9235 9032 0 9036 9237
subst 2952 9032 9225 9234 9238
subst 9228 0 9225 9239 7768
mp 9226 9227 9240
* 167 6
= 9242 1
+ 6160 167
= 9244 1
+ 60 6
+ 69 5
+ 9247 167
= 9248 1
+ 60 5
s 9250
+ 9247 17
s 9252
= 9253 1
+ 9195 1
s 9255
+ 9196 5
s 9257
= 9258 1
+ 9195 192
+ 9196 6
= 9261 8200
= 1 9193
refl 9179
law 9264
subst 9263 9179 9195 9212 9265
refl 9260
law 9267
subst 9262 9195 9179 9266 9268
= 1 9261
addS 9195 1
law 9271
subst 9270 9260 9256 9272 9268
subst 9259 9260 9221 9269 9273
= 9253 192
+ 9247 1
+ 250 5
= 9276 9277
+ 5941 1
+ 276 5
= 9279 9280
all 9281
spec 29 59 953
spec 9282 1 9283
spec 9278 5 9284
refl 9251
law 9286
subst 9275 9250 9255 9285 9287
subst 9254 9256 9221 9274 9288
addS 60 5
law 9290
subst 9249 9251 9221 9289 9291
= 9244 8204
subst 9293 58 60 953 7895
subst 9245 9246 9221 9292 9294
mulS 6 1
law 9296
subst 9243 7893 9221 9295 9297
intro 9298
gen 9299
mp 9224 9241 9300
gen 9301
mp 63 9219 9302
intro 9303
* 51 192
= 9305 192
imp 56 9306
all 9307
* 51 0
= 9309 0
ind 56
mul0 51
law 9312
mp 9310 9311 9313
* 51 6
= 9315 1
+ 55 51
+ 2515 51
= 9318 1
+ 55 0
s 9320
+ 2515 0
s 9322
= 9323 1
s 55
s 2515
= 9326 192
refl 9325
law 9328
subst 9327 55 1 953 9329
= 9323 192
add0 55
law 9332
refl 9321
law 9334
subst 9331 9320 55 9333 9335
subst 9324 9325 192 9330 9336
addS 55 0
law 9338
subst 9319 9321 192 9337 9339
mulS 51 1
law 9341
subst 9316 9317 192 9340 9342
intro 9343
gen 9344
mp 9308 9314 9345
mp 57 9304 9346
intro 9347
= 5670 1
+ 9032 1
+ 3619 5
= 9351 1
= 9351 13
refl 9350
law 9354
subst 9353 9032 0 9036 9355
subst 9352 2 1 5943 9356
mulS 1 0
law 9358
subst 9349 9350 1 9357 9359
gen 9360
mp 54 9348 9361
intro 9362
* 0 192
= 9364 0
imp 49 9365
all 9366
* 0 0
= 9368 0
ind 49
mul0 0
law 9371
mp 9369 9370 9372
* 0 6
= 9374 1
+ 48 0
+ 675 0
= 9377 1
add0 48
law 9379
subst 9378 48 0 953 9380
mulS 0 1
law 9382
subst 9375 9376 0 9381 9383
intro 9384
gen 9385
mp 9367 9373 9386
mp 50 9363 9387
intro 9388
= 112 25
imp 9390 3659
= 127 8
imp 9392 3738
all 9393
spec 40 17 953
spec 9394 5 9395
spec 9391 1 9396
= 623 1
spec 14 5 7377
subst 9398 13 8 9399 953
subst 5250 42 8 9400 4551
mp 36 9397 9401
intro 9402
gen 9403
gen 9404
gen 9405
mp 47 9389 9406
intro 9407
+ 17 192
= 9409 8198
imp 9410 37
imp 38 9411
all 9412
= 2576 2175
imp 9414 103
ind 38
subst 9000 2175 1 7386 953
subst 513 2576 1 9417 5363
intro 9418
mp 9415 9416 9419
= 8264 9
inj 25 8
law 9422
+ 111 6
= 9424 1
subst 9425 8198 9 9167 953
= 1 9424
addS 17 1
law 9428
refl 9409
law 9430
subst 9427 9409 8264 9429 9431
subst 8267 9409 9 9426 9432
mp 9421 9423 9433
mp 36 953 9434
intro 9435
intro 9436
gen 9437
mp 9413 9420 9438
gen 9439
gen 9440
mp 41 9408 9441
intro 9442
+ 111 18
= 9444 1
+ 596 5
= 9446 1
+ 4982 1
+ 17 112
= 613 9449
spec 2624 17 2625
spec 9450 1 9451
= 9446 13
refl 19
law 9454
subst 9453 18 4982 4992 9455
subst 9447 9448 31 9452 9456
= 1 9446
+ 596 1
+ 111 25
= 9459 9460
spec 1475 5 1476
spec 9461 1 9462
subst 9458 19 20 9463 9455
subst 9445 19 31 9457 9464
gen 9465
gen 9466
gen 9467
mp 35 9443 9468
intro 9469
+ 17 13
+ 134 17
= 1 9472
spec 1475 1 1476
spec 2623 5 9474
refl 26
law 9476
subst 9473 26 9471 9475 9477
= 9444 112
refl 20
law 9480
subst 9479 8 13 6876 9481
subst 9445 9471 26 9478 9482
subst 9447 20 26 9483 9463
gen 9484
gen 9485
gen 9486
mp 30 9470 9487
intro 9488
+ 18 192
+ 17 8198
= 9490 9491
imp 21 9492
all 9493
+ 8 0
+ 5 2175
= 9495 9496
ind 21
+ 18 0
= 9499 1
= 18 25
= 1 2576
refl 2175
law 9503
subst 9502 2175 1 7386 9504
subst 9501 1 2175 9505 5365
add0 8
law 9507
subst 9500 8 9496 9506 9508
mp 9497 9498 9509
+ 596 6
= 9511 1
s 19
s 9446
= 9514 1
s 20
s 9444
= 9517 1
+ 17 9
+ 111 9120
= 9520 112
= 1 8212
subst 9522 8198 9 9167 8241
refl 9519
law 9524
subst 9521 9 8198 9523 9525
= 1 9520
addS 17 8
law 9528
subst 9527 9519 9516 9529 9525
subst 9518 9519 9491 9526 9530
= 9514 192
refl 9513
law 9533
subst 9532 19 20 953 9534
subst 9515 9516 9491 9531 9535
addS 18 1
law 9537
subst 9512 9513 9491 9536 9538
intro 9539
gen 9540
mp 9494 9510 9541
gen 9542
gen 9543
mp 24 9489 9544
intro 9545
+ 192 5
= 8198 9547
imp 14 9548
all 9549
= 2175 2
ind 14
= 1 6914
refl 2
law 9554
subst 9553 2 1 5943 9555
subst 8998 1 2 9556 7386
mp 9551 9552 9557
= 9120 1
s 13
+ 6 17
= 1 9561
spec 11 1 953
spec 10 5 9563
refl 9547
law 9565
subst 9562 9547 9560 9564 9566
= 9120 192
refl 9
law 9569
subst 9568 8 13 953 9570
subst 9559 9560 9547 9567 9571
subst 8213 9 9547 9572 9167
intro 9573
gen 9574
mp 9550 9558 9575
gen 9576
mp 16 9546 9577
intro 9578
+ 6 192
s 8198
= 9580 9581
imp 10 9582
all 9583
+ 192 0
= 9585 7383
ind 10
+ 6 0
= 9588 1
subst 8153 1 2175 9505 8175
add0 192
law 9591
subst 9589 192 7383 9590 9592
mp 9586 9587 9593
+ 167 6
= 9595 1
s 7
s 8214
= 9598 1
s 9
s 9120
= 9601 192
refl 9600
law 9603
subst 9602 9 8198 9523 9604
= 9598 192
refl 9597
law 9607
subst 9606 7 9 953 9608
subst 9599 9600 9581 9605 9609
addS 6 1
law 9611
subst 9596 9597 9581 9610 9612
intro 9613
gen 9614
mp 9584 9594 9615
gen 9616
mp 12 9579 9617
intro 9618
+ 0 192
= 9620 192
imp 3 9621
all 9622
= 3626 0
ind 3
mp 9624 9625 3628
+ 0 6
= 9627 1
s 2
s 6914
= 9630 192
refl 9629
law 9632
subst 9631 2 1 953 9633
addS 0 1
law 9635
subst 9628 9629 192 9634 9636
intro 9637
gen 9638
mp 9623 9626 9639
mp 4 9619 9640"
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 6
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 6 result5
    (link Peanis.Theory.pa target part5.rest 6 result6
    (link Peanis.Theory.pa target part6.rest 5 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, (((n0 + (Nat.succ 0)) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → False)) → (((((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → False) → ((∀ n1 : Nat, (((n0 + (Nat.succ 0)) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, ((n0 + (Nat.succ 0)) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → False)) ∧ (((∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → False) → (∃ n1 : Nat, ((n0 + (Nat.succ 0)) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))))) :=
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
