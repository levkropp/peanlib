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
s 1
= 2 0
v n0
v n1
= 4 5
imp 3 6
+ 1 4
= 8 2
bot
imp 9 10
all 11
imp 12 10
s 5
+ 14 4
= 15 2
imp 16 10
all 17
imp 18 10
* 2 4
+ 20 5
v n2
= 21 22
imp 23 10
all 24
imp 25 10
imp 26 10
imp 19 27
imp 28 10
imp 13 29
imp 30 10
imp 7 31
imp 32 10
= 4 1
imp 33 34
all 35
s 2
s 37
= 38 0
imp 39 6
= 8 38
imp 41 10
all 42
imp 43 10
= 15 38
imp 45 10
all 46
imp 47 10
* 38 4
+ 49 5
= 50 22
imp 51 10
all 52
imp 53 10
imp 54 10
imp 48 55
imp 56 10
imp 44 57
imp 58 10
imp 40 59
imp 60 10
imp 61 34
all 62
imp 63 10
= 4 37
imp 61 65
all 66
imp 64 67
imp 36 68
imp 68 36
imp 70 10
imp 69 71
imp 72 10
all 73"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
v n5
* 221 5
+ 132 222
* 221 1
+ 117 224
= 223 225
imp 226 89
all 227
imp 228 89
imp 229 89
all 230
imp 231 89
+ 117 222
+ 17 224
= 233 234
imp 235 89
all 236
imp 237 89
imp 238 89
all 239
imp 240 89
= 223 234
imp 242 89
all 243
imp 244 89
imp 245 89
all 246
imp 247 89
imp 241 248
imp 232 249
all 250
all 251
all 252
all 253
* 132 1
= 255 117
imp 256 89
all 257
imp 258 89
* 132 5
+ 117 260
+ 17 255
= 261 262
imp 263 89
all 264
imp 265 89
imp 266 89
all 267
imp 268 89
imp 269 241
imp 259 270
all 271
all 272
all 273
all 274
+ 51 1
= 276 5
imp 277 89
all 278
imp 279 89
imp 280 202
all 281
= 276 6
imp 283 89
all 284
imp 285 89
all 286
s 117
= 7 288
imp 289 89
all 290
imp 291 89
* 288 1
+ 293 5
= 294 17
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 301 89
all 302
imp 303 89
all 304
all 305
= 7 117
imp 307 89
all 308
imp 309 89
+ 69 1
= 311 117
imp 312 89
imp 310 313
imp 314 89
imp 315 89
all 316
imp 317 89
imp 318 89
all 319
imp 320 89
imp 280 321
all 322
all 323
= 17 0
= 5 0
imp 325 326
= 276 117
imp 328 89
all 329
imp 330 89
= 7 132
imp 332 89
all 333
imp 334 89
* 117 17
+ 336 1
= 337 132
imp 338 89
imp 335 339
imp 340 89
imp 341 89
all 342
imp 343 89
imp 331 344
imp 345 89
imp 327 346
imp 347 89
imp 315 348
all 349
all 350
all 351
all 352
imp 326 196
= 276 17
imp 355 89
all 356
imp 357 89
imp 358 318
imp 359 89
imp 354 360
imp 361 89
imp 362 89
all 363
imp 364 89
all 365
all 366
= 7 17
imp 368 89
all 369
imp 370 89
imp 205 371
all 372
all 373
s 132
+ 375 1
s 221
= 376 377
imp 378 89
all 379
imp 380 89
* 375 5
+ 382 117
= 383 221
* 375 1
+ 385 17
= 386 221
imp 387 209
imp 384 388
imp 381 389
all 390
all 391
all 392
all 393
all 394
all 395
+ 288 1
= 397 221
imp 398 89
all 399
imp 400 89
* 132 117
+ 402 17
= 403 221
imp 404 89
imp 401 405
imp 406 89
= 7 221
imp 408 89
all 409
imp 410 89
+ 260 1
= 412 221
imp 413 89
imp 411 414
imp 415 89
= 117 5
= 17 1
imp 418 89
imp 417 419
imp 420 89
imp 416 421
imp 407 422
all 423
all 424
all 425
all 426
all 427
all 428
= 1 117
imp 325 430
* 117 1
+ 432 5
= 433 132
imp 434 89
all 435
imp 436 89
imp 437 89
imp 310 438
imp 439 89
imp 331 440
imp 441 89
imp 431 442
imp 443 89
imp 444 315
imp 348 445
imp 331 446
all 447
all 448
all 449
all 450
imp 444 312
imp 348 452
all 453
all 454
all 455
all 456
= 1 17
imp 326 458
+ 70 5
= 460 117
imp 461 89
all 462
imp 463 89
imp 464 89
imp 371 465
imp 466 89
imp 358 467
imp 468 89
imp 459 469
imp 470 89
+ 17 153
+ 132 432
= 472 473
imp 474 89
all 475
imp 476 89
imp 477 89
all 478
imp 479 89
imp 471 480
all 481
all 482
all 483
imp 315 444
all 485
all 486
all 487
all 488
imp 471 89
all 490
imp 491 89
all 492
all 493
+ 17 260
+ 117 255
= 495 496
imp 497 89
all 498
imp 499 89
imp 500 89
all 501
imp 502 89
imp 269 503
all 504
all 505
all 506
imp 178 113
all 508
all 509
= 25 69
imp 511 89
all 512
imp 513 89
imp 280 514
all 515
all 516
= 70 5
imp 518 89
all 519
imp 520 89
imp 197 113
imp 521 522
all 523
all 524
= 8 0
imp 526 89
all 527
imp 528 89
imp 529 196
all 530
= 432 17
imp 532 89
all 533
imp 534 89
= 432 18
imp 536 89
all 537
imp 538 89
= 432 5
imp 540 89
all 541
imp 542 89
imp 539 543
imp 535 544
all 545
all 546
all 547
imp 539 535
imp 543 549
all 550
all 551
all 552
+ 0 432
= 472 554
imp 555 89
all 556
imp 557 89
imp 558 89
all 559
imp 560 89
imp 561 521
all 562
all 563
+ 17 132
+ 565 222
+ 17 117
+ 567 224
= 566 568
imp 569 89
all 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 575 232
all 576
all 577
all 578
all 579
imp 232 575
all 581
all 582
all 583
all 584
imp 521 561
all 586
all 587
+ 117 17
+ 589 255
= 261 590
imp 591 89
all 592
imp 593 89
imp 594 89
all 595
imp 596 89
imp 597 543
imp 543 597
imp 599 89
imp 598 600
imp 601 89
all 602
all 603
all 604
+ 567 1
= 606 5
imp 607 89
all 608
imp 609 89
imp 191 610
imp 269 611
all 612
all 613
all 614
imp 191 89
imp 616 209
all 617
all 618
+ 5 117
= 174 620
imp 621 89
all 622
imp 623 89
imp 624 113
imp 269 625
all 626
all 627
all 628
= 174 117
imp 630 89
all 631
imp 632 89
imp 310 109
imp 633 634
imp 269 635
all 636
all 637
all 638
+ 132 69
+ 117 70
= 640 641
imp 642 89
all 643
imp 644 89
imp 645 89
all 646
imp 647 89
imp 326 430
= 460 132
imp 650 89
all 651
imp 652 89
imp 653 89
imp 371 654
imp 655 89
imp 358 656
imp 657 89
imp 649 658
imp 659 89
imp 660 458
all 661
imp 191 662
imp 648 663
all 664
all 665
all 666
s 51
s 668
s 669
= 670 0
= 1 5
imp 671 672
= 276 670
imp 674 89
all 675
imp 676 89
= 7 670
imp 678 89
all 679
imp 680 89
* 670 1
+ 682 5
= 683 17
imp 684 89
all 685
imp 686 89
imp 687 89
imp 681 688
imp 689 89
imp 677 690
imp 691 89
imp 673 692
imp 693 89
= 1 669
imp 694 695
all 696
= 668 0
imp 698 672
= 276 668
imp 700 89
all 701
imp 702 89
= 7 668
imp 704 89
all 705
imp 706 89
* 668 1
+ 708 5
= 709 17
imp 710 89
all 711
imp 712 89
imp 713 89
imp 707 714
imp 715 89
imp 703 716
imp 717 89
imp 699 718
imp 719 89
= 1 51
imp 720 721
all 722
imp 697 723
all 724
imp 694 721
all 726
imp 727 723
all 728
imp 727 89
imp 730 697
imp 731 723
imp 723 731
hyp
* 668 5
+ 17 735
+ 51 708
= 736 737
imp 738 89
all 739
imp 740 89
imp 741 89
all 742
imp 743 89
imp 707 89
+ 669 1
= 746 5
imp 747 89
all 748
imp 749 89
= 8 669
imp 751 89
all 752
imp 753 89
spec 219 1 734
spec 218 669 755
spec 509 1 734
spec 508 669 757
mp 691 734 734
intro 759
intro 760
mp 693 734 761
intro 762
dne 763
spec 286 669 734
mp 677 764 765
mp 681 734 734
intro 767
intro 768
mp 689 766 769
intro 770
dne 771
mp 681 758 772
mp 754 756 773
+ 51 668
= 775 1
+ 51 51
+ 51 777
= 669 1
+ 777 51
+ 777 1
+ 51 276
= 781 782
+ 51 5
+ 784 1
+ 51 8
= 785 786
all 787
spec 23 51 734
spec 788 51 789
spec 783 51 790
s 777
= 1 780
= 780 1
+ 777 0
s 795
= 796 198
add0 777
law 798
refl 796
law 800
subst 797 795 777 799 801
addS 777 0
law 803
subst 794 796 792 802 804
refl 780
law 806
subst 793 780 792 805 807
= 669 198
= 1 777
= 777 1
+ 51 0
s 812
= 813 198
add0 51
law 815
refl 813
law 817
subst 814 812 51 816 818
addS 51 0
law 820
subst 811 813 668 819 821
refl 777
law 823
subst 810 777 668 822 824
refl 669
law 826
subst 809 668 777 825 827
subst 779 792 780 808 828
subst 779 780 778 791 829
subst 695 669 778 830 827
= 775 276
refl 775
law 833
subst 832 668 777 825 834
subst 776 778 669 831 835
+ 668 1
= 837 5
imp 838 89
all 839
imp 840 89
+ 51 735
+ 17 708
= 842 843
imp 844 89
all 845
imp 846 89
imp 847 89
all 848
imp 849 89
+ 775 1
= 851 5
imp 852 89
all 853
imp 854 89
imp 841 855
imp 850 856
+ 117 735
= 858 843
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
+ 17 668
+ 866 1
= 867 5
imp 868 89
all 869
imp 870 89
imp 191 871
imp 865 872
all 873
spec 614 668 734
spec 874 51 875
spec 857 1 876
+ 117 708
= 736 878
imp 879 89
all 880
imp 881 89
imp 882 89
all 883
imp 884 89
imp 865 885
all 886
spec 506 668 734
spec 887 1 888
spec 886 51 889
mp 744 890 734
mp 850 877 891
spec 618 1 734
spec 617 668 893
mp 745 894 734
mp 841 892 895
subst 209 775 669 836 896
mp 750 774 897
mp 695 734 898
intro 899
imp 671 458
= 683 117
imp 902 89
all 903
imp 904 89
imp 905 89
imp 681 906
imp 907 89
imp 677 908
imp 909 89
imp 901 910
imp 911 89
imp 912 721
all 913
= 837 670
imp 915 89
all 916
imp 917 89
* 670 5
+ 117 919
+ 51 682
= 920 921
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
+ 51 70
= 640 929
imp 930 89
all 931
imp 932 89
imp 933 89
all 934
imp 935 89
imp 660 721
all 937
imp 841 938
imp 936 939
+ 221 69
= 941 641
imp 942 89
all 943
imp 944 89
imp 945 89
all 946
imp 947 89
= 1 132
imp 326 949
= 460 221
imp 951 89
all 952
imp 953 89
imp 954 89
imp 371 955
imp 956 89
imp 358 957
imp 958 89
imp 950 959
imp 960 89
imp 961 458
all 962
imp 191 963
imp 948 964
all 965
spec 666 5 734
spec 966 51 967
spec 940 670 968
+ 132 919
+ 17 682
= 970 971
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
= 837 668
imp 979 89
all 980
imp 981 89
= 174 668
imp 983 89
all 984
imp 985 89
imp 707 109
imp 986 987
imp 865 988
all 989
spec 638 668 734
spec 990 1 991
spec 989 51 992
mp 744 993 734
mp 707 994 734
+ 668 0
= 996 668
spec 980 0 734
= 996 1
= 1 668
refl 668
law 1001
subst 1000 668 777 825 1002
+ 1 0
= 996 1004
refl 996
law 1006
subst 1005 668 777 825 1007
subst 999 795 777 799 1008
subst 999 777 668 1003 1009
mp 997 998 1010
intro 1011
mp 982 995 1012
+ 17 919
+ 117 682
= 1014 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
= 920 971
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 1029 1022
all 1030
spec 506 670 734
spec 1031 1 1032
spec 1030 5 1033
+ 132 682
= 1014 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 912 1042
+ 221 432
= 472 1044
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
all 1049
imp 1050 89
imp 660 1051
all 1052
spec 483 5 734
spec 1053 670 1054
spec 1043 1 1055
mp 694 1056 734
mp 1022 1034 1057
subst 978 1 51 1013 1058
mp 928 969 1059
+ 668 668
= 1061 670
spec 916 668 734
= 1061 1
+ 51 778
= 1 670
= 670 1
+ 778 51
= 1068 1
+ 51 780
= 1070 276
refl 1070
law 1072
subst 1071 780 778 791 1073
+ 778 1
+ 51 781
= 1075 1076
spec 788 777 789
spec 1077 51 1078
subst 1069 1070 1065 1074 1079
s 778
= 1 1068
+ 778 0
s 1083
= 1084 198
add0 778
law 1086
refl 1084
law 1088
subst 1085 1083 778 1087 1089
addS 778 0
law 1091
subst 1069 1084 1081 1090 1092
refl 1068
law 1094
subst 1082 1068 1081 1093 1095
= 670 198
refl 670
law 1098
subst 1097 669 778 830 1099
subst 1067 1081 1068 1096 1100
subst 1067 1068 1065 1080 1101
subst 1066 670 1065 1102 1099
+ 777 777
spec 783 777 790
+ 777 668
= 1106 781
refl 1106
law 1108
subst 1107 668 777 825 1109
+ 1 668
= 1061 1111
refl 1061
law 1113
subst 1112 668 777 825 1114
subst 1064 1106 1104 1110 1115
subst 1064 1104 1065 1105 1116
subst 1064 1065 670 1103 1117
mp 1062 1063 1118
intro 1119
mp 918 1060 1120
mp 914 734 1121
intro 1122
dne 1123
mp 695 734 1124
intro 1125
mp 745 900 1126
intro 1127
dne 1128
intro 1129
= 858 737
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
all 1135
imp 1136 89
+ 132 708
= 858 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
+ 132 735
= 1146 843
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 865
imp 1145 1154
= 1146 878
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
imp 865 1153
imp 1162 1163
all 1164
all 1165
spec 253 668 734
spec 1166 1 1167
spec 1165 5 1168
spec 1155 51 1169
= 708 670
imp 1171 89
all 1172
imp 1173 89
imp 1029 865
imp 1174 1175
all 1176
= 708 117
imp 1178 89
all 1179
imp 1180 89
imp 269 865
imp 1181 1182
all 1183
all 1184
spec 274 668 734
spec 1185 670 1186
spec 1177 1 1187
spec 1176 5 1188
* 668 668
= 1190 670
spec 1172 668 734
= 1190 1
* 777 777
= 1194 1
* 51 777
+ 1196 1196
= 1197 1
+ 777 1196
= 1199 781
= 1196 1
* 51 51
+ 1202 1202
= 1203 1
+ 51 1202
= 1205 276
spec 56 51 734
refl 1205
law 1208
subst 1206 1202 51 1207 1209
+ 1 1202
= 1203 1211
refl 1203
law 1213
subst 1212 1202 51 1207 1214
subst 1204 1205 777 1210 1215
* 51 276
+ 1202 55
= 1217 1218
* 51 8
* 51 5
+ 1221 55
= 1220 1222
all 1223
spec 74 51 734
spec 1224 51 1225
spec 1219 51 1226
subst 1201 1203 777 1216 1227
refl 1199
law 1229
subst 1200 1196 777 1228 1230
+ 1 1196
= 1197 1232
refl 1197
law 1234
subst 1233 1196 777 1228 1235
subst 1198 1199 1104 1231 1236
* 777 1
+ 55 55
= 1238 1239
* 784 1
+ 55 59
= 1241 1242
all 1243
spec 80 51 734
spec 1244 51 1245
spec 1240 777 1246
subst 1195 1197 1104 1237 1247
subst 1195 1104 1065 1105 1248
* 777 668
= 1250 1238
refl 1250
law 1252
subst 1251 668 777 825 1253
* 1 668
= 1190 1255
refl 1190
law 1257
subst 1256 668 777 825 1258
subst 1193 1250 1194 1254 1259
subst 1193 1194 1065 1249 1260
subst 1193 1065 670 1103 1261
mp 1191 1192 1262
intro 1263
mp 1174 1189 1264
mp 1022 1265 1057
mp 885 1170 1266
imp 698 458
= 709 117
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 707 1273
imp 1274 89
imp 703 1275
imp 1276 89
imp 1268 1277
imp 1278 89
imp 1279 89
all 1280
imp 660 89
all 1282
imp 1283 89
spec 493 5 734
spec 1284 668 1285
= 1146 737
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
+ 221 735
= 1294 843
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 698 430
= 709 132
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
imp 707 1307
imp 1308 89
imp 703 1309
imp 1310 89
imp 1302 1311
imp 1312 89
imp 1313 721
spec 1314 1 734
mp 1279 1315 734
= 736 1138
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
spec 886 17 889
+ 221 708
= 736 1325
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
imp 1313 1332
v n6
+ 1334 432
= 472 1335
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 961 1342
all 1343
spec 483 17 734
spec 1344 668 1345
spec 1333 1 1346
mp 1279 1347 734
mp 1323 1324 1348
subst 1301 1 51 1316 1349
mp 1293 734 1350
intro 1351
gen 1352
mp 1281 1286 1353
intro 1354
dne 1355
mp 1137 1267 1356
mp 744 1130 1357
intro 1358
gen 1359
intro 1360
intro 1361
mp 733 734 1362
spec 724 1 734
mp 730 734 734
mp 697 1364 1365
mp 723 734 1366
intro 1367
spec 728 1 734
mp 727 1369 734
mp 723 734 1370
intro 1371
mp 730 1368 1372
intro 1373
dne 1374
intro 1375
mp 732 1363 1376
intro 1377
gen 1378
intro 1379
+ 117 69
= 1381 929
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 471 721
all 1389
imp 841 1390
imp 1388 1391
spec 666 1 734
spec 665 51 1393
spec 1392 668 1394
= 842 737
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 850 865
imp 1137 1403
spec 1165 51 1168
spec 1404 51 1405
= 1014 921
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
spec 1176 51 1188
mp 1174 1414 1264
imp 694 89
all 1416
spec 493 1 734
spec 492 670 1418
spec 913 1 734
mp 694 1420 734
subst 978 1 51 1421 1058
mp 928 734 1422
intro 1423
gen 1424
mp 1417 1419 1425
intro 1426
dne 1427
mp 1413 1415 1428
mp 744 1406 1429
* 668 0
+ 51 1431
= 1432 737
imp 1433 89
all 1434
imp 1435 89
spec 1400 0 734
= 1432 1432
spec 1434 0 734
refl 1432
law 1440
mp 1438 1439 1441
intro 1442
mp 1436 1437 1443
intro 1444
mp 1402 1430 1445
mp 744 1395 1446
mp 982 1447 1012
intro 1448
gen 1449
mp 729 1380 1450
intro 1451
+ 669 735
= 1453 737
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
+ 669 708
= 736 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
= 858 1461
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
= 1453 843
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1482 865
imp 1475 1483
spec 1165 669 1168
spec 1484 51 1485
+ 669 682
= 1014 1487
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
spec 1176 669 1188
mp 1174 1495 1264
= 920 1487
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 912 695
spec 1504 1 734
mp 694 1505 734
subst 978 1 669 1506 1058
mp 1503 734 1507
intro 1508
gen 1509
mp 1417 1419 1510
intro 1511
dne 1512
mp 1494 1496 1513
mp 1468 1486 1514
+ 669 1431
= 1516 737
imp 1517 89
all 1518
imp 1519 89
spec 1458 0 734
* 668 51
+ 51 1522
= 1516 1523
spec 1518 51 734
= 1516 1
= 1 1523
= 1523 276
= 1522 1
* 777 51
= 1530 1
spec 1240 51 1246
subst 1531 1203 777 1216 1532
= 1522 52
refl 1522
law 1535
subst 1534 668 777 825 1536
subst 1529 1530 777 1533 1537
refl 1523
law 1539
subst 1528 1522 777 1538 1540
subst 1527 1523 778 1541 1540
+ 778 1431
= 1543 1075
= 1431 1
* 777 0
mul0 777
law 1547
* 1 0
= 1431 1549
refl 1431
law 1551
subst 1550 668 777 825 1552
subst 1545 1546 0 1548 1553
refl 1543
law 1555
subst 1544 1431 0 1554 1556
+ 1 1431
= 1516 1558
refl 1516
law 1560
subst 1559 669 778 830 1561
subst 1526 1543 1083 1557 1562
subst 1526 1083 778 1087 1563
subst 1526 778 1523 1542 1564
mp 1524 1525 1565
intro 1566
mp 1520 1521 1567
intro 1568
mp 1460 1515 1569
mp 744 1395 1570
mp 982 1571 1012
intro 1572
gen 1573
mp 725 1452 1574
intro 1575
= 397 17
imp 1577 89
all 1578
imp 1579 89
= 174 132
imp 1581 89
all 1582
imp 1583 89
imp 335 109
imp 1584 1585
imp 241 1586
all 1587
spec 638 5 734
spec 1588 1 1589
spec 636 17 1590
+ 221 153
= 1592 473
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
+ 1334 255
= 261 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
+ 1334 260
= 1608 262
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1615 269
imp 1607 1616
* 1334 5
+ 132 1618
* 1334 1
+ 117 1620
= 1619 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
+ 117 1618
+ 17 1620
= 1629 1630
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
= 1619 1630
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1637 1644
imp 1628 1645
all 1646
all 1647
spec 253 5 734
spec 1648 1 1649
spec 251 117 1650
spec 1617 17 1651
imp 325 949
= 433 221
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 310 1658
imp 1659 89
imp 331 1660
imp 1661 89
imp 1653 1662
imp 1663 89
= 495 1600
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1664 1671
= 1 221
imp 326 1673
= 460 1334
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
imp 371 1679
imp 1680 89
imp 358 1681
imp 1682 89
imp 1674 1683
imp 1684 89
v n7
+ 1686 432
= 472 1687
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1685 1694
all 1695
spec 483 117 734
spec 1696 5 1697
spec 1672 1 1698
mp 660 1699 734
mp 1051 1652 1700
mp 1599 1701 734
mp 480 1591 1702
mp 657 734 734
intro 1704
intro 1705
mp 659 734 1706
intro 1707
dne 1708
= 276 288
imp 1710 89
all 1711
imp 1712 89
= 276 375
imp 1714 89
all 1715
imp 1716 89
= 376 5
imp 1718 89
all 1719
imp 1720 89
imp 1721 280
imp 1717 1722
imp 113 280
imp 358 1724
all 1725
spec 130 51 734
spec 1726 173 1727
spec 1723 5 1728
= 2 117
imp 1730 89
all 1731
imp 1732 89
imp 102 286
spec 180 0 734
spec 1734 17 1735
spec 102 17 734
mp 1733 1736 1737
mp 1713 1729 1738
mp 1580 1739 734
mp 358 1709 1740
mp 371 734 734
intro 1742
intro 1743
mp 655 1741 1744
intro 1745
dne 1746
mp 371 1703 1747
mp 1580 1748 734
intro 1749
gen 1750
intro 1751
intro 1752
gen 1753
gen 1754
gen 1755
mp 667 1576 1756
intro 1757
= 8 117
imp 1759 89
all 1760
imp 1761 89
imp 1762 418
imp 126 1763
spec 219 5 734
spec 1764 1 1765
+ 5 132
= 397 1767
imp 1768 89
all 1769
imp 1770 89
imp 1771 126
imp 248 1772
+ 5 221
= 174 1774
imp 1775 89
all 1776
imp 1777 89
imp 1778 113
imp 1637 1779
all 1780
spec 628 17 734
spec 1781 5 1782
spec 1773 1 1783
mp 269 1784 734
= 118 620
imp 1786 89
all 1787
imp 1788 89
= 397 132
imp 1790 89
all 1791
imp 1792 89
= 133 5
imp 1794 89
all 1795
imp 1796 89
= 397 5
imp 1798 89
all 1799
imp 1800 89
imp 1797 1801
imp 1793 1802
= 376 17
imp 1804 89
all 1805
imp 1806 89
imp 113 1721
imp 1807 1808
all 1809
spec 130 6 734
spec 1810 17 1811
spec 1803 42 1812
mp 633 1813 734
= 25 42
spec 1787 1 734
+ 1 117
= 118 1817
spec 15 17 734
spec 1818 1 1819
mp 1815 1816 1820
intro 1821
mp 1789 1814 1822
mp 624 1785 1823
mp 113 1766 1824
= 7 567
imp 1826 89
all 1827
imp 1828 89
= 174 1767
imp 1830 89
all 1831
imp 1832 89
imp 1833 113
imp 241 1834
spec 1781 1 1782
spec 1835 5 1836
+ 17 222
+ 132 224
= 1838 1839
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 248 1846
+ 17 1618
= 1848 1621
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1637 1855
all 1856
spec 506 17 734
spec 1857 5 1858
spec 1847 1 1859
mp 269 1860 734
mp 503 1837 1861
= 118 567
imp 1863 89
all 1864
imp 1865 89
imp 1797 191
imp 1584 1867
+ 5 17
imp 113 1801
imp 1580 1870
all 1871
spec 130 198 734
spec 1872 17 1873
spec 1868 1869 1874
mp 310 1875 734
= 18 1869
spec 1864 5 734
spec 1818 5 1819
mp 1877 1878 1879
intro 1880
mp 1866 1876 1881
mp 1829 1862 1882
mp 209 1825 1883
intro 1884
intro 1885
intro 1886
gen 1887
gen 1888
gen 1889
mp 639 1758 1890
intro 1891
= 174 17
imp 1893 89
all 1894
imp 1895 89
spec 186 5 734
+ 620 1
= 1898 17
imp 1899 89
all 1900
imp 1901 89
= 397 565
imp 1903 89
all 1904
imp 1905 89
+ 565 1
= 1907 5
imp 1908 89
all 1909
imp 1910 89
imp 1911 1801
imp 1906 1912
spec 1810 42 1811
spec 1913 5 1914
mp 624 1915 734
imp 191 1911
imp 241 1917
+ 17 221
+ 1919 1
= 1920 5
imp 1921 89
all 1922
imp 1923 89
imp 191 1924
imp 1637 1925
all 1926
spec 614 17 734
spec 1927 1 1928
spec 1918 5 1929
mp 503 1930 1861
imp 126 89
imp 1932 310
spec 373 5 734
spec 1933 1 1934
mp 205 1935 734
mp 371 1931 1936
mp 1902 1916 1937
mp 1896 1897 1938
intro 1939
dne 1940
intro 1941
intro 1942
gen 1943
gen 1944
gen 1945
mp 629 1892 1946
intro 1947
imp 209 89
spec 373 1 734
spec 372 5 1950
mp 1949 1951 734
mp 191 734 1952
intro 1953
dne 1954
intro 1955
gen 1956
gen 1957
mp 619 1948 1958
intro 1959
= 25 173
imp 1961 89
all 1962
imp 1963 89
= 118 288
imp 1965 89
all 1966
imp 1967 89
imp 1801 126
imp 1968 1969
= 133 17
imp 1971 89
all 1972
imp 1973 89
imp 113 1797
imp 1974 1975
all 1976
spec 130 5 734
spec 1977 6 1978
spec 1970 1 1979
spec 107 5 734
mp 1964 1980 1981
mp 191 1982 734
+ 117 132
+ 1984 1
= 1985 17
imp 1986 89
all 1987
imp 1988 89
= 164 17
imp 1990 89
all 1991
imp 1992 89
= 1985 140
imp 1994 89
all 1995
imp 1996 89
+ 132 221
+ 1998 1
= 1999 138
imp 2000 89
all 2001
imp 2002 89
= 139 5
imp 2004 89
all 2005
imp 2006 89
= 1999 5
imp 2008 89
all 2009
imp 2010 89
imp 2007 2011
imp 2003 2012
+ 221 1334
+ 2014 1
= 2015 17
imp 2016 89
all 2017
imp 2018 89
= 2015 5
imp 2020 89
all 2021
imp 2022 89
imp 113 2023
imp 2019 2024
all 2025
spec 130 567 734
spec 2026 25 2027
spec 2013 5 2028
= 118 117
imp 2030 89
all 2031
imp 2032 89
= 133 132
imp 2034 89
all 2035
imp 2036 89
+ 221 1
= 2038 5
imp 2039 89
all 2040
imp 2041 89
+ 132 5
= 1999 2043
imp 2044 89
all 2045
imp 2046 89
imp 2042 2047
imp 2037 2048
= 2038 221
imp 2050 89
all 2051
imp 2052 89
+ 221 17
+ 2054 1
+ 221 5
= 2055 2056
imp 2057 89
all 2058
imp 2059 89
imp 113 2060
imp 2053 2061
all 2062
+ 1334 1
= 2064 117
imp 2065 89
all 2066
imp 2067 89
+ 1334 17
+ 2069 1
= 2070 140
imp 2071 89
all 2072
imp 2073 89
imp 113 2074
imp 2068 2075
all 2076
all 2077
spec 149 17 734
spec 2078 17 2079
spec 2063 117 2080
spec 2049 1 2081
spec 97 17 734
mp 2033 2082 2083
= 255 5
imp 2085 89
all 2086
imp 2087 89
= 224 5
imp 2089 89
all 2090
imp 2091 89
imp 197 2042
imp 2092 2093
spec 524 117 734
spec 2094 1 2095
+ 138 224
= 223 2097
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 2088
imp 2088 2104
imp 2106 89
imp 2105 2107
+ 221 1618
+ 2054 1620
= 2109 2110
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2117 2092
imp 2092 2117
imp 2119 89
imp 2118 2120
imp 2121 89
* 1686 5
+ 117 2123
* 1686 1
+ 589 2125
= 2124 2126
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
= 1620 5
imp 2134 89
all 2135
imp 2136 89
imp 2133 2137
imp 2137 2133
imp 2139 89
imp 2138 2140
imp 2141 89
all 2142
spec 604 117 734
spec 2143 17 2144
spec 2122 1 2145
mp 2105 734 734
intro 2147
intro 2148
mp 2108 2146 2149
intro 2150
dne 2151
= 2109 1630
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
= 1 140
refl 25
law 2161
subst 2160 25 5 734 2162
subst 2159 5 25 2163 734
mp 2104 2152 2164
mp 2088 2096 2165
mp 197 2166 734
mp 1797 2084 2167
mp 1997 2029 2168
= 140 1
imp 2170 2007
spec 115 25 734
spec 2171 5 2172
mp 110 2173 734
mp 1993 2169 2174
intro 2175
= 117 1
imp 2177 89
imp 1721 2178
spec 194 17 734
spec 2179 5 2180
mp 1580 2181 734
+ 17 0
+ 117 0
= 2184 1
= 2184 118
refl 1
law 2187
subst 672 1 0 734 2188
refl 2183
law 2190
subst 2186 0 1 2189 2191
subst 2185 25 5 734 2192
= 1 2184
add0 17
law 2195
subst 2194 2183 17 2196 2191
subst 2177 2183 5 2193 2197
mp 37 2182 2198
intro 2199
mp 197 2176 2200
mp 1989 734 2201
intro 2202
gen 2203
mp 112 1983 2204
intro 2205
dne 2206
intro 2207
intro 2208
gen 2209
gen 2210
gen 2211
mp 615 1960 2212
intro 2213
+ 0 255
= 495 2215
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
+ 0 224
= 1838 2223
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2230 2088
spec 563 17 734
spec 2231 1 2232
+ 589 260
+ 2184 255
= 2234 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
+ 567 222
+ 2183 224
= 2243 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
= 233 2223
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2251 2258
+ 565 1618
+ 567 1620
= 2260 2261
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2268 1628
all 2269
+ 565 2123
+ 567 2125
= 2271 2272
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
+ 132 2123
+ 117 2125
= 2280 2281
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2279 2288
all 2289
all 2290
spec 579 17 734
spec 2291 1 2292
spec 2270 0 2293
spec 2259 5 2294
+ 132 117
+ 2296 222
= 2297 234
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
+ 5 0
= 1 2183
add0 5
law 2307
refl 2305
law 2309
subst 2306 2305 5 2308 2310
refl 8
law 2312
spec 1847 8 1859
mp 597 2314 734
subst 1846 8 8 2313 2315
subst 2304 5 2305 2311 2316
mp 2242 2295 2317
mp 2222 2233 2318
intro 2319
mp 598 734 2320
= 2234 496
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
+ 2296 224
= 1838 2329
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2304 2336
spec 1857 8 1858
spec 2337 5 2338
+ 132 0
+ 2340 224
= 1838 2341
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2258 2251
imp 1628 2268
all 2350
imp 2288 2279
all 2352
all 2353
spec 584 17 734
spec 2354 1 2355
spec 2351 0 2356
spec 2349 5 2357
imp 2088 2230
spec 587 17 734
spec 2359 1 2360
mp 543 2361 734
mp 2222 2358 2362
subst 2348 8 8 2313 2363
subst 2304 2305 5 2308 2364
mp 2328 2339 2365
intro 2366
mp 599 2321 2367
intro 2368
gen 2369
gen 2370
gen 2371
mp 605 2214 2372
intro 2373
= 261 2215
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
* 117 0
+ 17 2382
= 2383 554
imp 2384 89
all 2385
imp 2386 89
spec 2379 0 734
* 17 0
+ 5 2389
+ 0 70
= 2390 2391
spec 2385 1 734
= 2383 1
= 153 1
* 1 17
+ 0 153
= 1 2397
= 2397 1
+ 0 2396
spec 3 2396 734
= 2397 2
* 1 117
= 432 2403
spec 66 17 734
spec 2404 1 2405
refl 2391
law 2407
subst 2402 70 2396 2406 2408
subst 2399 2400 2396 2401 2409
subst 2398 2391 2396 2410 2408
subst 2395 2396 2391 2411 2406
= 1 153
refl 70
law 2414
subst 2413 70 5 734 2415
subst 418 70 2391 2412 2416
= 2383 25
mul0 17
law 2419
refl 2390
law 2421
subst 2418 2389 0 2420 2422
subst 2394 2305 5 2308 2423
subst 2394 5 2391 2417 2424
mp 2392 2393 2425
intro 2426
mp 2387 2388 2427
intro 2428
mp 2381 734 2429
intro 2430
gen 2431
mp 520 734 2432
intro 2433
dne 2434
intro 2435
gen 2436
gen 2437
mp 588 2374 2438
intro 2439
+ 117 221
+ 2441 1618
+ 1984 1620
= 2442 2443
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
+ 132 1334
+ 2451 2123
+ 1998 2125
= 2452 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
* 1334 17
+ 2441 2461
= 2462 2443
imp 2463 89
all 2464
imp 2465 89
spec 2458 5 734
spec 2464 1 734
= 2462 1
+ 17 223
+ 221 2461
+ 117 2471
= 2472 1
+ 17 225
+ 117 1619
= 2475 1
* 1 221
+ 2477 567
+ 1984 1618
= 1 2479
= 2479 1
+ 567 2477
* 5 1334
+ 1984 2483
= 2484 1
+ 2477 117
+ 17 2486
+ 2483 1
+ 117 2488
+ 2483 118
= 2489 2490
+ 132 8
+ 5 133
= 2492 2493
all 2494
spec 34 17 734
spec 2495 2477 2496
spec 2491 117 2497
+ 117 2477
+ 17 2499
+ 132 2483
+ 117 2501
= 2502 118
+ 1 132
= 133 2504
spec 15 117 734
spec 2505 2477 2506
refl 2500
law 2508
subst 2503 2499 2486 2507 2509
+ 117 133
= 1985 2511
+ 2043 1
= 2513 2492
all 2514
spec 23 17 734
spec 2515 117 2516
spec 2512 2477 2517
subst 2485 2500 2487 2510 2518
subst 2485 2487 2478 2498 2519
= 2479 1985
* 1 1334
= 1620 2522
spec 66 221 734
spec 2523 1 2524
refl 568
law 2526
subst 2521 224 2477 2525 2527
subst 2481 2482 2478 2520 2528
subst 2480 568 2478 2529 2527
= 2475 118
= 1619 1
= 1619 133
refl 225
law 2534
subst 2533 224 2477 2525 2535
subst 2532 2499 2486 2507 2536
refl 2474
law 2538
subst 2531 225 2486 2537 2539
subst 2476 2487 2478 2498 2540
subst 2476 2478 568 2530 2541
= 2472 118
refl 2470
law 2544
subst 2543 223 225 734 2545
subst 2473 2474 568 2542 2546
* 5 221
+ 2548 565
= 1 2472
+ 2548 132
+ 17 2551
* 17 1334
+ 2553 1
+ 117 2554
+ 2553 118
= 2555 2556
spec 2495 2548 2496
spec 2557 132 2558
= 2471 1
+ 132 2548
+ 1 221
= 2038 2562
spec 15 132 734
spec 2563 2548 2564
= 2471 2038
spec 2523 5 2524
refl 223
law 2568
subst 2566 222 2548 2567 2569
subst 2560 2561 2551 2565 2570
subst 2543 223 2551 2571 2545
subst 2473 2552 2549 2559 2572
subst 2550 2470 2549 2573 2545
+ 565 2548
+ 2441 2553
= 2576 1
+ 17 2561
+ 221 2553
+ 117 2579
= 2580 118
refl 2578
law 2582
subst 2581 2561 2551 2565 2583
+ 2441 1
+ 117 2038
= 2585 2586
spec 2515 132 2516
spec 2587 2548 2588
subst 2577 2578 2552 2584 2589
subst 2577 2552 2549 2559 2590
= 2462 2585
refl 566
law 2593
subst 2592 222 2548 2567 2594
subst 2469 2575 2549 2591 2595
subst 2469 2549 2470 2574 2596
subst 2469 2470 568 2547 2597
mp 569 2468 2598
intro 2599
mp 2466 2467 2600
intro 2601
mp 2460 734 2602
intro 2603
gen 2604
mp 228 734 2605
intro 2606
dne 2607
mp 2450 734 2608
intro 2609
gen 2610
mp 231 734 2611
intro 2612
dne 2613
intro 2614
gen 2615
gen 2616
gen 2617
gen 2618
mp 585 2440 2619
intro 2620
+ 132 1620
= 2109 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
+ 1334 2123
+ 221 2125
= 2630 2631
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
= 2471 2622
imp 2639 89
all 2640
imp 2641 89
spec 2636 5 734
spec 2640 1 734
= 2470 2474
+ 1 2471
+ 1 1619
= 2646 2647
= 2471 1619
imp 2648 2649
* 1686 117
+ 1334 2651
+ 1 2652
= 2653 13
= 2652 5
imp 2654 2655
all 2656
spec 46 223 734
spec 2657 225 2658
spec 2650 17 2659
= 1 2475
subst 2661 2474 2478 2541 2539
subst 2481 2478 2474 2662 2529
subst 2469 568 2474 2663 734
= 1 2462
subst 2665 566 2549 2596 2594
subst 2473 2549 566 2666 2573
subst 2473 566 2474 2664 2667
mp 2645 2660 2668
mp 226 2644 2669
intro 2670
mp 2642 2643 2671
intro 2672
mp 2638 734 2673
intro 2674
gen 2675
mp 571 734 2676
intro 2677
dne 2678
mp 2629 734 2679
intro 2680
gen 2681
mp 574 734 2682
intro 2683
dne 2684
intro 2685
gen 2686
gen 2687
gen 2688
gen 2689
mp 580 2621 2690
intro 2691
+ 117 151
= 255 2693
imp 2694 89
all 2695
imp 2696 89
= 255 151
imp 2698 89
all 2699
imp 2700 89
= 224 2043
imp 2702 89
all 2703
imp 2704 89
= 224 132
imp 2706 89
all 2707
imp 2708 89
imp 2705 2709
imp 2092 2710
= 1620 18
imp 2712 89
all 2713
imp 2714 89
= 1620 17
imp 2716 89
all 2717
imp 2718 89
imp 2715 2719
imp 2137 2720
all 2721
spec 552 117 734
spec 2722 17 2723
spec 2711 153 2724
= 153 153
spec 2699 5 734
refl 153
law 2728
mp 2726 2727 2729
intro 2730
mp 2701 2725 2731
= 432 472
spec 2695 1 734
= 260 1
= 1 2693
refl 472
law 2737
subst 2736 472 554 734 2738
+ 0 260
= 1 2740
= 2740 1
+ 0 2403
spec 3 2403 734
= 2740 2
* 1 132
= 255 2746
spec 66 117 734
spec 2747 1 2748
refl 554
law 2750
subst 2745 432 2403 2749 2751
subst 2742 2743 2403 2744 2752
subst 2741 554 2403 2753 2751
subst 2735 2403 554 2754 2749
subst 2735 554 472 2739 2755
mp 2733 2734 2756
intro 2757
mp 2697 2732 2758
mp 259 734 2759
intro 2760
gen 2761
mp 557 734 2762
intro 2763
dne 2764
mp 535 734 2765
intro 2766
gen 2767
mp 560 734 2768
intro 2769
dne 2770
intro 2771
gen 2772
gen 2773
mp 564 2692 2774
intro 2775
= 432 1869
imp 2777 89
all 2778
imp 2779 89
= 255 17
imp 2781 89
all 2782
imp 2783 89
= 255 18
imp 2785 89
all 2786
imp 2787 89
imp 2788 2088
imp 2784 2789
= 224 17
imp 2791 89
all 2792
imp 2793 89
= 224 18
imp 2795 89
all 2796
imp 2797 89
imp 2798 2092
imp 2794 2799
all 2800
spec 547 17 734
spec 2801 1 2802
spec 2790 5 2803
mp 543 2804 734
spec 15 5 734
spec 1815 1 2806
subst 2088 8 13 2807 734
mp 2780 2805 2808
intro 2809
intro 2810
gen 2811
gen 2812
gen 2813
mp 553 2776 2814
intro 2815
= 255 589
imp 2817 89
all 2818
= 224 117
imp 2820 89
all 2821
imp 2822 89
+ 2296 1
= 2824 132
imp 2825 89
all 2826
imp 2827 89
refl 17
law 2829
subst 430 17 0 734 2830
spec 92 132 734
subst 2137 0 17 2831 2832
intro 2833
= 118 0
imp 2835 89
all 2836
imp 2837 89
spec 530 17 734
+ 0 132
= 1985 2840
imp 2841 89
all 2842
imp 2843 89
+ 0 5
= 2513 2845
imp 2846 89
all 2847
imp 2848 89
= 133 0
imp 2850 89
all 2851
imp 2852 89
imp 2849 2853
+ 2056 1
= 2855 18
imp 2856 89
all 2857
imp 2858 89
= 2038 17
imp 2860 89
all 2861
imp 2862 89
imp 2859 2863
all 2864
spec 171 17 734
spec 2865 0 2866
spec 2854 117 2867
= 2824 2840
imp 2869 89
all 2870
imp 2871 89
= 1985 2296
imp 2873 89
all 2874
imp 2875 89
+ 221 132
= 1999 2877
imp 2878 89
all 2879
imp 2880 89
+ 2877 1
= 2882 5
imp 2883 89
all 2884
imp 2885 89
imp 2886 2011
imp 2881 2887
+ 0 117
spec 2026 589 2027
spec 2888 2889 2890
= 567 589
= 1984 1
imp 2893 2011
spec 115 567 734
spec 2894 589 2895
= 1 2296
spec 2505 17 2506
refl 589
law 2899
subst 2897 589 567 2898 2900
mp 2892 2896 2901
mp 2876 2891 2902
= 133 2840
imp 2904 89
all 2905
imp 2906 89
= 2882 221
imp 2908 89
all 2909
imp 2910 89
imp 2042 2886
imp 2911 2912
+ 1334 221
+ 2914 1
= 2915 17
imp 2916 89
all 2917
imp 2918 89
= 2915 5
imp 2920 89
all 2921
imp 2922 89
imp 113 2923
imp 2919 2924
all 2925
spec 130 589 734
spec 2926 117 2927
spec 2913 2889 2928
mp 2828 2929 734
= 117 2889
= 132 1
imp 2932 2042
spec 115 117 734
spec 2933 2889 2934
= 1 2840
spec 3 117 734
refl 2889
law 2938
subst 2936 2889 117 2937 2939
mp 2931 2935 2940
mp 2907 2930 2941
mp 2872 2903 2942
mp 2844 2868 2943
mp 2838 2839 2944
mp 325 2834 2945
intro 2946
+ 222 1
= 2948 132
imp 2949 89
all 2950
imp 2951 89
= 2824 222
imp 2953 89
all 2954
imp 2955 89
= 2882 2461
imp 2957 89
all 2958
imp 2959 89
+ 2461 1
= 2961 5
imp 2962 89
all 2963
imp 2964 89
imp 2965 2886
imp 2960 2966
spec 2926 255 2927
spec 2967 117 2968
= 589 255
= 2296 1
imp 2971 2886
spec 115 589 734
spec 2972 255 2973
= 1 222
refl 255
law 2976
subst 2975 255 589 734 2977
mp 2970 2974 2978
mp 2956 2969 2979
* 221 17
+ 2981 1
= 2982 132
imp 2983 89
all 2984
imp 2985 89
= 2948 2981
imp 2987 89
all 2988
imp 2989 89
* 1334 117
= 2961 2991
imp 2992 89
all 2993
imp 2994 89
+ 2991 1
= 2996 5
imp 2997 89
all 2998
imp 2999 89
imp 3000 2965
imp 2995 3001
+ 2651 1
= 3003 17
imp 3004 89
all 3005
imp 3006 89
= 3003 5
imp 3008 89
all 3009
imp 3010 89
imp 113 3011
imp 3007 3012
all 3013
spec 130 255 734
spec 3014 260 3015
spec 3002 117 3016
= 2064 1334
imp 3018 89
all 3019
imp 3020 89
= 2961 1618
imp 3022 89
all 3023
imp 3024 89
imp 113 3025
imp 3021 3026
+ 1686 1
= 3028 1686
imp 3029 89
all 3030
imp 3031 89
* 1686 17
+ 3033 1
= 3034 2123
imp 3035 89
all 3036
imp 3037 89
imp 113 3038
imp 3032 3039
all 3040
v n8
+ 3042 1
= 3043 117
imp 3044 89
all 3045
imp 3046 89
* 3042 17
+ 3048 1
= 3049 153
imp 3050 89
all 3051
imp 3052 89
imp 113 3053
imp 3047 3054
all 3055
all 3056
spec 162 132 734
spec 3057 132 3058
spec 3041 1 3059
spec 3027 5 3060
spec 97 132 734
mp 2053 3061 3062
imp 1932 1762
spec 211 5 734
spec 3064 1 3065
mp 205 3066 734
mp 209 3063 3067
mp 2990 3017 3068
= 260 117
= 2981 1
imp 3071 3000
spec 115 260 734
spec 3072 117 3073
mp 3070 3074 734
mp 2986 3069 3075
mp 2952 2980 3076
mp 2828 2947 3077
mp 2823 734 3078
intro 3079
= 1620 132
imp 3081 89
all 3082
imp 3083 89
spec 3082 1 734
= 1839 2296
+ 1 1618
= 3087 2504
= 1618 132
imp 3088 3089
+ 1 3033
= 3091 13
= 3033 5
imp 3092 3093
all 3094
spec 46 224 734
spec 3095 117 3096
spec 3090 132 3097
= 2109 1
+ 2981 224
+ 2991 1618
= 3101 1
* 221 25
* 1334 140
= 3104 1
= 3104 1620
refl 3103
law 3107
subst 3106 25 5 734 3108
subst 3105 222 2296 734 3109
= 1 3104
* 1334 118
+ 2991 1620
= 3112 3113
* 1686 8
+ 2123 2125
= 3115 3116
all 3117
spec 74 221 734
spec 3118 17 3119
spec 3114 1 3120
subst 3111 3103 3100 3121 3108
subst 3102 3103 2296 3110 3122
= 2109 3087
= 1 2991
refl 2981
law 3126
subst 3125 2981 132 734 3127
refl 1839
law 3129
subst 3124 132 2981 3128 3130
subst 3099 3100 2296 3123 3131
mp 3086 3098 3132
mp 2820 3085 3133
intro 3134
mp 3084 734 3135
intro 3136
gen 3137
mp 112 734 3138
intro 3139
dne 3140
mp 2823 734 3141
intro 3142
mp 205 3080 3143
intro 3144
dne 3145
mp 2823 734 3146
intro 3147
gen 3148
mp 2819 734 3149
intro 3150
dne 3151
mp 2784 734 3152
intro 3153
gen 3154
mp 534 734 3155
intro 3156
dne 3157
intro 3158
intro 3159
gen 3160
gen 3161
gen 3162
mp 548 2816 3163
intro 3164
spec 218 0 755
mp 529 3166 734
spec 102 1 734
mp 102 3167 3168
intro 3169
gen 3170
mp 531 3165 3171
intro 3172
+ 153 1
= 3174 17
imp 3175 89
all 3176
imp 3177 89
= 118 153
imp 3179 89
all 3180
imp 3181 89
= 133 151
imp 3183 89
all 3184
imp 3185 89
= 152 5
imp 3187 89
all 3188
imp 3189 89
imp 3190 1797
imp 3186 3191
imp 113 2042
imp 2863 3193
all 3194
spec 130 17 734
spec 3195 70 3196
spec 3192 5 3197
= 133 260
imp 3199 89
all 3200
imp 3201 89
imp 280 3202
spec 516 17 734
spec 3203 1 3204
= 0 1
imp 3206 89
imp 3207 280
imp 102 3208
spec 215 0 734
spec 3209 1 3210
mp 102 3211 3168
refl 0
law 3213
subst 196 0 1 734 3214
mp 196 734 3215
intro 3216
mp 3207 3212 3217
mp 280 3205 3218
mp 3182 3198 3219
imp 2395 3190
spec 115 70 734
spec 3221 5 3222
mp 518 3223 734
mp 3178 3220 3224
intro 3225
= 153 432
subst 3227 1 0 734 2415
subst 2395 2389 0 2420 3228
subst 418 70 0 3229 2416
mp 326 734 3230
intro 3231
mp 197 3226 3232
mp 122 734 3233
intro 3234
gen 3235
mp 520 734 3236
intro 3237
dne 3238
intro 3239
intro 3240
gen 3241
gen 3242
mp 525 3173 3243
intro 3244
* 17 51
+ 3246 1
= 3247 69
imp 3248 89
all 3249
imp 3250 89
= 25 3246
imp 3252 89
all 3253
imp 3254 89
* 117 51
= 118 3256
imp 3257 89
all 3258
imp 3259 89
+ 3256 1
= 3261 5
imp 3262 89
all 3263
imp 3264 89
imp 3265 126
imp 3260 3266
* 5 51
spec 1977 3268 1978
spec 3267 59 3269
= 5 3268
imp 418 126
spec 115 5 734
spec 3272 3268 3273
= 1 3246
spec 53 5 734
refl 3268
law 3277
subst 3275 3268 5 3276 3278
mp 3271 3274 3279
mp 3255 3270 3280
= 25 17
imp 3282 89
all 3283
imp 3284 89
= 3261 153
imp 3286 89
all 3287
imp 3288 89
imp 280 3289
imp 2033 3290
= 152 260
imp 3292 89
all 3293
imp 3294 89
imp 113 3295
imp 2037 3296
all 3297
= 2038 117
imp 3299 89
all 3300
imp 3301 89
= 2982 153
imp 3303 89
all 3304
imp 3305 89
imp 113 3306
imp 3302 3307
all 3308
all 3309
spec 162 5 734
spec 3310 5 3311
spec 3298 51 3312
spec 3291 1 3313
spec 97 5 734
mp 3285 3314 3315
mp 280 3316 734
mp 3251 3281 3317
intro 3318
gen 3319
gen 3320
mp 517 3245 3321
intro 3322
+ 17 51
+ 3324 1
+ 5 51
= 3325 3326
imp 3327 89
all 3328
imp 3329 89
= 2513 18
imp 3331 89
all 3332
imp 3333 89
imp 3334 1974
all 3335
spec 171 5 734
spec 3336 1 3337
spec 169 51 3338
= 174 3326
imp 3340 89
all 3341
imp 3342 89
= 3325 173
imp 3344 89
all 3345
imp 3346 89
+ 117 51
+ 3348 1
= 3349 288
imp 3350 89
all 3351
imp 3352 89
= 3349 5
imp 3354 89
all 3355
imp 3356 89
imp 1801 3357
imp 3353 3358
+ 1 51
+ 132 51
+ 3361 1
= 3362 17
imp 3363 89
all 3364
imp 3365 89
= 3362 5
imp 3367 89
all 3368
imp 3369 89
imp 113 3370
imp 3366 3371
all 3372
spec 130 3326 734
spec 3373 6 3374
spec 3359 3360 3375
= 3326 6
= 3324 1
imp 3378 3357
spec 115 3326 734
spec 3379 6 3380
= 1 173
= 173 1
spec 1815 51 2806
= 1 3324
s 2305
s 2183
= 3387 198
refl 3386
law 3389
subst 3388 2305 5 2308 3390
addS 5 0
law 3392
subst 3378 3386 6 3391 3393
refl 3326
law 3395
subst 3385 3326 6 3394 3396
subst 3383 3326 784 3384 3397
refl 6
law 3399
subst 3382 6 784 3398 3400
subst 3378 784 6 3401 3384
mp 3377 3381 3402
mp 3347 3376 3403
= 7 3326
imp 3405 89
all 3406
imp 3407 89
= 397 173
imp 3409 89
all 3410
imp 3411 89
imp 191 1801
imp 3412 3413
spec 1810 198 1811
spec 3414 3360 3415
mp 178 3416 734
= 198 3360
= 6 1
imp 3419 191
spec 115 198 734
spec 3420 3360 3421
= 1 3326
spec 15 1 734
spec 14 51 3424
refl 3360
law 3426
subst 3423 3360 276 3425 3427
= 3326 1
s 1004
= 3386 198
add0 1
law 3432
refl 3430
law 3434
subst 3431 1004 1 3433 3435
addS 1 0
law 3437
subst 3429 3430 198 3436 3438
subst 3423 3360 198 3439 3427
subst 3419 3360 276 3425 3440
subst 3419 276 3360 3428 3441
mp 3418 3422 3442
mp 3408 3417 3443
mp 3343 3404 3444
mp 3330 3339 3445
intro 3446
gen 3447
gen 3448
mp 510 3323 3449
intro 3450
= 233 1839
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
+ 221 1620
= 1619 3459
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
spec 3464 1 734
= 262 261
spec 3453 5 734
+ 132 2981
= 1 3470
refl 261
law 3472
subst 3471 261 262 734 3473
mp 3468 3469 3474
intro 3475
mp 3455 3467 3476
intro 3477
mp 3466 734 3478
intro 3479
gen 3480
mp 265 734 3481
intro 3482
dne 3483
mp 3458 734 3484
intro 3485
gen 3486
mp 268 734 3487
intro 3488
dne 3489
intro 3490
gen 3491
gen 3492
gen 3493
mp 507 3451 3494
intro 3495
= 311 132
imp 3497 89
imp 310 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 280 3506
spec 323 5 734
spec 3507 1 3508
mp 280 3509 3218
imp 444 89
all 3511
imp 3512 89
= 117 0
imp 3514 949
= 276 132
imp 3516 89
all 3517
imp 3518 89
+ 255 5
= 3520 221
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
imp 335 3525
imp 3526 89
imp 3519 3527
imp 3528 89
imp 3515 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
spec 3532 1 734
imp 341 3531
= 132 0
imp 3537 1673
= 276 221
imp 3539 89
all 3540
imp 3541 89
+ 224 5
= 3543 1334
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
imp 411 3548
imp 3549 89
imp 3542 3550
imp 3551 89
imp 3538 3552
imp 3553 89
imp 416 3554
all 3555
= 311 1334
imp 3557 89
imp 310 3558
imp 3559 89
= 1 1334
imp 325 3561
= 433 1686
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
imp 310 3567
imp 3568 89
imp 331 3569
imp 3570 89
imp 3562 3571
imp 3572 89
imp 3560 3573
all 3574
all 3575
spec 488 117 734
spec 3576 17 3577
spec 3556 5 3578
spec 3536 1 3579
mp 315 3580 734
mp 444 3535 3581
intro 3582
mp 3534 734 3583
intro 3584
gen 3585
mp 317 734 3586
intro 3587
dne 3588
mp 3513 734 3589
intro 3590
gen 3591
mp 320 3510 3592
intro 3593
dne 3594
mp 492 734 3595
intro 3596
= 5 5
imp 196 3598
+ 59 17
= 3600 17
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
imp 191 3605
imp 3606 89
imp 280 3607
imp 3608 89
imp 3599 3609
imp 3610 89
spec 490 5 734
refl 5
law 3613
intro 3614
mp 3599 734 3615
imp 280 3207
spec 194 0 734
spec 3617 1 3618
mp 280 3619 734
mp 3206 3620 2189
intro 3621
dne 3622
intro 3623
mp 3608 3616 3624
intro 3625
mp 3611 3612 3626
intro 3627
mp 492 734 3628
intro 3629
mp 197 3597 3630
intro 3631
dne 3632
gen 3633
gen 3634
mp 494 3496 3635
intro 3636
= 0 17
spec 3617 17 3618
= 276 173
imp 3640 89
all 3641
imp 3642 89
imp 191 280
imp 3643 3644
spec 1726 198 1727
spec 3645 17 3646
spec 1734 1 1735
mp 102 3648 3168
mp 286 3647 3649
mp 310 734 734
intro 3651
intro 3652
mp 314 734 3653
intro 3654
dne 3655
mp 310 3650 3656
mp 331 3639 3657
mp 3638 3658 2831
intro 3659
dne 3660
intro 3661
mp 431 734 3662
mp 310 734 3656
spec 435 5 734
mp 312 734 734
intro 3666
intro 3667
mp 314 734 3668
intro 3669
dne 3670
mp 312 3665 3671
intro 3672
mp 437 3664 3673
intro 3674
intro 3675
mp 441 3663 3676
intro 3677
intro 3678
gen 3679
gen 3680
gen 3681
gen 3682
mp 489 3637 3683
intro 3684
imp 325 196
= 3174 132
imp 3687 89
imp 335 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 331 3693
imp 3694 89
imp 3686 3695
imp 3696 89
imp 3697 89
all 3698
= 311 221
imp 3700 89
imp 310 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 358 3706
imp 3707 89
imp 354 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
spec 366 17 734
spec 3713 5 3714
+ 221 255
= 261 3716
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
spec 3721 1 734
+ 5 70
+ 117 2389
= 3725 3726
spec 475 0 734
= 472 1
+ 153 17
= 3730 1
+ 132 2382
= 1 3732
= 3732 1
add0 117
law 3735
= 3732 133
refl 3726
law 3738
subst 3737 2389 0 2420 3739
subst 3734 2184 117 3736 3740
subst 3733 3726 117 3741 3739
= 5 117
imp 325 3743
+ 432 17
= 3745 132
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
imp 633 3750
imp 3751 89
imp 331 3752
imp 3753 89
imp 3744 3754
imp 3755 89
imp 3514 326
= 152 221
imp 3758 89
imp 411 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3519 3764
imp 3765 89
imp 3757 3766
imp 3767 89
imp 3531 3687
imp 3768 3769
imp 3537 326
= 7 1334
imp 3772 89
all 3773
imp 3774 89
= 2982 1334
imp 3776 89
imp 3775 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3542 3782
imp 3783 89
imp 3771 3784
imp 3785 89
imp 3554 413
imp 3786 3787
all 3788
= 337 1686
imp 3790 89
imp 335 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 331 3796
imp 3797 89
imp 327 3798
imp 3799 89
imp 3573 3557
imp 3800 3801
all 3802
all 3803
spec 456 117 734
spec 3804 17 3805
spec 3789 1 3806
spec 3770 5 3807
mp 3697 3808 734
mp 3756 3809 734
subst 3731 117 3726 3742 3810
+ 2396 5
= 1 3730
= 3730 42
refl 460
law 3815
subst 3814 70 2396 2406 3816
subst 3813 460 3812 3817 3816
+ 5 2396
spec 1815 2396 2806
= 472 25
refl 3725
law 3822
subst 3821 70 2396 2406 3823
subst 3729 3819 3812 3820 3824
subst 3729 3812 460 3818 3825
subst 3729 460 3726 3811 3826
mp 3727 3728 3827
intro 3828
mp 477 3724 3829
intro 3830
mp 3723 734 3831
intro 3832
gen 3833
mp 3699 3715 3834
intro 3835
dne 3836
intro 3837
gen 3838
gen 3839
gen 3840
mp 484 3685 3841
intro 3842
imp 325 89
imp 3514 325
+ 402 1
= 3846 221
imp 3847 89
imp 411 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3519 3853
imp 3854 89
imp 3845 3855
imp 3856 89
imp 3531 341
imp 3857 3858
imp 3519 3859
imp 3554 416
imp 3786 3861
imp 3542 3862
all 3863
imp 3573 3560
imp 3800 3865
imp 331 3866
all 3867
all 3868
spec 450 117 734
spec 3869 17 3870
spec 3864 5 3871
spec 3860 1 3872
imp 3638 89
spec 3209 17 3210
mp 1733 3875 1737
subst 196 0 17 734 3214
mp 325 734 3877
intro 3878
mp 3874 3876 3879
mp 331 3873 3880
mp 348 3881 734
mp 444 3882 734
mp 314 3883 3668
intro 3884
dne 3885
mp 312 734 3886
intro 3887
+ 336 5
= 3889 1
mp 431 734 734
intro 3891
intro 3892
mp 443 734 3893
intro 3894
dne 3895
mp 325 3896 734
spec 3 1 734
= 3889 13
= 336 1
* 0 5
spec 49 5 734
= 336 2396
refl 69
law 3904
subst 3903 17 0 734 3905
subst 3900 3901 0 3902 3906
refl 311
law 3908
subst 3899 69 0 3907 3909
subst 3890 2 1 3898 3910
subst 3890 1 117 3897 3911
mp 312 734 3912
intro 3913
mp 3844 3888 3914
intro 3915
dne 3916
intro 3917
intro 3918
gen 3919
gen 3920
gen 3921
gen 3922
mp 457 3843 3923
intro 3924
mp 345 734 734
intro 3926
intro 3927
mp 347 734 3928
intro 3929
dne 3930
mp 331 3931 734
= 3889 132
imp 3933 89
imp 1584 3934
imp 3935 89
+ 255 17
= 3937 221
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
imp 1584 3942
imp 3943 89
imp 401 3939
imp 3945 89
* 221 132
+ 3947 1
= 3948 1334
imp 3949 89
imp 3775 3950
imp 3951 89
= 5 17
imp 3953 89
imp 2177 3954
= 174 221
imp 3956 89
all 3957
imp 3958 89
+ 402 5
= 3960 221
imp 3961 89
imp 3959 3962
imp 3963 89
= 397 1334
imp 3965 89
all 3966
imp 3967 89
+ 3947 17
= 3969 1334
imp 3970 89
imp 3968 3971
imp 3972 89
= 2948 1334
imp 3974 89
imp 3775 3975
imp 3976 89
= 132 5
imp 3978 419
imp 3979 89
imp 3977 3980
imp 3973 3981
= 376 1686
imp 3983 89
all 3984
imp 3985 89
* 1334 221
+ 3987 117
= 3988 1686
imp 3989 89
imp 3986 3990
imp 3991 89
= 7 1686
imp 3993 89
all 3994
imp 3995 89
+ 1618 1
= 3997 1686
imp 3998 89
imp 3996 3999
imp 4000 89
= 221 5
imp 4002 2178
imp 4003 89
imp 4001 4004
imp 3992 4005
all 4006
= 397 3042
imp 4008 89
all 4009
imp 4010 89
* 1686 1334
+ 4012 17
= 4013 3042
imp 4014 89
imp 4011 4015
imp 4016 89
= 7 3042
imp 4018 89
all 4019
imp 4020 89
+ 2123 1
= 4022 3042
imp 4023 89
imp 4021 4024
imp 4025 89
= 1334 5
imp 4027 419
imp 4028 89
imp 4026 4029
imp 4017 4030
all 4031
all 4032
v n9
= 397 4034
imp 4035 89
all 4036
imp 4037 89
* 3042 117
+ 4039 17
= 4040 4034
imp 4041 89
imp 4038 4042
imp 4043 89
= 7 4034
imp 4045 89
all 4046
imp 4047 89
* 3042 5
+ 4049 1
= 4050 4034
imp 4051 89
imp 4048 4052
imp 4053 89
imp 4054 421
imp 4044 4055
all 4056
all 4057
all 4058
v n10
= 403 4060
imp 4061 89
imp 401 4062
imp 4063 89
= 412 4060
imp 4065 89
imp 411 4066
imp 4067 89
imp 4068 421
imp 4064 4069
all 4070
all 4071
all 4072
all 4073
spec 428 221 734
spec 4074 132 4075
spec 4059 117 4076
spec 4033 5 4077
spec 4007 1 4078
spec 3982 17 4079
mp 3964 4080 734
mp 3946 4081 734
mp 3953 734 734
intro 4083
intro 4084
mp 3955 4082 4085
intro 4086
dne 4087
subst 3952 5 17 4088 734
intro 4089
mp 401 734 734
mp 3938 4091 734
intro 4092
mp 3946 4090 4093
mp 407 734 4094
intro 4095
gen 4096
mp 3940 734 4097
intro 4098
dne 4099
intro 4100
mp 3941 734 734
intro 4102
intro 4103
mp 3943 734 4104
intro 4105
dne 4106
mp 3941 4101 4107
intro 4108
mp 1584 734 734
intro 4110
intro 4111
mp 3943 734 4112
intro 4113
dne 4114
mp 1584 4109 4115
intro 4116
= 5 132
imp 3514 4118
imp 3519 3944
imp 4120 89
imp 4119 4121
mp 4120 734 734
intro 4123
intro 4124
mp 4122 734 4125
intro 4126
dne 4127
mp 3519 4128 734
mp 3944 4117 4129
intro 4130
mp 338 734 734
intro 4132
intro 4133
mp 340 734 4134
intro 4135
dne 4136
mp 338 4131 4137
intro 4138
mp 335 734 734
intro 4140
intro 4141
mp 340 734 4142
intro 4143
dne 4144
mp 335 4139 4145
intro 4146
mp 341 4147 734
mp 3936 734 4148
intro 4149
gen 4150
mp 343 3932 4151
intro 4152
dne 4153
intro 4154
intro 4155
intro 4156
gen 4157
gen 4158
gen 4159
gen 4160
mp 451 3925 4161
intro 4162
= 221 198
imp 4164 89
all 4165
spec 281 132 734
spec 1723 132 1728
mp 1713 4168 1738
intro 4091
intro 4170
mp 406 734 4171
intro 4172
dne 4173
mp 401 4169 4174
mp 3542 4167 4175
= 132 17
imp 417 89
imp 4177 4178
imp 4179 89
= 376 6
imp 4181 89
all 4182
imp 4183 89
* 198 132
+ 4185 117
= 4186 1334
imp 4187 89
imp 4184 4188
imp 4189 89
* 198 17
+ 4191 5
= 4192 1334
imp 4193 89
imp 178 4194
imp 4195 89
= 118 221
imp 4197 89
all 4198
imp 4199 89
= 2064 5
imp 4201 89
all 4202
imp 4203 89
= 8 1334
imp 4205 89
all 4206
imp 4207 89
= 221 1
imp 4208 4209
imp 4204 4210
spec 219 132 734
spec 4211 17 4212
* 6 117
+ 4214 17
= 4215 1686
+ 58 132
= 4217 1686
= 8 132
imp 4219 89
all 4220
imp 4221 89
imp 4218 4222
imp 4216 4223
imp 3412 4224
= 376 288
imp 4226 89
all 4227
imp 4228 89
* 173 5
+ 4230 117
= 4231 3042
* 173 1
+ 4233 221
= 4234 3042
imp 4235 209
imp 4232 4236
imp 4229 4237
all 4238
+ 377 1
= 4240 375
imp 4241 89
all 4242
imp 4243 89
* 288 5
+ 4245 132
= 4246 4034
+ 293 17
= 4248 4034
imp 4249 209
imp 4247 4250
imp 4244 4251
all 4252
all 4253
= 383 4060
= 386 4060
imp 4256 209
imp 4255 4257
imp 381 4258
all 4259
all 4260
all 4261
v n11
= 383 4263
= 386 4263
imp 4265 209
imp 4264 4266
imp 381 4267
all 4268
all 4269
all 4270
all 4271
spec 395 1334 734
spec 4272 1 4273
spec 4262 5 4274
spec 4254 117 4275
spec 4239 17 4276
spec 4225 132 4277
mp 178 4278 734
mp 4193 4279 734
mp 4187 4280 734
mp 3302 4213 4281
= 4240 173
imp 4283 89
all 4284
imp 4285 89
* 6 221
+ 4287 132
= 4288 1686
+ 58 17
= 4290 1686
imp 4291 4208
imp 4289 4292
imp 4286 4293
s 1334
+ 4295 1
= 4296 288
imp 4297 89
all 4298
imp 4299 89
+ 4230 221
= 4301 3042
+ 4233 117
= 4303 3042
imp 4304 209
imp 4302 4305
imp 4300 4306
all 4307
s 1686
+ 4309 1
= 4310 375
imp 4311 89
all 4312
imp 4313 89
+ 4245 1334
= 4315 4034
imp 4316 4250
imp 4314 4317
all 4318
all 4319
spec 4262 117 4274
spec 4320 5 4321
spec 4308 132 4322
spec 4294 17 4323
mp 4184 4324 734
mp 4187 4325 734
mp 4193 4326 734
mp 4200 4282 4327
mp 4177 734 4328
+ 4185 5
= 4186 4330
= 2504 42
imp 4332 4177
= 2562 13
imp 4334 4002
all 4335
spec 46 117 734
spec 4336 5 4337
spec 4333 4185 4338
= 4288 1
= 1686 1
= 4215 4290
refl 132
law 4343
subst 1673 132 17 4328 4344
refl 4192
law 4346
subst 4342 17 132 4345 4347
= 1 4215
subst 4349 4192 1334 734 4347
subst 4341 4192 4330 4348 4350
subst 4340 1334 4330 4351 734
mp 4331 4339 4352
mp 417 4329 4353
intro 4354
intro 4355
mp 4193 734 734
intro 4357
intro 4358
mp 4195 734 4359
intro 4360
dne 4361
mp 4193 4356 4362
intro 4363
mp 178 734 734
intro 4365
intro 4366
mp 4195 734 4367
intro 4368
dne 4369
mp 178 4364 4370
intro 4371
+ 2403 17
= 4373 1686
imp 4374 89
imp 1801 4375
imp 4376 89
subst 4377 221 198 734 734
mp 4196 4372 4378
intro 4379
mp 4187 734 734
intro 4381
intro 4382
mp 4189 734 4383
intro 4384
dne 4385
mp 4187 4380 4386
intro 4387
mp 4184 734 734
intro 4389
intro 4390
mp 4189 734 4391
intro 4392
dne 4393
mp 4184 4388 4394
intro 4395
= 4240 5
imp 4397 89
all 4398
imp 4399 89
+ 2477 132
= 4401 1686
imp 4402 89
imp 4400 4403
imp 4404 89
subst 4405 221 198 734 734
mp 4190 4396 4406
mp 4180 734 4407
intro 4408
gen 4409
mp 4166 4176 4410
intro 4411
dne 4412
intro 4413
intro 4414
gen 4415
gen 4416
gen 4417
gen 4418
gen 4419
gen 4420
mp 429 4163 4421
intro 4422
* 377 17
+ 4424 132
s 4425
+ 4426 1
= 4427 4425
imp 4428 89
all 4429
imp 4430 89
spec 186 383 734
* 377 5
+ 4433 117
+ 4434 1
= 4435 4425
imp 4436 89
all 4437
imp 4438 89
= 4427 4434
imp 4440 89
all 4441
imp 4442 89
* 4295 117
+ 4444 221
s 4445
+ 4446 1
* 4295 17
+ 4448 132
= 4447 4449
imp 4450 89
all 4451
imp 4452 89
+ 4449 1
= 4454 5
imp 4455 89
all 4456
imp 4457 89
= 4447 5
imp 4459 89
all 4460
imp 4461 89
imp 4458 4462
imp 4453 4463
* 4309 132
+ 4465 1334
s 4466
+ 4467 1
= 4468 17
imp 4469 89
all 4470
imp 4471 89
= 4468 5
imp 4473 89
all 4474
imp 4475 89
imp 113 4476
imp 4472 4477
all 4478
s 383
spec 130 4480 734
spec 4479 386 4481
spec 4464 383 4482
+ 4424 377
+ 4484 1
= 4485 4434
imp 4486 89
all 4487
imp 4488 89
= 4427 4484
imp 4490 89
all 4491
imp 4492 89
+ 4444 4295
= 4447 4494
imp 4495 89
all 4496
imp 4497 89
+ 4494 1
= 4499 5
imp 4500 89
all 4501
imp 4502 89
imp 4503 4462
imp 4498 4504
+ 382 375
spec 4479 4506 4481
spec 4505 386 4507
+ 4424 375
+ 4509 1
= 4510 4484
imp 4511 89
all 4512
imp 4513 89
= 4427 4509
imp 4515 89
all 4516
imp 4517 89
+ 4444 377
= 4447 4519
imp 4520 89
all 4521
imp 4522 89
+ 4519 1
= 4524 5
imp 4525 89
all 4526
imp 4527 89
imp 4528 4462
imp 4523 4529
+ 382 288
spec 4479 4531 4481
spec 4530 4506 4532
= 4480 4531
= 4426 1
imp 4535 4462
spec 115 4480 734
spec 4536 4531 4537
= 1 4509
addS 382 117
law 4540
refl 4531
law 4542
subst 4539 4531 4480 4541 4543
mp 4534 4538 4544
mp 4518 4533 4545
+ 4424 1
= 4547 4424
imp 4548 89
all 4549
imp 4550 89
+ 4444 1
= 4552 4444
imp 4553 89
all 4554
imp 4555 89
+ 4444 5
= 4524 4557
imp 4558 89
all 4559
imp 4560 89
imp 4400 4561
imp 4556 4562
+ 4465 1
= 4564 4465
imp 4565 89
all 4566
imp 4567 89
+ 4465 17
+ 4569 1
+ 4465 5
= 4570 4571
imp 4572 89
all 4573
imp 4574 89
imp 113 4575
imp 4568 4576
all 4577
s 3042
* 4579 221
+ 4580 1
= 4581 117
imp 4582 89
all 4583
imp 4584 89
+ 4580 17
+ 4586 1
= 4587 140
imp 4588 89
all 4589
imp 4590 89
imp 113 4591
imp 4585 4592
all 4593
all 4594
spec 149 382 734
spec 4595 382 4596
spec 4578 288 4597
spec 4563 375 4598
spec 97 382 734
mp 4551 4599 4600
mp 381 4601 734
mp 4514 4546 4602
mp 4493 4508 4603
+ 4433 1
= 4605 4434
imp 4606 89
all 4607
imp 4608 89
= 4485 4433
imp 4610 89
all 4611
imp 4612 89
= 4499 4448
imp 4614 89
all 4615
imp 4616 89
+ 4448 1
= 4618 5
imp 4619 89
all 4620
imp 4621 89
imp 4622 4503
imp 4617 4623
+ 4465 4309
+ 4625 1
= 4626 17
imp 4627 89
all 4628
imp 4629 89
= 4626 5
imp 4631 89
all 4632
imp 4633 89
imp 113 4634
imp 4630 4635
all 4636
spec 130 4506 734
spec 4637 385 4638
spec 4624 386 4639
* 377 173
+ 4641 1
= 4642 4433
imp 4643 89
all 4644
imp 4645 89
= 4485 4641
imp 4647 89
all 4648
imp 4649 89
* 4295 288
= 4499 4651
imp 4652 89
all 4653
imp 4654 89
+ 4651 1
= 4656 5
imp 4657 89
all 4658
imp 4659 89
imp 4660 4503
imp 4655 4661
* 375 6
spec 4637 4663 4638
spec 4662 385 4664
= 4506 4663
= 4484 1
imp 4667 4503
spec 115 4506 734
spec 4668 4663 4669
= 1 4641
mulS 375 5
law 4672
refl 4663
law 4674
subst 4671 4663 4506 4673 4675
mp 4666 4670 4676
mp 4650 4665 4677
= 4240 377
imp 4679 89
all 4680
imp 4681 89
= 4296 4295
imp 4683 89
all 4684
imp 4685 89
* 4295 5
= 4656 4687
imp 4688 89
all 4689
imp 4690 89
imp 1801 4691
imp 4686 4692
= 4310 4309
imp 4694 89
all 4695
imp 4696 89
* 4309 17
+ 4698 1
* 4309 5
= 4699 4700
imp 4701 89
all 4702
imp 4703 89
imp 113 4704
imp 4697 4705
all 4706
+ 4579 1
= 4708 117
imp 4709 89
all 4710
imp 4711 89
* 4579 17
+ 4713 1
= 4714 153
imp 4715 89
all 4716
imp 4717 89
imp 113 4718
imp 4712 4719
all 4720
all 4721
spec 162 375 734
spec 4722 375 4723
spec 4707 6 4724
spec 4693 1 4725
spec 97 375 734
mp 4682 4726 4727
mp 191 4728 734
mp 4646 4678 4729
mp 4613 4640 4730
= 386 386
spec 4607 17 734
refl 386
law 4734
mp 4732 4733 4735
intro 4736
mp 4609 4731 4737
mp 4489 4604 4738
mp 4443 4483 4739
= 386 383
= 4434 1
imp 4742 4458
spec 115 386 734
spec 4743 383 4744
= 1 4425
refl 383
law 4747
subst 4746 383 221 734 4748
subst 4742 221 383 4749 734
mp 4741 4745 4750
mp 4439 4740 4751
mp 4431 4432 4752
intro 4753
mp 191 4754 1952
intro 4755
dne 4756
intro 4757
intro 4758
intro 4759
gen 4760
gen 4761
gen 4762
gen 4763
gen 4764
gen 4765
mp 396 4423 4766
intro 4767
imp 672 89
spec 215 1 734
spec 214 5 4770
mp 209 4771 3067
spec 3272 1 3273
subst 672 1 5 734 2188
mp 109 4773 4774
mp 113 734 4775
intro 4776
mp 4769 4772 4777
intro 4778
gen 4779
gen 4780
mp 374 4768 4781
intro 4782
imp 3699 89
imp 3514 196
imp 416 89
all 4786
imp 4787 89
imp 3519 4788
imp 4789 89
imp 4785 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
spec 4793 5 734
imp 341 3857
imp 416 3786
all 4798
imp 3560 3800
all 4800
all 4801
spec 352 117 734
spec 4802 17 4803
spec 4799 5 4804
spec 4797 1 4805
mp 315 4806 734
mp 348 4796 4807
intro 4808
mp 4795 734 4809
intro 4810
gen 4811
mp 317 734 4812
intro 4813
dne 4814
mp 4784 734 4815
intro 4816
gen 4817
mp 320 3510 4818
intro 4819
dne 4820
mp 365 734 4821
intro 4822
= 0 0
imp 196 4824
* 5 0
+ 4826 1
= 4827 17
imp 4828 89
imp 371 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 280 4834
imp 4835 89
imp 4825 4836
imp 4837 89
spec 363 0 734
intro 3214
mp 4825 734 4840
mp 4835 4841 3624
intro 4842
mp 4838 4839 4843
intro 4844
mp 365 734 4845
intro 4846
mp 197 4823 4847
intro 4848
dne 4849
gen 4850
gen 4851
mp 367 4783 4852
intro 4853
mp 327 734 3662
spec 342 1 734
mp 315 4856 734
intro 4857
intro 4858
mp 345 4855 4859
intro 4860
intro 4861
gen 4862
gen 4863
gen 4864
gen 4865
mp 353 4854 4866
intro 4867
spec 281 1 734
mp 280 4869 734
imp 3693 89
all 4871
imp 4872 89
imp 3706 89
all 4874
imp 4875 89
subst 458 5 198 734 3614
= 7 173
imp 4878 89
all 4879
imp 4880 89
+ 4233 5
= 4882 132
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
imp 4881 4887
imp 4888 89
imp 4889 89
all 4890
spec 305 1 734
spec 304 17 4892
= 7 375
imp 4894 89
all 4895
imp 4896 89
+ 4245 1
= 4898 221
imp 4899 89
imp 4897 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
= 7 377
imp 4909 89
all 4910
imp 4911 89
+ 382 1
= 4913 1334
imp 4914 89
imp 4912 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
spec 4921 1 734
= 174 288
imp 4925 89
all 4926
imp 4927 89
imp 4928 4884
imp 4929 89
spec 4903 5 734
mp 4928 734 734
mp 4883 4932 734
intro 4933
mp 4930 4931 4934
intro 4935
mp 4905 4924 4936
intro 4937
mp 4923 734 4938
intro 4939
gen 4940
mp 4885 734 4941
intro 4942
dne 4943
intro 4944
mp 4886 734 734
intro 4946
intro 4947
mp 4888 734 4948
intro 4949
dne 4950
mp 4886 4945 4951
intro 4952
mp 4881 734 734
intro 4954
intro 4955
mp 4888 734 4956
intro 4957
dne 4958
mp 4881 4953 4959
intro 4960
mp 4889 4961 734
mp 4908 734 4962
intro 4963
gen 4964
mp 4891 4893 4965
intro 4966
dne 4967
subst 4876 198 5 4877 4968
mp 4873 734 4969
intro 4970
gen 4971
mp 201 4870 4972
intro 4973
dne 4974
intro 4975
gen 4976
gen 4977
mp 324 4868 4978
intro 4979
= 294 173
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
imp 292 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 304 4990
all 4991
= 4882 0
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
imp 4881 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
ind 304
+ 58 0
= 5004 0
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
imp 286 5009
imp 5010 89
spec 5000 0 734
spec 286 1 734
mp 286 734 5013
* 198 0
+ 5015 0
= 5016 0
spec 5006 0 734
* 6 0
+ 5019 0
= 5020 1
mul0 198
law 5022
add0 5015
law 5024
subst 5021 5015 0 5023 5025
mp 5017 5018 5026
intro 5027
mp 5008 5014 5028
intro 5029
mp 5011 5012 5030
intro 5031
mp 5002 5003 5032
+ 385 5
= 5034 288
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
imp 4897 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
mp 298 734 734
intro 5045
intro 5046
mp 300 734 5047
intro 5048
dne 5049
* 377 1
+ 5051 5
= 5052 375
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
imp 4912 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
= 6 288
imp 5063 89
s 173
+ 5065 1
= 5066 375
imp 5067 89
all 5068
imp 5069 89
+ 385 173
= 5071 288
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
imp 5070 5076
imp 5077 89
spec 5060 6 734
= 174 375
imp 5080 89
all 5081
imp 5082 89
imp 3383 89
s 288
+ 5085 1
= 5086 5
imp 5087 89
all 5088
imp 5089 89
imp 5084 5090
imp 1801 5091
spec 215 6 734
spec 5092 288 5093
mp 5083 5094 734
mp 5064 5095 734
mp 5070 734 5096
+ 293 6
= 5098 173
spec 5073 1 734
+ 382 173
= 5101 1
s 294
+ 382 17
s 5104
= 5105 198
refl 5103
law 5107
subst 5106 294 17 734 5108
addS 293 5
law 5110
subst 5102 5103 173 5109 5111
mp 5099 5100 5112
intro 5113
mp 5075 5097 5114
intro 5115
mp 5078 5079 5116
intro 5117
mp 5062 734 5118
intro 5119
+ 385 0
= 5121 288
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
imp 1717 5126
imp 5127 89
spec 5060 0 734
spec 286 117 734
mp 1717 734 5130
* 288 198
+ 5132 0
= 5133 173
spec 5123 198 734
+ 4663 0
= 5136 1
+ 293 288
= 4506 1
+ 64 1
+ 64 173
= 5140 5141
= 1 375
subst 3382 6 288 734 3400
refl 288
law 5145
subst 5143 288 6 5144 5146
+ 58 6
refl 5148
law 5149
subst 5142 6 288 5147 5150
subst 5139 5098 173 5112 5151
mulS 288 1
law 5153
add0 5132
law 5155
subst 5137 5132 5138 5154 5156
subst 5137 5138 173 5152 5157
mp 5134 5135 5158
intro 5159
mp 5125 5131 5160
intro 5161
mp 5128 5129 5162
intro 5163
mp 5062 734 5164
intro 5165
mp 5064 5120 5166
intro 5167
dne 5168
mp 5062 734 5169
intro 5170
gen 5171
mp 297 5050 5172
intro 5173
dne 5174
intro 5175
mp 292 734 734
intro 5177
intro 5178
mp 300 734 5179
intro 5180
dne 5181
mp 292 5176 5182
mp 5044 734 5183
intro 5184
gen 5185
mp 303 734 5186
intro 5187
dne 5188
intro 5189
gen 5190
mp 4992 5033 5191
gen 5192
mp 306 4980 5193
intro 5194
gen 3649
mp 287 5195 5196
intro 5197
spec 203 1 734
mp 197 5199 3622
intro 5200
gen 5201
mp 282 5198 5202
intro 5203
+ 221 2123
+ 132 2125
= 5205 5206
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
+ 1334 4049
* 3042 1
+ 221 5215
= 5214 5216
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
* 1686 336
+ 221 5224
= 5225 5206
imp 5226 89
all 5227
imp 5228 89
spec 5221 69 734
* 1334 69
+ 132 5231
* 1334 70
+ 117 5233
= 5232 5234
spec 5227 70 734
= 5225 1
* 2461 5
+ 132 5238
* 2651 17
+ 221 5240
= 5241 1
* 2461 1
+ 117 5243
* 2651 5
+ 132 5245
= 5246 1
* 1 2553
+ 5248 117
* 1686 153
+ 132 5250
= 1 5251
= 5251 1
+ 117 5248
spec 2505 5248 2506
= 5251 133
= 5250 1
* 1334 2396
* 5 117
* 1686 5259
= 5260 1
* 1 2461
* 5 2651
= 5263 59
* 1 1686
= 2125 5265
spec 66 1334 734
spec 5266 17 5267
refl 5262
law 5269
subst 5264 2461 2553 5268 5270
* 2522 17
* 5 1686
* 5273 1
* 5 2125
= 5274 5275
spec 86 1 734
spec 85 1334 5277
spec 5276 17 5278
* 1620 17
* 2123 117
= 5281 2403
spec 5266 1 5267
refl 5280
law 5284
subst 5282 1620 2522 5283 5285
= 1 5281
* 2123 1
* 1686 59
= 5288 5289
* 4049 1
* 3042 59
= 5291 5292
all 5293
spec 86 1334 734
spec 5294 1 5295
spec 5290 17 5296
subst 5287 5280 5258 5297 5285
subst 5261 5280 5272 5286 5298
subst 5261 5272 5262 5279 5299
subst 5261 5262 5248 5271 5300
= 5250 2125
refl 5233
law 5303
subst 5302 70 2396 2406 5304
subst 5257 5258 5248 5301 5305
refl 5234
law 5307
subst 5256 5233 5248 5306 5308
subst 5253 5254 5249 5255 5309
subst 5252 5234 5249 5310 5308
= 5246 133
= 5245 1
* 2553 1
* 117 1686
* 5315 5
= 5316 1
* 17 2522
* 117 5273
= 5319 1
* 2396 1334
* 5259 1
* 5 432
= 5322 5323
spec 85 17 5277
spec 5324 1334 5325
* 70 1334
* 153 1686
= 5328 5265
refl 5327
law 5330
subst 5329 70 2396 2406 5331
= 1 5328
* 153 1
* 117 59
= 5334 5335
* 260 1
* 132 59
= 5337 5338
all 5339
spec 86 17 734
spec 5340 1 5341
spec 5336 1334 5342
subst 5333 5327 5318 5343 5331
subst 5320 5327 5321 5332 5344
subst 5320 5321 5248 5326 5345
* 17 1620
* 117 2123
= 5348 432
refl 5347
law 5350
subst 5349 1620 2522 5283 5351
* 5315 1
* 117 2125
= 5353 5354
spec 5340 1334 5341
spec 5355 1 5356
subst 5317 5347 5318 5352 5357
subst 5317 5318 5248 5346 5358
= 5245 64
refl 5243
law 5361
subst 5360 2461 2553 5268 5362
subst 5313 5314 5248 5359 5363
refl 5244
law 5365
subst 5312 5243 5248 5364 5366
subst 5247 5254 5249 5255 5367
subst 5247 5249 5234 5311 5368
+ 132 64
= 1619 5370
= 1 2651
refl 2461
law 5373
subst 5372 2461 221 734 5374
subst 5371 221 2461 5375 2535
subst 2532 5244 5234 5369 5376
subst 2560 225 5234 5377 734
+ 221 2396
= 5241 5379
refl 5239
law 5381
subst 5380 2461 221 734 5382
subst 5242 223 5234 5378 5383
* 5 2553
+ 5385 132
= 1 5241
+ 132 5385
spec 2563 5385 2564
= 5241 2038
= 5240 1
* 2553 5
* 5315 17
= 5393 1
* 17 2483
* 17 1686
* 117 5396
= 5397 1
* 5 17
* 5399 1334
* 17 117
* 5401 1
* 17 432
= 5402 5403
all 5336
spec 86 5 734
spec 5405 17 5406
spec 5404 1334 5407
* 69 1334
* 336 1686
= 5410 5265
spec 2404 5 2405
refl 5409
law 5413
subst 5411 69 5399 5412 5414
= 1 5410
* 336 1
* 117 70
= 5417 5418
spec 5340 5 5341
spec 5419 1334 5420
subst 5416 5409 5395 5421 5414
subst 5398 5409 5400 5415 5422
subst 5398 5400 5385 5408 5423
* 17 1618
* 117 3033
= 5426 432
spec 5266 5 5267
refl 5425
law 5429
subst 5427 1618 2483 5428 5430
spec 5355 5 5356
subst 5394 5425 5395 5431 5432
subst 5394 5395 5385 5424 5433
= 5240 2396
refl 5238
law 5436
subst 5435 2461 2553 5268 5437
subst 5391 5392 5385 5434 5438
subst 5390 5238 5385 5439 5382
subst 5242 5388 5386 5389 5440
subst 5387 5239 5386 5441 5382
= 5225 2038
= 5224 1
* 1334 5399
* 1686 5401
= 5446 1
* 5 2461
* 17 2651
= 5449 70
refl 5448
law 5451
subst 5450 2461 2553 5268 5452
* 2483 17
* 5396 1
* 17 2125
= 5455 5456
spec 5405 1334 5406
spec 5457 17 5458
* 1618 17
* 3033 117
= 5461 2403
refl 5460
law 5463
subst 5462 1618 2483 5428 5464
= 1 5461
* 3033 1
* 1686 70
= 5467 5468
spec 5294 5 5295
spec 5469 17 5470
subst 5466 5460 5445 5471 5464
subst 5447 5460 5454 5465 5472
subst 5447 5454 5448 5459 5473
subst 5447 5448 5385 5453 5474
= 5224 2125
refl 5231
law 5477
subst 5476 69 5399 5412 5478
subst 5444 5445 5385 5475 5479
refl 5232
law 5481
subst 5443 5231 5385 5480 5482
subst 5237 5388 5386 5389 5483
subst 5237 5386 5239 5442 5484
subst 5237 5239 5234 5384 5485
mp 5235 5236 5486
intro 5487
mp 5229 5230 5488
intro 5489
mp 5223 734 5490
intro 5491
gen 5492
mp 228 734 5493
intro 5494
dne 5495
mp 5213 734 5496
intro 5497
gen 5498
mp 231 734 5499
intro 5500
dne 5501
mp 1628 734 5502
intro 5503
gen 5504
mp 258 734 5505
intro 5506
dne 5507
intro 5508
intro 5509
gen 5510
gen 5511
gen 5512
gen 5513
mp 275 5204 5514
intro 5515
= 2109 1621
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
= 2630 5206
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
+ 1686 4049
= 5531 5216
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
* 4034 5
+ 3042 5539
* 4034 1
+ 1334 5541
= 5540 5542
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
* 3042 138
+ 1686 5550
= 5551 5216
imp 5552 89
all 5553
imp 5554 89
spec 5547 140 734
* 1686 140
+ 1334 5557
* 1686 25
+ 132 5559
= 5558 5560
spec 5553 25 734
= 5551 1
+ 2652 2123
* 3042 132
+ 1686 5565
+ 5566 3048
= 5567 1
+ 221 3033
+ 5569 2123
+ 1334 4039
+ 5571 3048
= 5572 1
+ 5205 3033
+ 1334 3048
+ 5575 4039
= 5576 1
+ 5206 3033
+ 221 4049
+ 5579 4039
= 5580 1
+ 5396 132
+ 5265 5582
* 3042 140
+ 221 5584
= 1 5585
= 5585 1
+ 5265 5396
+ 132 5588
* 5 3042
* 117 3042
+ 5590 5591
+ 221 5592
= 5593 1
+ 132 5396
+ 5265 5595
+ 221 5591
+ 5590 5597
+ 5590 1
= 5598 5599
spec 2563 5396 2564
refl 5596
law 5602
subst 5600 5595 5582 5601 5603
+ 221 5599
+ 5590 2038
= 5605 5606
+ 1334 8
+ 5 2064
= 5608 5609
all 5610
spec 34 132 734
spec 5611 5265 5612
spec 5607 5396 5613
subst 5594 5596 5583 5604 5614
= 5585 2038
= 5584 1
* 1686 42
* 3042 620
= 5619 1
+ 2125 3033
+ 4049 4039
= 5622 1
+ 5265 3033
+ 5590 4039
= 5625 5599
* 1 3042
= 5215 5627
spec 66 1686 734
spec 5628 17 5629
refl 5624
law 5631
subst 5626 3033 5396 5630 5632
+ 1 4039
= 5622 5634
spec 5628 1 5629
refl 5621
law 5637
subst 5635 2125 5265 5636 5638
subst 5623 5624 5588 5633 5639
* 3042 8
+ 4049 5215
= 5641 5642
* 4034 8
+ 5539 5541
= 5644 5645
all 5646
spec 74 1686 734
spec 5647 1 5648
spec 5643 17 5649
subst 5620 5621 5588 5640 5650
= 5584 5215
refl 5559
law 5653
subst 5652 25 42 1820 5654
subst 5617 5618 5588 5651 5655
refl 5560
law 5657
subst 5616 5559 5588 5656 5658
subst 5587 5589 5583 5615 5659
subst 5586 5560 5583 5660 5658
+ 5265 132
+ 5662 5396
+ 5590 221
+ 5664 5591
= 5665 1
+ 5664 1
= 5667 5606
* 17 4034
+ 5669 5
+ 5670 1
+ 5669 8
= 5671 5672
all 5673
spec 23 5265 734
spec 5674 132 5675
spec 5668 5396 5676
subst 5666 5596 5583 5604 5677
+ 5662 3033
+ 5664 4039
= 5680 5667
refl 5679
law 5682
subst 5681 3033 5396 5630 5683
= 5580 5634
= 5579 1
+ 132 5265
spec 2563 5265 2564
= 5579 2038
refl 5206
law 5690
subst 5689 2125 5265 5636 5691
subst 5686 5687 5662 5688 5692
refl 5578
law 5694
subst 5685 5206 5662 5693 5695
subst 5581 5679 5663 5684 5696
subst 5581 5663 5583 5678 5697
subst 5581 5583 5560 5661 5698
= 5576 5634
refl 5574
law 5701
subst 5700 5205 5206 734 5702
subst 5577 5578 5560 5699 5703
+ 5396 221
+ 5273 5705
= 1 5576
+ 5273 221
+ 5708 5396
* 17 3042
+ 5710 1334
+ 5711 5591
= 5712 1
+ 221 5396
+ 5273 5714
+ 1334 5591
+ 5710 5716
+ 5710 1
= 5717 5718
+ 1 1334
= 2064 5720
spec 15 221 734
spec 5721 5396 5722
refl 5715
law 5724
subst 5719 5714 5705 5723 5725
+ 5711 1
+ 5710 2064
= 5727 5728
* 117 4034
+ 5730 5
+ 5731 1
+ 5730 8
= 5732 5733
all 5734
spec 23 5273 734
spec 5735 221 5736
spec 5729 5396 5737
subst 5713 5715 5706 5726 5738
+ 5708 3033
+ 5711 4039
= 5741 5727
refl 5740
law 5743
subst 5742 3033 5396 5630 5744
= 5575 1
+ 221 5273
spec 5721 5273 5722
= 5575 2064
spec 5628 5 5629
refl 5205
law 5751
subst 5749 2123 5273 5750 5752
subst 5746 5747 5708 5748 5753
subst 5700 5205 5708 5754 5702
subst 5577 5740 5709 5745 5755
subst 5577 5709 5706 5739 5756
subst 5707 5574 5706 5757 5702
+ 5705 5273
+ 5591 1334
+ 5760 5710
= 5761 1
+ 5396 5708
+ 5591 5718
+ 5591 1
+ 5710 5765
= 5764 5766
* 132 4034
+ 5768 8
+ 5768 1
+ 5 5770
= 5769 5771
all 5772
spec 34 5396 734
spec 5773 5273 5774
spec 5767 221 5775
+ 5396 5747
+ 1334 5710
+ 5591 5778
= 5779 5765
refl 5777
law 5781
subst 5780 5747 5708 5748 5782
+ 5760 1
+ 5591 2064
= 5784 5785
+ 5768 5
+ 5787 1
= 5788 5769
all 5789
spec 23 5396 734
spec 5790 221 5791
spec 5786 5273 5792
subst 5762 5777 5763 5783 5793
subst 5762 5763 5706 5776 5794
+ 5705 2123
+ 5760 3048
= 5797 5784
refl 5796
law 5799
subst 5798 2123 5273 5750 5800
+ 1 3048
= 5572 5802
= 5571 1
= 5571 2064
refl 5569
law 5806
subst 5805 3033 5396 5630 5807
subst 5804 5714 5705 5723 5808
refl 5570
law 5810
subst 5803 5569 5705 5809 5811
subst 5573 5796 5759 5801 5812
subst 5573 5759 5706 5795 5813
subst 5573 5706 5574 5758 5814
subst 5573 5574 5560 5704 5815
= 5567 5802
refl 5564
law 5818
subst 5817 2652 5569 734 5819
subst 5568 5570 5560 5816 5820
+ 5315 1334
+ 5273 5822
= 1 5567
+ 5822 5273
* 132 3042
+ 5826 1686
+ 5827 5710
= 5828 1
+ 5273 1334
+ 5315 5830
+ 5826 5718
+ 5826 1
+ 5710 5833
= 5832 5834
* 221 4034
+ 5836 8
+ 5836 1
+ 5 5838
= 5837 5839
all 5840
spec 34 5315 734
spec 5841 5273 5842
spec 5835 1334 5843
+ 1334 5273
+ 5315 5845
+ 1686 5710
+ 5826 5847
= 5848 5833
+ 1 1686
= 3028 5850
spec 15 1334 734
spec 5851 5273 5852
refl 5846
law 5854
subst 5849 5845 5830 5853 5855
+ 5827 1
+ 5826 3028
= 5857 5858
+ 5836 5
+ 5860 1
= 5861 5837
all 5862
spec 23 5315 734
spec 5863 1334 5864
spec 5859 5273 5865
subst 5829 5846 5831 5856 5866
subst 5829 5831 5823 5844 5867
+ 5822 2123
+ 5827 3048
= 5870 5857
refl 5869
law 5872
subst 5871 2123 5273 5750 5873
= 5566 1
+ 1334 5315
spec 5851 5315 5852
= 5566 3028
spec 5628 117 5629
refl 2652
law 5880
subst 5878 2651 5315 5879 5881
subst 5875 5876 5822 5877 5882
subst 5817 2652 5822 5883 5819
subst 5568 5869 5825 5874 5884
subst 5568 5825 5823 5868 5885
subst 5824 5564 5823 5886 5819
+ 5273 5315
+ 1334 5888
+ 5710 5826
+ 1686 5890
= 5891 1
+ 5273 5876
+ 1686 5826
+ 5710 5894
= 5895 5718
refl 5893
law 5897
subst 5896 5876 5822 5877 5898
+ 1686 5718
+ 5710 3028
= 5900 5901
+ 3042 8
+ 5 3043
= 5903 5904
all 5905
spec 34 1334 734
spec 5906 5273 5907
spec 5902 5315 5908
subst 5892 5893 5823 5899 5909
= 5551 3028
= 5550 1
* 1686 620
* 3042 565
= 5914 1
+ 2123 2651
+ 3048 5565
= 5917 1
+ 5273 2651
+ 5710 5565
= 5920 5718
refl 5919
law 5922
subst 5921 2651 5315 5879 5923
+ 1 5565
= 5917 5925
refl 5916
law 5927
subst 5926 2123 5273 5750 5928
subst 5918 5919 5888 5924 5929
* 3042 25
+ 3048 5215
= 5931 5932
spec 5647 5 5648
spec 5933 117 5934
subst 5915 5916 5888 5930 5935
= 5550 5215
spec 2505 5 2506
refl 5557
law 5939
subst 5937 140 620 5938 5940
subst 5912 5913 5888 5936 5941
refl 5558
law 5943
subst 5911 5557 5888 5942 5944
subst 5563 5889 5823 5910 5945
subst 5563 5823 5564 5887 5946
subst 5563 5564 5560 5821 5947
mp 5561 5562 5948
intro 5949
mp 5555 5556 5950
intro 5951
mp 5549 734 5952
intro 5953
gen 5954
mp 5209 734 5955
intro 5956
dne 5957
mp 5538 734 5958
intro 5959
gen 5960
mp 5212 734 5961
intro 5962
dne 5963
mp 5530 734 5964
intro 5965
gen 5966
mp 228 734 5967
intro 5968
dne 5969
mp 5523 734 5970
intro 5971
gen 5972
mp 231 734 5973
intro 5974
dne 5975
intro 5976
intro 5977
gen 5978
gen 5979
gen 5980
gen 5981
mp 254 5516 5982
intro 5983
spec 1810 1 1811
spec 1871 5 5985
imp 419 1801
imp 126 5987
spec 215 5 734
spec 5988 1 5989
mp 113 5990 734
mp 192 5991 734
mp 191 5986 5992
mp 209 5993 734
mp 1896 1897 5994
intro 5995
dne 5996
intro 5997
intro 5998
gen 5999
gen 6000
mp 220 5984 6001
intro 6002
mp 197 5199 734
= 376 117
imp 6005 89
all 6006
imp 6007 89
spec 6006 1 734
+ 375 5
= 6010 1
= 1 138
refl 140
law 6013
subst 6012 140 17 734 6014
subst 430 17 140 6015 2830
= 6010 133
+ 51 1817
+ 117 198
+ 132 6
= 1 6020
= 6020 1
+ 117 276
+ 132 784
= 6024 1
+ 51 118
+ 51 2043
= 6027 276
spec 2505 1 2506
refl 6026
law 6030
subst 6028 118 1817 6029 6031
+ 132 276
+ 51 133
= 6033 6034
+ 221 8
+ 5 2038
= 6036 6037
all 6038
spec 34 117 734
spec 6039 51 6040
spec 6035 1 6041
subst 6025 6026 6018 6032 6042
= 6020 133
refl 6019
law 6045
subst 6044 198 276 3441 6046
subst 6022 6023 6018 6043 6047
subst 6021 6019 6018 6048 6046
+ 51 117
+ 6050 1
+ 51 132
+ 6052 5
= 6053 1
+ 6052 1
= 6055 6034
spec 788 117 789
spec 6056 1 6057
subst 6054 6026 6018 6032 6058
= 6010 13
= 375 1
spec 2505 51 2506
= 1 3361
= 3361 1
s 2184
s 2340
= 6066 198
refl 6065
law 6068
subst 6067 2184 117 3736 6069
addS 117 0
law 6071
subst 6064 6065 288 6070 6072
refl 3348
law 6074
subst 6063 3348 288 6073 6075
subst 6061 3348 6050 6062 6076
refl 397
law 6078
subst 6060 288 6050 6077 6079
subst 6011 6051 6018 6059 6080
subst 6011 6018 6019 6049 6081
subst 6017 198 5 4877 6082
subst 6011 140 17 6016 6083
mp 1577 6009 6084
intro 6085
mp 6008 734 6086
intro 6087
gen 6088
mp 201 6004 6089
intro 6090
dne 6091
mp 1580 734 6092
intro 6093
= 117 118
subst 6095 0 1 2189 2197
subst 2177 25 5 734 6096
mp 37 734 6097
intro 6098
dne 6099
mp 1580 734 6100
intro 6101
mp 197 6094 6102
intro 6103
dne 6104
mp 1580 734 6105
intro 6106
gen 6107
mp 112 734 6108
intro 6109
dne 6110
intro 6111
intro 6112
gen 6113
gen 6114
mp 216 6003 6115
intro 6116
= 8 173
imp 6118 89
all 6119
imp 6120 89
imp 616 6121
all 6122
imp 211 6123
all 6124
imp 102 89
imp 6126 529
all 6127
ind 211
mp 102 734 3168
intro 6130
dne 6131
intro 6132
gen 6133
mp 6128 6129 6134
= 25 288
imp 6136 89
all 6137
imp 6138 89
= 8 375
imp 6140 89
all 6141
imp 6142 89
spec 180 1 734
spec 179 17 6144
imp 1797 89
imp 6146 4222
spec 6147 1 734
imp 1797 4184
spec 180 17 734
spec 6149 1 6150
mp 126 6151 734
subst 1721 198 5 4877 6152
mp 1580 734 6153
intro 6154
mp 1932 6148 6155
mp 1762 6145 6156
subst 6143 198 5 4877 6157
mp 6139 734 6158
intro 6159
gen 6160
mp 201 6004 6161
intro 6162
dne 6163
mp 6121 734 6164
intro 6165
= 8 288
imp 6167 89
all 6168
imp 6169 89
spec 102 6 734
subst 6170 0 1 2189 6171
mp 6121 734 6172
intro 6173
mp 197 6166 6174
intro 6175
dne 6176
intro 6177
gen 6178
intro 6179
gen 6180
mp 6125 6135 6181
mp 212 6117 6182
intro 6183
= 198 0
imp 6185 89
= 6 198
imp 6187 89
all 6188
imp 6189 89
imp 6186 6190
imp 203 6191
all 6192
imp 4824 89
= 0 198
imp 6195 89
all 6196
imp 6197 89
imp 6194 6198
ind 203
mp 4824 734 3214
intro 6201
dne 6202
intro 6203
mp 6199 6200 6204
= 198 198
spec 6188 1 734
refl 198
law 6208
mp 6206 6207 6209
intro 6210
intro 6211
intro 6212
gen 6213
mp 6193 6205 6214
mp 204 6184 6215
intro 6216
mp 191 5986 734
spec 115 1 734
spec 114 5 6219
subst 458 5 1 734 3614
mp 672 6220 6221
mp 209 6218 6222
mp 1896 1897 6223
intro 6224
intro 6225
gen 6226
gen 6227
mp 195 6217 6228
intro 6229
nz 1
law 6231
+ 5 198
= 6233 2305
+ 1 6
= 6235 1004
= 6 0
imp 6236 6237
+ 1 173
= 6239 13
= 173 5
imp 6240 6241
all 6242
spec 46 198 734
spec 6243 0 6244
spec 6238 5 6245
+ 17 6
= 6247 1
+ 173 5
= 6249 1
subst 6250 5 2305 2311 734
+ 51 13
= 1 6249
+ 51 17
+ 6254 5
= 6255 1
+ 51 18
= 6257 276
refl 786
law 6259
subst 6258 8 13 2807 6260
+ 6254 1
+ 51 25
= 6262 6263
spec 788 5 789
spec 6264 1 6265
subst 6256 786 6252 6261 6266
= 6249 13
refl 7
law 6269
subst 6268 6 784 3398 6270
subst 6250 785 6252 6267 6271
subst 6253 7 6252 6272 6270
+ 5 276
+ 17 784
= 6275 1
+ 17 276
= 6277 6263
+ 117 8
+ 5 118
= 6279 6280
all 6281
spec 34 5 734
spec 6282 51 6283
spec 6278 1 6284
subst 6276 786 6252 6261 6285
= 6247 25
refl 6233
law 6288
subst 6287 198 276 3441 6289
subst 6248 6274 6252 6286 6290
subst 6248 6252 7 6273 6291
subst 6248 7 2305 6251 6292
mp 6234 6246 6293
mp 6185 6232 6294
mp 89 734 6295
intro 6296
gen 6297
mp 184 734 6298
intro 6299
dne 6300
intro 6301
gen 6302
mp 187 6230 6303
intro 6304
spec 3410 1 734
+ 288 5
= 6307 198
subst 458 5 25 2163 3614
= 6307 1
+ 51 42
s 25
s 140
= 1 6313
= 6313 1
+ 42 51
+ 620 51
= 6317 1
+ 1 6254
= 6274 786
spec 34 1 734
spec 33 51 6321
spec 6320 17 6322
+ 1 3324
+ 5 3348
= 6325 8
spec 1818 51 1819
refl 6324
law 6328
subst 6326 3324 6254 6327 6329
= 1898 6280
spec 23 1 734
spec 22 17 6332
spec 6331 51 6333
subst 6318 6324 6319 6330 6334
subst 6318 6319 6311 6323 6335
s 42
= 1 6317
+ 42 0
s 6339
+ 620 0
s 6341
= 6342 198
add0 42
law 6344
refl 6340
law 6346
subst 6343 6339 42 6345 6347
addS 42 0
law 6349
subst 6318 6340 6337 6348 6350
refl 6316
law 6352
subst 6338 6316 6337 6351 6353
= 6313 198
refl 6312
law 6356
subst 6355 25 42 1820 6357
subst 6315 6337 6316 6354 6358
subst 6315 6316 6311 6336 6359
subst 6314 6312 6311 6360 6357
+ 6050 5
= 6362 1
+ 51 140
= 6364 276
refl 6263
law 6366
subst 6365 25 42 1820 6367
= 6051 6026
spec 788 17 789
spec 6369 1 6370
subst 6363 6263 6311 6368 6371
= 6307 13
= 288 1
= 1 3348
= 3348 1
= 6065 198
refl 3387
law 6378
subst 6377 2183 17 2196 6379
addS 17 0
law 6381
subst 6376 3387 173 6380 6382
refl 3324
law 6384
subst 6375 3324 173 6383 6385
subst 6374 3324 6254 6327 6386
refl 174
law 6388
subst 6373 173 6254 6387 6389
subst 6310 6262 6311 6372 6390
subst 6310 6311 6312 6361 6391
subst 6308 25 5 6309 6392
mp 175 6306 6393
intro 6394
mp 3412 734 6395
intro 6396
gen 6397
mp 112 734 6398
intro 6399
dne 6400
intro 6401
gen 6402
gen 6403
mp 181 6305 6404
intro 6405
spec 135 1 734
+ 118 5
= 6408 18
= 2513 118
= 2043 117
imp 6410 6411
= 2055 8
= 2054 5
imp 6413 6414
all 6415
spec 40 118 734
spec 6416 17 6417
spec 6412 5 6418
+ 2043 17
= 6420 1
+ 1 620
+ 138 5
= 1 6423
= 6423 1
+ 565 5
= 6426 1
+ 5 1817
spec 6282 1 6283
spec 32 117 6429
+ 17 2043
= 6431 25
refl 6280
law 6433
subst 6432 118 1817 6029 6434
+ 17 133
= 1907 6436
= 164 6279
all 6438
spec 23 5 734
spec 6439 117 6440
spec 6437 1 6441
subst 6427 6280 6428 6435 6442
subst 6427 6428 6422 6430 6443
= 6423 13
refl 164
law 6446
subst 6445 140 620 5938 6447
subst 6425 1898 6422 6444 6448
subst 6424 164 6422 6449 6447
+ 1817 5
+ 1767 17
= 6452 1
+ 1 140
+ 5 138
= 6455 8
refl 6454
law 6457
subst 6456 140 620 5938 6458
+ 1767 1
= 6460 2493
spec 22 117 6332
spec 6461 5 6462
subst 6453 6454 6422 6459 6463
= 6420 42
refl 6408
law 6466
subst 6465 118 1817 6029 6467
subst 6421 6451 6422 6464 6468
subst 6421 6422 164 6450 6469
subst 6421 164 18 734 6470
mp 6409 6419 6471
mp 119 6407 6472
intro 6473
mp 137 734 6474
intro 6475
gen 6476
mp 167 734 6477
intro 6478
dne 6479
intro 6480
gen 6481
gen 6482
gen 6483
mp 172 6406 6484
intro 6485
* 221 117
+ 6487 1
= 6488 151
imp 6489 89
all 6490
imp 6491 89
* 1334 132
+ 6493 1
= 6494 6487
imp 6495 89
all 6496
imp 6497 89
+ 5259 255
+ 6487 6499
= 6500 151
spec 6496 6499 734
* 17 132
+ 6503 64
+ 6493 6504
= 6505 2403
= 1 2069
refl 2056
law 6508
subst 6507 2056 132 734 6509
subst 1673 132 2056 6510 4344
* 2069 5
+ 6503 6512
+ 6493 6513
* 2069 1
= 6514 6515
= 1 2043
refl 118
law 6518
subst 6517 118 17 734 6519
subst 430 17 118 6520 2830
= 6514 1
* 117 221
+ 5259 6523
+ 2477 6524
+ 64 6525
* 2056 118
* 2069 2043
= 1 6528
= 6528 1
* 1774 1817
+ 17 1334
* 6532 1767
= 6533 1
+ 64 5259
+ 2477 6523
+ 6535 6536
+ 5399 6503
* 132 1334
+ 2483 6539
+ 6538 6540
= 6541 1
+ 5259 6536
+ 64 6543
+ 6503 6540
+ 5399 6545
+ 5399 1
= 6546 6547
+ 6503 2488
+ 6503 1
+ 2483 6550
= 6549 6551
+ 6523 8
+ 6523 1
+ 5 6554
= 6553 6555
all 6556
spec 34 5259 734
spec 6557 2477 6558
spec 6552 6523 6559
refl 6544
law 6561
subst 6548 6543 6525 6560 6562
+ 6538 1
+ 5399 6550
= 6564 6565
+ 5401 5
+ 6567 1
+ 5401 8
= 6568 6569
all 6570
spec 23 64 734
spec 6571 5259 6572
spec 6566 6536 6573
subst 6542 6544 6526 6563 6574
* 5 1817
* 221 1817
+ 6576 6577
* 17 1767
* 1334 1767
+ 6579 6580
= 6581 1
+ 6535 6577
+ 6538 6580
= 6584 6564
= 6580 1
+ 224 6487
+ 1618 6493
= 6588 1
+ 2477 6487
+ 2483 6493
= 6591 2488
spec 2523 117 2524
refl 6590
law 6594
subst 6592 6487 6523 6593 6595
+ 1 6493
= 6588 6597
refl 6587
law 6599
subst 6598 224 2477 2525 6600
subst 6589 6590 6536 6596 6601
* 1334 8
+ 1618 1620
= 6603 6604
spec 3118 1 3119
spec 6605 117 6606
subst 6586 6587 6536 6602 6607
refl 6583
law 6609
subst 6585 6577 6536 6608 6610
+ 1 6580
= 6581 6612
= 6579 1
+ 59 5259
+ 69 6503
+ 1 6503
= 6616 6617
= 70 2396
spec 66 5 734
spec 6619 1 6620
refl 6615
law 6622
subst 6618 59 64 6621 6623
* 117 8
+ 153 432
= 6625 6626
all 6627
spec 74 5 734
spec 6628 1 6629
spec 72 117 6630
subst 6614 6615 6535 6624 6631
refl 6578
law 6633
subst 6613 6576 6535 6632 6634
subst 6582 6583 6537 6611 6635
* 6532 1
+ 70 1620
= 6637 6638
* 140 1
+ 432 59
= 6640 6641
all 6642
spec 80 5 734
spec 6643 221 6644
spec 6639 1817 6645
subst 6534 6578 6537 6636 6646
subst 6534 6537 6526 6575 6647
* 1774 118
* 6532 2043
= 6650 6637
refl 6649
law 6652
subst 6651 118 1817 6029 6653
* 1 2043
= 6528 6655
spec 5721 5 5722
refl 6527
law 6658
subst 6656 2056 1774 6657 6659
subst 6530 6649 6531 6654 6660
subst 6530 6531 6526 6648 6661
subst 6529 6527 6526 6662 6659
+ 2477 5259
+ 64 6664
+ 6523 6665
+ 2483 6503
+ 5399 6667
+ 6539 6668
= 6669 1
+ 6523 6664
+ 64 6671
+ 6539 6667
+ 5399 6673
= 6674 6547
= 6673 1
+ 6523 5259
+ 2477 6677
+ 6539 6503
+ 2483 6679
= 6680 2488
+ 6539 1
+ 1 6539
= 6682 6683
spec 15 6523 734
spec 6684 5259 6685
refl 6678
law 6687
subst 6681 6677 6524 6686 6688
+ 6539 2488
+ 2483 6682
= 6690 6691
* 221 1686
+ 6693 8
+ 6693 1
+ 5 6695
= 6694 6696
all 6697
spec 34 6523 734
spec 6698 2477 6699
spec 6692 5259 6700
subst 6676 6678 6525 6689 6701
refl 6672
law 6703
subst 6675 6671 6525 6702 6704
+ 6539 6547
+ 5399 6682
= 6706 6707
spec 6698 64 6699
spec 6708 6664 6709
subst 6670 6672 6526 6705 6710
* 2056 1
+ 5259 6712
+ 6523 6713
+ 6539 6513
= 6715 6682
= 6513 1
+ 64 2477
+ 5259 6718
+ 5399 2483
+ 6503 6720
= 6721 1
+ 5259 2477
+ 64 6723
+ 6503 2483
+ 5399 6725
= 6726 6547
= 6550 6617
spec 15 5259 734
spec 6728 2477 6729
refl 6724
law 6731
subst 6727 6723 6664 6730 6732
+ 6503 6547
= 6734 6565
spec 6557 64 6558
spec 6735 2477 6736
subst 6722 6724 6665 6733 6737
= 6513 6550
= 6512 1
* 1774 1
* 6532 5
= 6742 1
+ 59 224
+ 69 1618
= 6745 1
+ 64 224
+ 5399 1618
= 6748 6547
refl 6747
law 6750
subst 6749 224 2477 2525 6751
= 6745 3087
refl 6744
law 6754
subst 6753 59 64 6621 6755
subst 6746 6747 6718 6752 6756
spec 6639 1 6645
subst 6743 6744 6718 6757 6758
= 6512 64
refl 6712
law 6761
subst 6760 2056 1774 6657 6762
subst 6740 6741 6718 6759 6763
refl 6713
law 6765
subst 6739 6712 6718 6764 6766
subst 6717 6719 6665 6738 6767
refl 6714
law 6769
subst 6716 6713 6665 6768 6770
+ 1 6513
= 6514 6772
+ 6487 6713
refl 6774
law 6775
subst 6773 6487 6523 6593 6776
subst 6522 6714 6666 6771 6777
subst 6522 6666 6526 6711 6778
subst 6522 6526 6527 6663 6779
subst 6516 118 17 6521 6780
subst 6506 2056 132 6511 6781
mp 6501 6502 6782
intro 6783
mp 6498 734 6784
intro 6785
gen 6786
mp 121 734 6787
intro 6788
dne 6789
mp 6492 734 6790
intro 6791
gen 6792
mp 136 734 6793
intro 6794
dne 6795
intro 6796
intro 6797
gen 6798
gen 6799
gen 6800
gen 6801
mp 163 6486 6802
intro 6803
+ 221 117
+ 6805 1
= 6806 138
imp 6807 89
all 6808
imp 6809 89
+ 1334 132
+ 6811 1
= 6812 6805
imp 6813 89
all 6814
imp 6815 89
+ 6805 8
= 6817 138
spec 6814 8 734
+ 6811 18
= 6820 1817
= 6820 2070
= 6820 1
+ 5 2441
+ 1 6824
+ 2056 118
+ 2069 2043
= 1 6827
= 6827 1
+ 1774 1817
+ 6532 1767
= 6831 1
+ 1 2441
+ 5 6833
spec 32 2441 6429
+ 221 1817
+ 5 6836
+ 1334 1767
+ 17 6838
= 6839 25
= 6838 1
+ 1 6805
+ 5 6811
= 6843 8
spec 5721 117 5722
refl 6842
law 6846
subst 6844 6805 2441 6845 6847
+ 1686 8
+ 5 3028
= 6849 6850
all 6851
spec 34 221 734
spec 6852 1 6853
spec 5610 117 6854
subst 6841 6842 6833 6848 6855
refl 6837
law 6857
subst 6840 6836 6833 6856 6858
+ 6532 1
+ 17 2064
= 6860 6861
spec 6439 221 6440
spec 6862 1817 6863
subst 6832 6837 6834 6859 6864
subst 6832 6834 6825 6835 6865
+ 1774 118
+ 6532 2043
= 6868 6860
refl 6867
law 6870
subst 6869 118 1817 6029 6871
+ 1 2043
= 6827 6873
refl 6826
law 6875
subst 6874 2056 1774 6657 6876
subst 6829 6867 6830 6872 6877
subst 6829 6830 6825 6866 6878
subst 6828 6826 6825 6879 6876
+ 2441 13
+ 2451 1869
= 6882 1
+ 1 1774
+ 117 6884
+ 5 6532
+ 132 6886
= 6887 1
+ 117 1774
+ 1 6889
+ 132 6532
+ 5 6891
= 6892 8
+ 132 25
= 6894 6436
spec 6039 5 6040
spec 6895 221 6896
refl 6890
law 6898
subst 6893 6889 6824 6897 6899
spec 6039 1 6040
spec 2494 1774 6901
subst 6888 6890 6825 6900 6902
+ 221 13
+ 117 6904
+ 1334 1869
+ 132 6906
= 6907 133
= 6906 1
+ 1 2056
+ 5 2069
= 6911 8
refl 6910
law 6913
subst 6912 2056 1774 6657 6914
spec 5610 5 6854
subst 6909 6910 6884 6915 6916
refl 6905
law 6918
subst 6908 6904 6884 6917 6919
+ 2451 1
+ 132 2064
= 6921 6922
= 2855 6036
all 6924
spec 23 117 734
spec 6925 221 6926
spec 6923 13 6927
subst 6883 6905 6885 6920 6928
subst 6883 6885 6825 6903 6929
+ 2441 8
+ 2451 18
= 6932 6921
refl 6931
law 6934
subst 6933 8 13 2807 6935
+ 1 18
= 6820 6937
refl 6817
law 6939
subst 6938 6805 2441 6845 6940
subst 6823 6931 6881 6936 6941
subst 6823 6881 6825 6930 6942
subst 6823 6825 6826 6880 6943
subst 6822 118 17 6521 6944
subst 6821 2056 132 6511 6945
mp 6818 6819 6946
intro 6947
mp 6816 734 6948
intro 6949
gen 6950
mp 121 734 6951
intro 6952
dne 6953
mp 6810 734 6954
intro 6955
gen 6956
mp 136 734 6957
intro 6958
dne 6959
intro 6960
intro 6961
gen 6962
gen 6963
gen 6964
gen 6965
mp 150 6804 6966
intro 6967
= 2492 17
spec 3300 8 734
+ 221 18
= 6971 1
= 6971 13
= 1 2054
refl 2043
law 6975
subst 6974 2043 117 734 6976
refl 117
law 6978
subst 949 117 2043 6977 6979
+ 1 1767
+ 2054 5
= 1 6982
= 6982 1
+ 1919 5
= 6985 1
+ 5 2504
spec 32 132 6429
+ 17 2056
= 6989 25
spec 2563 1 2564
refl 2493
law 6992
subst 6990 133 2504 6991 6993
+ 17 2038
= 1920 6995
spec 6439 132 6440
spec 6996 1 6997
subst 6986 2493 6987 6994 6998
subst 6986 6987 6981 6988 6999
= 6982 13
spec 2563 5 2564
refl 2513
law 7003
subst 7001 2043 1767 7002 7004
subst 6984 6460 6981 7000 7005
subst 6983 2513 6981 7006 7004
+ 132 13
+ 221 1869
= 7009 1
+ 5 2054
= 7011 8
refl 6873
law 7013
subst 7012 2043 1767 7002 7014
spec 5611 1 5612
spec 6038 5 7016
subst 7010 6873 6981 7015 7017
= 6971 2038
refl 2492
law 7020
subst 7019 8 13 2807 7021
subst 6972 7008 6981 7018 7022
subst 6972 6981 2513 7007 7023
subst 6973 2043 117 6980 7024
subst 6972 118 17 6521 7025
mp 6969 6970 7026
intro 7027
mp 3302 734 7028
intro 7029
gen 7030
mp 121 734 7031
intro 7032
dne 7033
mp 1974 734 7034
intro 7035
gen 7036
mp 121 734 7037
intro 7038
dne 7039
intro 7040
intro 7041
gen 7042
gen 7043
gen 7044
mp 131 6968 7045
intro 7046
= 2305 1
spec 111 0 734
= 2183 1
subst 7050 5 1 734 2308
mp 7048 7049 7051
intro 7052
intro 7053
gen 7054
gen 7055
mp 116 7047 7056
intro 7057
= 3360 198
spec 105 51 734
= 1 6
subst 7061 198 276 3441 6209
subst 3429 276 198 7062 3425
mp 7059 7060 7063
intro 7064
gen 7065
mp 108 7058 7066
intro 7067
spec 100 1 734
mp 3 7069 3898
intro 7070
gen 7071
mp 103 7068 7072
intro 7073
= 1004 1
spec 95 0 734
mp 7075 7076 3433
intro 7077
gen 7078
mp 98 7074 7079
intro 7080
= 1549 0
spec 90 0 734
mul0 1
law 7084
mp 7082 7083 7085
intro 7086
gen 7087
mp 93 7081 7088
intro 7089
* 69 198
* 5 198
* 17 7092
= 7091 7093
imp 84 7094
all 7095
* 59 0
* 5 1549
= 7097 7098
ind 84
* 69 0
= 7101 1
= 2389 70
= 1 4826
refl 1549
law 7105
subst 7104 1549 0 7085 7106
refl 4826
law 7108
subst 7103 0 1549 7107 7109
= 1 2389
mul0 5
law 7112
subst 7111 4826 0 7113 7109
subst 3206 4826 7098 7110 7114
mul0 59
law 7116
subst 7102 0 7098 7115 7117
mp 7099 7100 7118
* 336 6
= 7120 1
+ 82 69
* 336 5
+ 7123 336
= 7124 1
+ 83 69
* 117 69
+ 7127 336
= 7128 1
+ 59 5
* 17 7130
+ 69 17
* 117 7132
= 7133 432
* 17 6
= 1 7135
mulS 5 1
law 7137
refl 7092
law 7139
subst 7136 7092 7130 7138 7140
refl 7131
law 7142
subst 7134 7130 7092 7141 7143
= 1 7133
* 117 311
+ 7127 432
= 7146 7147
* 132 8
+ 260 255
= 7149 7150
all 7151
spec 74 17 734
spec 7152 59 7153
spec 7148 5 7154
subst 7145 7131 7126 7155 7143
subst 7129 7131 7093 7144 7156
+ 1 336
= 7124 7158
refl 7122
law 7160
subst 7159 82 83 734 7161
subst 7125 7126 7093 7157 7162
mulS 69 1
law 7164
subst 7121 7122 7093 7163 7165
intro 7166
gen 7167
mp 7096 7119 7168
gen 7169
gen 7170
mp 87 7090 7171
intro 7172
* 589 5
= 7174 1
* 1 18
* 5 589
= 7177 1
+ 2396 64
+ 5259 5399
= 7180 1
+ 70 64
+ 153 5399
= 7183 3174
spec 66 1 734
spec 65 5 7185
refl 7182
law 7187
subst 7184 64 59 7186 7188
+ 1 5399
= 7180 7190
spec 65 17 7185
refl 7179
law 7193
subst 7191 2396 70 7192 7194
subst 7181 7182 77 7189 7195
* 5 118
+ 5259 59
= 7197 7198
spec 74 1 734
spec 73 17 7200
spec 7199 5 7201
subst 7178 7179 77 7196 7202
* 589 1
* 1 589
= 7204 7205
spec 66 18 734
spec 7206 1 7207
subst 7175 7176 77 7203 7208
gen 7209
gen 7210
gen 7211
mp 81 7173 7212
intro 7213
* 17 6233
* 17 198
+ 69 7216
= 7215 7217
imp 72 7218
all 7219
* 5 1004
+ 59 4826
= 7221 7222
ind 72
* 17 2305
= 7225 1
= 69 1
+ 59 0
+ 69 0
= 7229 311
refl 7228
law 7231
subst 7230 0 4826 7114 7232
= 1 7229
add0 59
law 7235
subst 7234 7228 59 7236 7232
subst 7227 7228 7222 7233 7237
= 7225 70
refl 7221
law 7240
subst 7239 1004 1 3433 7241
subst 7226 59 7222 7238 7242
mp 7223 7224 7243
* 117 6247
= 7245 1
* 17 9
s 18
* 117 7248
= 7249 1
+ 68 17
* 117 18
+ 7252 117
= 7253 1
+ 71 17
+ 336 153
+ 7256 117
= 7257 1
+ 70 17
+ 69 7259
+ 153 117
+ 336 7261
= 7262 337
* 117 6
= 1 7264
mulS 17 1
law 7266
refl 7216
law 7268
subst 7265 7216 7259 7267 7269
refl 7260
law 7271
subst 7263 7259 7216 7270 7272
+ 7256 1
+ 336 3174
= 7274 7275
+ 3960 1
+ 402 8
= 7277 7278
all 7279
spec 23 69 734
spec 7280 70 7281
spec 7276 17 7282
subst 7258 7260 7217 7273 7283
= 7253 1817
refl 7251
law 7286
subst 7285 68 71 734 7287
subst 7254 7255 7217 7284 7288
mulS 17 8
law 7290
subst 7250 7251 7217 7289 7291
= 7245 432
addS 5 1
law 7294
refl 7215
law 7296
subst 7293 6233 9 7295 7297
subst 7246 7247 7217 7292 7298
intro 7299
gen 7300
mp 7220 7244 7301
gen 7302
gen 7303
mp 75 7214 7304
intro 7305
* 198 5
= 7092 7307
imp 65 7308
all 7309
= 1549 48
ind 65
= 4826 1
= 1 3901
spec 49 1 734
refl 48
law 7316
subst 7314 48 0 7315 7317
subst 7313 0 48 7318 7085
mp 7311 7312 7319
= 7135 1
= 7132 1
+ 64 5
* 6 17
= 1 7324
spec 62 1 734
spec 61 5 7326
refl 7307
law 7328
subst 7325 7307 7323 7327 7329
= 7132 42
refl 7130
law 7332
subst 7331 59 64 734 7333
subst 7322 7323 7307 7330 7334
subst 7321 7130 7307 7335 7138
intro 7336
gen 7337
mp 7310 7320 7338
gen 7339
mp 67 7306 7340
intro 7341
* 6 198
+ 7092 198
= 7343 7344
imp 61 7345
all 7346
+ 1549 0
= 5015 7348
ind 61
= 5019 1
+ 4826 0
= 1 7352
add0 1549
law 7354
refl 7348
law 7356
subst 7353 7348 1549 7355 7357
subst 3206 1549 7348 7358 7107
subst 7351 0 7348 7359 5023
mp 7349 7350 7360
* 173 6
= 7362 1
+ 4230 173
= 7364 1
+ 60 6
+ 69 5
+ 7367 173
= 7368 1
+ 60 5
s 7370
+ 7367 17
s 7372
= 7373 1
+ 7130 1
s 7375
+ 7132 5
s 7377
= 7378 1
+ 7130 198
+ 7132 6
= 7381 6235
refl 7380
law 7383
subst 7382 7130 7092 7141 7384
= 1 7381
addS 7130 1
law 7387
subst 7386 7380 7376 7388 7384
subst 7379 7380 7344 7385 7389
= 7373 198
+ 7367 1
+ 311 5
= 7392 7393
+ 3889 1
+ 337 5
= 7395 7396
all 7397
spec 29 59 734
spec 7398 1 7399
spec 7394 5 7400
refl 7371
law 7402
subst 7391 7370 7375 7401 7403
subst 7374 7376 7344 7390 7404
addS 60 5
law 7406
subst 7369 7371 7344 7405 7407
= 7364 6239
subst 7409 58 60 734 5150
subst 7365 7366 7344 7408 7410
mulS 6 1
law 7412
subst 7363 5148 7344 7411 7413
intro 7414
gen 7415
mp 7347 7361 7416
gen 7417
mp 63 7342 7418
intro 7419
* 51 198
= 7421 198
imp 56 7422
all 7423
* 51 0
= 7425 0
ind 56
mul0 51
law 7428
mp 7426 7427 7429
* 51 6
= 7431 1
+ 55 51
+ 1221 51
= 7434 1
+ 55 0
s 7436
+ 1221 0
s 7438
= 7439 1
s 55
s 1221
= 7442 198
refl 7441
law 7444
subst 7443 55 1 734 7445
= 7439 198
add0 55
law 7448
refl 7437
law 7450
subst 7447 7436 55 7449 7451
subst 7440 7441 198 7446 7452
addS 55 0
law 7454
subst 7435 7437 198 7453 7455
mulS 51 1
law 7457
subst 7432 7433 198 7456 7458
intro 7459
gen 7460
mp 7424 7430 7461
mp 57 7420 7462
intro 7463
= 3268 1
+ 1549 1
+ 4826 5
= 7467 1
= 7467 13
refl 7466
law 7470
subst 7469 1549 0 7085 7471
subst 7468 2 1 3898 7472
mulS 1 0
law 7474
subst 7465 7466 1 7473 7475
gen 7476
mp 54 7464 7477
intro 7478
* 0 198
= 7480 0
imp 49 7481
all 7482
* 0 0
= 7484 0
ind 49
mul0 0
law 7487
mp 7485 7486 7488
* 0 6
= 7490 1
+ 48 0
+ 3901 0
= 7493 1
add0 48
law 7495
subst 7494 48 0 734 7496
mulS 0 1
law 7498
subst 7491 7492 0 7497 7499
intro 7500
gen 7501
mp 7483 7489 7502
mp 50 7479 7503
intro 7504
= 118 25
= 117 17
imp 7506 7507
= 133 8
imp 7509 3978
all 7510
spec 40 17 734
spec 7511 5 7512
spec 7508 1 7513
= 620 1
spec 14 5 3424
subst 7515 13 8 7516 734
subst 2170 42 8 7517 1820
mp 36 7514 7518
intro 7519
gen 7520
gen 7521
gen 7522
mp 47 7505 7523
intro 7524
+ 17 198
= 7526 6233
imp 7527 37
imp 38 7528
all 7529
= 2305 1004
imp 7531 109
ind 38
subst 7050 1004 1 3433 734
subst 418 2305 1 7534 2311
intro 7535
mp 7532 7533 7536
= 6312 9
inj 25 8
law 7539
+ 117 6
= 7541 1
subst 7542 6233 9 7295 734
= 1 7541
addS 17 1
law 7545
refl 7526
law 7547
subst 7544 7526 6312 7546 7548
subst 6315 7526 9 7543 7549
mp 7538 7540 7550
mp 36 734 7551
intro 7552
intro 7553
gen 7554
mp 7530 7537 7555
gen 7556
gen 7557
mp 41 7525 7558
intro 7559
+ 117 18
= 7561 1
+ 589 5
= 7563 1
+ 1869 1
+ 17 118
= 606 7566
spec 6439 17 6440
spec 7567 1 7568
= 7563 13
refl 19
law 7571
subst 7570 18 1869 1879 7572
subst 7564 7565 31 7569 7573
= 1 7563
+ 589 1
+ 117 25
= 7576 7577
spec 2515 5 2516
spec 7578 1 7579
subst 7575 19 20 7580 7572
subst 7562 19 31 7574 7581
gen 7582
gen 7583
gen 7584
mp 35 7560 7585
intro 7586
+ 17 13
+ 140 17
= 1 7589
spec 2515 1 2516
spec 6438 5 7591
refl 26
law 7593
subst 7590 26 7588 7592 7594
= 7561 118
refl 20
law 7597
subst 7596 8 13 2807 7598
subst 7562 7588 26 7595 7599
subst 7564 20 26 7600 7580
gen 7601
gen 7602
gen 7603
mp 30 7587 7604
intro 7605
+ 18 198
+ 17 6233
= 7607 7608
imp 21 7609
all 7610
+ 8 0
+ 5 1004
= 7612 7613
ind 21
+ 18 0
= 7616 1
= 18 25
= 1 2305
refl 1004
law 7620
subst 7619 1004 1 3433 7621
subst 7618 1 1004 7622 2313
add0 8
law 7624
subst 7617 8 7613 7623 7625
mp 7614 7615 7626
+ 589 6
= 7628 1
s 19
s 7563
= 7631 1
s 20
s 7561
= 7634 1
+ 17 9
+ 117 7248
= 7637 118
= 1 6247
subst 7639 6233 9 7295 6289
refl 7636
law 7641
subst 7638 9 6233 7640 7642
= 1 7637
addS 17 8
law 7645
subst 7644 7636 7633 7646 7642
subst 7635 7636 7608 7643 7647
= 7631 198
refl 7630
law 7650
subst 7649 19 20 734 7651
subst 7632 7633 7608 7648 7652
addS 18 1
law 7654
subst 7629 7630 7608 7653 7655
intro 7656
gen 7657
mp 7611 7627 7658
gen 7659
gen 7660
mp 24 7606 7661
intro 7662
+ 198 5
= 6233 7664
imp 14 7665
all 7666
= 1004 2
ind 14
= 1 2845
refl 2
law 7671
subst 7670 2 1 3898 7672
subst 7048 1 2 7673 3433
mp 7668 7669 7674
= 7248 1
s 13
+ 6 17
= 1 7678
spec 11 1 734
spec 10 5 7680
refl 7664
law 7682
subst 7679 7664 7677 7681 7683
= 7248 198
refl 9
law 7686
subst 7685 8 13 734 7687
subst 7676 7677 7664 7684 7688
subst 6248 9 7664 7689 7295
intro 7690
gen 7691
mp 7667 7675 7692
gen 7693
mp 16 7663 7694
intro 7695
+ 6 198
s 6233
= 7697 7698
imp 10 7699
all 7700
+ 198 0
= 7702 3430
ind 10
+ 6 0
= 7705 1
subst 6187 1 1004 7622 6209
add0 198
law 7708
subst 7706 198 3430 7707 7709
mp 7703 7704 7710
+ 173 6
= 7712 1
s 7
s 6249
= 7715 1
s 9
s 7248
= 7718 198
refl 7717
law 7720
subst 7719 9 6233 7640 7721
= 7715 198
refl 7714
law 7724
subst 7723 7 9 734 7725
subst 7716 7717 7698 7722 7726
addS 6 1
law 7728
subst 7713 7714 7698 7727 7729
intro 7730
gen 7731
mp 7701 7711 7732
gen 7733
mp 12 7696 7734
intro 7735
+ 0 198
= 7737 198
imp 3 7738
all 7739
+ 0 0
= 7741 0
ind 3
add0 0
law 7744
mp 7742 7743 7745
+ 0 6
= 7747 1
s 2
s 2845
= 7750 198
refl 7749
law 7752
subst 7751 2 1 734 7753
addS 0 1
law 7755
subst 7748 7749 198 7754 7756
intro 7757
gen 7758
mp 7740 7746 7759
mp 4 7736 7760"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 12
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 9 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 12 result4
    (link Peanis.Theory.pa target part4.rest 2 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0)))) → (((∀ n1 : Nat, ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0)))) → False) → (∀ n1 : Nat, ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ (Nat.succ (Nat.succ 0)))))))) → (((((∀ n1 : Nat, ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0)))) → False) → (∀ n1 : Nat, ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ (Nat.succ (Nat.succ 0))))))) → (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0))))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = (Nat.succ 0)))) → (((∀ n1 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + n1) = n0))))) → (n1 = (Nat.succ 0)))) → False) → (∀ n1 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + n1) = n0))))) → (n1 = (Nat.succ (Nat.succ (Nat.succ 0)))))))) ∧ ((((∀ n1 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + n1) = n0))))) → (n1 = (Nat.succ 0)))) → False) → (∀ n1 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) + n1) = n0))))) → (n1 = (Nat.succ (Nat.succ (Nat.succ 0))))))) → (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = (Nat.succ 0))))))) :=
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
