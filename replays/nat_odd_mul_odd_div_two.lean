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
v n2
= 4 5
imp 3 6
+ 1 4
= 8 2
bot
imp 9 10
all 11
imp 12 10
v n1
s 14
+ 15 4
= 16 2
imp 17 10
all 18
imp 19 10
* 2 4
+ 21 14
v n3
= 22 23
imp 24 10
all 25
imp 26 10
imp 27 10
imp 20 28
imp 29 10
imp 13 30
imp 31 10
imp 7 32
imp 33 10
= 4 1
imp 34 35
all 36
= 4 14
imp 3 38
= 22 5
imp 40 10
all 41
imp 42 10
imp 43 10
imp 20 44
imp 45 10
imp 13 46
imp 47 10
imp 39 48
imp 49 10
imp 50 35
all 51
= 5 0
imp 3 53
* 2 23
+ 55 4
v n5
v n4
* 57 58
= 56 59
imp 60 10
imp 20 61
imp 62 10
imp 63 10
all 64
imp 65 10
imp 13 66
imp 67 10
imp 54 68
imp 69 10
= 14 0
imp 3 71
* 2 5
+ 73 4
= 74 58
imp 75 10
imp 20 76
imp 77 10
imp 78 10
all 79
imp 80 10
imp 13 81
imp 82 10
imp 72 83
imp 84 10
= 4 0
imp 3 86
* 2 14
+ 88 4
= 89 57
imp 90 10
imp 20 91
imp 92 10
imp 93 10
all 94
imp 95 10
imp 13 96
imp 97 10
imp 87 98
imp 99 10
* 58 14
+ 101 4
= 5 102
imp 100 103
imp 85 104
imp 70 105
all 106
all 107
all 108
imp 52 109
imp 37 110
all 111
all 112"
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
v n4
+ 116 1
= 117 101
imp 118 83
all 119
imp 120 83
+ 116 17
+ 122 1
+ 101 5
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
* 116 17
+ 135 1
* 101 5
= 136 137
imp 138 83
all 139
imp 140 83
imp 97 141
imp 121 142
all 143
all 144
all 145
all 146
s 17
+ 148 1
= 149 6
imp 150 83
all 151
imp 152 83
imp 97 153
all 154
all 155
= 7 5
imp 157 83
all 158
imp 159 83
imp 160 83
all 161
= 149 5
imp 163 83
all 164
imp 165 83
imp 93 83
imp 166 167
all 168
all 169
= 1 0
imp 171 83
s 1
= 5 173
imp 174 83
all 175
imp 176 83
imp 172 177
all 178
imp 97 83
= 8 17
imp 181 83
all 182
imp 183 83
imp 180 184
all 185
all 186
imp 167 166
imp 97 188
all 189
all 190
imp 184 93
imp 97 192
all 193
all 194
+ 51 1
= 196 5
imp 197 83
all 198
imp 199 83
imp 200 177
all 201
= 7 17
imp 203 83
all 204
imp 205 83
imp 180 206
all 207
all 208
s 116
+ 210 1
v n5
s 212
= 211 213
imp 214 83
all 215
imp 216 83
* 210 5
+ 218 101
= 219 212
* 210 1
+ 221 17
= 222 212
imp 223 184
imp 220 224
imp 217 225
all 226
all 227
all 228
all 229
all 230
all 231
s 101
+ 233 1
= 234 212
imp 235 83
all 236
imp 237 83
* 116 101
+ 239 17
= 240 212
imp 241 83
imp 238 242
imp 243 83
= 7 212
imp 245 83
all 246
imp 247 83
* 116 5
+ 249 1
= 250 212
imp 251 83
imp 248 252
imp 253 83
= 101 5
= 17 1
imp 256 83
imp 255 257
imp 258 83
imp 254 259
imp 244 260
all 261
all 262
all 263
all 264
all 265
all 266
= 17 0
= 5 0
imp 268 269
= 196 101
imp 271 83
all 272
imp 273 83
= 7 116
imp 275 83
all 276
imp 277 83
* 101 17
+ 279 1
= 280 116
imp 281 83
imp 278 282
imp 283 83
imp 284 83
all 285
imp 286 83
imp 274 287
imp 288 83
imp 270 289
imp 290 83
imp 268 171
+ 137 1
= 293 116
imp 294 83
imp 278 295
imp 296 83
imp 297 83
all 298
imp 299 83
imp 274 300
imp 301 83
imp 292 302
imp 303 83
imp 304 93
imp 291 305
all 306
all 307
all 308
all 309
= 7 101
imp 311 83
all 312
imp 313 83
+ 69 1
= 315 101
imp 316 83
imp 314 317
imp 318 83
imp 319 291
all 320
all 321
all 322
all 323
= 196 6
imp 325 83
all 326
imp 327 83
all 328
= 7 233
imp 330 83
all 331
imp 332 83
* 233 1
+ 334 5
= 335 17
imp 336 83
all 337
imp 338 83
imp 339 83
imp 333 340
imp 341 83
imp 342 83
all 343
imp 344 83
all 345
all 346
imp 319 83
all 348
imp 349 83
imp 350 83
all 351
imp 352 83
imp 200 353
all 354
all 355
= 1 101
imp 268 357
* 101 1
+ 359 5
= 360 116
imp 361 83
all 362
imp 363 83
imp 364 83
imp 314 365
imp 366 83
imp 274 367
imp 368 83
imp 358 369
imp 370 83
imp 319 371
all 372
all 373
all 374
all 375
= 1 17
imp 269 377
= 196 17
imp 379 83
all 380
imp 381 83
+ 70 5
= 383 101
imp 384 83
all 385
imp 386 83
imp 387 83
imp 206 388
imp 389 83
imp 382 390
imp 391 83
imp 378 392
imp 393 83
imp 394 83
all 395
imp 396 83
all 397
all 398
imp 371 319
imp 291 400
imp 274 401
all 402
all 403
all 404
all 405
imp 371 316
imp 291 407
all 408
all 409
all 410
all 411
s 51
= 413 0
= 250 0
imp 414 415
= 196 413
imp 417 83
all 418
imp 419 83
= 7 413
imp 421 83
all 422
imp 423 83
* 212 17
+ 425 5
* 413 426
+ 427 1
* 212 116
= 428 429
imp 430 83
imp 424 431
imp 432 83
imp 433 83
all 434
imp 435 83
imp 420 436
imp 437 83
imp 416 438
imp 439 83
imp 414 268
* 413 101
+ 442 1
= 443 429
imp 444 83
imp 424 445
imp 446 83
imp 447 83
all 448
imp 449 83
imp 420 450
imp 451 83
imp 441 452
imp 453 83
= 101 0
imp 414 455
* 413 116
+ 457 1
v n6
* 459 212
= 458 460
imp 461 83
imp 424 462
imp 463 83
imp 464 83
all 465
imp 466 83
imp 420 467
imp 468 83
imp 456 469
imp 470 83
imp 414 171
* 413 5
+ 473 1
= 474 460
imp 475 83
imp 424 476
imp 477 83
imp 478 83
all 479
imp 480 83
imp 420 481
imp 482 83
imp 472 483
imp 484 83
= 101 1
imp 485 486
imp 471 487
imp 414 269
* 413 17
+ 490 1
v n7
* 492 459
= 491 493
imp 494 83
imp 424 495
imp 496 83
imp 497 83
all 498
imp 499 83
imp 420 500
imp 501 83
imp 489 502
imp 503 83
= 474 493
imp 505 83
imp 424 506
imp 507 83
imp 508 83
all 509
imp 510 83
imp 420 511
imp 512 83
imp 472 513
imp 514 83
imp 515 93
imp 504 516
all 517
v n8
* 519 492
= 280 520
imp 521 83
imp 278 522
imp 523 83
imp 524 83
all 525
imp 526 83
imp 274 527
imp 528 83
imp 270 529
imp 530 83
= 293 520
imp 532 83
imp 278 533
imp 534 83
imp 535 83
all 536
imp 537 83
imp 274 538
imp 539 83
imp 292 540
imp 541 83
imp 542 93
imp 531 543
all 544
all 545
hyp
spec 309 239 547
spec 546 413 548
spec 518 17 549
spec 488 250 550
mp 454 551 547
+ 413 1
= 553 413
imp 554 83
all 555
imp 556 83
* 413 250
+ 558 51
= 559 239
imp 560 83
imp 557 561
imp 562 83
= 426 0
imp 414 564
* 459 101
+ 566 17
* 413 567
+ 568 1
= 569 460
imp 570 83
imp 424 571
imp 572 83
imp 573 83
all 574
imp 575 83
imp 420 576
imp 577 83
imp 565 578
imp 579 83
imp 433 580
imp 478 504
all 582
= 315 493
imp 584 83
imp 314 585
imp 586 83
imp 587 531
all 588
all 589
spec 323 239 547
spec 590 413 591
spec 583 250 592
spec 581 51 593
+ 413 0
= 595 413
spec 555 0 547
= 595 1
+ 51 51
= 1 413
= 1 599
= 599 1
+ 51 0
s 603
= 604 173
add0 51
law 606
refl 604
law 608
subst 605 603 51 607 609
addS 51 0
law 611
subst 602 604 413 610 612
refl 599
law 614
subst 601 599 413 613 615
refl 413
law 617
subst 600 413 599 616 618
+ 599 0
add0 599
law 621
+ 1 0
= 595 623
refl 595
law 625
subst 624 413 599 616 626
subst 598 620 599 622 627
subst 598 599 413 619 628
mp 596 597 629
intro 630
mp 557 547 631
+ 427 51
= 633 1
* 116 473
* 413 1
+ 636 51
+ 635 637
* 212 490
+ 473 51
+ 639 640
= 641 1
+ 635 116
+ 639 212
= 644 1
* 116 640
+ 490 51
* 212 647
* 212 1
= 648 649
= 1 116
imp 414 651
+ 636 5
= 653 212
imp 654 83
all 655
imp 656 83
imp 657 83
imp 424 658
imp 659 83
imp 420 660
imp 661 83
imp 652 662
imp 663 83
imp 664 83
all 665
= 1 212
imp 269 667
= 383 459
imp 669 83
all 670
imp 671 83
imp 672 83
imp 206 673
imp 674 83
imp 382 675
imp 676 83
imp 668 677
imp 678 83
imp 679 83
all 680
imp 681 83
spec 398 101 547
spec 682 413 683
= 647 116
+ 442 51
= 686 1
= 443 212
imp 688 83
imp 424 689
imp 690 83
imp 691 83
all 692
imp 693 83
imp 420 694
imp 695 83
imp 441 696
imp 697 83
= 458 459
imp 699 83
imp 424 700
imp 701 83
imp 702 83
all 703
imp 704 83
imp 420 705
imp 706 83
imp 456 707
imp 708 83
imp 414 667
= 653 459
imp 711 83
all 712
imp 713 83
imp 714 83
imp 424 715
imp 716 83
imp 420 717
imp 718 83
imp 710 719
imp 720 83
imp 721 688
imp 709 722
= 491 492
imp 724 83
imp 424 725
imp 726 83
imp 727 83
all 728
imp 729 83
imp 420 730
imp 731 83
imp 489 732
imp 733 83
= 1 459
imp 414 735
= 653 492
imp 737 83
all 738
imp 739 83
imp 740 83
imp 424 741
imp 742 83
imp 420 743
imp 744 83
imp 736 745
imp 746 83
= 474 459
imp 747 748
imp 734 749
all 750
= 280 519
imp 752 83
imp 278 753
imp 754 83
imp 755 83
all 756
imp 757 83
imp 274 758
imp 759 83
imp 270 760
imp 761 83
= 1 492
imp 268 763
= 360 519
imp 765 83
all 766
imp 767 83
imp 768 83
imp 314 769
imp 770 83
imp 274 771
imp 772 83
imp 764 773
imp 774 83
= 315 492
imp 775 776
imp 762 777
all 778
all 779
spec 411 116 547
spec 780 413 781
spec 751 17 782
spec 723 1 783
mp 698 784 547
mp 664 785 547
= 686 443
= 1 5
= 1 51
imp 721 789
spec 790 1 547
mp 664 791 547
refl 1
law 793
subst 788 1 51 792 794
refl 647
law 796
subst 787 51 1 795 797
subst 687 491 116 786 798
mp 685 547 799
intro 800
gen 801
mp 666 684 802
intro 803
dne 804
refl 646
law 806
subst 650 640 101 805 807
* 5 116
+ 809 116
+ 809 810
= 1 648
= 648 1
+ 5 5
+ 51 814
* 116 815
+ 17 17
+ 51 817
* 212 818
= 819 1
+ 809 809
+ 116 821
* 17 212
+ 823 823
+ 212 824
= 825 1
+ 116 809
+ 809 827
+ 212 823
+ 823 829
+ 823 1
= 830 831
+ 212 1
+ 1 212
= 833 834
spec 15 116 547
spec 835 809 836
refl 828
law 838
subst 832 827 810 837 839
+ 212 831
+ 823 833
= 841 842
+ 459 8
+ 459 1
+ 5 845
= 844 846
all 847
spec 34 116 547
spec 848 809 849
spec 843 809 850
subst 826 828 811 840 851
* 116 51
* 116 814
+ 853 854
* 212 51
* 212 817
+ 856 857
= 858 1
+ 116 854
+ 212 857
= 861 833
= 857 1
+ 249 249
+ 425 425
= 865 1
+ 809 249
+ 823 425
= 868 831
* 1 212
= 649 870
spec 66 116 547
spec 871 5 872
refl 867
law 874
subst 869 249 809 873 875
+ 1 425
= 865 877
refl 864
law 879
subst 878 249 809 873 880
subst 866 867 821 876 881
* 212 25
+ 425 649
= 883 884
* 459 8
* 459 5
* 459 1
+ 887 888
= 886 889
all 890
spec 74 116 547
spec 891 5 892
spec 885 5 893
subst 863 864 821 882 894
refl 860
law 896
subst 862 854 821 895 897
+ 1 857
= 858 899
spec 53 116 547
refl 855
law 902
subst 900 853 116 901 903
subst 859 860 822 898 904
* 212 196
+ 856 649
= 906 907
spec 891 51 892
spec 908 814 909
subst 820 855 822 905 910
subst 820 822 811 852 911
= 647 1
+ 814 51
+ 817 51
= 915 1
+ 51 5
+ 5 917
+ 17 196
+ 51 25
= 919 920
+ 101 8
+ 5 102
= 922 923
all 924
spec 34 5 547
spec 925 51 926
spec 921 5 927
+ 5 51
+ 5 929
+ 17 51
+ 17 931
= 932 25
= 25 42
spec 15 5 547
spec 934 51 935
refl 930
law 937
subst 933 929 917 936 938
+ 817 1
+ 17 25
= 940 941
+ 124 1
= 943 922
all 944
spec 23 5 547
spec 945 5 946
spec 942 51 947
subst 916 930 918 939 948
subst 916 918 815 928 949
+ 1 51
= 647 951
= 490 1
* 599 5
* 599 17
= 955 1
* 51 5
+ 957 957
* 51 17
+ 959 959
= 960 1
+ 5 957
+ 17 959
= 963 25
spec 56 5 547
refl 962
law 966
subst 964 957 5 965 967
+ 1 959
= 960 969
refl 958
law 971
subst 970 957 5 965 972
subst 961 962 814 968 973
* 599 1
+ 55 55
= 975 976
* 917 1
+ 55 59
= 978 979
all 980
spec 80 51 547
spec 981 51 982
spec 977 5 983
subst 956 958 814 974 984
* 1 17
= 490 986
refl 473
law 988
subst 987 413 599 616 989
subst 953 954 814 985 990
refl 640
law 992
subst 952 473 814 991 993
subst 913 914 815 950 994
subst 650 640 815 995 807
subst 813 816 811 912 996
subst 812 646 811 997 807
+ 821 116
+ 824 1
+ 823 831
= 1000 1001
* 101 459
+ 1003 5
+ 1004 1
+ 1003 8
= 1005 1006
all 1007
spec 23 809 547
spec 1008 809 1009
spec 1002 116 1010
= 644 834
= 639 1
= 639 649
refl 635
law 1015
subst 1014 473 814 991 1016
subst 1013 854 821 895 1017
refl 643
law 1019
subst 1012 635 821 1018 1020
subst 645 999 811 1011 1021
subst 645 811 646 998 1022
subst 645 646 239 808 1023
+ 639 1
= 641 1025
imp 721 83
all 1027
imp 269 735
= 383 492
imp 1030 83
all 1031
imp 1032 83
imp 1033 83
imp 206 1034
imp 1035 83
imp 382 1036
imp 1037 83
imp 1029 1038
imp 1039 83
imp 1040 83
all 1041
imp 1042 83
spec 398 116 547
spec 1043 413 1044
= 640 212
= 491 459
imp 1047 83
imp 424 1048
imp 1049 83
imp 1050 83
all 1051
imp 1052 83
imp 420 1053
imp 1054 83
imp 489 1055
imp 1056 83
= 443 492
imp 1058 83
imp 424 1059
imp 1060 83
imp 1061 83
all 1062
imp 1063 83
imp 420 1064
imp 1065 83
imp 441 1066
imp 1067 83
imp 747 1047
imp 1068 1069
= 491 519
imp 1071 83
imp 424 1072
imp 1073 83
imp 1074 83
all 1075
imp 1076 83
imp 420 1077
imp 1078 83
imp 489 1079
imp 1080 83
imp 414 763
= 653 519
imp 1083 83
all 1084
imp 1085 83
imp 1086 83
imp 424 1087
imp 1088 83
imp 420 1089
imp 1090 83
imp 1082 1091
imp 1092 83
= 474 492
imp 1093 1094
imp 1081 1095
all 1096
v n9
= 280 1098
imp 1099 83
imp 278 1100
imp 1101 83
imp 1102 83
all 1103
imp 1104 83
imp 274 1105
imp 1106 83
imp 270 1107
imp 1108 83
= 1 519
imp 268 1110
= 360 1098
imp 1112 83
all 1113
imp 1114 83
imp 1115 83
imp 314 1116
imp 1117 83
imp 274 1118
imp 1119 83
imp 1111 1120
imp 1121 83
= 315 519
imp 1122 1123
imp 1109 1124
all 1125
all 1126
spec 411 212 547
spec 1127 413 1128
spec 1097 5 1129
spec 1070 1 1130
mp 1057 1131 547
mp 721 1132 547
= 647 491
imp 747 789
spec 1135 1 547
mp 721 1136 547
subst 788 1 51 1137 794
subst 1134 51 1 1138 993
subst 913 474 212 1133 1139
mp 1046 547 1140
intro 1141
gen 1142
mp 1028 1045 1143
intro 1144
dne 1145
refl 638
law 1147
subst 1026 637 116 1146 1148
subst 642 643 239 1024 1149
+ 1 821
+ 1 1151
+ 51 1152
= 1 641
+ 1 1
+ 51 1155
+ 821 1156
+ 824 815
= 1158 1
+ 1 809
+ 1 1160
+ 51 1161
+ 809 1162
+ 5 823
+ 5 1164
+ 51 1165
+ 823 1166
= 1167 1
+ 809 1161
+ 51 1169
+ 823 1165
+ 51 1171
= 1172 196
= 1171 1
+ 809 1160
+ 1 1175
+ 823 1164
+ 5 1177
= 1178 8
+ 823 8
+ 5 831
= 1180 1181
+ 1003 1
+ 5 1183
= 1006 1184
all 1185
spec 34 809 547
spec 1186 1 1187
spec 1182 809 1188
refl 1176
law 1190
subst 1179 1175 1151 1189 1191
spec 1182 1160 1188
subst 1174 1176 1152 1192 1193
refl 1170
law 1195
subst 1173 1169 1152 1194 1196
+ 823 196
+ 51 831
= 1198 1199
spec 1186 51 1187
spec 1200 1161 1201
subst 1168 1170 1153 1197 1202
+ 809 1156
+ 809 1204
+ 823 815
+ 823 1206
= 1207 831
= 1206 1
+ 809 1155
+ 51 1210
+ 823 814
+ 51 1212
= 1213 196
= 1212 1
+ 809 1
+ 1 1216
+ 823 5
+ 5 1218
= 1219 8
+ 1 823
= 831 1221
spec 15 809 547
spec 1222 1 1223
refl 1217
law 1225
subst 1220 1216 1160 1224 1226
spec 1182 1 1188
subst 1215 1217 1161 1227 1228
refl 1211
law 1230
subst 1214 1210 1161 1229 1231
spec 1200 1155 1201
subst 1209 1211 1162 1232 1233
refl 1205
law 1235
subst 1208 1204 1162 1234 1236
spec 1002 1156 1010
subst 1159 1205 1163 1237 1238
subst 1159 1163 1153 1203 1239
+ 821 637
+ 824 640
= 1242 1000
= 640 1
+ 1155 51
= 914 1
+ 1 196
+ 5 196
+ 51 8
= 1248 1249
spec 34 1 547
spec 33 51 1251
spec 1250 1 1252
+ 1 951
= 930 8
spec 15 1 547
spec 14 51 1256
refl 1254
law 1258
subst 1255 951 196 1257 1259
+ 814 1
+ 5 8
= 1261 1262
spec 23 1 547
spec 22 1 1264
spec 1263 51 1265
subst 1246 1254 1247 1260 1266
subst 1246 1247 1156 1253 1267
= 640 951
= 473 1
= 954 1
= 958 1
+ 1 55
= 962 8
spec 56 1 547
refl 1273
law 1276
subst 1274 55 1 1275 1277
+ 1 957
= 958 1279
refl 976
law 1281
subst 1280 55 1 1275 1282
subst 1272 1273 1155 1278 1283
spec 977 1 983
subst 1271 976 1155 1284 1285
= 473 64
refl 636
law 1288
subst 1287 413 599 616 1289
subst 1270 975 1155 1286 1290
refl 637
law 1292
subst 1269 636 1155 1291 1293
subst 1244 1245 1156 1268 1294
refl 1241
law 1296
subst 1243 637 1156 1295 1297
+ 1 640
= 641 1299
subst 1300 635 821 1018 1148
subst 642 1241 1157 1298 1301
subst 642 1157 1153 1240 1302
subst 1154 638 1153 1303 1148
+ 1152 51
+ 5 824
+ 5 1306
+ 1307 51
= 1308 1
+ 51 1151
+ 1 1310
spec 1250 1151 1252
+ 1151 51
+ 1 1313
+ 1306 51
+ 5 1315
= 1316 8
= 1315 1
+ 51 821
+ 1 1319
spec 1250 821 1252
+ 821 51
+ 1 1322
+ 824 51
+ 5 1324
= 1325 8
= 1324 1
+ 51 809
+ 809 1328
spec 1200 809 1201
+ 809 51
+ 809 1331
+ 823 51
+ 823 1333
= 1334 831
spec 1222 51 1223
refl 1332
law 1337
subst 1335 1331 1328 1336 1338
spec 1002 51 1010
subst 1327 1332 1329 1339 1340
subst 1327 1329 1319 1330 1341
refl 1323
law 1343
subst 1326 1322 1319 1342 1344
+ 1306 1
+ 5 1000
= 1346 1347
spec 22 821 1264
spec 1348 51 1349
subst 1318 1323 1320 1345 1350
subst 1318 1320 1310 1321 1351
refl 1314
law 1353
subst 1317 1313 1310 1352 1354
+ 1307 1
+ 5 1346
= 1356 1357
spec 22 1151 1264
spec 1358 51 1359
subst 1309 1314 1311 1355 1360
subst 1309 1311 1153 1312 1361
= 633 951
= 427 1
* 599 1160
* 599 1164
= 1366 1
+ 1160 1160
+ 1164 1164
= 1369 1
+ 1164 1
= 1371 1181
spec 22 809 1264
spec 1372 1160 1373
subst 1370 1176 1152 1192 1374
* 51 1160
+ 1376 1376
* 51 1164
+ 1378 1378
= 1379 1
+ 1160 1376
+ 1164 1378
= 1382 1371
= 1378 1
* 51 809
+ 55 1385
* 51 823
+ 957 1387
= 1388 1
+ 1 1385
+ 5 1387
= 1391 8
spec 56 809 547
refl 1390
law 1394
subst 1392 1385 809 1393 1395
+ 1 1387
= 1388 1397
refl 1386
law 1399
subst 1398 55 1 1275 1400
subst 1389 1390 1160 1396 1401
* 51 8
+ 957 55
= 1403 1404
all 1405
spec 74 51 547
spec 1406 1 1407
spec 1405 809 1408
subst 1384 1386 1160 1402 1409
refl 1381
law 1411
subst 1383 1376 1160 1410 1412
+ 1 1378
= 1379 1414
refl 1377
law 1416
subst 1415 1376 1160 1410 1417
subst 1380 1381 1368 1413 1418
spec 977 1160 983
subst 1367 1377 1368 1419 1420
subst 1367 1368 1152 1375 1421
* 599 250
* 599 426
= 1424 975
= 426 1
= 426 13
refl 250
law 1428
subst 1427 249 809 873 1429
subst 1426 1216 1160 1224 1430
refl 1423
law 1432
subst 1425 250 1160 1431 1433
* 1 426
= 427 1435
refl 558
law 1437
subst 1436 413 599 616 1438
subst 1364 1423 1365 1434 1439
subst 1364 1365 1152 1422 1440
refl 559
law 1442
subst 1363 558 1152 1441 1443
subst 634 1305 1153 1362 1444
subst 634 1153 638 1304 1445
subst 634 638 239 1150 1446
mp 560 632 1447
intro 1448
mp 563 594 1449
mp 440 552 1450
intro 1451
intro 1452
intro 1453
gen 1454
gen 1455
gen 1456
intro 1457
intro 1458
gen 1459
gen 1460
intro 1461
imp 268 83
= 196 116
imp 1464 83
all 1465
imp 1466 83
imp 455 268
+ 239 1
= 1469 212
imp 1470 83
imp 248 1471
imp 1472 83
imp 1473 83
all 1474
imp 1475 83
imp 1467 1476
imp 1477 83
imp 1468 1478
imp 1479 83
imp 455 651
* 116 1
+ 1482 5
= 1483 212
imp 1484 83
all 1485
imp 1486 83
imp 1487 83
imp 278 1488
imp 1489 83
imp 1467 1490
imp 1491 83
imp 1481 1492
imp 1493 83
imp 1494 284
imp 1480 1495
imp 1467 1496
= 196 212
imp 1498 83
all 1499
imp 1500 83
= 116 0
imp 1502 269
= 7 459
imp 1504 83
all 1505
imp 1506 83
+ 425 1
= 1508 459
imp 1509 83
imp 1507 1510
imp 1511 83
imp 1512 83
all 1513
imp 1514 83
imp 1501 1515
imp 1516 83
imp 1503 1517
imp 1518 83
imp 1502 667
+ 649 5
= 1521 459
imp 1522 83
all 1523
imp 1524 83
imp 1525 83
imp 248 1526
imp 1527 83
imp 1501 1528
imp 1529 83
imp 1520 1530
imp 1531 83
imp 1532 254
imp 1519 1533
imp 1501 1534
all 1535
= 280 492
imp 1537 83
imp 278 1538
imp 1539 83
imp 1540 83
all 1541
imp 1542 83
imp 274 1543
imp 1544 83
imp 270 1545
imp 1546 83
imp 268 735
= 360 492
imp 1549 83
all 1550
imp 1551 83
imp 1552 83
imp 314 1553
imp 1554 83
imp 274 1555
imp 1556 83
imp 1548 1557
imp 1558 83
= 315 459
imp 1560 83
imp 314 1561
imp 1562 83
imp 1559 1563
imp 1547 1564
imp 274 1565
all 1566
all 1567
spec 405 101 547
spec 1568 17 1569
spec 1536 5 1570
spec 1497 1 1571
= 0 17
imp 1573 83
= 2 101
imp 1575 83
all 1576
imp 1577 83
= 0 1
imp 1579 83
imp 1580 200
imp 91 1581
spec 190 0 547
spec 1582 17 1583
spec 91 17 547
mp 1578 1584 1585
refl 0
law 1587
subst 171 0 17 547 1588
mp 268 547 1589
intro 1590
mp 1574 1586 1591
mp 274 1572 1592
mp 291 1593 547
mp 371 1594 547
mp 316 547 547
intro 1596
intro 1597
mp 318 1595 1598
intro 1599
dne 1600
mp 316 547 1601
intro 1602
+ 279 5
= 1604 1
mp 358 547 547
intro 1606
intro 1607
mp 370 547 1608
intro 1609
dne 1610
mp 268 1611 547
spec 3 1 547
= 1604 13
= 279 1
* 0 5
spec 49 5 547
= 279 986
refl 69
law 1619
subst 1618 17 0 547 1620
subst 1615 1616 0 1617 1621
refl 315
law 1623
subst 1614 69 0 1622 1624
subst 1605 2 1 1613 1625
subst 1605 1 101 1612 1626
mp 316 547 1627
intro 1628
mp 1463 1603 1629
intro 1630
dne 1631
intro 1632
intro 1633
gen 1634
gen 1635
gen 1636
gen 1637
mp 412 1462 1638
intro 1639
mp 288 547 547
intro 1641
intro 1642
mp 290 547 1643
intro 1644
dne 1645
mp 274 1646 547
= 149 116
imp 1648 83
all 1649
imp 1650 83
= 1604 116
imp 1652 83
imp 1651 1653
imp 1654 83
+ 1482 17
= 1656 212
imp 1657 83
all 1658
imp 1659 83
imp 1660 83
imp 1651 1661
imp 1662 83
imp 238 1658
imp 1664 83
+ 429 1
= 1666 459
imp 1667 83
imp 1507 1668
imp 1669 83
= 5 17
imp 1671 83
imp 486 1672
= 149 212
imp 1674 83
all 1675
imp 1676 83
+ 239 5
= 1678 212
imp 1679 83
imp 1677 1680
imp 1681 83
= 234 459
imp 1683 83
all 1684
imp 1685 83
+ 429 17
= 1687 459
imp 1688 83
imp 1686 1689
imp 1690 83
* 212 5
+ 1692 1
= 1693 459
imp 1694 83
imp 1507 1695
imp 1696 83
= 116 5
imp 1698 257
imp 1699 83
imp 1697 1700
imp 1691 1701
= 211 492
imp 1703 83
all 1704
imp 1705 83
+ 460 101
= 1707 492
imp 1708 83
imp 1706 1709
imp 1710 83
= 7 492
imp 1712 83
all 1713
imp 1714 83
+ 887 1
= 1716 492
imp 1717 83
imp 1715 1718
imp 1719 83
= 212 5
imp 486 83
imp 1721 1722
imp 1723 83
imp 1720 1724
imp 1711 1725
all 1726
= 234 519
imp 1728 83
all 1729
imp 1730 83
+ 493 17
= 1732 519
imp 1733 83
imp 1731 1734
imp 1735 83
= 7 519
imp 1737 83
all 1738
imp 1739 83
* 492 5
+ 1741 1
= 1742 519
imp 1743 83
imp 1740 1744
imp 1745 83
= 459 5
imp 1747 257
imp 1748 83
imp 1746 1749
imp 1736 1750
all 1751
all 1752
= 234 1098
imp 1754 83
all 1755
imp 1756 83
* 519 101
+ 1758 17
= 1759 1098
imp 1760 83
imp 1757 1761
imp 1762 83
= 7 1098
imp 1764 83
all 1765
imp 1766 83
* 519 5
+ 1768 1
= 1769 1098
imp 1770 83
imp 1767 1771
imp 1772 83
imp 1773 259
imp 1763 1774
all 1775
all 1776
all 1777
v n10
= 240 1779
imp 1780 83
imp 238 1781
imp 1782 83
= 250 1779
imp 1784 83
imp 248 1785
imp 1786 83
imp 1787 259
imp 1783 1788
all 1789
all 1790
all 1791
all 1792
spec 266 212 547
spec 1793 116 1794
spec 1778 101 1795
spec 1753 5 1796
spec 1727 1 1797
spec 1702 17 1798
mp 1682 1799 547
mp 1665 1800 547
mp 1671 547 547
intro 1802
intro 1803
mp 1673 1801 1804
intro 1805
dne 1806
subst 1670 5 17 1807 547
intro 1808
mp 238 547 547
mp 1657 1810 547
intro 1811
mp 1665 1809 1812
mp 244 547 1813
intro 1814
gen 1815
mp 1659 547 1816
intro 1817
dne 1818
intro 1819
mp 1660 547 547
intro 1821
intro 1822
mp 1662 547 1823
intro 1824
dne 1825
mp 1660 1820 1826
intro 1827
mp 1651 547 547
intro 1829
intro 1830
mp 1662 547 1831
intro 1832
dne 1833
mp 1651 1828 1834
intro 1835
= 5 116
imp 455 1837
imp 1467 1663
imp 1839 83
imp 1838 1840
mp 1839 547 547
intro 1842
intro 1843
mp 1841 547 1844
intro 1845
dne 1846
mp 1467 1847 547
mp 1663 1836 1848
intro 1849
mp 281 547 547
intro 1851
intro 1852
mp 283 547 1853
intro 1854
dne 1855
mp 281 1850 1856
intro 1857
mp 278 547 547
intro 1859
intro 1860
mp 283 547 1861
intro 1862
dne 1863
mp 278 1858 1864
intro 1865
mp 284 1866 547
mp 1655 547 1867
intro 1868
gen 1869
mp 286 1647 1870
intro 1871
dne 1872
intro 1873
intro 1874
intro 1875
gen 1876
gen 1877
gen 1878
gen 1879
mp 406 1640 1880
intro 1881
= 315 116
imp 1883 83
imp 314 1884
imp 1885 83
imp 1886 83
all 1887
imp 1888 83
imp 1889 83
all 1890
imp 1891 83
imp 200 1892
spec 355 5 547
spec 1893 1 1894
spec 1582 1 1583
spec 91 1 547
mp 91 1896 1897
subst 171 0 1 547 1588
mp 171 547 1899
intro 1900
mp 1580 1898 1901
mp 200 1895 1902
imp 371 83
all 1904
imp 1905 83
imp 1494 83
all 1907
imp 1908 83
spec 1907 1 547
imp 284 1494
imp 254 1532
all 1912
imp 1563 1559
all 1914
all 1915
spec 375 101 547
spec 1916 17 1917
spec 1913 5 1918
spec 1911 1 1919
mp 319 1920 547
mp 371 1910 1921
intro 1922
mp 1909 547 1923
intro 1924
gen 1925
mp 349 547 1926
intro 1927
dne 1928
mp 1906 547 1929
intro 1930
gen 1931
mp 352 1903 1932
intro 1933
dne 1934
mp 397 547 1935
intro 1936
= 5 5
imp 171 1938
+ 59 17
= 1940 17
imp 1941 83
all 1942
imp 1943 83
imp 1944 83
imp 166 1945
imp 1946 83
imp 200 1947
imp 1948 83
imp 1939 1949
imp 1950 83
spec 395 5 547
refl 5
law 1953
intro 1954
mp 1939 547 1955
imp 200 1580
spec 169 0 547
spec 1957 1 1958
mp 200 1959 547
subst 788 1 0 547 794
mp 1579 1960 1961
intro 1962
dne 1963
intro 1964
mp 1948 1956 1965
intro 1966
mp 1951 1952 1967
intro 1968
mp 397 547 1969
intro 1970
mp 172 1937 1971
intro 1972
dne 1973
gen 1974
gen 1975
mp 399 1882 1976
intro 1977
spec 1957 17 1958
= 196 148
imp 1980 83
all 1981
imp 1982 83
imp 166 200
imp 1983 1984
imp 97 200
imp 382 1986
all 1987
spec 114 51 547
spec 1988 173 1989
spec 1985 17 1990
imp 91 328
spec 155 0 547
spec 1992 1 1993
mp 91 1994 1897
mp 328 1991 1995
mp 314 547 547
intro 1997
intro 1998
mp 318 547 1999
intro 2000
dne 2001
mp 314 1996 2002
mp 274 1979 2003
refl 17
law 2005
subst 357 17 0 547 2006
mp 1573 2004 2007
intro 2008
dne 2009
intro 2010
mp 358 547 2011
mp 314 547 2002
spec 362 5 547
mp 318 547 1598
intro 2015
dne 2016
mp 316 2014 2017
intro 2018
mp 364 2013 2019
intro 2020
intro 2021
mp 368 2012 2022
intro 2023
intro 2024
gen 2025
gen 2026
gen 2027
gen 2028
mp 376 1978 2029
intro 2030
spec 201 1 547
mp 200 2032 547
imp 300 83
all 2034
imp 2035 83
= 315 212
imp 2037 83
imp 314 2038
imp 2039 83
imp 2040 83
all 2041
imp 2042 83
imp 2043 83
all 2044
imp 2045 83
subst 377 5 173 547 1954
= 7 148
imp 2048 83
all 2049
imp 2050 83
* 148 1
+ 2052 5
= 2053 116
imp 2054 83
all 2055
imp 2056 83
imp 2057 83
imp 2051 2058
imp 2059 83
imp 2060 83
all 2061
spec 346 1 547
spec 345 17 2063
= 7 210
imp 2065 83
all 2066
imp 2067 83
* 233 5
+ 2069 1
= 2070 212
imp 2071 83
imp 2068 2072
imp 2073 83
imp 2074 83
all 2075
imp 2076 83
imp 2077 83
all 2078
imp 2079 83
= 7 213
imp 2081 83
all 2082
imp 2083 83
+ 218 1
= 2085 459
imp 2086 83
imp 2084 2087
imp 2088 83
imp 2089 83
all 2090
imp 2091 83
imp 2092 83
all 2093
imp 2094 83
spec 2093 1 547
= 149 233
imp 2097 83
all 2098
imp 2099 83
imp 2100 2055
imp 2101 83
spec 2075 5 547
mp 2100 547 547
mp 2054 2104 547
intro 2105
mp 2102 2103 2106
intro 2107
mp 2077 2096 2108
intro 2109
mp 2095 547 2110
intro 2111
gen 2112
mp 2056 547 2113
intro 2114
dne 2115
intro 2116
mp 2057 547 547
intro 2118
intro 2119
mp 2059 547 2120
intro 2121
dne 2122
mp 2057 2117 2123
intro 2124
mp 2051 547 547
intro 2126
intro 2127
mp 2059 547 2128
intro 2129
dne 2130
mp 2051 2125 2131
intro 2132
mp 2060 2133 547
mp 2080 547 2134
intro 2135
gen 2136
mp 2062 2064 2137
intro 2138
dne 2139
subst 2046 173 5 2047 2140
mp 2036 547 2141
intro 2142
gen 2143
mp 176 2033 2144
intro 2145
dne 2146
intro 2147
gen 2148
gen 2149
mp 356 2031 2150
intro 2151
= 335 148
imp 2153 83
all 2154
imp 2155 83
imp 2156 83
imp 333 2157
imp 2158 83
imp 2159 83
all 2160
imp 2161 83
imp 345 2162
all 2163
= 2053 0
imp 2165 83
all 2166
imp 2167 83
imp 2168 83
imp 2051 2169
imp 2170 83
imp 2171 83
all 2172
imp 2173 83
ind 345
+ 58 0
= 2176 0
imp 2177 83
all 2178
imp 2179 83
imp 2180 83
imp 328 2181
imp 2182 83
spec 2172 0 547
spec 328 1 547
mp 328 547 2185
* 173 0
+ 2187 0
= 2188 0
spec 2178 0 547
* 6 0
+ 2191 0
= 2192 1
mul0 173
law 2194
add0 2187
law 2196
subst 2193 2187 0 2195 2197
mp 2189 2190 2198
intro 2199
mp 2180 2186 2200
intro 2201
mp 2183 2184 2202
intro 2203
mp 2174 2175 2204
+ 221 5
= 2206 233
imp 2207 83
all 2208
imp 2209 83
imp 2210 83
imp 2068 2211
imp 2212 83
imp 2213 83
all 2214
imp 2215 83
mp 339 547 547
intro 2217
intro 2218
mp 341 547 2219
intro 2220
dne 2221
* 213 1
+ 2223 5
= 2224 210
imp 2225 83
all 2226
imp 2227 83
imp 2228 83
imp 2084 2229
imp 2230 83
imp 2231 83
all 2232
imp 2233 83
= 6 233
imp 2235 83
s 148
+ 2237 1
= 2238 210
imp 2239 83
all 2240
imp 2241 83
+ 221 148
= 2243 233
imp 2244 83
all 2245
imp 2246 83
imp 2247 83
imp 2242 2248
imp 2249 83
spec 2232 6 547
= 149 210
imp 2252 83
all 2253
imp 2254 83
= 234 5
imp 2256 83
all 2257
imp 2258 83
= 148 1
imp 2260 83
s 233
+ 2262 1
= 2263 5
imp 2264 83
all 2265
imp 2266 83
imp 2261 2267
imp 2259 2268
spec 190 6 547
spec 2269 233 2270
mp 2255 2271 547
mp 2236 2272 547
mp 2242 547 2273
+ 334 6
= 2275 148
spec 2245 1 547
+ 218 148
= 2278 1
s 335
+ 218 17
s 2281
= 2282 173
refl 2280
law 2284
subst 2283 335 17 547 2285
addS 334 5
law 2287
subst 2279 2280 148 2286 2288
mp 2276 2277 2289
intro 2290
mp 2247 2274 2291
intro 2292
mp 2250 2251 2293
intro 2294
mp 2234 547 2295
intro 2296
= 196 210
imp 2298 83
all 2299
imp 2300 83
+ 221 0
= 2302 233
imp 2303 83
all 2304
imp 2305 83
imp 2306 83
imp 2301 2307
imp 2308 83
spec 2232 0 547
spec 328 101 547
mp 2301 547 2311
* 233 173
+ 2313 0
= 2314 148
spec 2304 173 547
* 210 6
+ 2317 0
= 2318 1
+ 334 233
+ 218 210
= 2321 1
+ 64 1
+ 64 148
= 2323 2324
= 1 210
= 1 148
refl 6
law 2328
subst 2327 6 233 547 2329
refl 233
law 2331
subst 2326 233 6 2330 2332
+ 58 6
refl 2334
law 2335
subst 2325 6 233 2333 2336
subst 2322 2275 148 2289 2337
mulS 233 1
law 2339
add0 2313
law 2341
subst 2319 2313 2320 2340 2342
subst 2319 2320 148 2338 2343
mp 2315 2316 2344
intro 2345
mp 2306 2312 2346
intro 2347
mp 2309 2310 2348
intro 2349
mp 2234 547 2350
intro 2351
mp 2236 2297 2352
intro 2353
dne 2354
mp 2234 547 2355
intro 2356
gen 2357
mp 338 2222 2358
intro 2359
dne 2360
intro 2361
mp 333 547 547
intro 2363
intro 2364
mp 341 547 2365
intro 2366
dne 2367
mp 333 2362 2368
mp 2216 547 2369
intro 2370
gen 2371
mp 344 547 2372
intro 2373
dne 2374
intro 2375
gen 2376
mp 2164 2205 2377
gen 2378
mp 347 2152 2379
intro 2380
gen 1995
mp 329 2381 2382
intro 2383
mp 270 547 2011
spec 285 1 547
mp 319 2386 547
intro 2387
intro 2388
mp 288 2385 2389
intro 2390
intro 2391
gen 2392
gen 2393
gen 2394
gen 2395
mp 324 2384 2396
intro 2397
mp 274 1646 1592
= 136 212
imp 2400 83
imp 248 2401
imp 2402 83
imp 2403 83
all 2404
imp 455 269
imp 2405 83
imp 1467 2407
imp 2408 83
imp 2406 2409
mp 2408 547 547
intro 2411
intro 2412
mp 2410 547 2413
intro 2414
dne 2415
= 0 101
imp 2417 83
= 2 116
imp 2419 83
all 2420
imp 2421 83
spec 1582 101 1583
spec 91 101 547
mp 2422 2423 2424
subst 171 0 101 547 1588
mp 455 547 2426
intro 2427
mp 2418 2425 2428
mp 1467 2416 2429
= 101 17
imp 2431 167
* 212 101
+ 2433 1
= 2434 459
imp 2435 83
imp 1507 2436
imp 2437 83
= 116 101
imp 2439 257
imp 2440 83
imp 2438 2441
imp 1691 2442
spec 1727 17 1797
spec 2443 1 2444
mp 1682 2445 547
mp 2403 2446 547
mp 2431 547 547
intro 2448
intro 2449
mp 2432 2447 2450
intro 2451
dne 2452
intro 2453
mp 2400 547 547
intro 2455
intro 2456
mp 2402 547 2457
intro 2458
dne 2459
mp 2400 2454 2460
intro 2461
mp 248 547 547
intro 2463
intro 2464
mp 2402 547 2465
intro 2466
dne 2467
mp 248 2462 2468
intro 2469
mp 2403 2470 547
mp 2431 547 2471
intro 2472
gen 2473
mp 2405 2430 2474
intro 2475
dne 2476
intro 2477
mp 281 2478 1856
intro 2479
mp 278 2480 1864
intro 2481
mp 284 2482 547
mp 37 547 2483
intro 2484
gen 2485
mp 286 2399 2486
intro 2487
dne 2488
mp 93 547 2489
intro 2490
mp 292 547 547
intro 2492
intro 2493
mp 303 547 2494
intro 2495
dne 2496
mp 268 2497 547
subst 788 1 0 2498 794
mp 270 547 547
intro 2500
intro 2501
mp 290 547 2502
intro 2503
dne 2504
mp 268 2505 547
subst 256 0 1 2499 2506
mp 93 547 2507
intro 2508
mp 1463 2491 2509
intro 2510
dne 2511
intro 2512
intro 2513
gen 2514
gen 2515
gen 2516
gen 2517
mp 310 2398 2518
intro 2519
= 212 173
imp 2521 83
all 2522
spec 201 116 547
= 196 233
imp 2525 83
all 2526
imp 2527 83
= 211 5
imp 2529 83
all 2530
imp 2531 83
imp 2532 200
imp 2301 2533
spec 1988 148 1989
spec 2534 116 2535
spec 1992 17 1993
mp 1578 2537 1585
mp 2528 2536 2538
intro 1810
intro 2540
mp 243 547 2541
intro 2542
dne 2543
mp 238 2539 2544
mp 1501 2524 2545
= 116 17
imp 255 83
imp 2547 2548
imp 2549 83
= 211 6
imp 2551 83
all 2552
imp 2553 83
* 173 116
+ 2555 101
= 2556 459
imp 2557 83
imp 2554 2558
imp 2559 83
* 173 17
+ 2561 5
= 2562 459
imp 2563 83
imp 153 2564
imp 2565 83
= 102 212
imp 2567 83
all 2568
imp 2569 83
= 833 101
imp 2571 83
all 2572
imp 2573 83
= 845 5
imp 2575 83
all 2576
imp 2577 83
= 8 459
imp 2579 83
all 2580
imp 2581 83
= 212 1
imp 2582 2583
imp 2578 2584
spec 194 116 547
spec 2585 17 2586
= 234 148
imp 2588 83
all 2589
imp 2590 83
* 6 101
+ 2592 17
= 2593 492
+ 58 116
= 2595 492
= 8 116
imp 2597 83
all 2598
imp 2599 83
imp 2596 2600
imp 2594 2601
imp 2591 2602
= 211 233
imp 2604 83
all 2605
imp 2606 83
* 148 5
+ 2608 101
= 2609 519
+ 2052 212
= 2611 519
imp 2612 184
imp 2610 2613
imp 2607 2614
all 2615
+ 213 1
= 2617 210
imp 2618 83
all 2619
imp 2620 83
+ 2069 116
= 2622 1098
+ 334 17
= 2624 1098
imp 2625 184
imp 2623 2626
imp 2621 2627
all 2628
all 2629
= 219 1779
= 222 1779
imp 2632 184
imp 2631 2633
imp 217 2634
all 2635
all 2636
all 2637
v n11
= 219 2639
= 222 2639
imp 2641 184
imp 2640 2642
imp 217 2643
all 2644
all 2645
all 2646
all 2647
spec 231 459 547
spec 2648 1 2649
spec 2638 5 2650
spec 2630 101 2651
spec 2616 17 2652
spec 2603 116 2653
mp 153 2654 547
mp 2563 2655 547
mp 2557 2656 547
mp 2574 2587 2657
= 2617 148
imp 2659 83
all 2660
imp 2661 83
* 6 212
+ 2663 116
= 2664 492
+ 58 17
= 2666 492
imp 2667 2582
imp 2665 2668
imp 2662 2669
s 459
+ 2671 1
= 2672 233
imp 2673 83
all 2674
imp 2675 83
+ 2608 212
= 2677 519
+ 2052 101
= 2679 519
imp 2680 184
imp 2678 2681
imp 2676 2682
all 2683
s 492
+ 2685 1
= 2686 210
imp 2687 83
all 2688
imp 2689 83
+ 2069 459
= 2691 1098
imp 2692 2626
imp 2690 2693
all 2694
all 2695
spec 2638 101 2650
spec 2696 5 2697
spec 2684 116 2698
spec 2670 17 2699
mp 2554 2700 547
mp 2557 2701 547
mp 2563 2702 547
mp 2570 2658 2703
mp 2547 547 2704
+ 2555 5
= 2556 2706
+ 1 116
= 2708 42
imp 2709 2547
= 834 13
imp 2711 1721
all 2712
spec 46 101 547
spec 2713 5 2714
spec 2710 2555 2715
= 2664 1
= 492 1
= 2593 2666
refl 116
law 2720
subst 667 116 17 2704 2721
refl 2562
law 2723
subst 2719 17 116 2722 2724
= 1 2593
subst 2726 2562 459 547 2724
subst 2718 2562 2706 2725 2727
subst 2717 459 2706 2728 547
mp 2707 2716 2729
mp 255 2705 2730
intro 2731
intro 2732
mp 2563 547 547
intro 2734
intro 2735
mp 2565 547 2736
intro 2737
dne 2738
mp 2563 2733 2739
intro 2740
mp 153 547 547
intro 2742
intro 2743
mp 2565 547 2744
intro 2745
dne 2746
mp 153 2741 2747
intro 2748
* 1 101
+ 2750 17
= 2751 492
imp 2752 83
imp 2259 2753
imp 2754 83
subst 2755 212 173 547 547
mp 2566 2749 2756
intro 2757
mp 2557 547 547
intro 2759
intro 2760
mp 2559 547 2761
intro 2762
dne 2763
mp 2557 2758 2764
intro 2765
mp 2554 547 547
intro 2767
intro 2768
mp 2559 547 2769
intro 2770
dne 2771
mp 2554 2766 2772
intro 2773
= 2617 5
imp 2775 83
all 2776
imp 2777 83
+ 870 116
= 2779 492
imp 2780 83
imp 2778 2781
imp 2782 83
subst 2783 212 173 547 547
mp 2560 2774 2784
mp 2550 547 2785
intro 2786
gen 2787
mp 2523 2546 2788
intro 2789
dne 2790
intro 2791
intro 2792
gen 2793
gen 2794
gen 2795
gen 2796
gen 2797
gen 2798
mp 267 2520 2799
intro 2800
* 213 17
+ 2802 116
s 2803
+ 2804 1
= 2805 2803
imp 2806 83
all 2807
imp 2808 83
spec 161 219 547
* 213 5
+ 2811 101
+ 2812 1
= 2813 2803
imp 2814 83
all 2815
imp 2816 83
= 2805 2812
imp 2818 83
all 2819
imp 2820 83
* 2671 101
+ 2822 212
s 2823
+ 2824 1
* 2671 17
+ 2826 116
= 2825 2827
imp 2828 83
all 2829
imp 2830 83
+ 2827 1
= 2832 5
imp 2833 83
all 2834
imp 2835 83
= 2825 5
imp 2837 83
all 2838
imp 2839 83
imp 2836 2840
imp 2831 2841
* 2685 116
+ 2843 459
s 2844
+ 2845 1
= 2846 17
imp 2847 83
all 2848
imp 2849 83
= 2846 5
imp 2851 83
all 2852
imp 2853 83
imp 97 2854
imp 2850 2855
all 2856
s 219
spec 114 2858 547
spec 2857 222 2859
spec 2842 219 2860
+ 2802 213
+ 2862 1
= 2863 2812
imp 2864 83
all 2865
imp 2866 83
= 2805 2862
imp 2868 83
all 2869
imp 2870 83
+ 2822 2671
= 2825 2872
imp 2873 83
all 2874
imp 2875 83
+ 2872 1
= 2877 5
imp 2878 83
all 2879
imp 2880 83
imp 2881 2840
imp 2876 2882
spec 2857 2321 2859
spec 2883 222 2884
+ 2802 210
+ 2886 1
= 2887 2862
imp 2888 83
all 2889
imp 2890 83
= 2805 2886
imp 2892 83
all 2893
imp 2894 83
+ 2822 213
= 2825 2896
imp 2897 83
all 2898
imp 2899 83
+ 2896 1
= 2901 5
imp 2902 83
all 2903
imp 2904 83
imp 2905 2840
imp 2900 2906
+ 218 233
spec 2857 2908 2859
spec 2907 2321 2909
= 2858 2908
= 2804 1
imp 2912 2840
spec 99 2858 547
spec 2913 2908 2914
= 1 2886
addS 218 101
law 2917
refl 2908
law 2919
subst 2916 2908 2858 2918 2920
mp 2911 2915 2921
mp 2895 2910 2922
+ 2802 1
= 2924 2802
imp 2925 83
all 2926
imp 2927 83
+ 2822 1
= 2929 2822
imp 2930 83
all 2931
imp 2932 83
+ 2822 5
= 2901 2934
imp 2935 83
all 2936
imp 2937 83
imp 2778 2938
imp 2933 2939
+ 2843 1
= 2941 2843
imp 2942 83
all 2943
imp 2944 83
+ 2843 17
+ 2946 1
+ 2843 5
= 2947 2948
imp 2949 83
all 2950
imp 2951 83
imp 97 2952
imp 2945 2953
all 2954
s 519
* 2956 212
+ 2957 1
= 2958 101
imp 2959 83
all 2960
imp 2961 83
+ 2957 17
+ 2963 1
= 2964 124
imp 2965 83
all 2966
imp 2967 83
imp 97 2968
imp 2962 2969
all 2970
all 2971
spec 133 218 547
spec 2972 218 2973
spec 2955 233 2974
spec 2940 210 2975
spec 86 218 547
mp 2928 2976 2977
mp 217 2978 547
mp 2891 2923 2979
mp 2871 2885 2980
+ 2811 1
= 2982 2812
imp 2983 83
all 2984
imp 2985 83
= 2863 2811
imp 2987 83
all 2988
imp 2989 83
= 2877 2826
imp 2991 83
all 2992
imp 2993 83
+ 2826 1
= 2995 5
imp 2996 83
all 2997
imp 2998 83
imp 2999 2881
imp 2994 3000
+ 2843 2685
+ 3002 1
= 3003 17
imp 3004 83
all 3005
imp 3006 83
= 3003 5
imp 3008 83
all 3009
imp 3010 83
imp 97 3011
imp 3007 3012
all 3013
spec 114 2321 547
spec 3014 221 3015
spec 3001 222 3016
* 213 148
+ 3018 1
= 3019 2811
imp 3020 83
all 3021
imp 3022 83
= 2863 3018
imp 3024 83
all 3025
imp 3026 83
* 2671 233
= 2877 3028
imp 3029 83
all 3030
imp 3031 83
+ 3028 1
= 3033 5
imp 3034 83
all 3035
imp 3036 83
imp 3037 2881
imp 3032 3038
spec 3014 2317 3015
spec 3039 221 3040
= 2321 2317
= 2862 1
imp 3043 2881
spec 99 2321 547
spec 3044 2317 3045
= 1 3018
mulS 210 5
law 3048
refl 2317
law 3050
subst 3047 2317 2321 3049 3051
mp 3042 3046 3052
mp 3027 3041 3053
= 2617 213
imp 3055 83
all 3056
imp 3057 83
= 2672 2671
imp 3059 83
all 3060
imp 3061 83
* 2671 5
= 3033 3063
imp 3064 83
all 3065
imp 3066 83
imp 2259 3067
imp 3062 3068
= 2686 2685
imp 3070 83
all 3071
imp 3072 83
* 2685 17
+ 3074 1
* 2685 5
= 3075 3076
imp 3077 83
all 3078
imp 3079 83
imp 97 3080
imp 3073 3081
all 3082
+ 2956 1
= 3084 101
imp 3085 83
all 3086
imp 3087 83
* 2956 17
+ 3089 1
= 3090 137
imp 3091 83
all 3092
imp 3093 83
imp 97 3094
imp 3088 3095
all 3096
all 3097
spec 146 210 547
spec 3098 210 3099
spec 3083 6 3100
spec 3069 1 3101
spec 86 210 547
mp 3058 3102 3103
mp 166 3104 547
mp 3023 3054 3105
mp 2990 3017 3106
= 222 222
spec 2984 17 547
refl 222
law 3110
mp 3108 3109 3111
intro 3112
mp 2986 3107 3113
mp 2867 2981 3114
mp 2821 2861 3115
= 222 219
= 2812 1
imp 3118 2836
spec 99 222 547
spec 3119 219 3120
= 1 2803
refl 219
law 3123
subst 3122 219 212 547 3124
subst 3118 212 219 3125 547
mp 3117 3121 3126
mp 2817 3116 3127
mp 2809 2810 3128
intro 3129
imp 184 83
spec 208 1 547
spec 207 5 3132
mp 3131 3133 547
mp 166 3130 3134
intro 3135
dne 3136
intro 3137
intro 3138
intro 3139
gen 3140
gen 3141
gen 3142
gen 3143
gen 3144
gen 3145
mp 232 2801 3146
intro 3147
imp 788 83
spec 190 1 547
spec 189 5 3150
imp 110 83
= 8 101
imp 3153 83
all 3154
imp 3155 83
imp 3152 3156
spec 186 5 547
spec 3157 1 3158
mp 180 3159 547
mp 184 3151 3160
imp 256 110
spec 99 5 547
spec 3162 1 3163
subst 788 1 5 547 794
mp 93 3164 3165
mp 97 547 3166
intro 3167
mp 3149 3161 3168
intro 3169
gen 3170
gen 3171
mp 209 3148 3172
intro 3173
spec 178 1 547
mp 172 3175 1963
intro 3176
gen 3177
mp 202 3174 3178
intro 3179
= 149 17
imp 3181 83
all 3182
imp 3183 83
spec 161 5 547
= 234 17
imp 3186 83
all 3187
imp 3188 83
imp 97 2259
imp 3189 3190
= 211 17
imp 3192 83
all 3193
imp 3194 83
imp 97 2532
imp 3195 3196
all 3197
spec 114 6 547
spec 3198 1 3199
spec 3191 5 3200
imp 257 2259
imp 110 3202
spec 190 5 547
spec 3203 1 3204
mp 97 3205 547
mp 167 3206 547
mp 166 3201 3207
mp 184 3208 547
mp 3184 3185 3209
intro 3210
dne 3211
intro 3212
intro 3213
gen 3214
gen 3215
mp 195 3180 3216
intro 3217
mp 172 3175 547
= 211 101
imp 3220 83
all 3221
imp 3222 83
spec 3221 1 547
+ 210 5
= 3225 1
= 1 122
refl 124
law 3228
subst 3227 124 17 547 3229
subst 357 17 124 3230 2006
= 3225 117
+ 1 101
+ 51 3233
+ 101 173
+ 116 6
= 1 3236
= 3236 1
+ 101 196
+ 116 917
= 3240 1
+ 51 102
+ 116 5
+ 51 3243
= 3244 196
= 117 2708
spec 15 101 547
spec 3246 1 3247
refl 3242
law 3249
subst 3245 102 3233 3248 3250
+ 116 196
+ 51 117
= 3252 3253
+ 212 8
+ 5 833
= 3255 3256
all 3257
spec 34 101 547
spec 3258 51 3259
spec 3254 1 3260
subst 3241 3242 3234 3251 3261
= 3236 117
= 6 1
= 1 929
= 929 1
s 623
+ 5 0
s 3268
= 3269 173
add0 1
law 3271
refl 3267
law 3273
subst 3270 623 1 3272 3274
addS 1 0
law 3276
subst 3266 3267 173 3275 3277
refl 951
law 3279
subst 3265 951 173 3278 3280
subst 3264 951 196 1257 3281
refl 3235
law 3283
subst 3263 173 196 3282 3284
subst 3238 3239 3234 3262 3285
subst 3237 3235 3234 3286 3284
+ 51 101
+ 3288 1
+ 51 116
+ 3290 5
= 3291 1
+ 3290 1
= 3293 3253
+ 917 1
= 3295 1249
all 3296
spec 23 51 547
spec 3297 101 3298
spec 3294 1 3299
subst 3292 3242 3234 3251 3300
= 3225 13
= 210 1
+ 101 51
spec 3246 51 3247
+ 116 51
= 1 3306
= 3306 1
+ 101 0
s 3309
+ 116 0
s 3311
= 3312 173
add0 101
law 3314
refl 3310
law 3316
subst 3313 3309 101 3315 3317
addS 101 0
law 3319
subst 3308 3310 233 3318 3320
refl 3304
law 3322
subst 3307 3304 233 3321 3323
subst 3303 3304 3288 3305 3324
refl 234
law 3326
subst 3302 233 3288 3325 3327
subst 3226 3289 3234 3301 3328
subst 3226 3234 3235 3287 3329
subst 3232 173 5 2047 3330
subst 3226 124 17 3231 3331
mp 3186 3224 3332
intro 3333
mp 3223 547 3334
intro 3335
gen 3336
mp 176 3219 3337
intro 3338
dne 3339
mp 3189 547 3340
intro 3341
= 101 102
= 1 3309
+ 17 0
add0 17
law 3346
refl 3345
law 3348
subst 3344 3345 17 3347 3349
subst 3343 0 1 1961 3350
subst 486 25 5 547 3351
mp 37 547 3352
intro 3353
dne 3354
mp 3189 547 3355
intro 3356
mp 172 3342 3357
intro 3358
dne 3359
mp 3189 547 3360
intro 3361
gen 3362
mp 96 547 3363
intro 3364
dne 3365
intro 3366
intro 3367
gen 3368
gen 3369
mp 191 3218 3370
intro 3371
imp 166 83
= 8 148
imp 3374 83
all 3375
imp 3376 83
imp 3373 3377
all 3378
imp 186 3379
all 3380
imp 91 83
= 8 0
imp 3383 83
all 3384
imp 3385 83
imp 3382 3386
all 3387
ind 186
mp 91 547 1897
intro 3390
dne 3391
intro 3392
gen 3393
mp 3388 3389 3394
= 25 233
imp 3396 83
all 3397
imp 3398 83
= 8 210
imp 3400 83
all 3401
imp 3402 83
spec 155 1 547
spec 154 17 3404
= 117 5
imp 3406 83
all 3407
imp 3408 83
imp 3409 83
imp 3410 2600
spec 3411 1 547
imp 3409 2554
spec 155 17 547
spec 3413 1 3414
mp 110 3415 547
subst 2532 173 5 2047 3416
mp 3189 547 3417
intro 3418
mp 3152 3412 3419
mp 3156 3405 3420
subst 3403 173 5 2047 3421
mp 3399 547 3422
intro 3423
gen 3424
mp 176 3219 3425
intro 3426
dne 3427
mp 3377 547 3428
intro 3429
= 8 233
imp 3431 83
all 3432
imp 3433 83
spec 91 6 547
subst 3434 0 1 1961 3435
mp 3377 547 3436
intro 3437
mp 172 3430 3438
intro 3439
dne 3440
intro 3441
gen 3442
intro 3443
gen 3444
mp 3381 3395 3445
mp 187 3372 3446
intro 3447
= 173 0
imp 3449 83
= 6 173
imp 3451 83
all 3452
imp 3453 83
imp 3450 3454
imp 178 3455
all 3456
= 0 0
imp 3458 83
= 0 173
imp 3460 83
all 3461
imp 3462 83
imp 3459 3463
ind 178
mp 3458 547 1588
intro 3466
dne 3467
intro 3468
mp 3464 3465 3469
= 173 173
spec 3452 1 547
refl 173
law 3473
mp 3471 3472 3474
intro 3475
intro 3476
intro 3477
gen 3478
mp 3457 3470 3479
mp 179 3448 3480
intro 3481
mp 166 3201 547
spec 99 1 547
spec 98 5 3484
subst 377 5 1 547 1954
mp 788 3485 3486
mp 184 3483 3487
mp 3184 3185 3488
intro 3489
intro 3490
gen 3491
gen 3492
mp 170 3482 3493
intro 3494
nz 1
law 3496
+ 5 173
= 3498 3268
+ 1 6
= 3500 623
= 6 0
imp 3501 3502
+ 1 148
= 3504 13
= 148 5
imp 3505 3506
all 3507
spec 46 173 547
spec 3508 0 3509
spec 3503 5 3510
+ 17 6
= 3512 1
+ 148 5
= 3514 1
= 1 3345
add0 5
law 3517
refl 3268
law 3519
subst 3516 3268 5 3518 3520
subst 3515 5 3268 3521 547
+ 51 13
= 1 3514
+ 51 17
+ 3525 5
= 3526 1
+ 51 18
= 3528 196
spec 934 1 935
refl 1249
law 3531
subst 3529 8 13 3530 3532
+ 3525 1
= 3534 920
spec 3297 5 3298
spec 3535 1 3536
subst 3527 1249 3523 3533 3537
= 3514 13
= 1 931
= 931 1
s 3345
= 3542 173
refl 3269
law 3544
subst 3543 3268 5 3518 3545
addS 5 0
law 3547
subst 3541 3269 6 3546 3548
refl 929
law 3550
subst 3540 929 6 3549 3551
subst 2260 929 917 936 3552
refl 7
law 3554
subst 3539 6 917 3553 3555
subst 3515 3295 3523 3538 3556
subst 3524 7 3523 3557 3555
+ 17 917
= 3559 1
spec 921 1 927
subst 3560 1249 3523 3533 3561
= 3512 25
refl 3498
law 3564
subst 3563 173 196 3282 3565
subst 3513 1248 3523 3562 3566
subst 3513 3523 7 3558 3567
subst 3513 7 3268 3522 3568
mp 3499 3511 3569
mp 3449 3497 3570
mp 83 547 3571
intro 3572
gen 3573
mp 159 547 3574
intro 3575
dne 3576
intro 3577
gen 3578
mp 162 3495 3579
intro 3580
spec 2589 1 547
+ 233 5
= 3583 173
= 1 124
refl 25
law 3586
subst 3585 25 5 547 3587
subst 377 5 25 3588 1954
= 3583 1
+ 51 42
s 25
s 124
= 1 3593
= 3593 1
+ 42 51
+ 5 101
+ 3597 51
= 3598 1
+ 1 3525
spec 1250 17 1252
+ 1 931
+ 5 3304
= 3603 8
= 102 3233
spec 15 17 547
spec 3605 51 3606
refl 3602
law 3608
subst 3604 931 3525 3607 3609
+ 3597 1
= 3611 923
spec 22 17 1264
spec 3612 51 3613
subst 3599 3602 3600 3610 3614
subst 3599 3600 3591 3601 3615
s 42
= 1 3598
+ 42 0
s 3619
+ 3597 0
s 3621
= 3622 173
add0 42
law 3624
refl 3620
law 3626
subst 3623 3619 42 3625 3627
addS 42 0
law 3629
subst 3599 3620 3617 3628 3630
refl 3596
law 3632
subst 3618 3596 3617 3631 3633
= 3593 173
spec 3605 1 3606
refl 3592
law 3637
subst 3635 25 42 3636 3638
subst 3595 3617 3596 3634 3639
subst 3595 3596 3591 3616 3640
subst 3594 3592 3591 3641 3638
+ 3288 5
= 3643 1
+ 51 124
= 3645 196
refl 920
law 3647
subst 3646 25 42 3636 3648
= 3289 3242
spec 3297 17 3298
spec 3650 1 3651
subst 3644 920 3591 3649 3652
= 3583 13
= 233 1
= 1 3304
= 3304 1
= 3310 173
refl 3542
law 3659
subst 3658 3345 17 3347 3660
addS 17 0
law 3662
subst 3657 3542 148 3661 3663
refl 931
law 3665
subst 3656 931 148 3664 3666
subst 3655 931 3525 3607 3667
refl 149
law 3669
subst 3654 148 3525 3668 3670
subst 3590 3534 3591 3653 3671
subst 3590 3591 3592 3642 3672
subst 3584 25 5 3589 3673
mp 150 3582 3674
intro 3675
mp 2591 547 3676
intro 3677
gen 3678
mp 96 547 3679
intro 3680
dne 3681
intro 3682
gen 3683
gen 3684
mp 156 3581 3685
intro 3686
= 2434 135
imp 3688 83
all 3689
imp 3690 83
* 459 116
+ 3692 1
= 3693 2433
imp 3694 83
all 3695
imp 3696 83
* 5 101
+ 3698 1482
+ 2433 3699
= 3700 135
spec 3695 3699 547
* 17 116
+ 3703 64
+ 3692 3704
= 3705 2750
+ 212 5
+ 459 17
= 1 3708
refl 3707
law 3710
subst 3709 3707 116 547 3711
subst 667 116 3707 3712 2721
* 3708 5
+ 3703 3714
+ 3692 3715
* 3708 1
= 3716 3717
= 1 3243
refl 102
law 3720
subst 3719 102 17 547 3721
subst 357 17 102 3722 2006
= 3716 1
* 101 212
+ 3698 3725
+ 870 3726
+ 64 3727
* 3707 102
* 3708 3243
= 1 3730
= 3730 1
+ 5 212
* 3733 3233
+ 17 459
+ 5 116
* 3735 3736
= 3737 1
+ 64 3698
+ 870 3725
+ 3739 3740
* 5 17
+ 3742 3703
* 5 459
* 116 459
+ 3744 3745
+ 3743 3746
= 3747 1
+ 3698 3740
+ 64 3749
+ 3703 3746
+ 3742 3751
+ 3742 1
= 3752 3753
+ 3744 1
+ 3703 3755
+ 3703 1
+ 3744 3757
= 3756 3758
+ 3725 8
+ 3725 1
+ 5 3761
= 3760 3762
all 3763
spec 34 3698 547
spec 3764 870 3765
spec 3759 3725 3766
refl 3750
law 3768
subst 3754 3749 3727 3767 3769
+ 3743 1
+ 3742 3757
= 3771 3772
* 17 101
+ 3774 5
+ 3775 1
+ 3774 8
= 3776 3777
all 3778
spec 23 64 547
spec 3779 3698 3780
spec 3773 3740 3781
subst 3748 3750 3728 3770 3782
* 5 3233
* 212 3233
+ 3784 3785
* 17 3736
* 459 3736
+ 3787 3788
= 3789 1
+ 3739 3785
+ 3743 3788
= 3792 3771
= 3788 1
+ 649 2433
+ 887 3692
= 3796 1
+ 870 2433
+ 3744 3692
= 3799 3755
* 1 459
= 888 3801
spec 66 212 547
spec 3802 101 3803
refl 3798
law 3805
subst 3800 2433 3725 3804 3806
+ 1 3692
= 3796 3808
spec 3802 1 3803
refl 3795
law 3811
subst 3809 649 870 3810 3812
subst 3797 3798 3740 3807 3813
* 492 8
* 492 1
+ 1741 3816
= 3815 3817
all 3818
spec 74 212 547
spec 3819 1 3820
spec 890 101 3821
subst 3794 3795 3740 3814 3822
refl 3791
law 3824
subst 3793 3785 3740 3823 3825
+ 1 3788
= 3789 3827
= 3787 1
+ 59 3698
+ 69 3703
+ 1 3703
= 3831 3832
= 70 986
spec 66 5 547
spec 3834 1 3835
refl 3830
law 3837
subst 3833 59 64 3836 3838
* 101 8
+ 137 359
= 3840 3841
all 3842
spec 74 5 547
spec 3843 1 3844
spec 72 101 3845
subst 3829 3830 3739 3839 3846
refl 3786
law 3848
subst 3828 3784 3739 3847 3849
subst 3790 3791 3741 3826 3850
* 3735 1
+ 70 888
= 3852 3853
* 124 1
+ 359 59
= 3855 3856
all 3857
spec 80 5 547
spec 3858 212 3859
spec 3854 3233 3860
subst 3738 3786 3741 3851 3861
subst 3738 3741 3728 3783 3862
* 3733 102
* 3735 3243
= 3865 3852
refl 3864
law 3867
subst 3866 102 3233 3248 3868
* 1 3243
= 3730 3870
+ 1 459
= 845 3872
spec 15 212 547
spec 3873 5 3874
refl 3729
law 3876
subst 3871 3707 3733 3875 3877
subst 3732 3864 3734 3869 3878
subst 3732 3734 3728 3863 3879
subst 3731 3729 3728 3880 3877
+ 870 3698
+ 64 3882
+ 3725 3883
+ 3744 3703
+ 3742 3885
+ 3745 3886
= 3887 1
+ 3725 3882
+ 64 3889
+ 3745 3885
+ 3742 3891
= 3892 3753
= 3891 1
+ 3725 3698
+ 870 3895
+ 3745 3703
+ 3744 3897
= 3898 3755
+ 3745 1
+ 1 3745
= 3900 3901
spec 15 3725 547
spec 3902 3698 3903
refl 3896
law 3905
subst 3899 3895 3726 3904 3906
+ 3745 3755
+ 3744 3900
= 3908 3909
* 212 492
+ 3911 8
+ 3911 1
+ 5 3913
= 3912 3914
all 3915
spec 34 3725 547
spec 3916 870 3917
spec 3910 3698 3918
subst 3894 3896 3727 3907 3919
refl 3890
law 3921
subst 3893 3889 3727 3920 3922
+ 3745 3753
+ 3742 3900
= 3924 3925
spec 3916 64 3917
spec 3926 3882 3927
subst 3888 3890 3728 3923 3928
* 3707 1
+ 3698 3930
+ 3725 3931
+ 3745 3715
= 3933 3900
= 3715 1
+ 64 870
+ 3698 3936
+ 3742 3744
+ 3703 3938
= 3939 1
+ 3698 870
+ 64 3941
+ 3703 3744
+ 3742 3943
= 3944 3753
= 3757 3832
spec 15 3698 547
spec 3946 870 3947
refl 3942
law 3949
subst 3945 3941 3882 3948 3950
+ 3703 3753
= 3952 3772
spec 3764 64 3765
spec 3953 870 3954
subst 3940 3942 3883 3951 3955
= 3715 3757
= 3714 1
* 3733 1
* 3735 5
= 3960 1
+ 59 649
+ 69 887
= 3963 1
+ 64 649
+ 3742 887
= 3966 3753
refl 3965
law 3968
subst 3967 649 870 3810 3969
+ 1 887
= 3963 3971
refl 3962
law 3973
subst 3972 59 64 3836 3974
subst 3964 3965 3936 3970 3975
spec 3854 1 3860
subst 3961 3962 3936 3976 3977
= 3714 64
refl 3930
law 3980
subst 3979 3707 3733 3875 3981
subst 3958 3959 3936 3978 3982
refl 3931
law 3984
subst 3957 3930 3936 3983 3985
subst 3935 3937 3883 3956 3986
refl 3932
law 3988
subst 3934 3931 3883 3987 3989
+ 1 3715
= 3716 3991
+ 2433 3931
refl 3993
law 3994
subst 3992 2433 3725 3804 3995
subst 3724 3932 3884 3990 3996
subst 3724 3884 3728 3929 3997
subst 3724 3728 3729 3881 3998
subst 3718 102 17 3723 3999
subst 3706 3707 116 3713 4000
mp 3701 3702 4001
intro 4002
mp 3697 547 4003
intro 4004
gen 4005
mp 105 547 4006
intro 4007
dne 4008
mp 3691 547 4009
intro 4010
gen 4011
mp 120 547 4012
intro 4013
dne 4014
intro 4015
intro 4016
gen 4017
gen 4018
gen 4019
gen 4020
mp 147 3687 4021
intro 4022
+ 212 101
+ 4024 1
= 4025 122
imp 4026 83
all 4027
imp 4028 83
+ 459 116
+ 4030 1
= 4031 4024
imp 4032 83
all 4033
imp 4034 83
+ 4024 8
= 4036 122
spec 4033 8 547
+ 4030 18
= 4039 3233
+ 3708 1
= 4039 4041
= 4039 1
+ 101 212
+ 5 4044
+ 1 4045
+ 3707 102
+ 3708 3243
= 1 4048
= 4048 1
+ 3733 3233
+ 3735 3736
= 4052 1
+ 1 4044
+ 5 4054
spec 925 1 926
spec 32 4044 4056
+ 212 3233
+ 5 4058
+ 459 3736
+ 17 4060
= 4061 25
= 4060 1
+ 1 4024
+ 5 4030
= 4065 8
spec 3873 101 3874
refl 4064
law 4068
subst 4066 4024 4044 4067 4069
+ 492 8
+ 492 1
+ 5 4072
= 4071 4073
all 4074
spec 34 212 547
spec 4075 1 4076
spec 847 101 4077
subst 4063 4064 4054 4070 4078
refl 4059
law 4080
subst 4062 4058 4054 4079 4081
+ 3735 1
+ 17 845
= 4083 4084
spec 945 212 946
spec 4085 3233 4086
subst 4053 4059 4055 4082 4087
subst 4053 4055 4046 4057 4088
+ 3733 102
+ 3735 3243
= 4091 4083
refl 4090
law 4093
subst 4092 102 3233 3248 4094
+ 1 3243
= 4048 4096
refl 4047
law 4098
subst 4097 3707 3733 3875 4099
subst 4050 4090 4051 4095 4100
subst 4050 4051 4046 4089 4101
subst 4049 4047 4046 4102 4099
+ 4044 13
+ 116 459
+ 5 17
+ 4105 4106
= 4107 1
+ 1 3733
+ 101 4109
+ 5 3735
+ 116 4111
= 4112 1
+ 101 3733
+ 1 4114
+ 116 3735
+ 5 4116
= 4117 8
+ 116 25
+ 17 117
= 4119 4120
spec 3258 5 3259
spec 4121 212 4122
refl 4115
law 4124
subst 4118 4114 4045 4123 4125
+ 116 8
+ 5 117
= 4127 4128
spec 3258 1 3259
spec 4129 3733 4130
subst 4113 4115 4046 4126 4131
+ 212 13
+ 101 4133
+ 459 4106
+ 116 4135
= 4136 117
= 4135 1
+ 1 3707
+ 5 3708
= 4140 8
refl 4139
law 4142
subst 4141 3707 3733 3875 4143
spec 847 5 4077
subst 4138 4139 4109 4144 4145
refl 4134
law 4147
subst 4137 4133 4109 4146 4148
+ 4105 1
+ 116 845
= 4150 4151
+ 3707 1
= 4153 3255
all 4154
spec 23 101 547
spec 4155 212 4156
spec 4152 13 4157
subst 4108 4134 4110 4149 4158
subst 4108 4110 4046 4132 4159
+ 4044 8
+ 4105 18
= 4162 4150
refl 4161
law 4164
subst 4163 8 13 3530 4165
+ 1 18
= 4039 4167
refl 4036
law 4169
subst 4168 4024 4044 4067 4170
subst 4043 4161 4104 4166 4171
subst 4043 4104 4046 4160 4172
subst 4043 4046 4047 4103 4173
subst 4042 102 17 3723 4174
subst 4040 3707 116 3713 4175
mp 4037 4038 4176
intro 4177
mp 4035 547 4178
intro 4179
gen 4180
mp 105 547 4181
intro 4182
dne 4183
mp 4029 547 4184
intro 4185
gen 4186
mp 120 547 4187
intro 4188
dne 4189
intro 4190
intro 4191
gen 4192
gen 4193
gen 4194
gen 4195
mp 134 4023 4196
intro 4197
= 117 17
imp 4199 83
all 4200
imp 4201 83
= 4127 17
spec 2572 8 547
+ 212 18
= 4205 1
= 4205 13
+ 212 17
= 1 4208
refl 3243
law 4210
subst 4209 3243 101 547 4211
refl 101
law 4213
subst 651 101 3243 4212 4214
+ 1 3736
+ 3243 1
+ 4208 5
= 1 4218
= 4218 1
+ 3736 1
+ 17 212
+ 4222 5
= 4223 1
+ 5 2708
spec 32 116 4056
+ 17 3707
= 4227 25
spec 835 1 836
refl 4128
law 4230
subst 4228 117 2708 4229 4231
+ 4222 1
+ 17 833
= 4233 4234
spec 945 116 946
spec 4235 1 4236
subst 4224 4128 4225 4232 4237
subst 4224 4225 4216 4226 4238
= 4218 13
spec 835 5 836
refl 4217
law 4242
subst 4240 3243 3736 4241 4243
subst 4220 4221 4216 4239 4244
subst 4219 4217 4216 4245 4243
+ 116 13
+ 212 4106
= 4248 1
+ 5 4208
= 4250 8
refl 4096
law 4252
subst 4251 3243 3736 4241 4253
spec 848 1 849
spec 3257 5 4255
subst 4249 4096 4216 4254 4256
= 4205 833
refl 4127
law 4259
subst 4258 8 13 3530 4260
subst 4206 4247 4216 4257 4261
subst 4206 4216 4217 4246 4262
subst 4207 3243 101 4215 4263
subst 4206 102 17 3723 4264
mp 4203 4204 4265
intro 4266
mp 2574 547 4267
intro 4268
gen 4269
mp 105 547 4270
intro 4271
dne 4272
mp 4202 547 4273
intro 4274
gen 4275
mp 105 547 4276
intro 4277
dne 4278
intro 4279
intro 4280
gen 4281
gen 4282
gen 4283
mp 115 4198 4284
intro 4285
= 3268 1
spec 95 0 547
= 3345 1
subst 4289 5 1 547 3518
mp 4287 4288 4290
intro 4291
intro 4292
gen 4293
gen 4294
mp 100 4286 4295
intro 4296
spec 89 1 547
mp 3 4298 1613
intro 4299
gen 4300
mp 92 4297 4301
intro 4302
= 623 1
spec 84 0 547
mp 4304 4305 3272
intro 4306
gen 4307
mp 87 4303 4308
intro 4309
+ 101 17
* 4311 5
= 4312 1
* 1 18
* 5 4311
= 4315 1
+ 986 64
+ 3698 3742
= 4318 1
+ 70 64
+ 137 3742
= 4321 293
spec 66 1 547
spec 65 5 4323
refl 4320
law 4325
subst 4322 64 59 4324 4326
+ 1 3742
= 4318 4328
spec 65 17 4323
refl 4317
law 4331
subst 4329 986 70 4330 4332
subst 4319 4320 77 4327 4333
* 5 102
+ 3698 59
= 4335 4336
spec 74 1 547
spec 73 17 4338
spec 4337 5 4339
subst 4316 4317 77 4334 4340
* 4311 1
* 1 4311
= 4342 4343
spec 66 18 547
spec 4344 1 4345
subst 4313 4314 77 4341 4346
gen 4347
gen 4348
gen 4349
mp 81 4310 4350
intro 4351
* 17 3498
* 17 173
+ 69 4354
= 4353 4355
imp 72 4356
all 4357
* 5 623
* 5 0
+ 59 4360
= 4359 4361
ind 72
* 17 3268
= 4364 1
= 69 1
+ 59 0
+ 69 0
= 4368 315
* 17 0
= 1 4370
mul0 5
law 4372
refl 4360
law 4374
subst 4371 4360 0 4373 4375
refl 4367
law 4377
subst 4369 0 4360 4376 4378
= 1 4368
add0 59
law 4381
subst 4380 4367 59 4382 4378
subst 4366 4367 4361 4379 4383
= 4364 70
refl 4359
law 4386
subst 4385 623 1 3272 4387
subst 4365 59 4361 4384 4388
mp 4362 4363 4389
* 101 3512
= 4391 1
* 17 9
s 18
* 101 4394
= 4395 1
+ 68 17
* 101 18
+ 4398 101
= 4399 1
+ 71 17
+ 279 137
+ 4402 101
= 4403 1
+ 70 17
+ 69 4405
+ 137 101
+ 279 4407
= 4408 280
* 101 6
= 1 4410
mulS 17 1
law 4412
refl 4354
law 4414
subst 4411 4354 4405 4413 4415
refl 4406
law 4417
subst 4409 4405 4354 4416 4418
+ 4402 1
+ 279 293
= 4420 4421
+ 1678 1
+ 239 8
= 4423 4424
all 4425
spec 23 69 547
spec 4426 70 4427
spec 4422 17 4428
subst 4404 4406 4355 4419 4429
= 4399 3233
refl 4397
law 4432
subst 4431 68 71 547 4433
subst 4400 4401 4355 4430 4434
mulS 17 8
law 4436
subst 4396 4397 4355 4435 4437
= 4391 359
addS 5 1
law 4440
refl 4353
law 4442
subst 4439 3498 9 4441 4443
subst 4392 4393 4355 4438 4444
intro 4445
gen 4446
mp 4358 4390 4447
gen 4448
gen 4449
mp 75 4352 4450
intro 4451
* 5 173
* 173 5
= 4453 4454
imp 65 4455
all 4456
* 1 0
= 4458 48
ind 65
= 4360 1
= 1 1616
spec 49 1 547
refl 48
law 4464
subst 4462 48 0 4463 4465
mul0 1
law 4467
subst 4461 0 48 4466 4468
mp 4459 4460 4469
* 17 6
= 4471 1
+ 59 5
+ 69 17
= 4474 1
+ 64 5
* 6 17
= 1 4477
spec 62 1 547
spec 61 5 4479
refl 4454
law 4481
subst 4478 4454 4476 4480 4482
= 4474 42
refl 4473
law 4485
subst 4484 59 64 547 4486
subst 4475 4476 4454 4483 4487
mulS 5 1
law 4489
subst 4472 4473 4454 4488 4490
intro 4491
gen 4492
mp 4457 4470 4493
gen 4494
mp 67 4452 4495
intro 4496
* 6 173
+ 4453 173
= 4498 4499
imp 61 4500
all 4501
+ 4458 0
= 2187 4503
ind 61
= 2191 1
+ 4360 0
= 1 4507
add0 4458
law 4509
refl 4503
law 4511
subst 4508 4503 4458 4510 4512
= 1 4360
refl 4458
law 4515
subst 4514 4458 0 4468 4516
subst 1579 4458 4503 4513 4517
subst 4506 0 4503 4518 2195
mp 4504 4505 4519
* 148 6
= 4521 1
+ 2608 148
= 4523 1
+ 60 6
+ 69 5
+ 4526 148
= 4527 1
+ 60 5
s 4529
+ 4526 17
s 4531
= 4532 1
+ 4473 1
s 4534
+ 4474 5
s 4536
= 4537 1
+ 4473 173
+ 4474 6
= 4540 3500
= 1 4471
refl 4453
law 4543
subst 4542 4453 4473 4490 4544
refl 4539
law 4546
subst 4541 4473 4453 4545 4547
= 1 4540
addS 4473 1
law 4550
subst 4549 4539 4535 4551 4547
subst 4538 4539 4499 4548 4552
= 4532 173
+ 4526 1
+ 315 5
= 4555 4556
+ 1604 1
+ 280 5
= 4558 4559
all 4560
spec 29 59 547
spec 4561 1 4562
spec 4557 5 4563
refl 4530
law 4565
subst 4554 4529 4534 4564 4566
subst 4533 4535 4499 4553 4567
addS 60 5
law 4569
subst 4528 4530 4499 4568 4570
= 4523 3504
subst 4572 58 60 547 2336
subst 4524 4525 4499 4571 4573
mulS 6 1
law 4575
subst 4522 2334 4499 4574 4576
intro 4577
gen 4578
mp 4502 4520 4579
gen 4580
mp 63 4497 4581
intro 4582
* 51 173
= 4584 173
imp 56 4585
all 4586
* 51 0
= 4588 0
ind 56
mul0 51
law 4591
mp 4589 4590 4592
* 51 6
= 4594 1
+ 55 51
+ 957 51
= 4597 1
+ 55 0
s 4599
+ 957 0
s 4601
= 4602 1
s 55
s 957
= 4605 173
refl 4604
law 4607
subst 4606 55 1 547 4608
= 4602 173
add0 55
law 4611
refl 4600
law 4613
subst 4610 4599 55 4612 4614
subst 4603 4604 173 4609 4615
addS 55 0
law 4617
subst 4598 4600 173 4616 4618
mulS 51 1
law 4620
subst 4595 4596 173 4619 4621
intro 4622
gen 4623
mp 4587 4593 4624
mp 57 4583 4625
intro 4626
* 5 51
= 4628 1
+ 4458 1
+ 4360 5
= 4631 1
= 4631 13
refl 4630
law 4634
subst 4633 4458 0 4468 4635
subst 4632 2 1 1613 4636
mulS 1 0
law 4638
subst 4629 4630 1 4637 4639
gen 4640
mp 54 4627 4641
intro 4642
* 0 173
= 4644 0
imp 49 4645
all 4646
* 0 0
= 4648 0
ind 49
mul0 0
law 4651
mp 4649 4650 4652
* 0 6
= 4654 1
+ 48 0
+ 1616 0
= 4657 1
add0 48
law 4659
subst 4658 48 0 547 4660
mulS 0 1
law 4662
subst 4655 4656 0 4661 4663
intro 4664
gen 4665
mp 4647 4653 4666
mp 50 4643 4667
intro 4668
= 102 25
imp 4670 2431
= 117 8
imp 4672 1698
all 4673
spec 40 17 547
spec 4674 5 4675
spec 4671 1 4676
= 124 1
= 3597 1
spec 14 5 1256
subst 4679 13 8 4680 547
subst 4678 42 8 4681 3636
mp 36 4677 4682
intro 4683
gen 4684
gen 4685
gen 4686
mp 47 4669 4687
intro 4688
+ 17 173
= 4690 3498
imp 4691 37
imp 38 4692
all 4693
= 3268 623
imp 4695 93
ind 38
subst 4289 623 1 3272 547
subst 256 3268 1 4698 3521
intro 4699
mp 4696 4697 4700
= 3592 9
inj 25 8
law 4703
+ 101 6
= 4705 1
subst 4706 3498 9 4441 547
= 1 4705
addS 17 1
law 4709
refl 4690
law 4711
subst 4708 4690 3592 4710 4712
subst 3595 4690 9 4707 4713
mp 4702 4704 4714
mp 36 547 4715
intro 4716
intro 4717
gen 4718
mp 4694 4701 4719
gen 4720
gen 4721
mp 41 4689 4722
intro 4723
+ 101 18
= 4725 1
+ 4311 5
= 4727 1
+ 4106 1
+ 17 101
+ 4730 1
+ 17 102
= 4731 4732
spec 945 17 946
spec 4733 1 4734
= 4727 13
spec 3605 5 3606
refl 19
law 4738
subst 4736 18 4106 4737 4739
subst 4728 4729 31 4735 4740
= 1 4727
+ 4311 1
+ 101 25
= 4743 4744
= 4217 4127
all 4746
spec 23 17 547
spec 4747 5 4748
spec 4745 1 4749
subst 4742 19 20 4750 4739
subst 4726 19 31 4741 4751
gen 4752
gen 4753
gen 4754
mp 35 4724 4755
intro 4756
+ 17 13
+ 124 17
= 1 4759
spec 4747 1 4748
spec 944 5 4761
refl 26
law 4763
subst 4760 26 4758 4762 4764
= 4725 102
refl 20
law 4767
subst 4766 8 13 3530 4768
subst 4726 4758 26 4765 4769
subst 4728 20 26 4770 4750
gen 4771
gen 4772
gen 4773
mp 30 4757 4774
intro 4775
+ 18 173
+ 17 3498
= 4777 4778
imp 21 4779
all 4780
+ 8 0
+ 5 623
= 4782 4783
ind 21
+ 18 0
= 4786 1
= 18 25
= 1 3268
refl 623
law 4790
subst 4789 623 1 3272 4791
refl 8
law 4793
subst 4788 1 623 4792 4794
add0 8
law 4796
subst 4787 8 4783 4795 4797
mp 4784 4785 4798
+ 4311 6
= 4800 1
s 19
s 4727
= 4803 1
s 20
s 4725
= 4806 1
+ 17 9
+ 101 4394
= 4809 102
= 1 3512
subst 4811 3498 9 4441 3565
refl 4808
law 4813
subst 4810 9 3498 4812 4814
= 1 4809
addS 17 8
law 4817
subst 4816 4808 4805 4818 4814
subst 4807 4808 4778 4815 4819
= 4803 173
refl 4802
law 4822
subst 4821 19 20 547 4823
subst 4804 4805 4778 4820 4824
addS 18 1
law 4826
subst 4801 4802 4778 4825 4827
intro 4828
gen 4829
mp 4781 4799 4830
gen 4831
gen 4832
mp 24 4776 4833
intro 4834
+ 173 5
= 3498 4836
imp 14 4837
all 4838
= 623 2
ind 14
+ 0 5
= 1 4842
refl 2
law 4844
subst 4843 2 1 1613 4845
subst 4287 1 2 4846 3272
mp 4840 4841 4847
= 4394 1
s 13
+ 6 17
= 1 4851
spec 11 1 547
spec 10 5 4853
refl 4836
law 4855
subst 4852 4836 4850 4854 4856
= 4394 173
refl 9
law 4859
subst 4858 8 13 547 4860
subst 4849 4850 4836 4857 4861
subst 3513 9 4836 4862 4441
intro 4863
gen 4864
mp 4839 4848 4865
gen 4866
mp 16 4835 4867
intro 4868
+ 6 173
s 3498
= 4870 4871
imp 10 4872
all 4873
+ 173 0
= 4875 3267
ind 10
+ 6 0
= 4878 1
subst 3451 1 623 4792 3474
add0 173
law 4881
subst 4879 173 3267 4880 4882
mp 4876 4877 4883
+ 148 6
= 4885 1
s 7
s 3514
= 4888 1
s 9
s 4394
= 4891 173
refl 4890
law 4893
subst 4892 9 3498 4812 4894
= 4888 173
refl 4887
law 4897
subst 4896 7 9 547 4898
subst 4889 4890 4871 4895 4899
addS 6 1
law 4901
subst 4886 4887 4871 4900 4902
intro 4903
gen 4904
mp 4874 4884 4905
gen 4906
mp 12 4869 4907
intro 4908
+ 0 173
= 4910 173
imp 3 4911
all 4912
+ 0 0
= 4914 0
ind 3
add0 0
law 4917
mp 4915 4916 4918
+ 0 6
= 4920 1
s 2
s 4842
= 4923 173
refl 4922
law 4925
subst 4924 2 1 547 4926
addS 0 1
law 4928
subst 4921 4922 173 4927 4929
intro 4930
gen 4931
mp 4913 4919 4932
mp 4 4909 4933"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 8 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (Nat.succ 0)))) → ((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = n1)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n2) = n1) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (Nat.succ 0)))) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n5) = (n0 * n1)) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n4) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n2 = ((n0 * n3) + n4)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n2) = n0))))) → (n2 = (Nat.succ 0)))) → ((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n2) = n1))))) → (n2 = (Nat.succ 0)))) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n5) = (n0 * n1)))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n4) + n5) = n0))))) → (n2 = ((n0 * n3) + n4)))))))))))) :=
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
