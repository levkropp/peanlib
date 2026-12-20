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
v n1
* 0 1
z
s 3
s 4
v n0
* 5 6
+ 7 4
= 2 8
bot
imp 9 10
all 11
imp 12 10
= 0 8
imp 14 10
all 15
imp 16 10
imp 13 17
all 18
all 19"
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
+ 51 1
= 221 5
imp 222 89
all 223
imp 224 89
imp 225 202
all 226
= 221 6
imp 228 89
all 229
imp 230 89
all 231
s 117
= 7 233
imp 234 89
all 235
imp 236 89
* 233 1
+ 238 5
= 239 17
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
imp 246 89
all 247
imp 248 89
all 249
all 250
= 7 117
imp 252 89
all 253
imp 254 89
+ 69 1
= 256 117
imp 257 89
imp 255 258
imp 259 89
imp 260 89
all 261
imp 262 89
imp 263 89
all 264
imp 265 89
imp 225 266
all 267
all 268
= 17 0
= 5 0
imp 270 271
= 221 117
imp 273 89
all 274
imp 275 89
= 7 132
imp 277 89
all 278
imp 279 89
* 117 17
+ 281 1
= 282 132
imp 283 89
imp 280 284
imp 285 89
imp 286 89
all 287
imp 288 89
imp 276 289
imp 290 89
imp 272 291
imp 292 89
imp 260 293
all 294
all 295
all 296
all 297
imp 271 196
= 221 17
imp 300 89
all 301
imp 302 89
imp 303 263
imp 304 89
imp 299 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
= 1 117
imp 270 313
* 117 1
+ 315 5
= 316 132
imp 317 89
all 318
imp 319 89
imp 320 89
imp 255 321
imp 322 89
imp 276 323
imp 324 89
imp 314 325
imp 326 89
imp 260 327
all 328
all 329
all 330
all 331
= 1 17
imp 271 333
= 7 17
imp 335 89
all 336
imp 337 89
+ 70 5
= 339 117
imp 340 89
all 341
imp 342 89
imp 343 89
imp 338 344
imp 345 89
imp 303 346
imp 347 89
imp 334 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
imp 178 113
all 356
all 357
s 51
= 359 0
= 1 5
imp 360 361
= 221 359
imp 363 89
all 364
imp 365 89
= 7 359
imp 367 89
all 368
imp 369 89
* 359 1
+ 371 5
= 372 17
imp 373 89
all 374
imp 375 89
imp 376 89
imp 370 377
imp 378 89
imp 366 379
imp 380 89
imp 362 381
imp 382 89
= 1 51
imp 197 384
imp 383 385
all 386
all 387
+ 1 1
= 5 389
imp 390 89
all 391
imp 392 89
= 371 5
imp 394 89
all 395
imp 396 89
imp 393 397
imp 397 393
imp 399 89
imp 398 400
imp 401 89
all 402
= 8 0
imp 404 89
all 405
imp 406 89
imp 407 196
all 408
= 315 17
imp 410 89
all 411
imp 412 89
= 315 18
imp 414 89
all 415
imp 416 89
= 315 5
imp 418 89
all 419
imp 420 89
imp 417 421
imp 413 422
all 423
all 424
all 425
imp 417 413
imp 421 427
all 428
all 429
all 430
+ 17 153
+ 0 315
= 432 433
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
= 70 5
imp 441 89
all 442
imp 443 89
imp 440 444
all 445
all 446
* 132 5
+ 117 448
* 132 1
+ 17 450
= 449 451
imp 452 89
all 453
imp 454 89
imp 455 89
all 456
imp 457 89
+ 17 448
+ 117 450
= 459 460
imp 461 89
all 462
imp 463 89
imp 464 89
all 465
imp 466 89
imp 458 467
all 468
all 469
all 470
imp 205 338
all 472
all 473
s 132
+ 475 1
v n5
s 477
= 476 478
imp 479 89
all 480
imp 481 89
* 475 5
+ 483 117
= 484 477
* 475 1
+ 486 17
= 487 477
imp 488 209
imp 485 489
imp 482 490
all 491
all 492
all 493
all 494
all 495
all 496
+ 233 1
= 498 477
imp 499 89
all 500
imp 501 89
* 132 117
+ 503 17
= 504 477
imp 505 89
imp 502 506
imp 507 89
= 7 477
imp 509 89
all 510
imp 511 89
+ 448 1
= 513 477
imp 514 89
imp 512 515
imp 516 89
= 117 5
= 17 1
imp 519 89
imp 518 520
imp 521 89
imp 517 522
imp 508 523
all 524
all 525
all 526
all 527
all 528
all 529
imp 327 260
imp 293 531
imp 276 532
all 533
all 534
all 535
all 536
imp 327 257
imp 293 538
all 539
all 540
all 541
all 542
+ 132 315
= 432 544
imp 545 89
all 546
imp 547 89
imp 548 89
all 549
imp 550 89
imp 350 551
all 552
all 553
all 554
= 25 69
imp 556 89
all 557
imp 558 89
imp 225 559
all 560
all 561
imp 197 113
imp 444 563
all 564
all 565
+ 17 132
* 477 5
+ 567 568
+ 17 117
* 477 1
+ 570 571
= 569 572
imp 573 89
all 574
imp 575 89
imp 576 89
all 577
imp 578 89
+ 132 568
+ 117 571
= 580 581
imp 582 89
all 583
imp 584 89
imp 585 89
all 586
imp 587 89
imp 579 588
all 589
all 590
all 591
all 592
imp 588 579
all 594
all 595
all 596
all 597
imp 444 440
all 599
all 600
+ 117 17
+ 602 450
= 449 603
imp 604 89
all 605
imp 606 89
imp 607 89
all 608
imp 609 89
imp 610 421
imp 421 610
imp 612 89
imp 611 613
imp 614 89
all 615
all 616
all 617
+ 570 1
= 619 5
imp 620 89
all 621
imp 622 89
imp 191 623
imp 458 624
all 625
all 626
all 627
+ 5 117
= 174 629
imp 630 89
all 631
imp 632 89
imp 633 113
imp 458 634
all 635
all 636
all 637
= 174 117
imp 639 89
all 640
imp 641 89
imp 255 109
imp 642 643
imp 458 644
all 645
all 646
all 647
+ 117 568
+ 17 571
= 649 650
imp 651 89
all 652
imp 653 89
imp 654 89
all 655
imp 656 89
= 580 650
imp 658 89
all 659
imp 660 89
imp 661 89
all 662
imp 663 89
imp 657 664
imp 588 665
all 666
all 667
all 668
all 669
+ 17 315
= 432 671
imp 672 89
all 673
imp 674 89
imp 675 89
all 676
imp 677 89
all 678
all 679
* 0 5
+ 117 681
+ 17 48
= 682 683
imp 684 89
all 685
imp 686 89
imp 687 89
all 688
imp 689 89
imp 690 109
imp 109 690
imp 692 89
imp 691 693
imp 694 89
all 695
all 696
= 132 0
= 5 117
imp 698 699
= 221 477
imp 701 89
all 702
imp 703 89
= 174 477
imp 705 89
all 706
imp 707 89
+ 571 17
= 709 132
imp 710 89
all 711
imp 712 89
imp 713 89
imp 708 714
imp 715 89
imp 704 716
imp 717 89
imp 700 718
imp 719 89
imp 698 333
+ 571 5
= 722 117
imp 723 89
all 724
imp 725 89
imp 726 89
imp 512 727
imp 728 89
imp 704 729
imp 730 89
imp 721 731
imp 732 89
v n6
* 734 5
+ 477 735
* 734 1
+ 132 737
= 736 738
imp 739 89
all 740
imp 741 89
imp 742 89
all 743
imp 744 89
imp 745 109
imp 109 745
imp 747 89
imp 746 748
imp 749 89
imp 733 750
imp 720 751
all 752
all 753
all 754
all 755
all 756
imp 270 699
+ 315 17
= 759 132
imp 760 89
all 761
imp 762 89
imp 763 89
imp 642 764
imp 765 89
imp 276 766
imp 767 89
imp 758 768
imp 769 89
imp 327 109
imp 770 771
all 772
all 773
all 774
all 775
= 339 0
imp 777 89
all 778
imp 779 89
imp 780 89
imp 338 781
imp 782 89
imp 303 783
imp 784 89
imp 299 785
imp 786 89
imp 787 196
all 788
all 789
= 70 117
imp 791 89
all 792
imp 793 89
imp 196 794
imp 794 196
imp 796 89
imp 795 797
imp 798 89
imp 350 799
all 800
all 801
all 802
+ 132 69
+ 117 70
= 804 805
imp 806 89
all 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 271 313
= 339 132
imp 814 89
all 815
imp 816 89
imp 817 89
imp 338 818
imp 819 89
imp 303 820
imp 821 89
imp 813 822
imp 823 89
imp 824 333
all 825
imp 191 826
imp 812 827
all 828
all 829
all 830
imp 383 196
all 832
imp 393 833
imp 833 393
imp 835 89
imp 834 836
imp 837 89
all 838
imp 393 89
imp 383 384
all 841
imp 840 842
imp 842 840
imp 844 89
imp 843 845
imp 846 89
all 847
* 359 5
+ 849 51
= 371 850
imp 851 89
all 852
all 853
imp 853 89
imp 855 89
all 856
= 850 389
imp 858 89
all 859
imp 860 89
imp 861 89
all 862
+ 371 51
= 5 864
imp 865 89
all 866
imp 867 89
imp 840 868
imp 868 840
imp 870 89
imp 869 871
imp 872 89
all 873
imp 397 89
imp 868 875
all 876
imp 444 421
imp 413 878
all 879
all 880
all 881
= 17 864
imp 883 89
all 884
imp 885 89
imp 444 886
imp 868 887
all 888
all 889
= 70 69
imp 891 89
all 892
imp 893 89
= 69 864
imp 895 89
all 896
imp 897 89
= 117 864
imp 899 89
all 900
imp 901 89
imp 421 902
imp 868 903
hyp
spec 889 5 905
spec 904 59 906
mp 898 907 905
= 59 59
spec 892 1 905
refl 59
law 911
mp 909 910 912
intro 913
mp 894 908 914
intro 915
gen 916
gen 917
intro 918
= 17 389
imp 920 89
all 921
imp 922 89
imp 923 89
imp 924 886
imp 886 924
imp 926 89
imp 925 927
spec 873 5 905
mp 925 905 905
intro 930
intro 931
mp 928 929 932
intro 933
dne 934
spec 876 1 905
mp 868 936 905
= 371 17
imp 938 89
all 939
imp 940 89
= 371 117
imp 942 89
all 943
imp 944 89
imp 421 397
imp 945 946
imp 444 397
imp 941 948
all 949
spec 881 359 905
spec 950 5 951
spec 947 1 952
imp 923 941
imp 941 923
imp 955 89
imp 954 956
spec 402 5 905
mp 954 905 905
intro 959
intro 960
mp 957 958 961
intro 962
dne 963
mp 923 964 905
mp 941 953 965
mp 444 966 905
mp 397 937 967
intro 968
mp 924 935 969
intro 970
intro 971
gen 972
gen 973
mp 890 919 974
intro 975
= 450 17
imp 977 89
all 978
imp 979 89
= 571 117
imp 981 89
all 982
imp 983 89
* 132 59
= 985 17
spec 982 59 905
* 477 69
= 988 1
* 448 1
* 477 17
* 991 5
= 992 1
= 992 64
refl 990
law 995
subst 994 448 117 905 996
subst 993 315 17 905 997
= 1 992
* 991 1
* 477 70
= 1000 1001
* 735 1
* 734 59
= 1003 1004
all 1005
spec 86 132 905
spec 1006 5 1007
spec 1002 1 1008
subst 999 990 985 1009 996
subst 989 990 17 998 1010
mp 986 987 1011
intro 1012
mp 984 905 1013
intro 1014
gen 1015
mp 412 905 1016
intro 1017
dne 1018
mp 980 905 1019
intro 1020
gen 1021
mp 412 905 1022
intro 1023
dne 1024
intro 1025
intro 1026
gen 1027
gen 1028
gen 1029
mp 882 976 1030
intro 1031
spec 873 1 905
mp 870 905 905
intro 1034
intro 1035
mp 872 1033 1036
intro 1037
dne 1038
mp 868 1039 905
spec 402 1 905
mp 399 905 905
intro 1042
intro 1043
mp 401 1041 1044
intro 1045
dne 1046
mp 397 1047 905
mp 393 1040 1048
intro 1049
intro 1050
gen 1051
mp 877 1032 1052
intro 1053
imp 360 196
+ 849 1
= 1056 17
imp 1057 89
imp 370 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
imp 366 1063
imp 1064 89
imp 1055 1065
imp 1066 89
imp 1067 89
all 1068
spec 311 1 905
spec 310 359 1070
imp 360 333
= 372 117
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 370 1077
imp 1078 89
imp 366 1079
imp 1080 89
imp 1072 1081
imp 1082 89
imp 1083 89
all 1084
imp 824 89
all 1086
imp 1087 89
spec 354 5 905
spec 1088 359 1089
= 17 850
spec 900 5 905
* 359 17
+ 1093 51
= 1 1094
= 1094 1
imp 360 271
+ 1093 1
= 1098 117
imp 1099 89
imp 370 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 366 1105
imp 1106 89
imp 1097 1107
imp 1108 89
imp 360 270
* 359 117
+ 1111 1
= 1112 132
imp 1113 89
imp 370 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 366 1119
imp 1120 89
imp 1110 1121
imp 1122 89
imp 360 313
= 372 132
imp 1125 89
all 1126
imp 1127 89
imp 1128 89
imp 370 1129
imp 1130 89
imp 366 1131
imp 1132 89
imp 1124 1133
imp 1134 89
imp 1135 1099
imp 1123 1136
= 1098 477
imp 1138 89
imp 370 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 366 1144
imp 1145 89
imp 1097 1146
imp 1147 89
= 1 132
imp 360 1149
= 372 477
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 370 1155
imp 1156 89
imp 366 1157
imp 1158 89
imp 1150 1159
imp 1160 89
= 1056 132
imp 1161 1162
imp 1148 1163
all 1164
= 282 734
imp 1166 89
imp 280 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 276 1172
imp 1173 89
imp 272 1174
imp 1175 89
= 1 477
imp 270 1177
= 316 734
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 255 1183
imp 1184 89
imp 276 1185
imp 1186 89
imp 1178 1187
imp 1188 89
= 256 477
imp 1189 1190
imp 1176 1191
all 1192
all 1193
spec 542 17 905
spec 1194 359 1195
spec 1165 5 1196
spec 1137 1 1197
mp 1109 1198 905
mp 1083 1199 905
= 1094 1098
imp 1135 384
= 117 389
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1202
imp 1207 1208
imp 1208 1207
imp 1210 89
imp 1209 1211
spec 847 17 905
mp 1209 905 905
intro 1214
intro 1215
mp 1212 1213 1216
intro 1217
dne 1218
mp 1207 1219 905
spec 1202 1 1220
mp 1083 1221 905
refl 1
law 1223
subst 361 1 51 1222 1224
refl 850
law 1226
subst 1201 51 1 1225 1227
subst 1096 1056 17 1200 1228
subst 1095 850 17 1229 1227
mp 1091 1092 1230
intro 1231
mp 902 905 1232
intro 1233
gen 1234
mp 1085 1090 1235
intro 1236
dne 1237
mp 886 905 1238
intro 1239
gen 1240
mp 1069 1071 1241
intro 1242
dne 1243
intro 1244
mp 869 905 1245
refl 5
law 1247
subst 333 5 864 905 1248
spec 862 1 905
subst 840 864 5 1249 1250
mp 924 905 1251
intro 1252
gen 1253
mp 867 905 1254
intro 1255
dne 1256
intro 1257
mp 870 1246 1258
intro 1259
gen 1260
mp 874 1054 1261
intro 1262
spec 856 1 905
imp 861 855
imp 855 861
imp 1266 89
imp 1265 1267
spec 402 864 905
mp 1265 905 905
intro 1270
intro 1271
mp 1268 1269 1272
intro 1273
dne 1274
mp 861 1275 905
mp 855 1264 1276
intro 1277
gen 1278
mp 863 1263 1279
intro 1280
= 371 1094
imp 1282 89
spec 853 5 905
spec 1283 1 1284
mp 851 1285 905
mp 89 905 1286
intro 1287
gen 1288
mp 853 905 1289
intro 1290
dne 1291
intro 1292
gen 1293
mp 857 1281 1294
intro 1295
imp 209 89
s 1094
+ 1298 1
= 1299 1094
imp 1300 89
all 1301
imp 1302 89
spec 186 850 905
+ 1094 1
= 1305 1094
imp 1306 89
all 1307
imp 1308 89
+ 1111 51
s 1310
+ 1311 1
= 1312 1310
imp 1313 89
all 1314
imp 1315 89
+ 1310 1
= 1317 5
imp 1318 89
all 1319
imp 1320 89
= 1312 5
imp 1322 89
all 1323
imp 1324 89
imp 1321 1325
imp 1316 1326
* 359 132
+ 1328 51
s 1329
+ 1330 1
= 1331 17
imp 1332 89
all 1333
imp 1334 89
= 1331 5
imp 1336 89
all 1337
imp 1338 89
imp 113 1339
imp 1335 1340
all 1341
s 850
spec 130 1343 905
spec 1342 850 1344
spec 1327 850 1345
* 359 173
+ 1347 1
= 1348 1094
imp 1349 89
all 1350
imp 1351 89
= 1299 1347
imp 1353 89
all 1354
imp 1355 89
* 359 233
= 1312 1357
imp 1358 89
all 1359
imp 1360 89
+ 1357 1
= 1362 5
imp 1363 89
all 1364
imp 1365 89
imp 1366 1325
imp 1361 1367
* 359 6
spec 1342 1369 1344
spec 1368 850 1370
= 1343 1369
= 1298 1
imp 1373 1325
spec 115 1343 905
spec 1374 1369 1375
+ 5 5
+ 51 1377
+ 51 1378
= 1 1347
= 1347 1
+ 51 51
+ 51 5
* 1382 1383
+ 51 17
* 1382 1385
= 1386 1
+ 1383 1383
+ 1385 1385
= 1389 1
+ 5 1383
+ 51 1391
+ 17 1385
+ 51 1393
= 1394 221
+ 17 221
+ 51 25
= 1396 1397
+ 117 8
+ 5 118
= 1399 1400
all 1401
spec 34 5 905
spec 1402 51 1403
spec 1398 5 1404
refl 1392
law 1406
subst 1395 1391 1378 1405 1407
+ 1385 1
= 1409 1397
+ 1383 1
+ 51 8
= 1411 1412
all 1413
spec 23 51 905
spec 1414 5 1415
spec 1410 1383 1416
subst 1390 1392 1379 1408 1417
* 51 1383
+ 1419 1419
* 51 1385
+ 1421 1421
= 1422 1
+ 1383 1419
+ 1385 1421
= 1425 1409
= 1421 1
* 51 51
* 51 5
+ 1428 1429
* 51 17
+ 1428 1431
= 1432 1
+ 51 1429
+ 51 1431
= 1435 221
spec 56 5 905
refl 1434
law 1438
subst 1436 1429 5 1437 1439
+ 1 1431
= 1432 1441
spec 56 51 905
refl 1430
law 1444
subst 1442 1428 51 1443 1445
subst 1433 1434 1383 1440 1446
* 51 221
+ 1428 55
= 1448 1449
* 51 8
+ 1429 55
= 1451 1452
all 1453
spec 74 51 905
spec 1454 51 1455
spec 1450 5 1456
subst 1427 1430 1383 1447 1457
refl 1424
law 1459
subst 1426 1419 1383 1458 1460
+ 1 1421
= 1422 1462
refl 1420
law 1464
subst 1463 1419 1383 1458 1465
subst 1423 1424 1388 1461 1466
* 1382 1
+ 55 55
= 1468 1469
* 1383 1
+ 55 59
= 1471 1472
all 1473
spec 80 51 905
spec 1474 51 1475
spec 1470 1383 1476
subst 1387 1420 1388 1467 1477
subst 1387 1388 1379 1418 1478
* 1382 6
* 1382 173
= 1481 1468
= 173 1
+ 5 51
= 25 42
spec 15 5 905
spec 1485 51 1486
+ 17 51
= 1 1488
= 1488 1
+ 5 0
s 1491
+ 17 0
s 1493
= 1494 198
add0 5
law 1496
refl 1492
law 1498
subst 1495 1491 5 1497 1499
addS 5 0
law 1501
subst 1490 1492 6 1500 1502
refl 1484
law 1504
subst 1489 1484 6 1503 1505
subst 1483 1484 1383 1487 1506
refl 1480
law 1508
subst 1482 6 1383 1507 1509
* 1 173
= 1347 1511
= 1 1382
= 1382 1
+ 51 0
s 1515
= 1516 198
add0 51
law 1518
refl 1516
law 1520
subst 1517 1515 51 1519 1521
addS 51 0
law 1523
subst 1514 1516 359 1522 1524
refl 1382
law 1526
subst 1513 1382 359 1525 1527
refl 1369
law 1529
subst 1512 359 1382 1528 1530
subst 1381 1480 1384 1510 1531
subst 1381 1384 1379 1479 1532
subst 1380 1369 1379 1533 1530
+ 1378 51
+ 17 17
+ 51 1536
+ 1537 51
= 1538 1
+ 1377 51
+ 51 1540
+ 1536 51
+ 51 1542
= 1543 221
= 1542 1
+ 5 1484
+ 17 1488
= 1547 25
refl 1546
law 1549
subst 1548 1484 1383 1487 1550
+ 1536 1
+ 17 25
= 1552 1553
= 164 1399
all 1555
spec 23 5 905
spec 1556 5 1557
spec 1554 51 1558
subst 1545 1546 1391 1551 1559
subst 1545 1391 1378 1405 1560
refl 1541
law 1562
subst 1544 1540 1378 1561 1563
+ 1537 1
+ 51 1552
= 1565 1566
spec 1414 1377 1415
spec 1567 51 1568
subst 1539 1541 1379 1564 1569
s 1378
= 1 1538
+ 1378 0
s 1573
+ 1537 0
s 1575
= 1576 198
add0 1378
law 1578
refl 1574
law 1580
subst 1577 1573 1378 1579 1581
addS 1378 0
law 1583
subst 1539 1574 1571 1582 1584
refl 1535
law 1586
subst 1572 1535 1571 1585 1587
= 1298 198
+ 1 51
= 1094 1590
= 1093 1
* 1382 5
* 1382 17
= 1594 1
+ 1429 1429
+ 1431 1431
= 1597 1
+ 5 1429
+ 17 1431
= 1600 25
refl 1599
law 1602
subst 1601 1429 5 1437 1603
= 1597 1441
refl 1596
law 1606
subst 1605 1429 5 1437 1607
subst 1598 1599 1377 1604 1608
spec 1470 5 1476
subst 1595 1596 1377 1609 1610
* 1 17
= 1093 1612
refl 849
law 1614
subst 1613 359 1382 1528 1615
subst 1592 1593 1377 1611 1616
subst 1591 849 1377 1617 1227
subst 1096 1540 1378 1561 1618
refl 1343
law 1620
subst 1589 850 1378 1619 1621
subst 1373 1571 1535 1588 1622
subst 1373 1535 1379 1570 1623
subst 1373 1379 1369 1534 1624
mp 1372 1376 1625
mp 1356 1371 1626
= 1056 1094
imp 1628 89
all 1629
imp 1630 89
= 1348 849
imp 1632 89
all 1633
imp 1634 89
= 1362 1093
imp 1636 89
all 1637
imp 1638 89
= 1098 5
imp 1640 89
all 1641
imp 1642 89
imp 1643 1366
imp 1639 1644
* 359 475
+ 1646 1
= 1647 17
imp 1648 89
all 1649
imp 1650 89
= 1647 5
imp 1652 89
all 1653
imp 1654 89
imp 113 1655
imp 1651 1656
all 1657
spec 130 1369 905
spec 1658 371 1659
spec 1645 850 1660
+ 359 1
= 1662 359
imp 1663 89
all 1664
imp 1665 89
= 498 5
imp 1667 89
all 1668
imp 1669 89
= 1362 849
imp 1671 89
all 1672
imp 1673 89
imp 1670 1674
imp 1666 1675
= 1098 849
imp 1677 89
all 1678
imp 1679 89
imp 113 1680
imp 1666 1681
all 1682
= 1662 117
imp 1684 89
all 1685
imp 1686 89
= 1098 153
imp 1688 89
all 1689
imp 1690 89
imp 113 1691
imp 1687 1692
all 1693
all 1694
spec 162 359 905
spec 1695 359 1696
spec 1683 6 1697
spec 1676 1 1698
spec 97 359 905
mp 1666 1699 1700
spec 473 1 905
spec 472 5 1702
mp 1297 1703 905
mp 191 1701 1704
mp 1635 1661 1705
= 849 1
imp 1707 1643
spec 115 371 905
spec 1708 850 1709
mp 851 1710 905
mp 1631 1706 1711
mp 1352 1627 1712
mp 1303 1346 1713
spec 97 850 905
mp 1309 1714 1715
mp 1303 1304 1716
mp 89 905 1717
intro 1718
s 1093
+ 1720 1
= 1721 1093
imp 1722 89
all 1723
imp 1724 89
spec 186 849 905
= 1098 1093
imp 1727 89
all 1728
imp 1729 89
s 1111
+ 1731 1
= 1732 1111
imp 1733 89
all 1734
imp 1735 89
= 1112 5
imp 1737 89
all 1738
imp 1739 89
= 1732 5
imp 1741 89
all 1742
imp 1743 89
imp 1740 1744
imp 1736 1745
s 1328
+ 1747 1
= 1748 17
imp 1749 89
all 1750
imp 1751 89
= 1748 5
imp 1753 89
all 1754
imp 1755 89
imp 113 1756
imp 1752 1757
all 1758
s 849
spec 130 1760 905
spec 1759 849 1761
spec 1746 849 1762
= 1056 1093
imp 1764 89
all 1765
imp 1766 89
= 1721 849
imp 1768 89
all 1769
imp 1770 89
= 1732 1093
imp 1772 89
all 1773
imp 1774 89
imp 1643 1744
imp 1775 1776
spec 1759 371 1761
spec 1777 849 1778
= 1760 371
= 1720 1
imp 1781 1744
spec 115 1760 905
spec 1782 371 1783
= 1 849
refl 371
law 1786
subst 1785 371 850 905 1787
subst 1095 850 1378 1619 1227
s 1377
= 1 1542
+ 1377 0
s 1792
+ 1536 0
s 1794
= 1795 198
add0 1377
law 1797
refl 1793
law 1799
subst 1796 1792 1377 1798 1800
addS 1377 0
law 1802
subst 1545 1793 1790 1801 1803
refl 1540
law 1805
subst 1791 1540 1790 1804 1806
= 1720 198
refl 1760
law 1809
subst 1808 849 1377 1617 1810
subst 1781 1790 1540 1807 1811
subst 1781 1540 1378 1561 1812
subst 1781 1378 850 1789 1813
subst 1781 850 371 1788 1814
mp 1780 1784 1815
mp 1771 1779 1816
spec 1683 1 1697
spec 1682 5 1818
mp 1666 1819 1700
mp 209 1820 905
mp 1767 1817 1821
mp 1725 1763 1822
spec 97 849 905
mp 1730 1823 1824
mp 1725 1726 1825
mp 89 905 1826
intro 1827
mp 1297 1719 1828
intro 1829
dne 1830
intro 1831
gen 1832
gen 1833
mp 854 1296 1834
intro 1835
imp 1083 385
spec 387 5 905
spec 1837 1 1838
mp 383 1839 905
mp 955 905 905
intro 1841
intro 1842
mp 957 958 1843
intro 1844
dne 1845
imp 196 941
imp 941 196
imp 1848 89
imp 1847 1849
imp 196 945
imp 945 196
imp 1852 89
imp 1851 1853
imp 1854 89
imp 1083 1855
= 70 132
imp 1857 89
all 1858
imp 1859 89
imp 196 1860
imp 1860 196
imp 1862 89
imp 1861 1863
imp 1864 89
imp 824 1865
all 1866
spec 802 5 905
spec 1867 359 1868
spec 1856 1 1869
mp 383 1870 905
mp 1847 905 905
intro 1872
intro 1873
mp 1850 1871 1874
intro 1875
dne 1876
mp 196 1877 905
mp 941 1846 1878
mp 923 905 1879
intro 1880
mp 197 1840 1881
intro 1882
gen 1883
intro 1884
mp 843 905 1885
imp 383 89
all 1887
spec 354 1 905
spec 353 359 1889
= 0 51
= 221 51
imp 1892 89
all 1893
imp 1894 89
= 0 1
imp 1896 89
imp 225 1897
spec 194 0 905
spec 1898 51 1899
spec 231 0 905
mp 1895 1900 1901
imp 1083 384
spec 1903 1 905
mp 383 1904 905
imp 1083 196
all 1906
imp 923 1907
imp 1907 923
imp 1909 89
imp 1908 1910
spec 838 5 905
mp 1908 905 905
intro 1913
intro 1914
mp 1911 1912 1915
intro 1916
dne 1917
mp 923 1918 905
spec 1906 1 1919
mp 383 1920 905
subst 361 1 0 1921 1224
subst 1896 1 51 1905 1922
mp 1891 1902 1923
mp 89 905 1924
intro 1925
gen 1926
mp 1888 1890 1927
intro 1928
dne 1929
intro 1930
intro 1931
mp 844 1886 1932
intro 1933
gen 1934
mp 848 1836 1935
intro 1936
+ 17 849
+ 0 371
= 1938 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
+ 117 69
+ 0 70
= 1947 1948
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 350 196
all 1956
imp 225 1957
imp 1955 1958
spec 830 1 905
spec 829 0 1960
spec 1959 359 1961
imp 397 1946
spec 600 359 905
spec 1963 1 1964
mp 398 905 905
intro 1966
intro 1967
mp 401 1041 1968
intro 1969
dne 1970
mp 393 1971 905
mp 397 1965 1972
mp 1946 1962 1973
= 1382 359
spec 364 51 905
= 1 359
refl 359
law 1978
subst 1977 359 1382 1528 1979
mp 1975 1976 1980
intro 1981
mp 366 1974 1982
intro 1983
mp 834 905 1984
imp 1946 397
spec 446 359 905
spec 1986 1 1987
+ 117 849
= 1989 1939
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
+ 132 849
+ 17 371
= 1997 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
spec 1906 1 905
mp 383 2006 905
+ 117 371
= 1938 2008
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
= 1989 1998
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 2015
all 2023
spec 470 359 905
spec 2024 1 2025
spec 2023 5 2026
+ 132 371
= 1938 2028
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
imp 1083 2035
+ 477 315
= 432 2037
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 824 2044
all 2045
spec 554 5 905
spec 2046 359 2047
spec 2036 1 2048
mp 383 2049 905
mp 2015 2027 2050
subst 2005 1 0 2007 2051
mp 1996 905 2052
intro 2053
gen 2054
mp 1888 1890 2055
intro 2056
dne 2057
mp 1946 1988 2058
mp 397 1047 2059
intro 2060
mp 835 1985 2061
intro 2062
gen 2063
mp 839 1937 2064
intro 2065
= 498 17
imp 2067 89
all 2068
imp 2069 89
= 174 132
imp 2071 89
all 2072
imp 2073 89
imp 280 109
imp 2074 2075
imp 657 2076
all 2077
spec 647 5 905
spec 2078 1 2079
spec 645 17 2080
+ 477 153
= 2082 544
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
+ 734 450
= 449 2090
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
+ 734 448
= 2098 451
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 458
imp 2097 2106
+ 132 735
+ 117 737
= 2108 2109
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
+ 117 735
+ 17 737
= 2117 2118
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
= 2108 2118
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2125 2132
imp 2116 2133
all 2134
all 2135
spec 669 5 905
spec 2136 1 2137
spec 667 117 2138
spec 2107 17 2139
imp 270 1149
= 316 477
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
imp 255 2146
imp 2147 89
imp 276 2148
imp 2149 89
imp 2141 2150
imp 2151 89
= 459 2090
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2152 2159
imp 271 1177
= 339 734
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 338 2166
imp 2167 89
imp 303 2168
imp 2169 89
imp 2161 2170
imp 2171 89
v n7
+ 2173 315
= 432 2174
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2172 2181
all 2182
spec 554 117 905
spec 2183 5 2184
spec 2160 1 2185
mp 824 2186 905
mp 2044 2140 2187
mp 2089 2188 905
mp 551 2081 2189
mp 821 905 905
intro 2191
intro 2192
mp 823 905 2193
intro 2194
dne 2195
= 221 233
imp 2197 89
all 2198
imp 2199 89
= 221 475
imp 2201 89
all 2202
imp 2203 89
= 476 5
imp 2205 89
all 2206
imp 2207 89
imp 2208 225
imp 2204 2209
imp 113 225
imp 303 2211
all 2212
spec 130 51 905
spec 2213 173 2214
spec 2210 5 2215
= 2 117
imp 2217 89
all 2218
imp 2219 89
imp 102 231
spec 180 0 905
spec 2221 17 2222
spec 102 17 905
mp 2220 2223 2224
mp 2200 2216 2225
mp 2070 2226 905
mp 303 2196 2227
mp 338 905 905
intro 2229
intro 2230
mp 819 2228 2231
intro 2232
dne 2233
mp 338 2190 2234
mp 2070 2235 905
intro 2236
gen 2237
intro 2238
intro 2239
gen 2240
gen 2241
gen 2242
mp 831 2066 2243
intro 2244
+ 132 153
= 2246 433
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
+ 0 450
= 459 2254
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 421
spec 446 5 905
spec 2262 17 2263
+ 477 448
= 2265 451
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
+ 17 568
= 2273 581
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 657 2280
all 2281
spec 470 5 905
spec 2282 1 2283
spec 468 17 2284
+ 477 450
= 459 2286
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 327 2293
imp 271 1149
= 339 477
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 338 2300
imp 2301 89
imp 303 2302
imp 2303 89
imp 2295 2304
imp 2305 89
+ 734 315
= 432 2307
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2306 2314
all 2315
spec 554 17 905
spec 2316 5 2317
spec 2294 1 2318
mp 350 2319 905
mp 551 2285 2320
subst 2272 1 0 905 2321
mp 2253 2264 2322
intro 2323
mp 795 905 2324
imp 270 196
= 316 0
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
imp 255 2331
imp 2332 89
imp 276 2333
imp 2334 89
imp 2326 2335
imp 2336 89
imp 2337 89
all 2338
imp 787 89
all 2340
imp 2341 89
spec 354 0 905
spec 2342 5 2343
= 117 0
imp 2345 196
= 221 132
imp 2347 89
all 2348
imp 2349 89
+ 450 5
= 2351 0
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
imp 280 2356
imp 2357 89
imp 2350 2358
imp 2359 89
imp 2346 2360
imp 2361 89
imp 2362 196
spec 789 17 905
spec 2363 1 2364
mp 2337 2365 905
= 2265 2254
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 109
imp 109 2373
imp 2375 89
imp 2374 2376
= 17 132
imp 2345 2378
= 498 132
imp 2380 89
all 2381
imp 2382 89
+ 450 117
= 2384 477
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
imp 2383 2389
imp 2390 89
imp 2350 2391
imp 2392 89
imp 2379 2393
imp 2394 89
+ 734 568
+ 0 571
= 2396 2397
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 519
imp 519 2404
imp 2406 89
imp 2405 2407
imp 2408 89
imp 2362 2409
imp 2395 2410
= 5 477
imp 698 2412
= 709 734
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
imp 708 2418
imp 2419 89
imp 704 2420
imp 2421 89
imp 2413 2422
imp 2423 89
imp 698 196
= 722 0
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
imp 512 2430
imp 2431 89
imp 704 2432
imp 2433 89
imp 2425 2434
imp 2435 89
+ 2173 735
+ 0 737
= 2437 2438
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2445 109
imp 109 2445
imp 2447 89
imp 2446 2448
imp 2449 89
imp 2436 2450
imp 2424 2451
all 2452
= 477 0
= 5 734
imp 2454 2455
= 221 734
imp 2457 89
all 2458
imp 2459 89
= 174 734
imp 2461 89
all 2462
imp 2463 89
+ 737 17
= 2465 2173
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2464 2470
imp 2471 89
imp 2460 2472
imp 2473 89
imp 2456 2474
imp 2475 89
imp 2454 333
= 7 734
imp 2478 89
all 2479
imp 2480 89
+ 737 5
= 2482 117
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
imp 2481 2487
imp 2488 89
imp 2460 2489
imp 2490 89
imp 2477 2491
imp 2492 89
v n8
* 2173 5
+ 2494 2495
* 2173 1
+ 132 2497
= 2496 2498
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 109
imp 109 2505
imp 2507 89
imp 2506 2508
imp 2509 89
imp 2493 2510
imp 2476 2511
all 2512
all 2513
= 734 0
imp 2515 699
= 221 2173
imp 2517 89
all 2518
imp 2519 89
= 174 2173
imp 2521 89
all 2522
imp 2523 89
+ 2497 17
= 2525 132
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
imp 2524 2530
imp 2531 89
imp 2520 2532
imp 2533 89
imp 2516 2534
imp 2535 89
imp 2515 333
= 7 2173
imp 2538 89
all 2539
imp 2540 89
+ 2497 5
= 2542 117
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
imp 2541 2547
imp 2548 89
imp 2520 2549
imp 2550 89
imp 2537 2551
imp 2552 89
* 2494 5
+ 477 2554
* 2494 1
+ 132 2556
= 2555 2557
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 109
imp 109 2564
imp 2566 89
imp 2565 2567
imp 2568 89
imp 2553 2569
imp 2536 2570
all 2571
all 2572
all 2573
spec 756 17 905
spec 2574 117 2575
spec 2514 0 2576
spec 2453 5 2577
spec 2411 1 2578
mp 770 2579 905
mp 2337 2580 905
mp 2374 905 905
intro 2582
intro 2583
mp 2377 2581 2584
intro 2585
dne 2586
= 315 132
imp 2588 89
all 2589
imp 2590 89
= 450 5
imp 2592 89
all 2593
imp 2594 89
= 2273 2397
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2595 2602
spec 600 17 905
spec 2603 117 2604
mp 2591 2605 905
mp 2373 2587 2606
subst 519 1 0 2366 2607
mp 271 905 2608
intro 2609
gen 2610
mp 2339 2344 2611
intro 2612
dne 2613
intro 2614
mp 796 2325 2615
intro 2616
intro 2617
gen 2618
gen 2619
gen 2620
mp 803 2245 2621
intro 2622
= 0 0
imp 271 2624
+ 70 0
= 2626 0
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
imp 303 2631
imp 2632 89
imp 303 2633
imp 2634 89
imp 2625 2635
imp 2636 89
= 759 0
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 642 2642
imp 2643 89
imp 276 2644
imp 2645 89
imp 272 2646
imp 2647 89
imp 2337 109
imp 2648 2649
imp 2345 271
+ 450 17
= 2652 0
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
imp 2074 2657
imp 2658 89
imp 2350 2659
imp 2660 89
imp 2651 2661
imp 2662 89
imp 2362 109
imp 2663 2664
all 2665
all 2650
all 2667
spec 775 0 905
spec 2668 5 2669
spec 2666 1 2670
spec 2650 0 2671
mp 787 2672 905
refl 0
law 2674
intro 2675
mp 2625 905 2676
mp 303 905 905
* 5 0
+ 2679 0
= 2680 0
spec 2628 0 905
* 17 0
+ 2683 0
= 2684 1
+ 0 0
add0 0
law 2687
+ 1 0
= 2684 2689
mul0 5
law 2691
refl 2680
law 2693
subst 2690 2679 0 2692 2694
subst 2685 2686 0 2688 2695
mp 2681 2682 2696
intro 2697
mp 2630 2678 2698
intro 2699
intro 2700
mp 2634 2677 2701
intro 2702
mp 2637 2673 2703
intro 2704
gen 2705
gen 2706
mp 790 2623 2707
intro 2708
imp 270 89
imp 2383 761
imp 2711 89
= 2652 477
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
imp 2074 2717
imp 2718 89
= 117 17
imp 502 2714
imp 2721 89
imp 2720 89
imp 109 2723
= 476 477
imp 2725 89
all 2726
imp 2727 89
+ 448 117
= 2729 477
imp 2730 89
imp 2728 2731
imp 2732 89
+ 478 1
= 2734 734
imp 2735 89
all 2736
imp 2737 89
+ 991 132
= 2739 734
imp 2740 89
imp 2738 2741
imp 2742 89
+ 568 1
= 2744 734
imp 2745 89
imp 2481 2746
imp 2747 89
= 132 1
imp 2749 89
imp 37 2750
imp 2751 89
imp 2748 2752
imp 2743 2753
s 734
+ 2755 1
= 2756 2173
imp 2757 89
all 2758
imp 2759 89
* 734 117
+ 2761 477
= 2762 2173
imp 2763 89
imp 2760 2764
imp 2765 89
+ 735 1
= 2767 2173
imp 2768 89
imp 2541 2769
imp 2770 89
= 477 1
imp 2772 89
imp 518 2773
imp 2774 89
imp 2771 2775
imp 2766 2776
all 2777
= 498 2494
imp 2779 89
all 2780
imp 2781 89
* 2173 132
+ 2783 17
= 2784 2494
imp 2785 89
imp 2782 2786
imp 2787 89
= 7 2494
imp 2789 89
all 2790
imp 2791 89
+ 2495 1
= 2793 2494
imp 2794 89
imp 2792 2795
imp 2796 89
= 132 5
imp 2798 520
imp 2799 89
imp 2797 2800
imp 2788 2801
all 2802
all 2803
v n9
= 498 2805
imp 2806 89
all 2807
imp 2808 89
* 2494 117
+ 2810 17
= 2811 2805
imp 2812 89
imp 2809 2813
imp 2814 89
= 7 2805
imp 2816 89
all 2817
imp 2818 89
+ 2554 1
= 2820 2805
imp 2821 89
imp 2819 2822
imp 2823 89
imp 2824 522
imp 2815 2825
all 2826
all 2827
all 2828
v n10
= 504 2830
imp 2831 89
imp 502 2832
imp 2833 89
= 513 2830
imp 2835 89
imp 512 2836
imp 2837 89
imp 2838 522
imp 2834 2839
all 2840
all 2841
all 2842
all 2843
spec 529 477 905
spec 2844 132 2845
spec 2829 5 2846
spec 2804 117 2847
spec 2778 1 2848
spec 2754 17 2849
mp 2733 2850 905
mp 2722 2851 905
mp 2720 905 905
intro 2853
intro 2854
mp 2724 2852 2855
intro 2856
dne 2857
intro 2858
mp 502 905 905
mp 2713 2860 905
intro 2861
mp 2722 2859 2862
mp 2720 905 2863
intro 2864
gen 2865
mp 2715 905 2866
intro 2867
dne 2868
intro 2869
mp 2716 905 905
intro 2871
intro 2872
mp 2718 905 2873
intro 2874
dne 2875
mp 2716 2870 2876
intro 2877
mp 2074 905 905
intro 2879
intro 2880
mp 2718 905 2881
intro 2882
dne 2883
mp 2074 2878 2884
intro 2885
= 5 132
imp 2345 2887
imp 2350 2719
imp 2889 89
imp 2888 2890
mp 2889 905 905
intro 2892
intro 2893
mp 2891 905 2894
intro 2895
dne 2896
= 0 117
imp 2898 89
= 2 132
imp 2900 89
all 2901
imp 2902 89
imp 1897 225
imp 102 2904
spec 215 0 905
spec 2905 117 2906
spec 102 117 905
mp 2903 2907 2908
subst 196 0 117 905 2675
mp 2345 905 2910
intro 2911
mp 2899 2909 2912
mp 2350 2897 2913
mp 2719 2886 2914
intro 2915
mp 2383 905 905
mp 760 2917 905
intro 2918
mp 2712 2916 2919
mp 37 905 2920
intro 2921
gen 2922
mp 762 905 2923
intro 2924
dne 2925
intro 2926
mp 763 905 905
intro 2928
intro 2929
mp 765 905 2930
intro 2931
dne 2932
mp 763 2927 2933
intro 2934
mp 642 905 905
intro 2936
intro 2937
mp 765 905 2938
intro 2939
dne 2940
mp 642 2935 2941
intro 2942
mp 767 905 905
intro 2944
intro 2945
mp 769 905 2946
intro 2947
dne 2948
= 0 17
imp 2950 89
spec 2905 17 2906
mp 2220 2952 2224
subst 196 0 17 905 2675
mp 270 905 2954
intro 2955
mp 2951 2953 2956
mp 276 2949 2957
mp 766 2943 2958
mp 109 905 2959
intro 2960
mp 314 905 905
intro 2962
intro 2963
mp 326 905 2964
intro 2965
dne 2966
mp 270 2967 905
subst 361 1 117 2968 1224
mp 758 905 905
intro 2970
intro 2971
mp 769 905 2972
intro 2973
dne 2974
mp 270 2975 905
subst 519 117 1 2969 2976
mp 109 905 2977
intro 2978
mp 2710 2961 2979
intro 2980
dne 2981
intro 2982
intro 2983
gen 2984
gen 2985
gen 2986
gen 2987
mp 776 2709 2988
intro 2989
imp 698 89
+ 132 2495
+ 17 2497
= 2992 2993
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
= 498 734
imp 3001 89
all 3002
imp 3003 89
imp 2481 519
imp 3004 3005
imp 3000 3006
+ 117 2554
+ 17 2556
= 3008 3009
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 2541 109
imp 2524 3017
imp 3016 3018
all 3019
spec 647 132 905
spec 3020 5 3021
spec 3007 1 3022
= 736 2118
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
+ 477 737
= 2117 3031
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
+ 734 2497
= 2992 3039
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
+ 734 2495
= 3047 2993
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 3000
imp 3046 3055
+ 117 2556
= 2555 3057
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
= 2555 3009
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3016 3071
imp 3064 3072
all 3073
* 2805 5
+ 132 3075
* 2805 1
+ 117 3077
= 3076 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
+ 117 3075
+ 17 3077
= 3086 3087
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
= 3076 3087
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3094 3101
imp 3085 3102
all 3103
all 3104
spec 669 132 905
spec 3105 5 3106
spec 3074 117 3107
spec 3056 1 3108
imp 2454 1149
= 2482 477
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 2481 3115
imp 3116 89
imp 2460 3117
imp 3118 89
imp 3110 3119
imp 3120 89
+ 17 2495
= 3122 3039
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3121 3129
spec 2183 132 2184
spec 3130 5 3131
mp 720 3132 905
mp 3038 3109 3133
+ 477 2497
= 3047 3135
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
+ 477 2495
= 3143 2993
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 3150 3054
imp 3142 3151
+ 2173 2554
= 3153 3057
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
= 3153 3009
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3016 3167
imp 3160 3168
all 3169
spec 3105 117 3106
spec 3170 17 3171
spec 3152 1 3172
mp 745 3173 905
+ 17 735
= 3175 738
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
+ 117 2495
= 3183 2993
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
+ 117 2497
= 3122 3191
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3190 3198
+ 17 2554
= 3200 3057
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 3016 3207
all 3208
spec 470 132 905
spec 3209 1 3210
spec 3199 17 3211
imp 2454 313
= 2482 132
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 2481 3218
imp 3219 89
imp 2460 3220
imp 3221 89
imp 3213 3222
imp 3223 89
= 3122 3135
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3224 3231
spec 2316 132 2317
spec 3232 1 3233
mp 733 3234 905
mp 3182 3212 3235
mp 2132 3174 3236
mp 3030 3134 3237
mp 2125 3023 3238
mp 717 905 905
intro 3240
intro 3241
mp 719 905 3242
intro 3243
dne 3244
= 0 132
imp 3246 89
= 2 477
imp 3248 89
all 3249
imp 3250 89
spec 2905 132 2906
spec 102 132 905
mp 3251 3252 3253
subst 196 0 132 905 2675
mp 698 905 3255
intro 3256
mp 3247 3254 3257
mp 704 3245 3258
mp 708 905 905
intro 3260
intro 3261
mp 715 3259 3262
intro 3263
dne 3264
mp 708 3239 3265
mp 730 905 905
intro 3267
intro 3268
mp 732 905 3269
intro 3270
dne 3271
mp 704 3272 3258
mp 512 905 905
intro 3274
intro 3275
mp 728 3273 3276
intro 3277
dne 3278
mp 512 3266 3279
mp 109 905 3280
intro 3281
mp 721 905 905
intro 3283
intro 3284
mp 732 905 3285
intro 3286
dne 3287
mp 698 3288 905
subst 361 1 17 3289 1224
+ 477 681
+ 132 48
= 3291 3292
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3299 2720
imp 2720 3299
imp 3301 89
imp 3300 3302
+ 734 681
= 3304 683
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3311 2749
imp 2749 3311
imp 3313 89
imp 3312 3314
imp 3315 89
spec 696 117 905
spec 3316 17 3317
mp 3300 905 905
intro 3319
intro 3320
mp 3303 3318 3321
intro 3322
dne 3323
+ 734 69
+ 477 70
= 3325 3326
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
subst 3333 132 0 905 905
mp 3299 3324 3334
subst 2749 17 1 3290 3335
mp 700 905 905
intro 3337
intro 3338
mp 719 905 3339
intro 3340
dne 3341
mp 698 3342 905
subst 519 117 1 3336 3343
mp 109 905 3344
intro 3345
mp 2991 3282 3346
intro 3347
dne 3348
intro 3349
mp 746 905 3350
= 2117 738
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
= 736 2109
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
= 3047 2498
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3000 3054
imp 3372 3373
spec 3170 5 3171
spec 3374 17 3375
= 3122 2498
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 3000 3383
spec 3209 5 3210
spec 3384 117 3385
mp 3038 3386 3133
mp 3365 3376 3387
subst 333 5 1 905 1248
subst 3231 1 5 3389 3235
mp 3358 3388 3390
intro 3391
mp 747 3351 3392
intro 3393
intro 3394
intro 3395
gen 3396
gen 3397
gen 3398
gen 3399
gen 3400
mp 757 2990 3401
intro 3402
* 0 17
+ 132 3404
= 3405 1
= 682 1
add0 17
law 3408
= 682 118
spec 49 1 905
refl 683
law 3412
subst 3410 48 0 3411 3413
subst 3407 1493 17 3409 3414
subst 3406 683 17 3415 905
= 1 3405
+ 117 0
add0 117
law 3419
= 3405 133
spec 49 5 905
refl 682
law 3423
subst 3421 681 0 3422 3424
subst 3406 3418 117 3420 3425
subst 3417 682 117 3426 3424
subst 2749 682 17 3416 3427
mp 2720 905 3428
intro 3429
gen 3430
mp 686 905 3431
intro 3432
dne 3433
mp 37 905 3434
intro 3435
gen 3436
mp 689 905 3437
intro 3438
dne 3439
intro 3440
mp 691 905 3441
+ 132 681
= 3443 683
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
+ 17 681
= 3451 683
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
spec 679 0 905
spec 3458 5 3459
subst 3450 5 1 905 3460
intro 3461
mp 692 3442 3462
intro 3463
gen 3464
gen 3465
mp 697 3403 3466
intro 3467
+ 5 2683
+ 5 70
= 3469 3470
imp 3471 89
all 3472
imp 3473 89
spec 676 0 905
+ 1 2679
= 3476 3476
spec 3472 0 905
refl 3476
law 3479
mp 3477 3478 3480
intro 3481
mp 3474 3475 3482
intro 3483
gen 3484
gen 3485
mp 680 3468 3486
intro 3487
= 3143 2498
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
+ 477 2556
= 3153 3495
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
+ 2494 3075
+ 734 3077
= 3503 3504
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
* 2494 138
+ 2173 3512
= 3513 3495
imp 3514 89
all 3515
imp 3516 89
spec 3509 140 905
* 2173 140
+ 734 3519
* 2173 25
+ 132 3521
= 3520 3522
spec 3515 25 905
= 3513 1
* 2173 117
+ 734 3526
+ 3527 2495
* 2494 132
+ 2173 3529
* 2494 17
+ 3530 3531
= 3532 1
* 2173 17
+ 477 3534
+ 3535 2495
+ 734 2810
+ 3537 3531
= 3538 1
+ 3143 3534
+ 734 3531
+ 3541 2810
= 3542 1
+ 2498 3534
+ 2555 2810
= 3545 1
* 1 2173
* 17 2173
+ 3548 132
+ 3547 3549
* 2494 140
+ 477 3551
= 1 3552
= 3552 1
+ 3547 3548
+ 132 3555
* 5 2494
* 117 2494
+ 3557 3558
+ 477 3559
= 3560 1
+ 132 3548
+ 3547 3562
+ 477 3558
+ 3557 3564
+ 3557 1
= 3565 3566
+ 477 1
+ 1 477
= 3568 3569
spec 15 132 905
spec 3570 3548 3571
refl 3563
law 3573
subst 3567 3562 3549 3572 3574
+ 477 3566
+ 3557 3568
= 3576 3577
+ 734 8
+ 734 1
+ 5 3580
= 3579 3581
all 3582
spec 34 132 905
spec 3583 3547 3584
spec 3578 3548 3585
subst 3561 3563 3550 3575 3586
= 3552 3568
= 3551 1
* 2173 42
* 2494 629
= 3591 1
+ 2497 3534
+ 2554 2810
= 3594 1
+ 3547 3534
+ 3557 2810
= 3597 3566
* 1 2494
= 2556 3599
spec 66 2173 905
spec 3600 17 3601
refl 3596
law 3603
subst 3598 3534 3548 3602 3604
+ 1 2810
= 3594 3606
spec 3600 1 3601
refl 3593
law 3609
subst 3607 2497 3547 3608 3610
subst 3595 3596 3555 3605 3611
* 2494 8
+ 2554 2556
= 3613 3614
* 2805 8
+ 3075 3077
= 3616 3617
all 3618
spec 74 2173 905
spec 3619 1 3620
spec 3615 17 3621
subst 3592 3593 3555 3612 3622
= 3551 2556
+ 1 117
= 118 3625
spec 15 17 905
spec 3626 1 3627
refl 3521
law 3629
subst 3624 25 42 3628 3630
subst 3589 3590 3555 3623 3631
refl 3522
law 3633
subst 3588 3521 3555 3632 3634
subst 3554 3556 3550 3587 3635
subst 3553 3522 3550 3636 3634
+ 3547 132
+ 3638 3548
+ 3557 477
+ 3640 3558
= 3641 1
+ 3640 1
= 3643 3577
* 17 2805
+ 3645 5
+ 3646 1
+ 3645 8
= 3647 3648
all 3649
spec 23 3547 905
spec 3650 132 3651
spec 3644 3548 3652
subst 3642 3563 3550 3575 3653
+ 3638 3534
+ 3640 2810
= 3656 3643
refl 3655
law 3658
subst 3657 3534 3548 3602 3659
= 3545 3606
= 2555 1
+ 132 3547
spec 3570 3547 3571
= 2555 3568
refl 2498
law 3666
subst 3665 2497 3547 3608 3667
subst 3662 3663 3638 3664 3668
refl 3544
law 3670
subst 3661 2498 3638 3669 3671
subst 3546 3655 3639 3660 3672
subst 3546 3639 3550 3654 3673
subst 3546 3550 3522 3637 3674
= 3542 3606
refl 3540
law 3677
subst 3676 3143 2498 905 3678
subst 3543 3544 3522 3675 3679
* 5 2173
+ 3548 477
+ 3681 3682
= 1 3542
+ 3681 477
+ 3685 3548
* 17 2494
+ 3687 734
+ 3688 3558
= 3689 1
+ 477 3548
+ 3681 3691
+ 734 3558
+ 3687 3693
+ 3687 1
= 3694 3695
+ 1 734
= 3580 3697
spec 15 477 905
spec 3698 3548 3699
refl 3692
law 3701
subst 3696 3691 3682 3700 3702
+ 3688 1
+ 3687 3580
= 3704 3705
* 117 2805
+ 3707 5
+ 3708 1
+ 3707 8
= 3709 3710
all 3711
spec 23 3681 905
spec 3712 477 3713
spec 3706 3548 3714
subst 3690 3692 3683 3703 3715
+ 3685 3534
+ 3688 2810
= 3718 3704
refl 3717
law 3720
subst 3719 3534 3548 3602 3721
= 3541 1
+ 477 3681
spec 3698 3681 3699
= 3541 3580
spec 3600 5 3601
refl 3143
law 3728
subst 3726 2495 3681 3727 3729
subst 3723 3724 3685 3725 3730
subst 3676 3143 3685 3731 3678
subst 3543 3717 3686 3722 3732
subst 3543 3686 3683 3716 3733
subst 3684 3540 3683 3734 3678
+ 3682 3681
+ 3558 734
+ 3737 3687
= 3738 1
+ 3548 3685
+ 3558 3695
+ 3558 1
+ 3687 3742
= 3741 3743
* 132 2805
+ 3745 8
+ 3745 1
+ 5 3747
= 3746 3748
all 3749
spec 34 3548 905
spec 3750 3681 3751
spec 3744 477 3752
+ 3548 3724
+ 734 3687
+ 3558 3755
= 3756 3742
refl 3754
law 3758
subst 3757 3724 3685 3725 3759
+ 3737 1
+ 3558 3580
= 3761 3762
+ 3745 5
+ 3764 1
= 3765 3746
all 3766
spec 23 3548 905
spec 3767 477 3768
spec 3763 3681 3769
subst 3739 3754 3740 3760 3770
subst 3739 3740 3683 3753 3771
+ 3682 2495
+ 3737 3531
= 3774 3761
refl 3773
law 3776
subst 3775 2495 3681 3727 3777
+ 1 3531
= 3538 3779
= 3537 1
= 3537 3580
refl 3535
law 3783
subst 3782 3534 3548 3602 3784
subst 3781 3691 3682 3700 3785
refl 3536
law 3787
subst 3780 3535 3682 3786 3788
subst 3539 3773 3736 3778 3789
subst 3539 3736 3683 3772 3790
subst 3539 3683 3540 3735 3791
subst 3539 3540 3522 3680 3792
= 3532 3779
refl 3528
law 3795
subst 3794 3527 3535 905 3796
subst 3533 3536 3522 3793 3797
* 117 2173
+ 3799 734
+ 3681 3800
= 1 3532
+ 3800 3681
* 132 2494
+ 3804 2173
+ 3805 3687
= 3806 1
+ 3681 734
+ 3799 3808
+ 3804 3695
+ 3804 1
+ 3687 3811
= 3810 3812
* 477 2805
+ 3814 8
+ 3814 1
+ 5 3816
= 3815 3817
all 3818
spec 34 3799 905
spec 3819 3681 3820
spec 3813 734 3821
+ 734 3681
+ 3799 3823
+ 2173 3687
+ 3804 3825
= 3826 3811
+ 2173 1
+ 1 2173
= 3828 3829
spec 15 734 905
spec 3830 3681 3831
refl 3824
law 3833
subst 3827 3823 3808 3832 3834
+ 3805 1
+ 3804 3828
= 3836 3837
+ 3814 5
+ 3839 1
= 3840 3815
all 3841
spec 23 3799 905
spec 3842 734 3843
spec 3838 3681 3844
subst 3807 3824 3809 3835 3845
subst 3807 3809 3801 3822 3846
+ 3800 2495
+ 3805 3531
= 3849 3836
refl 3848
law 3851
subst 3850 2495 3681 3727 3852
= 3530 1
+ 734 3799
spec 3830 3799 3831
= 3530 3828
spec 3600 117 3601
refl 3527
law 3859
subst 3857 3526 3799 3858 3860
subst 3854 3855 3800 3856 3861
subst 3794 3527 3800 3862 3796
subst 3533 3848 3803 3853 3863
subst 3533 3803 3801 3847 3864
subst 3802 3528 3801 3865 3796
+ 3681 3799
+ 734 3867
+ 3687 3804
+ 2173 3869
= 3870 1
+ 3681 3855
+ 2173 3804
+ 3687 3873
= 3874 3695
refl 3872
law 3876
subst 3875 3855 3800 3856 3877
+ 2173 3695
+ 3687 3828
= 3879 3880
+ 2494 8
+ 2494 1
+ 5 3883
= 3882 3884
all 3885
spec 34 734 905
spec 3886 3681 3887
spec 3881 3799 3888
subst 3871 3872 3801 3878 3889
= 3513 3828
= 3512 1
* 2173 629
* 2494 567
= 3894 1
+ 2495 3526
+ 3531 3529
= 3897 1
+ 3681 3526
+ 3687 3529
= 3900 3695
refl 3899
law 3902
subst 3901 3526 3799 3858 3903
+ 1 3529
= 3897 3905
refl 3896
law 3907
subst 3906 2495 3681 3727 3908
subst 3898 3899 3867 3904 3909
* 2494 25
+ 3531 2556
= 3911 3912
spec 3619 5 3620
spec 3913 117 3914
subst 3895 3896 3867 3910 3915
= 3512 2556
+ 1 132
= 133 3918
spec 15 117 905
spec 3919 5 3920
refl 3519
law 3922
subst 3917 140 629 3921 3923
subst 3892 3893 3867 3916 3924
refl 3520
law 3926
subst 3891 3519 3867 3925 3927
subst 3525 3868 3801 3890 3928
subst 3525 3801 3528 3866 3929
subst 3525 3528 3522 3798 3930
mp 3523 3524 3931
intro 3932
mp 3517 3518 3933
intro 3934
mp 3511 905 3935
intro 3936
gen 3937
mp 3491 905 3938
intro 3939
dne 3940
mp 3502 905 3941
intro 3942
gen 3943
mp 3494 905 3944
intro 3945
dne 3946
mp 3372 905 3947
intro 3948
gen 3949
mp 584 905 3950
intro 3951
dne 3952
mp 3365 905 3953
intro 3954
gen 3955
mp 587 905 3956
intro 3957
dne 3958
intro 3959
intro 3960
gen 3961
gen 3962
gen 3963
gen 3964
mp 670 3488 3965
intro 3966
= 8 117
imp 3968 89
all 3969
imp 3970 89
imp 3971 519
imp 126 3972
spec 219 5 905
spec 3973 1 3974
+ 5 132
= 498 3976
imp 3977 89
all 3978
imp 3979 89
imp 3980 126
imp 664 3981
+ 5 477
= 174 3983
imp 3984 89
all 3985
imp 3986 89
imp 3987 113
imp 2125 3988
all 3989
spec 637 17 905
spec 3990 5 3991
spec 3982 1 3992
mp 458 3993 905
= 118 629
imp 3995 89
all 3996
imp 3997 89
= 133 5
imp 3999 89
all 4000
imp 4001 89
imp 4002 1670
imp 2383 4003
= 476 17
imp 4005 89
all 4006
imp 4007 89
imp 113 2208
imp 4008 4009
all 4010
spec 130 6 905
spec 4011 17 4012
spec 4004 42 4013
mp 642 4014 905
spec 3996 1 905
mp 1485 4016 3628
intro 4017
mp 3998 4015 4018
mp 633 3994 4019
mp 113 3975 4020
= 7 570
imp 4022 89
all 4023
imp 4024 89
= 174 3976
imp 4026 89
all 4027
imp 4028 89
imp 4029 113
imp 657 4030
spec 3990 1 3991
spec 4031 5 4032
+ 132 571
= 2273 4034
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 664 4041
= 3175 2109
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 2125 4049
all 4050
spec 470 17 905
spec 4051 5 4052
spec 4042 1 4053
mp 458 4054 905
mp 467 4033 4055
= 118 570
imp 4057 89
all 4058
imp 4059 89
imp 4002 191
imp 2074 4061
+ 5 17
imp 113 1670
imp 2070 4064
all 4065
spec 130 198 905
spec 4066 17 4067
spec 4062 4063 4068
mp 255 4069 905
= 18 4063
spec 4058 5 905
spec 3626 5 3627
mp 4071 4072 4073
intro 4074
mp 4060 4070 4075
mp 4025 4056 4076
mp 209 4021 4077
intro 4078
intro 4079
intro 4080
gen 4081
gen 4082
gen 4083
mp 648 3967 4084
intro 4085
= 174 17
imp 4087 89
all 4088
imp 4089 89
spec 186 5 905
+ 629 1
= 4092 17
imp 4093 89
all 4094
imp 4095 89
= 498 567
imp 4097 89
all 4098
imp 4099 89
+ 567 1
= 4101 5
imp 4102 89
all 4103
imp 4104 89
imp 4105 1670
imp 4100 4106
spec 4011 42 4012
spec 4107 5 4108
mp 633 4109 905
imp 191 4105
imp 657 4111
+ 17 477
+ 4113 1
= 4114 5
imp 4115 89
all 4116
imp 4117 89
imp 191 4118
imp 2125 4119
all 4120
spec 627 17 905
spec 4121 1 4122
spec 4112 5 4123
mp 467 4124 4055
imp 126 89
imp 4126 255
spec 473 5 905
spec 4127 1 4128
mp 205 4129 905
mp 338 4125 4130
mp 4096 4110 4131
mp 4090 4091 4132
intro 4133
dne 4134
intro 4135
intro 4136
gen 4137
gen 4138
gen 4139
mp 638 4086 4140
intro 4141
= 25 173
imp 4143 89
all 4144
imp 4145 89
= 118 233
imp 4147 89
all 4148
imp 4149 89
imp 1670 126
imp 4150 4151
= 133 17
imp 4153 89
all 4154
imp 4155 89
imp 113 4002
imp 4156 4157
all 4158
spec 130 5 905
spec 4159 6 4160
spec 4152 1 4161
spec 107 5 905
mp 4146 4162 4163
mp 191 4164 905
+ 117 132
+ 4166 1
= 4167 17
imp 4168 89
all 4169
imp 4170 89
= 164 17
imp 4172 89
all 4173
imp 4174 89
= 4167 140
imp 4176 89
all 4177
imp 4178 89
+ 132 477
+ 4180 1
= 4181 138
imp 4182 89
all 4183
imp 4184 89
= 139 5
imp 4186 89
all 4187
imp 4188 89
= 4181 5
imp 4190 89
all 4191
imp 4192 89
imp 4189 4193
imp 4185 4194
+ 477 734
+ 4196 1
= 4197 17
imp 4198 89
all 4199
imp 4200 89
= 4197 5
imp 4202 89
all 4203
imp 4204 89
imp 113 4205
imp 4201 4206
all 4207
spec 130 570 905
spec 4208 25 4209
spec 4195 5 4210
= 118 117
imp 4212 89
all 4213
imp 4214 89
= 133 132
imp 4216 89
all 4217
imp 4218 89
= 3568 5
imp 4220 89
all 4221
imp 4222 89
+ 132 5
= 4181 4224
imp 4225 89
all 4226
imp 4227 89
imp 4223 4228
imp 4219 4229
= 3568 477
imp 4231 89
all 4232
imp 4233 89
+ 477 17
+ 4235 1
+ 477 5
= 4236 4237
imp 4238 89
all 4239
imp 4240 89
imp 113 4241
imp 4234 4242
all 4243
= 3580 117
imp 4245 89
all 4246
imp 4247 89
+ 734 17
+ 4249 1
= 4250 140
imp 4251 89
all 4252
imp 4253 89
imp 113 4254
imp 4248 4255
all 4256
all 4257
spec 149 17 905
spec 4258 17 4259
spec 4244 117 4260
spec 4230 1 4261
spec 97 17 905
mp 4215 4262 4263
= 571 5
imp 4265 89
all 4266
imp 4267 89
imp 197 4223
imp 4268 4269
spec 565 117 905
spec 4270 1 4271
+ 138 571
= 580 4273
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 4280 2595
imp 2595 4280
imp 4282 89
imp 4281 4283
+ 4235 737
= 736 4285
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4292 4268
imp 4268 4292
imp 4294 89
imp 4293 4295
imp 4296 89
+ 602 2497
= 3183 4298
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
= 737 5
imp 4306 89
all 4307
imp 4308 89
imp 4305 4309
imp 4309 4305
imp 4311 89
imp 4310 4312
imp 4313 89
all 4314
spec 617 117 905
spec 4315 17 4316
spec 4297 1 4317
mp 4281 905 905
intro 4319
intro 4320
mp 4284 4318 4321
intro 4322
dne 4323
= 1 140
refl 25
law 4326
subst 4325 25 5 905 4327
subst 3030 5 25 4328 905
mp 4280 4324 4329
mp 2595 4272 4330
mp 197 4331 905
mp 4002 4264 4332
mp 4179 4211 4333
= 140 1
imp 4335 4189
spec 115 25 905
spec 4336 5 4337
mp 110 4338 905
mp 4175 4334 4339
intro 4340
= 117 1
imp 4342 89
imp 2208 4343
spec 194 17 905
spec 4344 5 4345
mp 2070 4346 905
= 3418 1
= 3418 118
subst 361 1 0 905 1224
refl 1493
law 4351
subst 4349 0 1 4350 4352
subst 4348 25 5 905 4353
= 1 3418
subst 4355 1493 17 3409 4352
subst 4342 1493 5 4354 4356
mp 37 4347 4357
intro 4358
mp 197 4341 4359
mp 4171 905 4360
intro 4361
gen 4362
mp 112 4165 4363
intro 4364
dne 4365
intro 4366
intro 4367
gen 4368
gen 4369
gen 4370
mp 628 4142 4371
intro 4372
imp 2602 2595
spec 446 17 905
spec 4374 1 4375
+ 602 448
+ 3418 450
= 4377 4378
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
+ 570 568
+ 1493 571
= 4386 4387
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
= 649 2397
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4394 4401
+ 567 735
+ 570 737
= 4403 4404
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4411 2116
all 4412
+ 567 2495
+ 570 2497
= 4414 4415
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
= 2992 3191
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4422 4429
all 4430
all 4431
spec 592 17 905
spec 4432 1 4433
spec 4413 0 4434
spec 4402 5 4435
+ 132 117
+ 4437 568
= 4438 650
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
= 1 1493
refl 1491
law 4447
subst 4446 1491 5 1497 4448
refl 8
law 4450
spec 4042 8 4053
mp 610 4452 905
subst 4041 8 8 4451 4453
subst 4445 5 1491 4449 4454
mp 4385 4436 4455
mp 2261 4376 4456
intro 4457
mp 611 905 4458
= 4377 460
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
+ 4437 571
= 2273 4467
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4445 4474
spec 4051 8 4052
spec 4475 5 4476
+ 132 0
+ 4478 571
= 2273 4479
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 4401 4394
imp 2116 4411
all 4488
imp 4429 4422
all 4490
all 4491
spec 597 17 905
spec 4492 1 4493
spec 4489 0 4494
spec 4487 5 4495
spec 2603 1 2604
mp 421 4497 905
mp 2261 4496 4498
subst 4486 8 8 4451 4499
subst 4445 1491 5 1497 4500
mp 4466 4477 4501
intro 4502
mp 612 4459 4503
intro 4504
gen 4505
gen 4506
gen 4507
mp 618 4373 4508
intro 4509
= 449 2254
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
* 117 0
+ 17 4518
= 4519 433
imp 4520 89
all 4521
imp 4522 89
spec 4515 0 905
= 3469 1948
spec 4521 1 905
= 4519 1
= 153 1
+ 0 153
= 1 4529
= 4529 1
+ 0 1612
spec 3 1612 905
= 4529 2
* 1 117
= 315 4535
spec 66 17 905
spec 4536 1 4537
refl 1948
law 4539
subst 4534 70 1612 4538 4540
subst 4531 4532 1612 4533 4541
subst 4530 1948 1612 4542 4540
subst 4528 1612 1948 4543 4538
= 1 153
refl 70
law 4546
subst 4545 70 5 905 4547
subst 519 70 1948 4544 4548
= 4519 25
mul0 17
law 4551
refl 3469
law 4553
subst 4550 2683 0 4552 4554
subst 4527 1491 5 1497 4555
subst 4527 5 1948 4549 4556
mp 4525 4526 4557
intro 4558
mp 4523 4524 4559
intro 4560
mp 4517 905 4561
intro 4562
gen 4563
mp 443 905 4564
intro 4565
dne 4566
intro 4567
gen 4568
gen 4569
mp 601 4510 4570
intro 4571
+ 117 477
+ 4573 735
+ 4166 737
= 4574 4575
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
+ 132 734
+ 4583 2495
+ 4180 2497
= 4584 4585
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
* 734 17
+ 4573 4593
= 4594 4575
imp 4595 89
all 4596
imp 4597 89
spec 4590 5 905
spec 4596 1 905
= 4594 1
+ 17 580
+ 477 4593
+ 117 4603
= 4604 1
+ 17 581
+ 117 2108
= 4607 1
* 1 477
+ 4609 570
+ 4166 735
= 1 4611
= 4611 1
+ 570 4609
* 5 734
+ 4166 4615
= 4616 1
+ 4609 117
+ 17 4618
+ 4615 1
+ 117 4620
+ 4615 118
= 4621 4622
+ 132 8
+ 5 133
= 4624 4625
all 4626
spec 34 17 905
spec 4627 4609 4628
spec 4623 117 4629
+ 117 4609
+ 17 4631
+ 132 4615
+ 117 4633
= 4634 118
spec 3919 4609 3920
refl 4632
law 4637
subst 4635 4631 4618 4636 4638
+ 117 133
= 4167 4640
+ 4224 1
= 4642 4624
all 4643
spec 23 17 905
spec 4644 117 4645
spec 4641 4609 4646
subst 4617 4632 4619 4639 4647
subst 4617 4619 4610 4630 4648
= 4611 4167
* 1 734
= 737 4651
spec 66 477 905
spec 4652 1 4653
refl 572
law 4655
subst 4650 571 4609 4654 4656
subst 4613 4614 4610 4649 4657
subst 4612 572 4610 4658 4656
= 4607 118
= 2108 1
= 2108 133
refl 581
law 4663
subst 4662 571 4609 4654 4664
subst 4661 4631 4618 4636 4665
refl 4606
law 4667
subst 4660 581 4618 4666 4668
subst 4608 4619 4610 4630 4669
subst 4608 4610 572 4659 4670
= 4604 118
refl 4602
law 4673
subst 4672 580 581 905 4674
subst 4605 4606 572 4671 4675
* 5 477
+ 4677 567
= 1 4604
+ 4677 132
+ 17 4680
* 17 734
+ 4682 1
+ 117 4683
+ 4682 118
= 4684 4685
spec 4627 4677 4628
spec 4686 132 4687
= 4603 1
+ 132 4677
spec 3570 4677 3571
= 4603 3568
spec 4652 5 4653
refl 580
law 4694
subst 4692 568 4677 4693 4695
subst 4689 4690 4680 4691 4696
subst 4672 580 4680 4697 4674
subst 4605 4681 4678 4688 4698
subst 4679 4602 4678 4699 4674
+ 567 4677
+ 4573 4682
= 4702 1
+ 17 4690
+ 477 4682
+ 117 4705
= 4706 118
refl 4704
law 4708
subst 4707 4690 4680 4691 4709
+ 4573 1
+ 117 3568
= 4711 4712
spec 4644 132 4645
spec 4713 4677 4714
subst 4703 4704 4681 4710 4715
subst 4703 4681 4678 4688 4716
= 4594 4711
refl 569
law 4719
subst 4718 568 4677 4693 4720
subst 4601 4701 4678 4717 4721
subst 4601 4678 4602 4700 4722
subst 4601 4602 572 4676 4723
mp 573 4600 4724
intro 4725
mp 4598 4599 4726
intro 4727
mp 4592 905 4728
intro 4729
gen 4730
mp 584 905 4731
intro 4732
dne 4733
mp 4582 905 4734
intro 4735
gen 4736
mp 587 905 4737
intro 4738
dne 4739
intro 4740
gen 4741
gen 4742
gen 4743
gen 4744
mp 598 4572 4745
intro 4746
= 4603 738
imp 4748 89
all 4749
imp 4750 89
spec 3140 5 905
spec 4749 1 905
= 4602 4606
+ 1 4603
+ 1 2108
= 4755 4756
= 4603 2108
imp 4757 4758
+ 1 3527
= 4760 13
= 3527 5
imp 4761 4762
all 4763
spec 46 580 905
spec 4764 581 4765
spec 4759 17 4766
= 1 4607
subst 4768 4606 4610 4670 4668
subst 4613 4610 4606 4769 4658
subst 4601 572 4606 4770 905
= 1 4594
subst 4772 569 4678 4722 4720
subst 4605 4678 569 4773 4699
subst 4605 569 4606 4771 4774
mp 4754 4767 4775
mp 582 4753 4776
intro 4777
mp 4751 4752 4778
intro 4779
mp 3142 905 4780
intro 4781
gen 4782
mp 575 905 4783
intro 4784
dne 4785
mp 745 905 4786
intro 4787
gen 4788
mp 578 905 4789
intro 4790
dne 4791
intro 4792
gen 4793
gen 4794
gen 4795
gen 4796
mp 593 4747 4797
intro 4798
+ 153 1
= 4800 17
imp 4801 89
all 4802
imp 4803 89
= 118 153
imp 4805 89
all 4806
imp 4807 89
= 133 151
imp 4809 89
all 4810
imp 4811 89
= 152 5
imp 4813 89
all 4814
imp 4815 89
imp 4816 4002
imp 4812 4817
= 3568 17
imp 4819 89
all 4820
imp 4821 89
imp 113 4223
imp 4822 4823
all 4824
spec 130 17 905
spec 4825 70 4826
spec 4818 5 4827
= 133 448
imp 4829 89
all 4830
imp 4831 89
imp 225 4832
spec 561 17 905
spec 4833 1 4834
spec 2905 1 2906
spec 102 1 905
mp 102 4836 4837
subst 196 0 1 905 2675
mp 196 905 4839
intro 4840
mp 1897 4838 4841
mp 225 4835 4842
mp 4808 4828 4843
imp 4528 4816
spec 115 70 905
spec 4845 5 4846
mp 441 4847 905
mp 4804 4844 4848
intro 4849
= 153 315
subst 4851 1 0 905 4547
subst 4528 2683 0 4552 4852
subst 519 70 0 4853 4548
mp 271 905 4854
intro 4855
mp 197 4850 4856
mp 122 905 4857
intro 4858
gen 4859
mp 443 905 4860
intro 4861
dne 4862
intro 4863
intro 4864
gen 4865
gen 4866
mp 566 4799 4867
intro 4868
* 17 51
+ 4870 1
= 4871 69
imp 4872 89
all 4873
imp 4874 89
= 25 4870
imp 4876 89
all 4877
imp 4878 89
* 117 51
= 118 4880
imp 4881 89
all 4882
imp 4883 89
+ 4880 1
= 4885 5
imp 4886 89
all 4887
imp 4888 89
imp 4889 126
imp 4884 4890
* 5 51
spec 4159 4892 4160
spec 4891 59 4893
= 5 4892
imp 519 126
spec 115 5 905
spec 4896 4892 4897
= 1 4870
spec 53 5 905
refl 4892
law 4901
subst 4899 4892 5 4900 4902
mp 4895 4898 4903
mp 4879 4894 4904
= 25 17
imp 4906 89
all 4907
imp 4908 89
= 4885 153
imp 4910 89
all 4911
imp 4912 89
imp 225 4913
imp 4215 4914
= 152 448
imp 4916 89
all 4917
imp 4918 89
imp 113 4919
imp 4219 4920
all 4921
= 3568 117
imp 4923 89
all 4924
imp 4925 89
+ 991 1
= 4927 153
imp 4928 89
all 4929
imp 4930 89
imp 113 4931
imp 4926 4932
all 4933
all 4934
spec 162 5 905
spec 4935 5 4936
spec 4922 51 4937
spec 4915 1 4938
spec 97 5 905
mp 4909 4939 4940
mp 225 4941 905
mp 4875 4905 4942
intro 4943
gen 4944
gen 4945
mp 562 4869 4946
intro 4947
= 4800 132
imp 4949 89
imp 280 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 276 4955
imp 4956 89
imp 2326 4957
imp 4958 89
imp 4959 89
all 4960
imp 1190 89
imp 255 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 303 4967
imp 4968 89
imp 299 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
spec 311 17 905
spec 4974 5 4975
= 449 2286
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
spec 4981 1 905
+ 117 2683
= 3470 4985
spec 546 0 905
= 432 1
+ 153 17
= 4989 1
+ 132 4518
= 1 4991
= 4991 1
= 4991 133
refl 4985
law 4995
subst 4994 2683 0 4552 4996
subst 4993 3418 117 3420 4997
subst 4992 4985 117 4998 4996
= 152 477
imp 5000 89
imp 512 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 2350 5006
imp 5007 89
imp 2651 5008
imp 5009 89
imp 2345 1149
= 2351 477
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
imp 280 5016
imp 5017 89
imp 2350 5018
imp 5019 89
imp 5011 5020
imp 5021 89
imp 5022 4949
imp 5010 5023
imp 698 271
= 4927 734
imp 5026 89
imp 2481 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 704 5032
imp 5033 89
imp 5025 5034
imp 5035 89
imp 698 1177
= 722 734
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
imp 512 5042
imp 5043 89
imp 704 5044
imp 5045 89
imp 5037 5046
imp 5047 89
imp 5048 514
imp 5036 5049
all 5050
= 282 2173
imp 5052 89
imp 280 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 276 5058
imp 5059 89
imp 272 5060
imp 5061 89
= 1 734
imp 270 5063
= 316 2173
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
imp 255 5069
imp 5070 89
imp 276 5071
imp 5072 89
imp 5064 5073
imp 5074 89
= 256 734
imp 5075 5076
imp 5062 5077
all 5078
all 5079
spec 542 117 905
spec 5080 17 5081
spec 5051 1 5082
spec 5024 5 5083
mp 4959 5084 905
mp 770 5085 905
subst 4990 117 4985 4999 5086
+ 1612 5
= 1 4989
= 4989 42
refl 339
law 5091
subst 5090 70 1612 4538 5092
subst 5089 339 5088 5093 5092
+ 5 1612
spec 1485 1612 1486
= 432 25
refl 3470
law 5098
subst 5097 70 1612 4538 5099
subst 4988 5095 5088 5096 5100
subst 4988 5088 339 5094 5101
subst 4988 339 4985 5087 5102
mp 4986 4987 5103
intro 5104
mp 548 4984 5105
intro 5106
mp 4983 905 5107
intro 5108
gen 5109
mp 4961 4976 5110
intro 5111
dne 5112
intro 5113
gen 5114
gen 5115
gen 5116
mp 555 4948 5117
intro 5118
imp 2345 270
+ 503 1
= 5121 477
imp 5122 89
imp 512 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 2350 5128
imp 5129 89
imp 5120 5130
imp 5131 89
imp 5022 286
imp 5132 5133
imp 2350 5134
imp 5048 517
imp 5036 5136
imp 704 5137
all 5138
imp 5076 89
imp 255 5140
imp 5141 89
imp 5075 5142
imp 5062 5143
imp 276 5144
all 5145
all 5146
spec 536 117 905
spec 5147 17 5148
spec 5139 5 5149
spec 5135 1 5150
mp 276 5151 2957
mp 293 5152 905
mp 327 5153 905
mp 257 905 905
intro 5155
intro 5156
mp 259 5154 5157
intro 5158
dne 5159
mp 257 905 5160
intro 5161
+ 281 5
= 5163 1
spec 3 1 905
= 5163 13
= 281 1
= 281 1612
refl 69
law 5169
subst 5168 17 0 905 5170
subst 5167 681 0 3422 5171
refl 256
law 5173
subst 5166 69 0 5172 5174
subst 5164 2 1 5165 5175
subst 5164 1 117 2968 5176
mp 257 905 5177
intro 5178
mp 2710 5162 5179
intro 5180
dne 5181
intro 5182
intro 5183
gen 5184
gen 5185
gen 5186
gen 5187
mp 543 5119 5188
intro 5189
mp 290 905 905
intro 5191
intro 5192
mp 292 905 5193
intro 5194
dne 5195
mp 276 5196 905
= 5163 132
imp 5198 89
imp 2074 5199
imp 5200 89
* 477 132
+ 5202 1
= 5203 734
imp 5204 89
imp 2481 5205
imp 5206 89
= 5 17
imp 5208 89
imp 4342 5209
+ 503 5
= 5211 477
imp 5212 89
imp 708 5213
imp 5214 89
+ 5202 17
= 5216 734
imp 5217 89
imp 3004 5218
imp 5219 89
imp 2748 2800
imp 5220 5221
= 476 2173
imp 5223 89
all 5224
imp 5225 89
* 734 477
+ 5227 117
= 5228 2173
imp 5229 89
imp 5226 5230
imp 5231 89
= 477 5
imp 5233 4343
imp 5234 89
imp 2771 5235
imp 5232 5236
all 5237
* 2173 734
+ 5239 17
= 5240 2494
imp 5241 89
imp 2782 5242
imp 5243 89
= 734 5
imp 5245 520
imp 5246 89
imp 2797 5247
imp 5244 5248
all 5249
all 5250
spec 2829 117 2846
spec 5251 5 5252
spec 5238 1 5253
spec 5222 17 5254
mp 5215 5255 905
mp 2722 5256 905
mp 5208 905 905
intro 5258
intro 5259
mp 5210 5257 5260
intro 5261
dne 5262
subst 5207 5 17 5263 905
intro 5264
mp 2722 5265 2862
mp 508 905 5266
intro 5267
gen 5268
mp 2715 905 5269
intro 5270
dne 5271
intro 5272
mp 2716 5273 2876
intro 5274
mp 2074 5275 2884
intro 5276
mp 2350 2897 905
mp 2719 5277 5278
intro 5279
mp 283 905 905
intro 5281
intro 5282
mp 285 905 5283
intro 5284
dne 5285
mp 283 5280 5286
intro 5287
mp 280 905 905
intro 5289
intro 5290
mp 285 905 5291
intro 5292
dne 5293
mp 280 5288 5294
intro 5295
mp 286 5296 905
mp 5201 905 5297
intro 5298
gen 5299
mp 288 5197 5300
intro 5301
dne 5302
intro 5303
intro 5304
intro 5305
gen 5306
gen 5307
gen 5308
gen 5309
mp 537 5190 5310
intro 5311
= 477 198
imp 5313 89
all 5314
spec 226 132 905
spec 2210 132 2215
mp 2200 5317 2225
intro 2860
intro 5319
mp 507 905 5320
intro 5321
dne 5322
mp 502 5318 5323
mp 704 5316 5324
= 132 17
imp 518 89
imp 5326 5327
imp 5328 89
= 476 6
imp 5330 89
all 5331
imp 5332 89
* 198 132
+ 5334 117
= 5335 734
imp 5336 89
imp 5333 5337
imp 5338 89
* 198 17
+ 5340 5
= 5341 734
imp 5342 89
imp 178 5343
imp 5344 89
= 118 477
imp 5346 89
all 5347
imp 5348 89
= 3580 5
imp 5350 89
all 5351
imp 5352 89
= 8 734
imp 5354 89
all 5355
imp 5356 89
imp 5357 2772
imp 5353 5358
spec 219 132 905
spec 5359 17 5360
= 498 173
imp 5362 89
all 5363
imp 5364 89
* 6 117
+ 5366 17
= 5367 2173
+ 58 132
= 5369 2173
= 8 132
imp 5371 89
all 5372
imp 5373 89
imp 5370 5374
imp 5368 5375
imp 5365 5376
= 476 233
imp 5378 89
all 5379
imp 5380 89
* 173 5
+ 5382 117
= 5383 2494
* 173 1
+ 5385 477
= 5386 2494
imp 5387 209
imp 5384 5388
imp 5381 5389
all 5390
= 2734 475
imp 5392 89
all 5393
imp 5394 89
* 233 5
+ 5396 132
= 5397 2805
+ 238 17
= 5399 2805
imp 5400 209
imp 5398 5401
imp 5395 5402
all 5403
all 5404
= 484 2830
= 487 2830
imp 5407 209
imp 5406 5408
imp 482 5409
all 5410
all 5411
all 5412
v n11
= 484 5414
= 487 5414
imp 5416 209
imp 5415 5417
imp 482 5418
all 5419
all 5420
all 5421
all 5422
spec 496 734 905
spec 5423 1 5424
spec 5413 5 5425
spec 5405 117 5426
spec 5391 17 5427
spec 5377 132 5428
mp 178 5429 905
mp 5342 5430 905
mp 5336 5431 905
mp 4926 5361 5432
= 2734 173
imp 5434 89
all 5435
imp 5436 89
* 6 477
+ 5438 132
= 5439 2173
+ 58 17
= 5441 2173
imp 5442 5357
imp 5440 5443
imp 5437 5444
= 2756 233
imp 5446 89
all 5447
imp 5448 89
+ 5382 477
= 5450 2494
+ 5385 117
= 5452 2494
imp 5453 209
imp 5451 5454
imp 5449 5455
all 5456
s 2173
+ 5458 1
= 5459 475
imp 5460 89
all 5461
imp 5462 89
+ 5396 734
= 5464 2805
imp 5465 5401
imp 5463 5466
all 5467
all 5468
spec 5413 117 5425
spec 5469 5 5470
spec 5457 132 5471
spec 5445 17 5472
mp 5333 5473 905
mp 5336 5474 905
mp 5342 5475 905
mp 5349 5433 5476
mp 5326 905 5477
+ 5334 5
= 5335 5479
= 3918 42
imp 5481 5326
= 3569 13
imp 5483 5233
all 5484
spec 46 117 905
spec 5485 5 5486
spec 5482 5334 5487
= 5439 1
= 2173 1
= 5367 5441
refl 132
law 5492
subst 1177 132 17 5477 5493
refl 5341
law 5495
subst 5491 17 132 5494 5496
= 1 5367
subst 5498 5341 734 905 5496
subst 5490 5341 5479 5497 5499
subst 5489 734 5479 5500 905
mp 5480 5488 5501
mp 518 5478 5502
intro 5503
intro 5504
mp 5342 905 905
intro 5506
intro 5507
mp 5344 905 5508
intro 5509
dne 5510
mp 5342 5505 5511
intro 5512
mp 178 905 905
intro 5514
intro 5515
mp 5344 905 5516
intro 5517
dne 5518
mp 178 5513 5519
intro 5520
+ 4535 17
= 5522 2173
imp 5523 89
imp 1670 5524
imp 5525 89
subst 5526 477 198 905 905
mp 5345 5521 5527
intro 5528
mp 5336 905 905
intro 5530
intro 5531
mp 5338 905 5532
intro 5533
dne 5534
mp 5336 5529 5535
intro 5536
mp 5333 905 905
intro 5538
intro 5539
mp 5338 905 5540
intro 5541
dne 5542
mp 5333 5537 5543
intro 5544
= 2734 5
imp 5546 89
all 5547
imp 5548 89
+ 4609 132
= 5550 2173
imp 5551 89
imp 5549 5552
imp 5553 89
subst 5554 477 198 905 905
mp 5339 5545 5555
mp 5329 905 5556
intro 5557
gen 5558
mp 5315 5325 5559
intro 5560
dne 5561
intro 5562
intro 5563
gen 5564
gen 5565
gen 5566
gen 5567
gen 5568
gen 5569
mp 530 5312 5570
intro 5571
* 478 17
+ 5573 132
s 5574
+ 5575 1
= 5576 5574
imp 5577 89
all 5578
imp 5579 89
spec 186 484 905
* 478 5
+ 5582 117
+ 5583 1
= 5584 5574
imp 5585 89
all 5586
imp 5587 89
= 5576 5583
imp 5589 89
all 5590
imp 5591 89
* 2755 117
+ 5593 477
s 5594
+ 5595 1
* 2755 17
+ 5597 132
= 5596 5598
imp 5599 89
all 5600
imp 5601 89
+ 5598 1
= 5603 5
imp 5604 89
all 5605
imp 5606 89
= 5596 5
imp 5608 89
all 5609
imp 5610 89
imp 5607 5611
imp 5602 5612
* 5458 132
+ 5614 734
s 5615
+ 5616 1
= 5617 17
imp 5618 89
all 5619
imp 5620 89
= 5617 5
imp 5622 89
all 5623
imp 5624 89
imp 113 5625
imp 5621 5626
all 5627
s 484
spec 130 5629 905
spec 5628 487 5630
spec 5613 484 5631
+ 5573 478
+ 5633 1
= 5634 5583
imp 5635 89
all 5636
imp 5637 89
= 5576 5633
imp 5639 89
all 5640
imp 5641 89
+ 5593 2755
= 5596 5643
imp 5644 89
all 5645
imp 5646 89
+ 5643 1
= 5648 5
imp 5649 89
all 5650
imp 5651 89
imp 5652 5611
imp 5647 5653
+ 483 475
spec 5628 5655 5630
spec 5654 487 5656
+ 5573 475
+ 5658 1
= 5659 5633
imp 5660 89
all 5661
imp 5662 89
= 5576 5658
imp 5664 89
all 5665
imp 5666 89
+ 5593 478
= 5596 5668
imp 5669 89
all 5670
imp 5671 89
+ 5668 1
= 5673 5
imp 5674 89
all 5675
imp 5676 89
imp 5677 5611
imp 5672 5678
+ 483 233
spec 5628 5680 5630
spec 5679 5655 5681
= 5629 5680
= 5575 1
imp 5684 5611
spec 115 5629 905
spec 5685 5680 5686
= 1 5658
addS 483 117
law 5689
refl 5680
law 5691
subst 5688 5680 5629 5690 5692
mp 5683 5687 5693
mp 5667 5682 5694
+ 5573 1
= 5696 5573
imp 5697 89
all 5698
imp 5699 89
+ 5593 1
= 5701 5593
imp 5702 89
all 5703
imp 5704 89
+ 5593 5
= 5673 5706
imp 5707 89
all 5708
imp 5709 89
imp 5549 5710
imp 5705 5711
+ 5614 1
= 5713 5614
imp 5714 89
all 5715
imp 5716 89
+ 5614 17
+ 5718 1
+ 5614 5
= 5719 5720
imp 5721 89
all 5722
imp 5723 89
imp 113 5724
imp 5717 5725
all 5726
s 2494
* 5728 477
+ 5729 1
= 5730 117
imp 5731 89
all 5732
imp 5733 89
+ 5729 17
+ 5735 1
= 5736 140
imp 5737 89
all 5738
imp 5739 89
imp 113 5740
imp 5734 5741
all 5742
all 5743
spec 149 483 905
spec 5744 483 5745
spec 5727 233 5746
spec 5712 475 5747
spec 97 483 905
mp 5700 5748 5749
mp 482 5750 905
mp 5663 5695 5751
mp 5642 5657 5752
+ 5582 1
= 5754 5583
imp 5755 89
all 5756
imp 5757 89
= 5634 5582
imp 5759 89
all 5760
imp 5761 89
= 5648 5597
imp 5763 89
all 5764
imp 5765 89
+ 5597 1
= 5767 5
imp 5768 89
all 5769
imp 5770 89
imp 5771 5652
imp 5766 5772
+ 5614 5458
+ 5774 1
= 5775 17
imp 5776 89
all 5777
imp 5778 89
= 5775 5
imp 5780 89
all 5781
imp 5782 89
imp 113 5783
imp 5779 5784
all 5785
spec 130 5655 905
spec 5786 486 5787
spec 5773 487 5788
* 478 173
+ 5790 1
= 5791 5582
imp 5792 89
all 5793
imp 5794 89
= 5634 5790
imp 5796 89
all 5797
imp 5798 89
* 2755 233
= 5648 5800
imp 5801 89
all 5802
imp 5803 89
+ 5800 1
= 5805 5
imp 5806 89
all 5807
imp 5808 89
imp 5809 5652
imp 5804 5810
* 475 6
spec 5786 5812 5787
spec 5811 486 5813
= 5655 5812
= 5633 1
imp 5816 5652
spec 115 5655 905
spec 5817 5812 5818
= 1 5790
mulS 475 5
law 5821
refl 5812
law 5823
subst 5820 5812 5655 5822 5824
mp 5815 5819 5825
mp 5799 5814 5826
= 2734 478
imp 5828 89
all 5829
imp 5830 89
= 2756 2755
imp 5832 89
all 5833
imp 5834 89
* 2755 5
= 5805 5836
imp 5837 89
all 5838
imp 5839 89
imp 1670 5840
imp 5835 5841
= 5459 5458
imp 5843 89
all 5844
imp 5845 89
* 5458 17
+ 5847 1
* 5458 5
= 5848 5849
imp 5850 89
all 5851
imp 5852 89
imp 113 5853
imp 5846 5854
all 5855
+ 5728 1
= 5857 117
imp 5858 89
all 5859
imp 5860 89
* 5728 17
+ 5862 1
= 5863 153
imp 5864 89
all 5865
imp 5866 89
imp 113 5867
imp 5861 5868
all 5869
all 5870
spec 162 475 905
spec 5871 475 5872
spec 5856 6 5873
spec 5842 1 5874
spec 97 475 905
mp 5831 5875 5876
mp 191 5877 905
mp 5795 5827 5878
mp 5762 5789 5879
= 487 487
spec 5756 17 905
refl 487
law 5883
mp 5881 5882 5884
intro 5885
mp 5758 5880 5886
mp 5638 5753 5887
mp 5592 5632 5888
= 487 484
= 5583 1
imp 5891 5607
spec 115 487 905
spec 5892 484 5893
= 1 5574
refl 484
law 5896
subst 5895 484 477 905 5897
subst 5891 477 484 5898 905
mp 5890 5894 5899
mp 5588 5889 5900
mp 5580 5581 5901
intro 5902
mp 191 5903 1704
intro 5904
dne 5905
intro 5906
intro 5907
intro 5908
gen 5909
gen 5910
gen 5911
gen 5912
gen 5913
gen 5914
mp 497 5572 5915
intro 5916
imp 361 89
spec 215 1 905
spec 214 5 5919
imp 4126 3971
spec 211 5 905
spec 5921 1 5922
mp 205 5923 905
mp 209 5920 5924
spec 4896 1 4897
subst 361 1 5 905 1224
mp 109 5926 5927
mp 113 905 5928
intro 5929
mp 5918 5925 5930
intro 5931
gen 5932
gen 5933
mp 474 5917 5934
intro 5935
= 649 4034
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
= 2108 3031
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
spec 5948 1 905
= 451 449
spec 5938 5 905
+ 132 991
= 1 5954
refl 449
law 5956
subst 5955 449 451 905 5957
mp 5952 5953 5958
intro 5959
mp 5940 5951 5960
intro 5961
mp 5950 905 5962
intro 5963
gen 5964
mp 454 905 5965
intro 5966
dne 5967
mp 5943 905 5968
intro 5969
gen 5970
mp 457 905 5971
intro 5972
dne 5973
intro 5974
gen 5975
gen 5976
gen 5977
mp 471 5936 5978
intro 5979
= 450 117
imp 5981 89
all 5982
imp 5983 89
+ 117 151
= 450 5985
imp 5986 89
all 5987
imp 5988 89
= 450 151
imp 5990 89
all 5991
imp 5992 89
= 571 4224
imp 5994 89
all 5995
imp 5996 89
= 571 132
imp 5998 89
all 5999
imp 6000 89
imp 5997 6001
imp 4268 6002
= 737 18
imp 6004 89
all 6005
imp 6006 89
= 737 17
imp 6008 89
all 6009
imp 6010 89
imp 6007 6011
imp 4309 6012
all 6013
spec 430 117 905
spec 6014 17 6015
spec 6003 153 6016
= 153 153
spec 5991 5 905
refl 153
law 6020
mp 6018 6019 6021
intro 6022
mp 5993 6017 6023
= 315 432
spec 5987 1 905
= 448 1
= 1 5985
refl 432
law 6029
subst 6028 432 433 905 6030
+ 0 448
= 1 6032
= 6032 1
+ 0 4535
spec 3 4535 905
= 6032 2
* 1 132
= 450 6038
spec 66 117 905
spec 6039 1 6040
refl 433
law 6042
subst 6037 315 4535 6041 6043
subst 6034 6035 4535 6036 6044
subst 6033 433 4535 6045 6043
subst 6027 4535 433 6046 6041
subst 6027 433 432 6031 6047
mp 6025 6026 6048
intro 6049
mp 5989 6024 6050
mp 5984 905 6051
intro 6052
gen 6053
mp 436 905 6054
intro 6055
dne 6056
mp 413 905 6057
intro 6058
gen 6059
mp 439 905 6060
intro 6061
dne 6062
intro 6063
gen 6064
gen 6065
mp 447 5980 6066
intro 6067
= 315 4063
imp 6069 89
all 6070
imp 6071 89
= 450 18
imp 6073 89
all 6074
imp 6075 89
imp 6076 2595
imp 980 6077
= 571 17
imp 6079 89
all 6080
imp 6081 89
= 571 18
imp 6083 89
all 6084
imp 6085 89
imp 6086 4268
imp 6082 6087
all 6088
spec 425 17 905
spec 6089 1 6090
spec 6078 5 6091
mp 421 6092 905
spec 1485 1 1486
subst 2595 8 13 6094 905
mp 6072 6093 6095
intro 6096
intro 6097
gen 6098
gen 6099
gen 6100
mp 431 6068 6101
intro 6102
= 450 602
imp 6104 89
all 6105
+ 4437 1
= 6107 132
imp 6108 89
all 6109
imp 6110 89
refl 17
law 6112
subst 313 17 0 905 6113
spec 92 132 905
subst 4309 0 17 6114 6115
intro 6116
= 118 0
imp 6118 89
all 6119
imp 6120 89
spec 408 17 905
+ 0 132
= 4167 6123
imp 6124 89
all 6125
imp 6126 89
+ 0 5
= 4642 6128
imp 6129 89
all 6130
imp 6131 89
= 133 0
imp 6133 89
all 6134
imp 6135 89
imp 6132 6136
+ 4237 1
= 6138 18
imp 6139 89
all 6140
imp 6141 89
imp 6142 4822
all 6143
spec 171 17 905
spec 6144 0 6145
spec 6137 117 6146
= 6107 6123
imp 6148 89
all 6149
imp 6150 89
= 4167 4437
imp 6152 89
all 6153
imp 6154 89
+ 477 132
= 4181 6156
imp 6157 89
all 6158
imp 6159 89
+ 6156 1
= 6161 5
imp 6162 89
all 6163
imp 6164 89
imp 6165 4193
imp 6160 6166
+ 0 117
spec 4208 602 4209
spec 6167 6168 6169
= 570 602
= 4166 1
imp 6172 4193
spec 115 570 905
spec 6173 602 6174
= 1 4437
spec 3919 17 3920
refl 602
law 6178
subst 6176 602 570 6177 6179
mp 6171 6175 6180
mp 6155 6170 6181
= 133 6123
imp 6183 89
all 6184
imp 6185 89
= 6161 477
imp 6187 89
all 6188
imp 6189 89
imp 4223 6165
imp 6190 6191
+ 734 477
+ 6193 1
= 6194 17
imp 6195 89
all 6196
imp 6197 89
= 6194 5
imp 6199 89
all 6200
imp 6201 89
imp 113 6202
imp 6198 6203
all 6204
spec 130 602 905
spec 6205 117 6206
spec 6192 6168 6207
mp 6111 6208 905
= 117 6168
imp 2749 4223
spec 115 117 905
spec 6211 6168 6212
= 1 6123
spec 3 117 905
refl 6168
law 6216
subst 6214 6168 117 6215 6217
mp 6210 6213 6218
mp 6186 6209 6219
mp 6151 6182 6220
mp 6127 6147 6221
mp 6121 6122 6222
mp 270 6117 6223
intro 6224
= 2744 132
imp 6226 89
all 6227
imp 6228 89
= 6107 568
imp 6230 89
all 6231
imp 6232 89
= 6161 4593
imp 6234 89
all 6235
imp 6236 89
+ 4593 1
= 6238 5
imp 6239 89
all 6240
imp 6241 89
imp 6242 6165
imp 6237 6243
spec 6205 450 6206
spec 6244 117 6245
= 602 450
= 4437 1
imp 6248 6165
spec 115 602 905
spec 6249 450 6250
= 1 568
refl 450
law 6253
subst 6252 450 602 905 6254
mp 6247 6251 6255
mp 6233 6246 6256
= 4927 132
imp 6258 89
all 6259
imp 6260 89
= 2744 991
imp 6262 89
all 6263
imp 6264 89
= 6238 2761
imp 6266 89
all 6267
imp 6268 89
+ 2761 1
= 6270 5
imp 6271 89
all 6272
imp 6273 89
imp 6274 6242
imp 6269 6275
+ 3526 1
= 6277 17
imp 6278 89
all 6279
imp 6280 89
= 6277 5
imp 6282 89
all 6283
imp 6284 89
imp 113 6285
imp 6281 6286
all 6287
spec 130 450 905
spec 6288 448 6289
spec 6276 117 6290
= 3580 734
imp 6292 89
all 6293
imp 6294 89
= 6238 735
imp 6296 89
all 6297
imp 6298 89
imp 113 6299
imp 6295 6300
= 3828 2173
imp 6302 89
all 6303
imp 6304 89
+ 3534 1
= 6306 2495
imp 6307 89
all 6308
imp 6309 89
imp 113 6310
imp 6305 6311
all 6312
= 3883 117
imp 6314 89
all 6315
imp 6316 89
+ 3531 1
= 6318 153
imp 6319 89
all 6320
imp 6321 89
imp 113 6322
imp 6317 6323
all 6324
all 6325
spec 162 132 905
spec 6326 132 6327
spec 6313 1 6328
spec 6301 5 6329
spec 97 132 905
mp 4234 6330 6331
mp 209 6332 5924
mp 6265 6291 6333
= 448 117
= 991 1
imp 6336 6274
spec 115 448 905
spec 6337 117 6338
mp 6335 6339 905
mp 6261 6334 6340
mp 6229 6257 6341
mp 6111 6225 6342
mp 984 905 6343
intro 6344
= 737 132
imp 6346 89
all 6347
imp 6348 89
spec 6347 1 905
= 4034 4437
+ 1 735
= 6352 3918
= 735 132
imp 6353 6354
+ 1 3534
= 6356 13
= 3534 5
imp 6357 6358
all 6359
spec 46 571 905
spec 6360 117 6361
spec 6355 132 6362
= 736 1
+ 991 571
+ 2761 735
= 6366 1
* 477 25
* 734 140
= 6369 1
= 6369 737
refl 6368
law 6372
subst 6371 25 5 905 6373
subst 6370 568 4437 905 6374
= 1 6369
* 734 118
+ 2761 737
= 6377 6378
* 2173 8
+ 2495 2497
= 6380 6381
all 6382
spec 74 477 905
spec 6383 17 6384
spec 6379 1 6385
subst 6376 6368 6365 6386 6373
subst 6367 6368 4437 6375 6387
= 736 6352
= 1 2761
refl 991
law 6391
subst 6390 991 132 905 6392
refl 4034
law 6394
subst 6389 132 991 6393 6395
subst 6364 6365 4437 6388 6396
mp 6351 6363 6397
mp 981 6350 6398
intro 6399
mp 6349 905 6400
intro 6401
gen 6402
mp 112 905 6403
intro 6404
dne 6405
mp 984 905 6406
intro 6407
mp 205 6345 6408
intro 6409
dne 6410
mp 984 905 6411
intro 6412
gen 6413
mp 6106 905 6414
intro 6415
dne 6416
mp 980 905 6417
intro 6418
gen 6419
mp 412 905 6420
intro 6421
dne 6422
intro 6423
intro 6424
gen 6425
gen 6426
gen 6427
mp 426 6103 6428
intro 6429
spec 219 1 905
spec 218 0 6431
mp 407 6432 905
mp 102 6433 4837
intro 6434
gen 6435
mp 409 6430 6436
intro 6437
spec 939 1 905
subst 333 5 389 905 1248
= 1593 1
= 1596 1
+ 1 55
= 1599 8
spec 56 1 905
refl 6443
law 6446
subst 6444 55 1 6445 6447
+ 1 1429
= 1596 6449
refl 1469
law 6451
subst 6450 55 1 6445 6452
subst 6442 6443 389 6448 6453
spec 1470 1 1476
subst 6441 1469 389 6454 6455
= 849 64
subst 6457 359 1382 1528 1787
subst 1707 1468 389 6456 6458
subst 1707 389 5 6440 6459
mp 394 6439 6460
intro 6461
mp 941 905 6462
intro 6463
gen 6464
mp 392 905 6465
intro 6466
dne 6467
intro 6468
mp 398 905 6469
spec 921 1 905
subst 1785 371 5 905 1787
subst 519 371 389 6459 6472
mp 390 6471 6473
intro 6474
mp 923 905 6475
intro 6476
gen 6477
mp 396 905 6478
intro 6479
dne 6480
intro 6481
mp 399 6470 6482
intro 6483
gen 6484
mp 403 6438 6485
intro 6486
= 8 51
imp 6488 89
all 6489
imp 6490 89
spec 218 51 6431
spec 357 1 905
spec 356 51 6493
mp 380 905 905
intro 6495
intro 6496
mp 382 905 6497
intro 6498
dne 6499
spec 231 51 905
mp 366 6500 6501
mp 370 905 905
intro 6503
intro 6504
mp 378 6502 6505
intro 6506
dne 6507
mp 370 6494 6508
mp 6491 6492 6509
mp 225 6510 4842
intro 6511
intro 6512
gen 6513
gen 6514
mp 388 6487 6515
intro 6516
+ 1488 1
= 6518 1484
imp 6519 89
all 6520
imp 6521 89
= 4642 18
imp 6523 89
all 6524
imp 6525 89
imp 6526 4156
all 6527
spec 171 5 905
spec 6528 1 6529
spec 169 51 6530
= 174 1484
imp 6532 89
all 6533
imp 6534 89
= 6518 173
imp 6536 89
all 6537
imp 6538 89
+ 117 51
+ 6540 1
= 6541 233
imp 6542 89
all 6543
imp 6544 89
= 6541 5
imp 6546 89
all 6547
imp 6548 89
imp 1670 6549
imp 6545 6550
+ 132 51
+ 6552 1
= 6553 17
imp 6554 89
all 6555
imp 6556 89
= 6553 5
imp 6558 89
all 6559
imp 6560 89
imp 113 6561
imp 6557 6562
all 6563
spec 130 1484 905
spec 6564 6 6565
spec 6551 1590 6566
= 1484 6
imp 1490 6549
spec 115 1484 905
spec 6569 6 6570
= 1 173
refl 6
law 6573
subst 6572 6 1383 1507 6574
subst 1490 1383 6 6575 1487
mp 6568 6571 6576
mp 6539 6567 6577
= 7 1484
imp 6579 89
all 6580
imp 6581 89
imp 191 1670
imp 5365 6583
spec 4011 198 4012
spec 6584 1590 6585
mp 178 6586 905
= 198 1590
= 6 1
imp 6589 191
spec 115 198 905
spec 6590 1590 6591
= 1 1484
spec 15 1 905
spec 14 51 6594
refl 1590
law 6596
subst 6593 1590 221 6595 6597
= 1484 1
s 2689
= 1492 198
add0 1
law 6602
refl 6600
law 6604
subst 6601 2689 1 6603 6605
addS 1 0
law 6607
subst 6599 6600 198 6606 6608
subst 6593 1590 198 6609 6597
subst 6589 1590 221 6595 6610
subst 6589 221 1590 6598 6611
mp 6588 6592 6612
mp 6582 6587 6613
mp 6535 6578 6614
mp 6522 6531 6615
intro 6616
gen 6617
gen 6618
mp 358 6517 6619
intro 6620
= 256 132
imp 6622 89
imp 255 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 225 6631
spec 268 5 905
spec 6632 1 6633
mp 225 6634 4842
imp 327 89
all 6636
imp 6637 89
imp 5022 89
all 6639
imp 6640 89
spec 6639 1 905
imp 286 5022
imp 517 5048
all 6644
imp 5142 5075
all 6646
all 6647
spec 331 117 905
spec 6648 17 6649
spec 6645 5 6650
spec 6643 1 6651
mp 260 6652 905
mp 327 6642 6653
intro 6654
mp 6641 905 6655
intro 6656
gen 6657
mp 262 905 6658
intro 6659
dne 6660
mp 6638 905 6661
intro 6662
gen 6663
mp 265 6635 6664
intro 6665
dne 6666
mp 353 905 6667
intro 6668
= 5 5
imp 196 6670
+ 59 17
= 6672 17
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
imp 191 6677
imp 6678 89
imp 225 6679
imp 6680 89
imp 6671 6681
imp 6682 89
spec 351 5 905
intro 1248
mp 6671 905 6685
spec 1898 1 1899
mp 225 6687 905
mp 1896 6688 4350
intro 6689
dne 6690
intro 6691
mp 6680 6686 6692
intro 6693
mp 6683 6684 6694
intro 6695
mp 353 905 6696
intro 6697
mp 197 6669 6698
intro 6699
dne 6700
gen 6701
gen 6702
mp 355 6621 6703
intro 6704
spec 1898 17 1899
= 221 173
imp 6707 89
all 6708
imp 6709 89
imp 191 225
imp 6710 6711
spec 2213 198 2214
spec 6712 17 6713
spec 2221 1 2222
mp 102 6715 4837
mp 231 6714 6716
mp 255 905 905
intro 6718
intro 6719
mp 259 905 6720
intro 6721
dne 6722
mp 255 6717 6723
mp 276 6706 6724
mp 2950 6725 6114
intro 6726
dne 6727
intro 6728
mp 314 905 6729
mp 255 905 6723
spec 318 5 905
mp 259 905 5157
intro 6733
dne 6734
mp 257 6732 6735
intro 6736
mp 320 6731 6737
intro 6738
intro 6739
mp 324 6730 6740
intro 6741
intro 6742
gen 6743
gen 6744
gen 6745
gen 6746
mp 332 6705 6747
intro 6748
imp 4961 89
imp 517 89
all 6751
imp 6752 89
imp 2350 6753
imp 6754 89
imp 2346 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
spec 6758 5 905
imp 286 5132
imp 517 5036
all 6763
imp 5142 5062
all 6765
all 6766
spec 297 117 905
spec 6767 17 6768
spec 6764 5 6769
spec 6762 1 6770
mp 260 6771 905
mp 293 6761 6772
intro 6773
mp 6760 905 6774
intro 6775
gen 6776
mp 262 905 6777
intro 6778
dne 6779
mp 6750 905 6780
intro 6781
gen 6782
mp 265 6635 6783
intro 6784
dne 6785
mp 310 905 6786
intro 6787
imp 196 2624
+ 2679 1
= 6790 17
imp 6791 89
imp 338 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
imp 225 6797
imp 6798 89
imp 6789 6799
imp 6800 89
spec 308 0 905
mp 6789 905 2676
mp 6798 6803 6692
intro 6804
mp 6801 6802 6805
intro 6806
mp 310 905 6807
intro 6808
mp 197 6788 6809
intro 6810
dne 6811
gen 6812
gen 6813
mp 312 6749 6814
intro 6815
mp 272 905 6729
spec 287 1 905
mp 260 6818 905
intro 6819
intro 6820
mp 290 6817 6821
intro 6822
intro 6823
gen 6824
gen 6825
gen 6826
gen 6827
mp 298 6816 6828
intro 6829
spec 226 1 905
mp 225 6831 905
imp 4955 89
all 6833
imp 6834 89
imp 4967 89
all 6836
imp 6837 89
subst 333 5 198 905 1248
= 7 173
imp 6840 89
all 6841
imp 6842 89
+ 5385 5
= 6844 132
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
imp 6843 6849
imp 6850 89
imp 6851 89
all 6852
spec 250 1 905
spec 249 17 6854
= 7 475
imp 6856 89
all 6857
imp 6858 89
+ 5396 1
= 6860 477
imp 6861 89
imp 6859 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
= 7 478
imp 6871 89
all 6872
imp 6873 89
+ 483 1
= 6875 734
imp 6876 89
imp 6874 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
spec 6883 1 905
= 174 233
imp 6887 89
all 6888
imp 6889 89
imp 6890 6846
imp 6891 89
spec 6865 5 905
mp 6890 905 905
mp 6845 6894 905
intro 6895
mp 6892 6893 6896
intro 6897
mp 6867 6886 6898
intro 6899
mp 6885 905 6900
intro 6901
gen 6902
mp 6847 905 6903
intro 6904
dne 6905
intro 6906
mp 6848 905 905
intro 6908
intro 6909
mp 6850 905 6910
intro 6911
dne 6912
mp 6848 6907 6913
intro 6914
mp 6843 905 905
intro 6916
intro 6917
mp 6850 905 6918
intro 6919
dne 6920
mp 6843 6915 6921
intro 6922
mp 6851 6923 905
mp 6870 905 6924
intro 6925
gen 6926
mp 6853 6855 6927
intro 6928
dne 6929
subst 6838 198 5 6839 6930
mp 6835 905 6931
intro 6932
gen 6933
mp 201 6832 6934
intro 6935
dne 6936
intro 6937
gen 6938
gen 6939
mp 269 6830 6940
intro 6941
= 239 173
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
imp 237 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 249 6952
all 6953
= 6844 0
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
imp 6843 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
ind 249
+ 58 0
= 6966 0
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
imp 231 6971
imp 6972 89
spec 6962 0 905
spec 231 1 905
mp 231 905 6975
* 198 0
+ 6977 0
= 6978 0
spec 6968 0 905
* 6 0
+ 6981 0
= 6982 1
mul0 198
law 6984
add0 6977
law 6986
subst 6983 6977 0 6985 6987
mp 6979 6980 6988
intro 6989
mp 6970 6976 6990
intro 6991
mp 6973 6974 6992
intro 6993
mp 6964 6965 6994
+ 486 5
= 6996 233
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
imp 6859 7001
imp 7002 89
imp 7003 89
all 7004
imp 7005 89
mp 243 905 905
intro 7007
intro 7008
mp 245 905 7009
intro 7010
dne 7011
* 478 1
+ 7013 5
= 7014 475
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
imp 6874 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
= 6 233
imp 7025 89
s 173
+ 7027 1
= 7028 475
imp 7029 89
all 7030
imp 7031 89
+ 486 173
= 7033 233
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
imp 7032 7038
imp 7039 89
spec 7022 6 905
= 174 475
imp 7042 89
all 7043
imp 7044 89
imp 1483 89
s 233
+ 7047 1
= 7048 5
imp 7049 89
all 7050
imp 7051 89
imp 7046 7052
imp 1670 7053
spec 215 6 905
spec 7054 233 7055
mp 7045 7056 905
mp 7026 7057 905
mp 7032 905 7058
+ 238 6
= 7060 173
spec 7035 1 905
+ 483 173
= 7063 1
s 239
+ 483 17
s 7066
= 7067 198
refl 7065
law 7069
subst 7068 239 17 905 7070
addS 238 5
law 7072
subst 7064 7065 173 7071 7073
mp 7061 7062 7074
intro 7075
mp 7037 7059 7076
intro 7077
mp 7040 7041 7078
intro 7079
mp 7024 905 7080
intro 7081
+ 486 0
= 7083 233
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
imp 2204 7088
imp 7089 89
spec 7022 0 905
spec 231 117 905
mp 2204 905 7092
* 233 198
+ 7094 0
= 7095 173
spec 7085 198 905
+ 5812 0
= 7098 1
+ 238 233
= 5655 1
+ 64 1
+ 64 173
= 7102 7103
= 1 475
subst 6572 6 233 905 6574
refl 233
law 7107
subst 7105 233 6 7106 7108
+ 58 6
refl 7110
law 7111
subst 7104 6 233 7109 7112
subst 7101 7060 173 7074 7113
mulS 233 1
law 7115
add0 7094
law 7117
subst 7099 7094 7100 7116 7118
subst 7099 7100 173 7114 7119
mp 7096 7097 7120
intro 7121
mp 7087 7093 7122
intro 7123
mp 7090 7091 7124
intro 7125
mp 7024 905 7126
intro 7127
mp 7026 7082 7128
intro 7129
dne 7130
mp 7024 905 7131
intro 7132
gen 7133
mp 242 7012 7134
intro 7135
dne 7136
intro 7137
mp 237 905 905
intro 7139
intro 7140
mp 245 905 7141
intro 7142
dne 7143
mp 237 7138 7144
mp 7006 905 7145
intro 7146
gen 7147
mp 248 905 7148
intro 7149
dne 7150
intro 7151
gen 7152
mp 6954 6995 7153
gen 7154
mp 251 6942 7155
intro 7156
gen 6716
mp 232 7157 7158
intro 7159
spec 203 1 905
mp 197 7161 6690
intro 7162
gen 7163
mp 227 7160 7164
intro 7165
spec 4011 1 4012
spec 4065 5 7167
imp 520 1670
imp 126 7169
spec 215 5 905
spec 7170 1 7171
mp 113 7172 905
mp 192 7173 905
mp 191 7168 7174
mp 209 7175 905
mp 4090 4091 7176
intro 7177
dne 7178
intro 7179
intro 7180
gen 7181
gen 7182
mp 220 7166 7183
intro 7184
mp 197 7161 905
= 476 117
imp 7187 89
all 7188
imp 7189 89
spec 7188 1 905
+ 475 5
= 7192 1
= 1 138
refl 140
law 7195
subst 7194 140 17 905 7196
subst 313 17 140 7197 6113
= 7192 133
+ 51 3625
+ 117 198
+ 132 6
= 1 7202
= 7202 1
+ 117 221
+ 132 1383
= 7206 1
+ 51 118
+ 51 4224
= 7209 221
spec 3919 1 3920
refl 7208
law 7212
subst 7210 118 3625 7211 7213
+ 132 221
+ 51 133
= 7215 7216
+ 477 8
+ 5 3568
= 7218 7219
all 7220
spec 34 117 905
spec 7221 51 7222
spec 7217 1 7223
subst 7207 7208 7200 7214 7224
= 7202 133
refl 7201
law 7227
subst 7226 198 221 6611 7228
subst 7204 7205 7200 7225 7229
subst 7203 7201 7200 7230 7228
+ 51 117
+ 7232 1
+ 51 132
+ 7234 5
= 7235 1
+ 7234 1
= 7237 7216
spec 1414 117 1415
spec 7238 1 7239
subst 7236 7208 7200 7214 7240
= 7192 13
= 475 1
spec 3919 51 3920
= 1 6552
= 6552 1
s 3418
s 4478
= 7248 198
refl 7247
law 7250
subst 7249 3418 117 3420 7251
addS 117 0
law 7253
subst 7246 7247 233 7252 7254
refl 6540
law 7256
subst 7245 6540 233 7255 7257
subst 7243 6540 7232 7244 7258
refl 498
law 7260
subst 7242 233 7232 7259 7261
subst 7193 7233 7200 7241 7262
subst 7193 7200 7201 7231 7263
subst 7199 198 5 6839 7264
subst 7193 140 17 7198 7265
mp 2067 7191 7266
intro 7267
mp 7190 905 7268
intro 7269
gen 7270
mp 201 7186 7271
intro 7272
dne 7273
mp 2070 905 7274
intro 7275
= 117 118
subst 7277 0 1 4350 4356
subst 4342 25 5 905 7278
mp 37 905 7279
intro 7280
dne 7281
mp 2070 905 7282
intro 7283
mp 197 7276 7284
intro 7285
dne 7286
mp 2070 905 7287
intro 7288
gen 7289
mp 112 905 7290
intro 7291
dne 7292
intro 7293
intro 7294
gen 7295
gen 7296
mp 216 7185 7297
intro 7298
imp 191 89
= 8 173
imp 7301 89
all 7302
imp 7303 89
imp 7300 7304
all 7305
imp 211 7306
all 7307
imp 102 89
imp 7309 407
all 7310
ind 211
mp 102 905 4837
intro 7313
dne 7314
intro 7315
gen 7316
mp 7311 7312 7317
= 25 233
imp 7319 89
all 7320
imp 7321 89
= 8 475
imp 7323 89
all 7324
imp 7325 89
spec 180 1 905
spec 179 17 7327
imp 4002 89
imp 7329 5374
spec 7330 1 905
imp 4002 5333
spec 180 17 905
spec 7332 1 7333
mp 126 7334 905
subst 2208 198 5 6839 7335
mp 2070 905 7336
intro 7337
mp 4126 7331 7338
mp 3971 7328 7339
subst 7326 198 5 6839 7340
mp 7322 905 7341
intro 7342
gen 7343
mp 201 7186 7344
intro 7345
dne 7346
mp 7304 905 7347
intro 7348
= 8 233
imp 7350 89
all 7351
imp 7352 89
spec 102 6 905
subst 7353 0 1 4350 7354
mp 7304 905 7355
intro 7356
mp 197 7349 7357
intro 7358
dne 7359
intro 7360
gen 7361
intro 7362
gen 7363
mp 7308 7318 7364
mp 212 7299 7365
intro 7366
= 198 0
imp 7368 89
= 6 198
imp 7370 89
all 7371
imp 7372 89
imp 7369 7373
imp 203 7374
all 7375
imp 2624 89
= 0 198
imp 7378 89
all 7379
imp 7380 89
imp 7377 7381
ind 203
mp 2624 905 2675
intro 7384
dne 7385
intro 7386
mp 7382 7383 7387
= 198 198
spec 7371 1 905
refl 198
law 7391
mp 7389 7390 7392
intro 7393
intro 7394
intro 7395
gen 7396
mp 7376 7388 7397
mp 204 7367 7398
intro 7399
mp 191 7168 905
spec 115 1 905
spec 114 5 7402
mp 361 7403 3389
mp 209 7401 7404
mp 4090 4091 7405
intro 7406
intro 7407
gen 7408
gen 7409
mp 195 7400 7410
intro 7411
nz 1
law 7413
+ 5 198
= 7415 1491
+ 1 6
= 7417 2689
= 6 0
imp 7418 7419
+ 1 173
= 7421 13
= 173 5
imp 7422 7423
all 7424
spec 46 198 905
spec 7425 0 7426
spec 7420 5 7427
+ 17 6
= 7429 1
+ 173 5
= 7431 1
subst 7432 5 1491 4449 905
+ 51 13
= 1 7431
+ 1385 5
= 7436 1
+ 51 18
= 7438 221
refl 1412
law 7440
subst 7439 8 13 6094 7441
spec 1410 1 1416
subst 7437 1412 7434 7442 7443
= 7431 13
refl 7
law 7446
subst 7445 6 1383 1507 7447
subst 7432 1411 7434 7444 7448
subst 7435 7 7434 7449 7447
+ 5 221
+ 17 1383
= 7452 1
spec 1398 1 1404
subst 7453 1412 7434 7442 7454
= 7429 25
refl 7415
law 7457
subst 7456 198 221 6611 7458
subst 7430 7451 7434 7455 7459
subst 7430 7434 7 7450 7460
subst 7430 7 1491 7433 7461
mp 7416 7428 7462
mp 7368 7414 7463
mp 89 905 7464
intro 7465
gen 7466
mp 184 905 7467
intro 7468
dne 7469
intro 7470
gen 7471
mp 187 7412 7472
intro 7473
spec 5363 1 905
+ 233 5
= 7476 198
subst 333 5 25 4328 1248
= 7476 1
+ 51 42
s 25
s 140
= 1 7482
= 7482 1
+ 42 51
+ 629 51
= 7486 1
+ 1 1385
= 7451 1412
spec 34 1 905
spec 33 51 7490
spec 7489 17 7491
+ 1 1488
+ 5 6540
= 7494 8
spec 3626 51 3627
refl 7493
law 7497
subst 7495 1488 1385 7496 7498
= 4092 1400
spec 23 1 905
spec 22 17 7501
spec 7500 51 7502
subst 7487 7493 7488 7499 7503
subst 7487 7488 7480 7492 7504
s 42
= 1 7486
+ 42 0
s 7508
+ 629 0
s 7510
= 7511 198
add0 42
law 7513
refl 7509
law 7515
subst 7512 7508 42 7514 7516
addS 42 0
law 7518
subst 7487 7509 7506 7517 7519
refl 7485
law 7521
subst 7507 7485 7506 7520 7522
= 7482 198
refl 7481
law 7525
subst 7524 25 42 3628 7526
subst 7484 7506 7485 7523 7527
subst 7484 7485 7480 7505 7528
subst 7483 7481 7480 7529 7526
+ 7232 5
= 7531 1
+ 51 140
= 7533 221
refl 1397
law 7535
subst 7534 25 42 3628 7536
= 7233 7208
spec 1414 17 1415
spec 7538 1 7539
subst 7532 1397 7480 7537 7540
= 7476 13
= 233 1
= 1 6540
= 6540 1
= 7247 198
refl 1494
law 7547
subst 7546 1493 17 3409 7548
addS 17 0
law 7550
subst 7545 1494 173 7549 7551
refl 1488
law 7553
subst 7544 1488 173 7552 7554
subst 7543 1488 1385 7496 7555
refl 174
law 7557
subst 7542 173 1385 7556 7558
subst 7479 1409 7480 7541 7559
subst 7479 7480 7481 7530 7560
subst 7477 25 5 7478 7561
mp 175 7475 7562
intro 7563
mp 5365 905 7564
intro 7565
gen 7566
mp 112 905 7567
intro 7568
dne 7569
intro 7570
gen 7571
gen 7572
mp 181 7474 7573
intro 7574
spec 135 1 905
+ 118 5
= 7577 18
= 4642 118
= 4224 117
imp 7579 7580
= 4236 8
= 4235 5
imp 7582 7583
all 7584
spec 40 118 905
spec 7585 17 7586
spec 7581 5 7587
+ 4224 17
= 7589 1
+ 1 629
+ 138 5
= 1 7592
= 7592 1
+ 567 5
= 7595 1
+ 5 3625
spec 1402 1 1403
spec 32 117 7598
+ 17 4224
= 7600 25
refl 1400
law 7602
subst 7601 118 3625 7211 7603
+ 17 133
= 4101 7605
spec 1556 117 1557
spec 7606 1 7607
subst 7596 1400 7597 7604 7608
subst 7596 7597 7591 7599 7609
= 7592 13
refl 164
law 7612
subst 7611 140 629 3921 7613
subst 7594 4092 7591 7610 7614
subst 7593 164 7591 7615 7613
+ 3625 5
+ 3976 17
= 7618 1
+ 1 140
+ 5 138
= 7621 8
refl 7620
law 7623
subst 7622 140 629 3921 7624
+ 3976 1
= 7626 4625
spec 22 117 7501
spec 7627 5 7628
subst 7619 7620 7591 7625 7629
= 7589 42
refl 7577
law 7632
subst 7631 118 3625 7211 7633
subst 7590 7617 7591 7630 7634
subst 7590 7591 164 7616 7635
subst 7590 164 18 905 7636
mp 7578 7588 7637
mp 119 7576 7638
intro 7639
mp 137 905 7640
intro 7641
gen 7642
mp 167 905 7643
intro 7644
dne 7645
intro 7646
gen 7647
gen 7648
gen 7649
mp 172 7575 7650
intro 7651
* 477 117
+ 7653 1
= 7654 151
imp 7655 89
all 7656
imp 7657 89
* 734 132
+ 7659 1
= 7660 7653
imp 7661 89
all 7662
imp 7663 89
* 5 117
+ 7665 450
+ 7653 7666
= 7667 151
spec 7662 7666 905
* 17 132
+ 7670 64
+ 7659 7671
= 7672 4535
= 1 4249
refl 4237
law 7675
subst 7674 4237 132 905 7676
subst 1177 132 4237 7677 5493
* 4249 5
+ 7670 7679
+ 7659 7680
* 4249 1
= 7681 7682
= 1 4224
refl 118
law 7685
subst 7684 118 17 905 7686
subst 313 17 118 7687 6113
= 7681 1
* 117 477
+ 7665 7690
+ 4609 7691
+ 64 7692
* 4237 118
* 4249 4224
= 1 7695
= 7695 1
* 3983 3625
+ 17 734
* 7699 3976
= 7700 1
+ 64 7665
+ 4609 7690
+ 7702 7703
* 5 17
+ 7705 7670
* 132 734
+ 4615 7707
+ 7706 7708
= 7709 1
+ 7665 7703
+ 64 7711
+ 7670 7708
+ 7705 7713
+ 7705 1
= 7714 7715
+ 7670 4620
+ 7670 1
+ 4615 7718
= 7717 7719
+ 7690 8
+ 7690 1
+ 5 7722
= 7721 7723
all 7724
spec 34 7665 905
spec 7725 4609 7726
spec 7720 7690 7727
refl 7712
law 7729
subst 7716 7711 7692 7728 7730
+ 7706 1
+ 7705 7718
= 7732 7733
* 17 117
+ 7735 5
+ 7736 1
+ 7735 8
= 7737 7738
all 7739
spec 23 64 905
spec 7740 7665 7741
spec 7734 7703 7742
subst 7710 7712 7693 7731 7743
* 5 3625
* 477 3625
+ 7745 7746
* 17 3976
* 734 3976
+ 7748 7749
= 7750 1
+ 7702 7746
+ 7706 7749
= 7753 7732
= 7749 1
+ 571 7653
+ 735 7659
= 7757 1
+ 4609 7653
+ 4615 7659
= 7760 4620
spec 4652 117 4653
refl 7759
law 7763
subst 7761 7653 7690 7762 7764
+ 1 7659
= 7757 7766
refl 7756
law 7768
subst 7767 571 4609 4654 7769
subst 7758 7759 7703 7765 7770
* 734 8
+ 735 737
= 7772 7773
spec 6383 1 6384
spec 7774 117 7775
subst 7755 7756 7703 7771 7776
refl 7752
law 7778
subst 7754 7746 7703 7777 7779
+ 1 7749
= 7750 7781
= 7748 1
+ 59 7665
+ 69 7670
+ 1 7670
= 7785 7786
= 70 1612
spec 66 5 905
spec 7788 1 7789
refl 7784
law 7791
subst 7787 59 64 7790 7792
* 117 8
+ 153 315
= 7794 7795
all 7796
spec 74 5 905
spec 7797 1 7798
spec 72 117 7799
subst 7783 7784 7702 7793 7800
refl 7747
law 7802
subst 7782 7745 7702 7801 7803
subst 7751 7752 7704 7780 7804
* 7699 1
+ 70 737
= 7806 7807
* 140 1
+ 315 59
= 7809 7810
all 7811
spec 80 5 905
spec 7812 477 7813
spec 7808 3625 7814
subst 7701 7747 7704 7805 7815
subst 7701 7704 7693 7744 7816
* 3983 118
* 7699 4224
= 7819 7806
refl 7818
law 7821
subst 7820 118 3625 7211 7822
* 1 4224
= 7695 7824
spec 3698 5 3699
refl 7694
law 7827
subst 7825 4237 3983 7826 7828
subst 7697 7818 7698 7823 7829
subst 7697 7698 7693 7817 7830
subst 7696 7694 7693 7831 7828
+ 4609 7665
+ 64 7833
+ 7690 7834
+ 4615 7670
+ 7705 7836
+ 7707 7837
= 7838 1
+ 7690 7833
+ 64 7840
+ 7707 7836
+ 7705 7842
= 7843 7715
= 7842 1
+ 7690 7665
+ 4609 7846
+ 7707 7670
+ 4615 7848
= 7849 4620
+ 7707 1
+ 1 7707
= 7851 7852
spec 15 7690 905
spec 7853 7665 7854
refl 7847
law 7856
subst 7850 7846 7691 7855 7857
+ 7707 4620
+ 4615 7851
= 7859 7860
* 477 2173
+ 7862 8
+ 7862 1
+ 5 7864
= 7863 7865
all 7866
spec 34 7690 905
spec 7867 4609 7868
spec 7861 7665 7869
subst 7845 7847 7692 7858 7870
refl 7841
law 7872
subst 7844 7840 7692 7871 7873
+ 7707 7715
+ 7705 7851
= 7875 7876
spec 7867 64 7868
spec 7877 7833 7878
subst 7839 7841 7693 7874 7879
* 4237 1
+ 7665 7881
+ 7690 7882
+ 7707 7680
= 7884 7851
= 7680 1
+ 64 4609
+ 7665 7887
+ 7705 4615
+ 7670 7889
= 7890 1
+ 7665 4609
+ 64 7892
+ 7670 4615
+ 7705 7894
= 7895 7715
= 7718 7786
spec 15 7665 905
spec 7897 4609 7898
refl 7893
law 7900
subst 7896 7892 7833 7899 7901
+ 7670 7715
= 7903 7733
spec 7725 64 7726
spec 7904 4609 7905
subst 7891 7893 7834 7902 7906
= 7680 7718
= 7679 1
* 3983 1
* 7699 5
= 7911 1
+ 59 571
+ 69 735
= 7914 1
+ 64 571
+ 7705 735
= 7917 7715
refl 7916
law 7919
subst 7918 571 4609 4654 7920
= 7914 6352
refl 7913
law 7923
subst 7922 59 64 7790 7924
subst 7915 7916 7887 7921 7925
spec 7808 1 7814
subst 7912 7913 7887 7926 7927
= 7679 64
refl 7881
law 7930
subst 7929 4237 3983 7826 7931
subst 7909 7910 7887 7928 7932
refl 7882
law 7934
subst 7908 7881 7887 7933 7935
subst 7886 7888 7834 7907 7936
refl 7883
law 7938
subst 7885 7882 7834 7937 7939
+ 1 7680
= 7681 7941
+ 7653 7882
refl 7943
law 7944
subst 7942 7653 7690 7762 7945
subst 7689 7883 7835 7940 7946
subst 7689 7835 7693 7880 7947
subst 7689 7693 7694 7832 7948
subst 7683 118 17 7688 7949
subst 7673 4237 132 7678 7950
mp 7668 7669 7951
intro 7952
mp 7664 905 7953
intro 7954
gen 7955
mp 121 905 7956
intro 7957
dne 7958
mp 7658 905 7959
intro 7960
gen 7961
mp 136 905 7962
intro 7963
dne 7964
intro 7965
intro 7966
gen 7967
gen 7968
gen 7969
gen 7970
mp 163 7652 7971
intro 7972
+ 477 117
+ 7974 1
= 7975 138
imp 7976 89
all 7977
imp 7978 89
+ 734 132
+ 7980 1
= 7981 7974
imp 7982 89
all 7983
imp 7984 89
+ 7974 8
= 7986 138
spec 7983 8 905
+ 7980 18
= 7989 3625
= 7989 4250
= 7989 1
+ 5 4573
+ 1 7993
+ 4237 118
+ 4249 4224
= 1 7996
= 7996 1
+ 3983 3625
+ 7699 3976
= 8000 1
+ 1 4573
+ 5 8002
spec 32 4573 7598
+ 477 3625
+ 5 8005
+ 734 3976
+ 17 8007
= 8008 25
= 8007 1
+ 1 7974
+ 5 7980
= 8012 8
spec 3698 117 3699
refl 8011
law 8015
subst 8013 7974 4573 8014 8016
+ 2173 8
+ 5 3828
= 8018 8019
all 8020
spec 34 477 905
spec 8021 1 8022
spec 3582 117 8023
subst 8010 8011 8002 8017 8024
refl 8006
law 8026
subst 8009 8005 8002 8025 8027
+ 7699 1
+ 17 3580
= 8029 8030
spec 1556 477 1557
spec 8031 3625 8032
subst 8001 8006 8003 8028 8033
subst 8001 8003 7994 8004 8034
+ 3983 118
+ 7699 4224
= 8037 8029
refl 8036
law 8039
subst 8038 118 3625 7211 8040
+ 1 4224
= 7996 8042
refl 7995
law 8044
subst 8043 4237 3983 7826 8045
subst 7998 8036 7999 8041 8046
subst 7998 7999 7994 8035 8047
subst 7997 7995 7994 8048 8045
+ 4573 13
+ 4583 4063
= 8051 1
+ 1 3983
+ 117 8053
+ 5 7699
+ 132 8055
= 8056 1
+ 117 3983
+ 1 8058
+ 132 7699
+ 5 8060
= 8061 8
+ 132 25
= 8063 7605
spec 7221 5 7222
spec 8064 477 8065
refl 8059
law 8067
subst 8062 8058 7993 8066 8068
spec 7221 1 7222
spec 4626 3983 8070
subst 8057 8059 7994 8069 8071
+ 477 13
+ 117 8073
+ 734 4063
+ 132 8075
= 8076 133
= 8075 1
+ 1 4237
+ 5 4249
= 8080 8
refl 8079
law 8082
subst 8081 4237 3983 7826 8083
spec 3582 5 8023
subst 8078 8079 8053 8084 8085
refl 8074
law 8087
subst 8077 8073 8053 8086 8088
+ 4583 1
+ 132 3580
= 8090 8091
= 6138 7218
all 8093
spec 23 117 905
spec 8094 477 8095
spec 8092 13 8096
subst 8052 8074 8054 8089 8097
subst 8052 8054 7994 8072 8098
+ 4573 8
+ 4583 18
= 8101 8090
refl 8100
law 8103
subst 8102 8 13 6094 8104
+ 1 18
= 7989 8106
refl 7986
law 8108
subst 8107 7974 4573 8014 8109
subst 7992 8100 8050 8105 8110
subst 7992 8050 7994 8099 8111
subst 7992 7994 7995 8049 8112
subst 7991 118 17 7688 8113
subst 7990 4237 132 7678 8114
mp 7987 7988 8115
intro 8116
mp 7985 905 8117
intro 8118
gen 8119
mp 121 905 8120
intro 8121
dne 8122
mp 7979 905 8123
intro 8124
gen 8125
mp 136 905 8126
intro 8127
dne 8128
intro 8129
intro 8130
gen 8131
gen 8132
gen 8133
gen 8134
mp 150 7973 8135
intro 8136
= 4624 17
spec 4924 8 905
+ 477 18
= 8140 1
= 8140 13
= 1 4235
refl 4224
law 8144
subst 8143 4224 117 905 8145
refl 117
law 8147
subst 1149 117 4224 8146 8148
+ 1 3976
+ 4235 5
= 1 8151
= 8151 1
+ 4113 5
= 8154 1
+ 5 3918
spec 32 132 7598
+ 17 4237
= 8158 25
spec 3570 1 3571
refl 4625
law 8161
subst 8159 133 3918 8160 8162
+ 17 3568
= 4114 8164
spec 1556 132 1557
spec 8165 1 8166
subst 8155 4625 8156 8163 8167
subst 8155 8156 8150 8157 8168
= 8151 13
spec 3570 5 3571
refl 4642
law 8172
subst 8170 4224 3976 8171 8173
subst 8153 7626 8150 8169 8174
subst 8152 4642 8150 8175 8173
+ 132 13
+ 477 4063
= 8178 1
+ 5 4235
= 8180 8
refl 8042
law 8182
subst 8181 4224 3976 8171 8183
spec 3583 1 3584
spec 7220 5 8185
subst 8179 8042 8150 8184 8186
= 8140 3568
refl 4624
law 8189
subst 8188 8 13 6094 8190
subst 8141 8177 8150 8187 8191
subst 8141 8150 4642 8176 8192
subst 8142 4224 117 8149 8193
subst 8141 118 17 7688 8194
mp 8138 8139 8195
intro 8196
mp 4926 905 8197
intro 8198
gen 8199
mp 121 905 8200
intro 8201
dne 8202
mp 4156 905 8203
intro 8204
gen 8205
mp 121 905 8206
intro 8207
dne 8208
intro 8209
intro 8210
gen 8211
gen 8212
gen 8213
mp 131 8137 8214
intro 8215
= 1491 1
spec 111 0 905
= 1493 1
subst 8219 5 1 905 1497
mp 8217 8218 8220
intro 8221
intro 8222
gen 8223
gen 8224
mp 116 8216 8225
intro 8226
= 1590 198
spec 105 51 905
= 1 6
subst 8230 198 221 6611 7392
subst 6599 221 198 8231 6595
mp 8228 8229 8232
intro 8233
gen 8234
mp 108 8227 8235
intro 8236
spec 100 1 905
mp 3 8238 5165
intro 8239
gen 8240
mp 103 8237 8241
intro 8242
= 2689 1
spec 95 0 905
mp 8244 8245 6603
intro 8246
gen 8247
mp 98 8243 8248
intro 8249
* 1 0
= 8251 0
spec 90 0 905
mul0 1
law 8254
mp 8252 8253 8255
intro 8256
gen 8257
mp 93 8250 8258
intro 8259
* 69 198
* 5 198
* 17 8262
= 8261 8263
imp 84 8264
all 8265
* 59 0
* 5 8251
= 8267 8268
ind 84
* 69 0
= 8271 1
= 2683 70
= 1 2679
refl 8251
law 8275
subst 8274 8251 0 8255 8276
refl 2679
law 8278
subst 8273 0 8251 8277 8279
= 1 2683
subst 8281 2679 0 2692 8279
subst 1896 2679 8268 8280 8282
mul0 59
law 8284
subst 8272 0 8268 8283 8285
mp 8269 8270 8286
* 281 6
= 8288 1
+ 82 69
* 281 5
+ 8291 281
= 8292 1
+ 83 69
* 117 69
+ 8295 281
= 8296 1
+ 59 5
* 17 8298
+ 69 17
* 117 8300
= 8301 315
* 17 6
= 1 8303
mulS 5 1
law 8305
refl 8262
law 8307
subst 8304 8262 8298 8306 8308
refl 8299
law 8310
subst 8302 8298 8262 8309 8311
= 1 8301
* 117 256
+ 8295 315
= 8314 8315
* 132 8
+ 448 450
= 8317 8318
all 8319
spec 74 17 905
spec 8320 59 8321
spec 8316 5 8322
subst 8313 8299 8294 8323 8311
subst 8297 8299 8263 8312 8324
+ 1 281
= 8292 8326
refl 8290
law 8328
subst 8327 82 83 905 8329
subst 8293 8294 8263 8325 8330
mulS 69 1
law 8332
subst 8289 8290 8263 8331 8333
intro 8334
gen 8335
mp 8266 8287 8336
gen 8337
gen 8338
mp 87 8260 8339
intro 8340
* 602 5
= 8342 1
* 1 18
* 5 602
= 8345 1
+ 1612 64
+ 7665 7705
= 8348 1
+ 70 64
+ 153 7705
= 8351 4800
spec 66 1 905
spec 65 5 8353
refl 8350
law 8355
subst 8352 64 59 8354 8356
+ 1 7705
= 8348 8358
spec 65 17 8353
refl 8347
law 8361
subst 8359 1612 70 8360 8362
subst 8349 8350 77 8357 8363
* 5 118
+ 7665 59
= 8365 8366
spec 74 1 905
spec 73 17 8368
spec 8367 5 8369
subst 8346 8347 77 8364 8370
* 602 1
* 1 602
= 8372 8373
spec 66 18 905
spec 8374 1 8375
subst 8343 8344 77 8371 8376
gen 8377
gen 8378
gen 8379
mp 81 8341 8380
intro 8381
* 17 7415
* 17 198
+ 69 8384
= 8383 8385
imp 72 8386
all 8387
* 5 2689
+ 59 2679
= 8389 8390
ind 72
* 17 1491
= 8393 1
= 69 1
+ 59 0
+ 69 0
= 8397 256
refl 8396
law 8399
subst 8398 0 2679 8282 8400
= 1 8397
add0 59
law 8403
subst 8402 8396 59 8404 8400
subst 8395 8396 8390 8401 8405
= 8393 70
refl 8389
law 8408
subst 8407 2689 1 6603 8409
subst 8394 59 8390 8406 8410
mp 8391 8392 8411
* 117 7429
= 8413 1
* 17 9
s 18
* 117 8416
= 8417 1
+ 68 17
* 117 18
+ 8420 117
= 8421 1
+ 71 17
+ 281 153
+ 8424 117
= 8425 1
+ 70 17
+ 69 8427
+ 153 117
+ 281 8429
= 8430 282
* 117 6
= 1 8432
mulS 17 1
law 8434
refl 8384
law 8436
subst 8433 8384 8427 8435 8437
refl 8428
law 8439
subst 8431 8427 8384 8438 8440
+ 8424 1
+ 281 4800
= 8442 8443
+ 5211 1
+ 503 8
= 8445 8446
all 8447
spec 23 69 905
spec 8448 70 8449
spec 8444 17 8450
subst 8426 8428 8385 8441 8451
= 8421 3625
refl 8419
law 8454
subst 8453 68 71 905 8455
subst 8422 8423 8385 8452 8456
mulS 17 8
law 8458
subst 8418 8419 8385 8457 8459
= 8413 315
addS 5 1
law 8462
refl 8383
law 8464
subst 8461 7415 9 8463 8465
subst 8414 8415 8385 8460 8466
intro 8467
gen 8468
mp 8388 8412 8469
gen 8470
gen 8471
mp 75 8382 8472
intro 8473
* 198 5
= 8262 8475
imp 65 8476
all 8477
= 8251 48
ind 65
= 2679 1
= 1 681
refl 48
law 8483
subst 8482 48 0 3411 8484
subst 8481 0 48 8485 8255
mp 8479 8480 8486
= 8303 1
= 8300 1
+ 64 5
* 6 17
= 1 8491
spec 62 1 905
spec 61 5 8493
refl 8475
law 8495
subst 8492 8475 8490 8494 8496
= 8300 42
refl 8298
law 8499
subst 8498 59 64 905 8500
subst 8489 8490 8475 8497 8501
subst 8488 8298 8475 8502 8306
intro 8503
gen 8504
mp 8478 8487 8505
gen 8506
mp 67 8474 8507
intro 8508
* 6 198
+ 8262 198
= 8510 8511
imp 61 8512
all 8513
+ 8251 0
= 6977 8515
ind 61
= 6981 1
= 1 2680
add0 8251
law 8520
refl 8515
law 8522
subst 8519 8515 8251 8521 8523
subst 1896 8251 8515 8524 8277
subst 8518 0 8515 8525 6985
mp 8516 8517 8526
* 173 6
= 8528 1
+ 5382 173
= 8530 1
+ 60 6
+ 69 5
+ 8533 173
= 8534 1
+ 60 5
s 8536
+ 8533 17
s 8538
= 8539 1
+ 8298 1
s 8541
+ 8300 5
s 8543
= 8544 1
+ 8298 198
+ 8300 6
= 8547 7417
refl 8546
law 8549
subst 8548 8298 8262 8309 8550
= 1 8547
addS 8298 1
law 8553
subst 8552 8546 8542 8554 8550
subst 8545 8546 8511 8551 8555
= 8539 198
+ 8533 1
+ 256 5
= 8558 8559
+ 5163 1
+ 282 5
= 8561 8562
all 8563
spec 29 59 905
spec 8564 1 8565
spec 8560 5 8566
refl 8537
law 8568
subst 8557 8536 8541 8567 8569
subst 8540 8542 8511 8556 8570
addS 60 5
law 8572
subst 8535 8537 8511 8571 8573
= 8530 7421
subst 8575 58 60 905 7112
subst 8531 8532 8511 8574 8576
mulS 6 1
law 8578
subst 8529 7110 8511 8577 8579
intro 8580
gen 8581
mp 8514 8527 8582
gen 8583
mp 63 8509 8584
intro 8585
* 51 198
= 8587 198
imp 56 8588
all 8589
* 51 0
= 8591 0
ind 56
mul0 51
law 8594
mp 8592 8593 8595
* 51 6
= 8597 1
+ 55 51
+ 1429 51
= 8600 1
+ 55 0
s 8602
+ 1429 0
s 8604
= 8605 1
s 55
s 1429
= 8608 198
refl 8607
law 8610
subst 8609 55 1 905 8611
= 8605 198
add0 55
law 8614
refl 8603
law 8616
subst 8613 8602 55 8615 8617
subst 8606 8607 198 8612 8618
addS 55 0
law 8620
subst 8601 8603 198 8619 8621
mulS 51 1
law 8623
subst 8598 8599 198 8622 8624
intro 8625
gen 8626
mp 8590 8596 8627
mp 57 8586 8628
intro 8629
= 4892 1
+ 8251 1
+ 2679 5
= 8633 1
= 8633 13
refl 8632
law 8636
subst 8635 8251 0 8255 8637
subst 8634 2 1 5165 8638
mulS 1 0
law 8640
subst 8631 8632 1 8639 8641
gen 8642
mp 54 8630 8643
intro 8644
* 0 198
= 8646 0
imp 49 8647
all 8648
* 0 0
= 8650 0
ind 49
mul0 0
law 8653
mp 8651 8652 8654
* 0 6
= 8656 1
+ 48 0
+ 681 0
= 8659 1
add0 48
law 8661
subst 8660 48 0 905 8662
mulS 0 1
law 8664
subst 8657 8658 0 8663 8665
intro 8666
gen 8667
mp 8649 8655 8668
mp 50 8645 8669
intro 8670
= 118 25
imp 8672 2720
= 133 8
imp 8674 2798
all 8675
spec 40 17 905
spec 8676 5 8677
spec 8673 1 8678
= 629 1
spec 14 5 6594
subst 8680 13 8 8681 905
subst 4335 42 8 8682 3628
mp 36 8679 8683
intro 8684
gen 8685
gen 8686
gen 8687
mp 47 8671 8688
intro 8689
+ 17 198
= 8691 7415
imp 8692 37
imp 38 8693
all 8694
= 1491 2689
imp 8696 109
ind 38
subst 8219 2689 1 6603 905
subst 519 1491 1 8699 4449
intro 8700
mp 8697 8698 8701
= 7481 9
inj 25 8
law 8704
+ 117 6
= 8706 1
subst 8707 7415 9 8463 905
= 1 8706
addS 17 1
law 8710
refl 8691
law 8712
subst 8709 8691 7481 8711 8713
subst 7484 8691 9 8708 8714
mp 8703 8705 8715
mp 36 905 8716
intro 8717
intro 8718
gen 8719
mp 8695 8702 8720
gen 8721
gen 8722
mp 41 8690 8723
intro 8724
+ 117 18
= 8726 1
+ 602 5
= 8728 1
+ 4063 1
+ 17 118
= 619 8731
spec 1556 17 1557
spec 8732 1 8733
= 8728 13
refl 19
law 8736
subst 8735 18 4063 4073 8737
subst 8729 8730 31 8734 8738
= 1 8728
+ 602 1
+ 117 25
= 8741 8742
spec 4644 5 4645
spec 8743 1 8744
subst 8740 19 20 8745 8737
subst 8727 19 31 8739 8746
gen 8747
gen 8748
gen 8749
mp 35 8725 8750
intro 8751
+ 17 13
+ 140 17
= 1 8754
spec 4644 1 4645
spec 1555 5 8756
refl 26
law 8758
subst 8755 26 8753 8757 8759
= 8726 118
refl 20
law 8762
subst 8761 8 13 6094 8763
subst 8727 8753 26 8760 8764
subst 8729 20 26 8765 8745
gen 8766
gen 8767
gen 8768
mp 30 8752 8769
intro 8770
+ 18 198
+ 17 7415
= 8772 8773
imp 21 8774
all 8775
+ 8 0
+ 5 2689
= 8777 8778
ind 21
+ 18 0
= 8781 1
= 18 25
= 1 1491
refl 2689
law 8785
subst 8784 2689 1 6603 8786
subst 8783 1 2689 8787 4451
add0 8
law 8789
subst 8782 8 8778 8788 8790
mp 8779 8780 8791
+ 602 6
= 8793 1
s 19
s 8728
= 8796 1
s 20
s 8726
= 8799 1
+ 17 9
+ 117 8416
= 8802 118
= 1 7429
subst 8804 7415 9 8463 7458
refl 8801
law 8806
subst 8803 9 7415 8805 8807
= 1 8802
addS 17 8
law 8810
subst 8809 8801 8798 8811 8807
subst 8800 8801 8773 8808 8812
= 8796 198
refl 8795
law 8815
subst 8814 19 20 905 8816
subst 8797 8798 8773 8813 8817
addS 18 1
law 8819
subst 8794 8795 8773 8818 8820
intro 8821
gen 8822
mp 8776 8792 8823
gen 8824
gen 8825
mp 24 8771 8826
intro 8827
+ 198 5
= 7415 8829
imp 14 8830
all 8831
= 2689 2
ind 14
= 1 6128
refl 2
law 8836
subst 8835 2 1 5165 8837
subst 8217 1 2 8838 6603
mp 8833 8834 8839
= 8416 1
s 13
+ 6 17
= 1 8843
spec 11 1 905
spec 10 5 8845
refl 8829
law 8847
subst 8844 8829 8842 8846 8848
= 8416 198
refl 9
law 8851
subst 8850 8 13 905 8852
subst 8841 8842 8829 8849 8853
subst 7430 9 8829 8854 8463
intro 8855
gen 8856
mp 8832 8840 8857
gen 8858
mp 16 8828 8859
intro 8860
+ 6 198
s 7415
= 8862 8863
imp 10 8864
all 8865
+ 198 0
= 8867 6600
ind 10
+ 6 0
= 8870 1
subst 7370 1 2689 8787 7392
add0 198
law 8873
subst 8871 198 6600 8872 8874
mp 8868 8869 8875
+ 173 6
= 8877 1
s 7
s 7431
= 8880 1
s 9
s 8416
= 8883 198
refl 8882
law 8885
subst 8884 9 7415 8805 8886
= 8880 198
refl 8879
law 8889
subst 8888 7 9 905 8890
subst 8881 8882 8863 8887 8891
addS 6 1
law 8893
subst 8878 8879 8863 8892 8894
intro 8895
gen 8896
mp 8866 8876 8897
gen 8898
mp 12 8861 8899
intro 8900
+ 0 198
= 8902 198
imp 3 8903
all 8904
= 2686 0
ind 3
mp 8906 8907 2688
+ 0 6
= 8909 1
s 2
s 6128
= 8912 198
refl 8911
law 8914
subst 8913 2 1 905 8915
addS 0 1
law 8917
subst 8910 8911 198 8916 8918
intro 8919
gen 8920
mp 8905 8908 8921
mp 4 8901 8922"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 7
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 6 result5
    (link Peanis.Theory.pa target part5.rest 7 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n1) = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 * n1) = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → (∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))))))) :=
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
