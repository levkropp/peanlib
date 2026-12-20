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
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
s 10
* 11 1
+ 12 10
= 3 13
imp 14 5
all 15
imp 16 5
+ 1 1
= 0 18
imp 19 5
all 20
imp 21 5
+ 3 1
v n3
= 23 24
imp 25 5
all 26
imp 27 5
imp 28 4
+ 24 1
= 30 3
imp 31 5
all 32
imp 33 5
= 1 9
imp 34 35
imp 36 5
imp 29 37
imp 38 5
= 0 13
imp 40 5
all 41
imp 42 5
imp 39 43
all 44
imp 22 45
imp 17 46
imp 8 47
all 48
all 49"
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
= 17 383
imp 869 83
all 870
imp 871 83
imp 872 387
imp 387 872
imp 874 83
imp 873 875
imp 876 83
imp 877 83
= 17 858
imp 879 83
all 880
imp 881 83
imp 882 387
imp 387 882
imp 884 83
imp 883 885
imp 886 83
imp 878 887
imp 887 878
imp 889 83
imp 888 890
imp 891 83
all 892
all 893
= 25 111
imp 895 83
all 896
imp 897 83
imp 898 200
imp 116 190
imp 900 83
imp 899 901
imp 902 83
imp 903 83
all 904
imp 905 83
all 906
all 907
+ 111 843
+ 17 365
= 909 910
imp 911 83
all 912
imp 913 83
imp 914 83
all 915
imp 916 83
imp 917 877
imp 877 917
imp 919 83
imp 918 920
imp 921 83
all 922
all 923
= 444 5
imp 925 83
all 926
imp 927 83
imp 582 928
imp 928 582
imp 930 83
imp 929 931
imp 932 83
imp 104 933
all 934
all 935
all 936
all 937
imp 903 387
all 939
imp 940 877
imp 877 940
imp 942 83
imp 941 943
imp 944 83
imp 203 945
all 946
all 947
= 112 126
imp 949 83
all 950
imp 951 83
= 18 111
imp 952 953
imp 131 265
imp 955 83
imp 954 956
imp 957 83
imp 952 895
imp 131 190
imp 960 83
imp 959 961
imp 962 83
imp 963 103
imp 958 964
all 965
all 966
all 967
all 968
imp 903 862
all 970
imp 971 887
imp 887 971
imp 973 83
imp 972 974
imp 975 83
imp 203 976
all 977
all 978
= 8 111
imp 980 83
all 981
imp 982 83
= 25 126
imp 984 83
all 985
imp 986 83
imp 987 980
= 127 17
imp 989 83
all 990
imp 991 83
imp 992 190
imp 993 83
imp 988 994
imp 995 83
imp 996 862
all 997
= 111 858
imp 999 83
all 1000
imp 1001 83
imp 1002 387
imp 387 1002
imp 1004 83
imp 1003 1005
imp 1006 83
imp 998 1007
imp 1007 998
imp 1009 83
imp 1008 1010
imp 1011 83
imp 983 1012
hyp
spec 978 5 1014
spec 1013 1 1015
mp 203 1016 1014
mp 973 1014 1014
intro 1018
intro 1019
mp 975 1017 1020
intro 1021
dne 1022
intro 1014
mp 883 1014 1024
mp 884 1025 1024
intro 1026
mp 887 1023 1027
intro 1028
intro 1029
intro 1030
gen 1031
gen 1032
intro 1033
= 111 383
imp 1035 83
all 1036
imp 1037 83
imp 1038 387
imp 387 1038
imp 1040 83
imp 1039 1041
imp 1042 83
imp 1043 83
imp 1044 1007
imp 1007 1044
imp 1046 83
imp 1045 1047
imp 1048 83
spec 893 5 1014
spec 1049 1 1050
mp 888 1014 1014
intro 1052
intro 1053
mp 891 1051 1054
intro 1055
dne 1056
imp 996 83
all 1058
imp 1059 83
spec 907 5 1014
spec 1060 1 1061
spec 867 1 1014
mp 864 1014 1014
intro 1064
intro 1065
mp 866 1063 1066
intro 1067
dne 1068
imp 963 862
spec 1070 1 1014
mp 903 1071 1014
mp 862 1069 1072
imp 963 387
imp 1038 872
imp 872 1038
imp 1076 83
imp 1075 1077
imp 1078 83
all 1074
imp 1080 1079
imp 1079 1080
imp 1082 83
imp 1081 1083
= 8 126
imp 1085 83
all 1086
imp 1087 83
= 25 471
imp 1089 83
all 1090
imp 1091 83
imp 1092 1085
+ 471 1
= 1094 17
imp 1095 83
all 1096
imp 1097 83
imp 1098 190
imp 1099 83
imp 1093 1100
imp 1101 83
imp 1102 387
all 1103
= 126 383
imp 1105 83
all 1106
imp 1107 83
imp 1108 387
imp 387 1108
imp 1110 83
imp 1109 1111
imp 1112 83
imp 1104 1113
imp 1113 1104
imp 1115 83
imp 1114 1116
imp 1117 83
imp 1088 1118
spec 947 17 1014
spec 1119 5 1120
mp 898 1121 1014
mp 1082 1014 1014
intro 1123
intro 1124
mp 1084 1122 1125
intro 1126
dne 1127
mp 1079 1128 1014
spec 1074 1 1129
mp 903 1130 1014
mp 387 1073 1131
mp 83 1014 1132
intro 1133
gen 1134
mp 905 1062 1135
intro 1136
dne 1137
intro 1138
mp 878 1057 1139
intro 1140
mp 972 1014 1141
mp 863 1014 1014
intro 1143
intro 1144
mp 866 1063 1145
intro 1146
dne 1147
imp 1002 872
imp 872 1002
imp 1150 83
imp 1149 1151
imp 1152 83
imp 1079 83
imp 1154 1153
imp 1153 1154
imp 1156 83
imp 1155 1157
imp 1113 83
= 126 858
imp 1160 83
all 1161
imp 1162 83
imp 1163 387
imp 387 1163
imp 1165 83
imp 1164 1166
imp 1167 83
imp 1159 1168
imp 1168 1159
imp 1170 83
imp 1169 1171
imp 1172 83
spec 893 17 1014
spec 1173 5 1174
mp 1156 1014 1014
intro 1176
intro 1177
mp 1158 1175 1178
intro 1179
dne 1180
mp 1153 1181 1014
mp 1081 1014 1014
intro 1183
intro 1184
mp 1084 1122 1185
intro 1186
dne 1187
= 127 471
imp 1189 83
all 1190
imp 1191 83
= 596 126
imp 1192 1193
= 1094 126
imp 1195 83
all 1196
imp 1197 83
imp 1198 264
imp 1199 83
imp 1194 1200
imp 1201 83
imp 1192 949
imp 1198 190
imp 1204 83
imp 1203 1205
imp 1206 83
imp 1207 513
imp 1202 1208
= 1094 728
imp 1210 83
all 1211
imp 1212 83
+ 126 5
= 1214 471
imp 1213 1215
+ 728 1
= 1217 471
imp 1218 83
all 1219
imp 1220 83
imp 1221 265
imp 1222 83
imp 1216 1223
imp 1224 83
imp 1213 1189
imp 1221 190
imp 1227 83
imp 1226 1228
imp 1229 83
imp 1230 103
imp 1225 1231
all 1232
v n7
= 112 1234
imp 1235 83
all 1236
imp 1237 83
= 18 728
imp 1238 1239
+ 1234 1
= 1241 111
imp 1242 83
all 1243
imp 1244 83
imp 1245 265
imp 1246 83
imp 1240 1247
imp 1248 83
= 25 728
imp 1238 1250
imp 1245 190
imp 1252 83
imp 1251 1253
imp 1254 83
imp 1255 103
imp 1249 1256
all 1257
all 1258
spec 968 111 1014
spec 1259 17 1260
spec 1233 5 1261
spec 1209 1 1262
mp 958 1263 1014
mp 963 1264 1014
subst 387 5 1 1265 1014
intro 1266
gen 1267
mp 1080 1188 1268
mp 1079 1182 1269
intro 1270
mp 834 1148 1271
intro 1272
gen 1273
intro 1274
mp 973 1142 1275
intro 1276
intro 1277
gen 1278
gen 1279
mp 979 1034 1280
intro 1281
imp 131 83
= 18 25
+ 1 111
= 1285 13
imp 1286 512
all 1287
spec 46 5 1014
spec 1288 1 1289
spec 44 17 1290
= 596 1
= 1 134
mp 959 1014 1014
intro 1294
intro 1295
mp 962 1014 1296
intro 1297
dne 1298
= 1094 5
imp 1300 83
all 1301
imp 1302 83
imp 1303 83
= 8 471
imp 1305 83
all 1306
imp 1307 83
imp 1304 1308
spec 205 111 1014
spec 1309 17 1310
mp 1283 1311 1014
mp 952 1299 1312
refl 25
law 1314
subst 1293 25 111 1313 1315
mp 954 1014 1014
intro 1317
intro 1318
mp 957 1014 1319
intro 1320
dne 1321
mp 952 1322 1312
subst 1292 111 25 1316 1323
mp 1284 1291 1324
mp 103 1014 1325
intro 1326
mp 960 1014 1014
intro 1328
intro 1329
mp 962 1014 1330
intro 1331
dne 1332
mp 131 1333 1014
refl 1
law 1335
subst 355 1 0 1334 1336
mp 955 1014 1014
intro 1338
intro 1339
mp 957 1014 1340
intro 1341
dne 1342
mp 131 1343 1014
subst 513 0 1 1337 1344
mp 103 1014 1345
intro 1346
mp 1283 1327 1347
intro 1348
dne 1349
intro 1350
intro 1351
gen 1352
gen 1353
gen 1354
gen 1355
mp 969 1282 1356
intro 1357
+ 126 843
+ 111 365
= 1359 1360
imp 1361 83
all 1362
imp 1363 83
imp 1364 83
all 1365
imp 1366 83
imp 1367 1079
imp 1079 1367
imp 1369 83
imp 1368 1370
+ 471 843
= 1372 910
imp 1373 83
all 1374
imp 1375 83
imp 1376 83
all 1377
imp 1378 83
imp 1379 1113
imp 1113 1379
imp 1381 83
imp 1380 1382
imp 1383 83
spec 923 17 1014
spec 1384 5 1385
mp 1368 1014 1014
intro 1387
intro 1388
mp 1371 1386 1389
intro 1390
dne 1391
+ 126 365
= 909 1393
imp 1394 83
all 1395
imp 1396 83
imp 1397 83
all 1398
imp 1399 83
= 1359 910
imp 1401 83
all 1402
imp 1403 83
imp 1404 83
all 1405
imp 1406 83
+ 17 843
= 1408 1393
imp 1409 83
all 1410
imp 1411 83
imp 1412 83
all 1413
imp 1414 83
imp 1407 1415
= 1408 1360
imp 1417 83
all 1418
imp 1419 83
imp 1420 83
all 1421
imp 1422 83
imp 917 1423
all 1424
spec 464 353 1014
spec 1425 5 1426
spec 1416 17 1427
imp 1400 391
imp 391 1400
imp 1430 83
imp 1429 1431
+ 471 365
= 1359 1433
imp 1434 83
all 1435
imp 1436 83
imp 1437 83
all 1438
imp 1439 83
imp 1440 391
imp 391 1440
imp 1442 83
imp 1441 1443
imp 1444 83
imp 895 1445
= 1372 1360
imp 1447 83
all 1448
imp 1449 83
imp 1450 83
all 1451
imp 1452 83
imp 1453 391
imp 391 1453
imp 1455 83
imp 1454 1456
imp 1457 83
imp 117 1458
all 1459
imp 1367 391
imp 391 1367
imp 1462 83
imp 1461 1463
imp 1464 83
imp 104 1465
all 1466
all 1467
spec 937 353 1014
spec 1468 5 1469
spec 1460 17 1470
spec 1446 1 1471
mp 899 1014 1014
intro 1473
intro 1474
mp 902 1014 1475
intro 1476
dne 1477
mp 898 1478 1014
mp 200 1472 1479
mp 1430 1014 1014
intro 1481
intro 1482
mp 1432 1480 1483
intro 1484
dne 1485
spec 396 1 1014
mp 392 1014 1014
intro 1488
intro 1489
mp 395 1487 1490
intro 1491
dne 1492
spec 1074 1 1014
mp 903 1494 1014
mp 387 1493 1495
mp 391 1486 1496
mp 1400 1428 1497
mp 1367 1392 1498
mp 1079 1014 1499
intro 1500
gen 1501
mp 905 1062 1502
intro 1503
dne 1504
intro 1505
mp 941 1014 1506
mp 393 1014 1014
intro 1508
intro 1509
mp 395 1487 1510
intro 1511
dne 1512
mp 1429 1014 1014
intro 1514
intro 1515
mp 1432 1480 1516
intro 1517
dne 1518
= 1408 1433
imp 1520 83
all 1521
imp 1522 83
imp 1523 83
all 1524
imp 1525 83
imp 1379 1526
spec 1425 17 1426
spec 1527 5 1528
mp 1369 1014 1014
intro 1530
intro 1531
mp 1371 1386 1532
intro 1533
dne 1534
mp 1079 1535 1014
mp 1367 1529 1536
mp 1400 1519 1537
mp 391 1513 1538
intro 1539
gen 1540
intro 1541
mp 942 1507 1542
intro 1543
intro 1544
gen 1545
gen 1546
mp 948 1358 1547
intro 1548
+ 132 565
= 574 1550
imp 1551 83
all 1552
imp 1553 83
imp 1554 83
all 1555
imp 1556 83
imp 1557 928
imp 928 1557
imp 1559 83
imp 1558 1560
+ 471 17
+ 1562 731
= 730 1563
imp 1564 83
all 1565
imp 1566 83
imp 1567 83
all 1568
imp 1569 83
= 565 5
imp 1571 83
all 1572
imp 1573 83
imp 1570 1574
imp 1574 1570
imp 1576 83
imp 1575 1577
imp 1578 83
* 1234 5
+ 111 1580
* 1234 1
+ 596 1582
= 1581 1583
imp 1584 83
all 1585
imp 1586 83
imp 1587 83
all 1588
imp 1589 83
= 731 5
imp 1591 83
all 1592
imp 1593 83
imp 1590 1594
imp 1594 1590
imp 1596 83
imp 1595 1597
imp 1598 83
all 1599
spec 611 111 1014
spec 1600 17 1601
spec 1579 1 1602
mp 1558 1014 1014
intro 1604
intro 1605
mp 1561 1603 1606
intro 1607
dne 1608
+ 17 731
= 730 1610
imp 1611 83
all 1612
imp 1613 83
imp 1614 83
all 1615
imp 1616 83
subst 1293 25 5 1014 1315
subst 1617 5 25 1618 1014
mp 1557 1609 1619
intro 1620
mp 929 1014 1621
mp 1559 1014 1014
intro 1623
intro 1624
mp 1561 1603 1625
intro 1626
dne 1627
mp 928 1628 1014
subst 1617 25 5 1014 1629
intro 1630
mp 930 1622 1631
intro 1632
intro 1633
gen 1634
gen 1635
gen 1636
gen 1637
mp 938 1549 1638
intro 1639
+ 0 365
= 1408 1641
imp 1642 83
all 1643
imp 1644 83
imp 1645 83
all 1646
imp 1647 83
imp 1648 391
spec 440 353 1014
spec 1649 1 1650
= 909 1641
imp 1652 83
all 1653
imp 1654 83
imp 1655 83
all 1656
imp 1657 83
imp 1407 917
imp 1400 1659
imp 917 1407
imp 1367 1661
all 1662
all 1663
spec 663 353 1014
spec 1664 1 1665
spec 1663 5 1666
spec 1660 0 1667
spec 1416 1 1427
mp 917 1669 1014
mp 1423 1668 1670
= 365 17
imp 1672 83
all 1673
imp 1674 83
imp 391 1648
spec 594 353 1014
spec 1676 5 1677
imp 872 1675
imp 1675 872
imp 1680 83
imp 1679 1681
spec 396 5 1014
mp 1679 1014 1014
intro 1684
intro 1685
mp 1682 1683 1686
intro 1687
dne 1688
mp 872 1689 1014
mp 1675 1678 1690
mp 1658 1671 1691
mp 1648 1651 1692
mp 391 1513 1693
intro 1694
mp 873 1014 1695
mp 1680 1014 1014
intro 1697
intro 1698
mp 1682 1683 1699
intro 1700
dne 1701
spec 1649 5 1650
imp 917 1379
imp 1453 1704
all 1705
spec 1664 5 1665
spec 1706 1 1707
spec 1662 0 1708
spec 1425 1 1426
spec 1424 5 1710
mp 1423 1711 1670
mp 917 1709 1712
spec 1676 1 1677
mp 387 1493 1014
mp 391 1714 1715
mp 1648 1713 1716
mp 1658 1703 1717
mp 1675 1702 1718
intro 1719
mp 874 1696 1720
intro 1721
intro 1722
mp 918 1014 1723
imp 872 83
+ 51 843
= 1726 910
imp 1727 83
all 1728
imp 1729 83
imp 1730 83
all 1731
imp 1732 83
+ 51 365
= 909 1734
imp 1735 83
all 1736
imp 1737 83
imp 1738 83
all 1739
imp 1740 83
= 1359 1734
imp 1742 83
all 1743
imp 1744 83
imp 1745 83
all 1746
imp 1747 83
imp 1733 1407
imp 1748 1749
spec 1706 51 1707
spec 1750 1 1751
imp 354 327
= 366 111
imp 1754 83
all 1755
imp 1756 83
imp 1757 83
imp 364 1758
imp 1759 83
imp 360 1760
imp 1761 83
imp 1753 1762
imp 1763 83
imp 1764 83
all 1765
imp 818 83
all 1767
imp 1768 83
spec 348 5 1014
spec 1769 353 1770
imp 354 307
= 366 126
imp 1773 83
all 1774
imp 1775 83
imp 1776 83
imp 364 1777
imp 1778 83
imp 360 1779
imp 1780 83
imp 1772 1781
imp 1782 83
imp 1783 378
imp 1038 83
all 1784
imp 1785 1786
imp 1786 1785
imp 1788 83
imp 1787 1789
spec 841 17 1014
mp 1787 1014 1014
intro 1792
intro 1793
mp 1790 1791 1794
intro 1795
dne 1796
mp 1785 1797 1014
spec 1784 1 1798
mp 1764 1799 1014
spec 1424 17 1710
imp 1783 1526
= 1 126
imp 265 1803
= 333 471
imp 1805 83
all 1806
imp 1807 83
imp 1808 83
imp 332 1809
imp 1810 83
imp 297 1811
imp 1812 83
imp 1804 1813
imp 1814 83
+ 728 309
= 426 1816
imp 1817 83
all 1818
imp 1819 83
imp 1820 83
all 1821
imp 1822 83
imp 1815 1823
all 1824
spec 548 17 1014
spec 1825 353 1826
spec 1802 1 1827
mp 1764 1828 1014
mp 1415 1801 1829
subst 1379 1 51 1800 1830
mp 1748 1014 1831
intro 1832
gen 1833
mp 1766 1771 1834
intro 1835
dne 1836
mp 1741 1752 1837
= 1408 1734
imp 1839 83
all 1840
imp 1841 83
imp 1842 83
all 1843
imp 1844 83
spec 1424 51 1710
imp 377 83
all 1847
spec 348 1 1014
spec 347 353 1849
imp 1764 378
all 1851
imp 1725 1852
imp 1852 1725
imp 1854 83
imp 1853 1855
spec 841 5 1014
mp 1853 1014 1014
intro 1858
intro 1859
mp 1856 1857 1860
intro 1861
dne 1862
mp 1076 1014 1014
intro 1864
intro 1865
mp 1078 1014 1866
intro 1867
dne 1868
mp 872 1869 1014
mp 1038 1014 1870
intro 1871
mp 1725 1863 1872
spec 1851 1 1873
mp 377 1874 1014
imp 1764 1415
+ 471 309
= 426 1877
imp 1878 83
all 1879
imp 1880 83
imp 1881 83
all 1882
imp 1883 83
imp 818 1884
all 1885
spec 548 5 1014
spec 1886 353 1887
spec 1876 1 1888
mp 377 1889 1014
mp 1423 1711 1890
subst 1407 1 51 1875 1891
mp 1741 1014 1892
intro 1893
gen 1894
mp 1848 1850 1895
intro 1896
dne 1897
mp 1845 1846 1898
mp 1733 1838 1899
mp 917 1014 1900
intro 1901
+ 0 843
= 1903 910
imp 1904 83
all 1905
imp 1906 83
imp 1907 83
all 1908
imp 1909 83
= 1359 1641
imp 1911 83
all 1912
imp 1913 83
imp 1914 83
all 1915
imp 1916 83
imp 1910 1407
imp 1917 1918
spec 1706 0 1707
spec 1919 1 1920
mp 1658 1921 1691
spec 1424 0 1710
mp 873 1014 1014
intro 1924
intro 1925
mp 876 1014 1926
intro 1927
dne 1928
mp 872 1929 1014
mp 387 1493 1930
mp 391 1714 1931
mp 1648 1923 1932
mp 1910 1922 1933
mp 917 1014 1934
intro 1935
mp 1725 1902 1936
intro 1937
dne 1938
intro 1939
mp 919 1724 1940
intro 1941
gen 1942
gen 1943
mp 924 1640 1944
intro 1945
imp 120 83
imp 1947 983
spec 205 5 1014
spec 1948 1 1949
mp 199 1950 1014
imp 963 83
all 1952
imp 1953 83
spec 1952 1 1014
mp 899 1014 1024
mp 116 1014 1014
intro 1957
dne 1958
intro 1959
mp 900 1956 1960
intro 1961
mp 903 1955 1962
intro 1963
mp 1954 1014 1964
intro 1965
gen 1966
mp 202 1951 1967
intro 1968
dne 1969
mp 906 1014 1970
intro 1971
+ 1 0
= 1973 5
imp 203 1974
= 0 0
imp 107 1976
imp 1977 83
imp 1975 1978
imp 1979 83
spec 904 0 1014
+ 5 0
= 1982 1
spec 213 1 1014
spec 212 5 1984
mp 203 1985 1014
mp 107 1986 1014
add0 1
law 1988
subst 1983 1 5 1987 1989
intro 1990
mp 1975 1014 1991
refl 0
law 1993
intro 1994
mp 1977 1992 1995
intro 1996
mp 1980 1981 1997
intro 1998
mp 906 1014 1999
intro 2000
mp 199 1972 2001
intro 2002
dne 2003
gen 2004
gen 2005
mp 908 1946 2006
intro 2007
imp 1725 882
imp 882 1725
imp 2010 83
imp 2009 2011
spec 867 5 1014
mp 2010 1014 1014
intro 2014
intro 2015
mp 2012 2013 2016
intro 2017
dne 2018
mp 882 2019 1014
mp 872 2020 1014
intro 2021
dne 2022
intro 2023
mp 873 1014 2024
mp 387 1014 1014
intro 2026
dne 2027
intro 2028
mp 874 2025 2029
intro 2030
mp 877 1014 2031
intro 2032
dne 2033
intro 2034
mp 883 1014 2035
mp 2009 1014 1014
intro 2037
intro 2038
mp 2012 2013 2039
intro 2040
dne 2041
mp 873 1014 1024
mp 874 2043 1024
intro 2044
mp 877 1014 2045
intro 2046
mp 1725 2042 2047
intro 2048
mp 884 2036 2049
intro 2050
intro 2051
mp 888 1014 2052
mp 874 1014 1014
intro 2054
intro 2055
mp 876 1014 2056
intro 2057
dne 2058
mp 883 1014 1014
intro 2060
intro 2061
mp 886 1014 2062
intro 2063
dne 2064
mp 1725 2042 1014
mp 882 2065 2066
mp 387 2059 2067
mp 872 1014 2068
mp 83 1014 2069
intro 2070
mp 884 1014 1014
intro 2072
intro 2073
mp 886 1014 2074
intro 2075
dne 2076
mp 387 2077 1930
mp 882 2019 2078
mp 872 2079 1014
mp 83 1014 2080
intro 2081
mp 1725 2071 2082
intro 2083
dne 2084
intro 2085
intro 2086
mp 889 2053 2087
intro 2088
gen 2089
gen 2090
mp 894 2008 2091
intro 2092
imp 354 190
+ 843 1
= 2095 17
imp 2096 83
imp 364 2097
imp 2098 83
imp 2099 83
all 2100
imp 2101 83
imp 360 2102
imp 2103 83
imp 2094 2104
imp 2105 83
imp 2106 83
all 2107
spec 305 1 1014
spec 304 353 2109
= 17 844
spec 1000 5 1014
* 353 17
+ 2113 51
= 1 2114
= 2114 1
imp 354 265
+ 2113 1
= 2118 111
imp 2119 83
imp 364 2120
imp 2121 83
imp 2122 83
all 2123
imp 2124 83
imp 360 2125
imp 2126 83
imp 2117 2127
imp 2128 83
imp 354 264
* 353 111
+ 2131 1
= 2132 126
imp 2133 83
imp 364 2134
imp 2135 83
imp 2136 83
all 2137
imp 2138 83
imp 360 2139
imp 2140 83
imp 2130 2141
imp 2142 83
imp 1783 2119
imp 2143 2144
= 2118 471
imp 2146 83
imp 364 2147
imp 2148 83
imp 2149 83
all 2150
imp 2151 83
imp 360 2152
imp 2153 83
imp 2117 2154
imp 2155 83
imp 354 1803
= 366 471
imp 2158 83
all 2159
imp 2160 83
imp 2161 83
imp 364 2162
imp 2163 83
imp 360 2164
imp 2165 83
imp 2157 2166
imp 2167 83
= 2095 126
imp 2168 2169
imp 2156 2170
all 2171
= 276 728
imp 2173 83
imp 274 2174
imp 2175 83
imp 2176 83
all 2177
imp 2178 83
imp 270 2179
imp 2180 83
imp 266 2181
imp 2182 83
= 1 471
imp 264 2184
= 310 728
imp 2186 83
all 2187
imp 2188 83
imp 2189 83
imp 249 2190
imp 2191 83
imp 270 2192
imp 2193 83
imp 2185 2194
imp 2195 83
= 250 471
imp 2196 2197
imp 2183 2198
all 2199
all 2200
spec 536 17 1014
spec 2201 353 2202
spec 2172 5 2203
spec 2145 1 2204
mp 2129 2205 1014
mp 1764 2206 1014
= 2114 2118
subst 355 1 51 1800 1336
refl 844
law 2210
subst 2208 51 1 2209 2211
subst 2116 2095 17 2207 2212
subst 2115 844 17 2213 2211
mp 2111 2112 2214
intro 2215
mp 1002 1014 2216
intro 2217
gen 2218
mp 1766 1771 2219
intro 2220
dne 2221
mp 882 1014 2222
intro 2223
gen 2224
mp 2108 2110 2225
intro 2226
dne 2227
intro 2228
mp 863 1014 2229
refl 5
law 2231
subst 327 5 858 1014 2232
spec 856 1 1014
subst 834 858 5 2233 2234
mp 1725 1014 2235
intro 2236
gen 2237
mp 861 1014 2238
intro 2239
dne 2240
intro 2241
mp 864 2230 2242
intro 2243
gen 2244
mp 868 2093 2245
intro 2246
spec 850 1 1014
imp 855 849
imp 849 855
imp 2250 83
imp 2249 2251
spec 396 858 1014
mp 2249 1014 1014
intro 2254
intro 2255
mp 2252 2253 2256
intro 2257
dne 2258
mp 855 2259 1014
mp 849 2248 2260
intro 2261
gen 2262
mp 857 2247 2263
intro 2264
= 365 2114
imp 2266 83
spec 847 5 1014
spec 2267 1 2268
mp 845 2269 1014
mp 83 1014 2270
intro 2271
gen 2272
mp 847 1014 2273
intro 2274
dne 2275
intro 2276
gen 2277
mp 851 2265 2278
intro 2279
imp 203 83
s 2114
+ 2282 1
= 2283 2114
imp 2284 83
all 2285
imp 2286 83
spec 180 844 1014
+ 2114 1
= 2289 2114
imp 2290 83
all 2291
imp 2292 83
+ 2131 51
s 2294
+ 2295 1
= 2296 2294
imp 2297 83
all 2298
imp 2299 83
+ 2294 1
= 2301 5
imp 2302 83
all 2303
imp 2304 83
= 2296 5
imp 2306 83
all 2307
imp 2308 83
imp 2305 2309
imp 2300 2310
* 353 126
+ 2312 51
s 2313
+ 2314 1
= 2315 17
imp 2316 83
all 2317
imp 2318 83
= 2315 5
imp 2320 83
all 2321
imp 2322 83
imp 107 2323
imp 2319 2324
all 2325
s 844
spec 124 2327 1014
spec 2326 844 2328
spec 2311 844 2329
* 353 167
+ 2331 1
= 2332 2114
imp 2333 83
all 2334
imp 2335 83
= 2283 2331
imp 2337 83
all 2338
imp 2339 83
* 353 227
= 2296 2341
imp 2342 83
all 2343
imp 2344 83
+ 2341 1
= 2346 5
imp 2347 83
all 2348
imp 2349 83
imp 2350 2309
imp 2345 2351
* 353 6
spec 2326 2353 2328
spec 2352 844 2354
= 2327 2353
= 2282 1
imp 2357 2309
spec 109 2327 1014
spec 2358 2353 2359
+ 5 5
+ 51 2361
+ 51 2362
= 1 2331
= 2331 1
+ 51 51
+ 51 5
* 2366 2367
+ 51 17
* 2366 2369
= 2370 1
+ 2367 2367
+ 2369 2369
= 2373 1
+ 5 2367
+ 51 2375
+ 17 2369
+ 51 2377
= 2378 215
+ 17 215
+ 51 25
= 2380 2381
+ 111 8
+ 5 112
= 2383 2384
all 2385
spec 34 5 1014
spec 2386 51 2387
spec 2382 5 2388
refl 2376
law 2390
subst 2379 2375 2362 2389 2391
+ 2369 1
= 2393 2381
+ 2367 1
+ 51 8
= 2395 2396
all 2397
spec 23 51 1014
spec 2398 5 2399
spec 2394 2367 2400
subst 2374 2376 2363 2392 2401
* 51 2367
+ 2403 2403
* 51 2369
+ 2405 2405
= 2406 1
+ 2367 2403
+ 2369 2405
= 2409 2393
= 2405 1
* 51 51
* 51 5
+ 2412 2413
* 51 17
+ 2412 2415
= 2416 1
+ 51 2413
+ 51 2415
= 2419 215
spec 56 5 1014
refl 2418
law 2422
subst 2420 2413 5 2421 2423
+ 1 2415
= 2416 2425
spec 56 51 1014
refl 2414
law 2428
subst 2426 2412 51 2427 2429
subst 2417 2418 2367 2424 2430
* 51 215
+ 2412 55
= 2432 2433
* 51 8
+ 2413 55
= 2435 2436
all 2437
spec 74 51 1014
spec 2438 51 2439
spec 2434 5 2440
subst 2411 2414 2367 2431 2441
refl 2408
law 2443
subst 2410 2403 2367 2442 2444
+ 1 2405
= 2406 2446
refl 2404
law 2448
subst 2447 2403 2367 2442 2449
subst 2407 2408 2372 2445 2450
* 2366 1
+ 55 55
= 2452 2453
* 2367 1
+ 55 59
= 2455 2456
all 2457
spec 80 51 1014
spec 2458 51 2459
spec 2454 2367 2460
subst 2371 2404 2372 2451 2461
subst 2371 2372 2363 2402 2462
* 2366 6
* 2366 167
= 2465 2452
= 167 1
+ 5 51
= 25 42
spec 15 5 1014
spec 2469 51 2470
+ 17 51
= 1 2472
= 2472 1
s 1982
+ 17 0
s 2476
= 2477 192
add0 5
law 2479
refl 2475
law 2481
subst 2478 1982 5 2480 2482
addS 5 0
law 2484
subst 2474 2475 6 2483 2485
refl 2468
law 2487
subst 2473 2468 6 2486 2488
subst 2467 2468 2367 2471 2489
refl 2464
law 2491
subst 2466 6 2367 2490 2492
* 1 167
= 2331 2494
= 1 2366
= 2366 1
+ 51 0
s 2498
= 2499 192
add0 51
law 2501
refl 2499
law 2503
subst 2500 2498 51 2502 2504
addS 51 0
law 2506
subst 2497 2499 353 2505 2507
refl 2366
law 2509
subst 2496 2366 353 2508 2510
refl 2353
law 2512
subst 2495 353 2366 2511 2513
subst 2365 2464 2368 2493 2514
subst 2365 2368 2363 2463 2515
subst 2364 2353 2363 2516 2513
+ 2362 51
+ 17 17
+ 51 2519
+ 2520 51
= 2521 1
+ 2361 51
+ 51 2523
+ 2519 51
+ 51 2525
= 2526 215
= 2525 1
+ 5 2468
+ 17 2472
= 2530 25
refl 2529
law 2532
subst 2531 2468 2367 2471 2533
+ 2519 1
+ 17 25
= 2535 2536
= 158 2383
all 2538
spec 23 5 1014
spec 2539 5 2540
spec 2537 51 2541
subst 2528 2529 2375 2534 2542
subst 2528 2375 2362 2389 2543
refl 2524
law 2545
subst 2527 2523 2362 2544 2546
+ 2520 1
+ 51 2535
= 2548 2549
spec 2398 2361 2399
spec 2550 51 2551
subst 2522 2524 2363 2547 2552
s 2362
= 1 2521
+ 2362 0
s 2556
+ 2520 0
s 2558
= 2559 192
add0 2362
law 2561
refl 2557
law 2563
subst 2560 2556 2362 2562 2564
addS 2362 0
law 2566
subst 2522 2557 2554 2565 2567
refl 2518
law 2569
subst 2555 2518 2554 2568 2570
= 2282 192
+ 1 51
= 2114 2573
= 2113 1
* 2366 5
* 2366 17
= 2577 1
+ 2413 2413
+ 2415 2415
= 2580 1
+ 5 2413
+ 17 2415
= 2583 25
refl 2582
law 2585
subst 2584 2413 5 2421 2586
= 2580 2425
refl 2579
law 2589
subst 2588 2413 5 2421 2590
subst 2581 2582 2361 2587 2591
spec 2454 5 2460
subst 2578 2579 2361 2592 2593
* 1 17
= 2113 2595
refl 843
law 2597
subst 2596 353 2366 2511 2598
subst 2575 2576 2361 2594 2599
subst 2574 843 2361 2600 2211
subst 2116 2523 2362 2544 2601
refl 2327
law 2603
subst 2572 844 2362 2602 2604
subst 2357 2554 2518 2571 2605
subst 2357 2518 2363 2553 2606
subst 2357 2363 2353 2517 2607
mp 2356 2360 2608
mp 2340 2355 2609
= 2095 2114
imp 2611 83
all 2612
imp 2613 83
= 2332 843
imp 2615 83
all 2616
imp 2617 83
= 2346 2113
imp 2619 83
all 2620
imp 2621 83
= 2118 5
imp 2623 83
all 2624
imp 2625 83
imp 2626 2350
imp 2622 2627
* 353 469
+ 2629 1
= 2630 17
imp 2631 83
all 2632
imp 2633 83
= 2630 5
imp 2635 83
all 2636
imp 2637 83
imp 107 2638
imp 2634 2639
all 2640
spec 124 2353 1014
spec 2641 365 2642
spec 2628 844 2643
+ 353 1
= 2645 353
imp 2646 83
all 2647
imp 2648 83
= 492 5
imp 2650 83
all 2651
imp 2652 83
= 2346 843
imp 2654 83
all 2655
imp 2656 83
imp 2653 2657
imp 2649 2658
= 2118 843
imp 2660 83
all 2661
imp 2662 83
imp 107 2663
imp 2649 2664
all 2665
= 2645 111
imp 2667 83
all 2668
imp 2669 83
= 2118 147
imp 2671 83
all 2672
imp 2673 83
imp 107 2674
imp 2670 2675
all 2676
all 2677
spec 156 353 1014
spec 2678 353 2679
spec 2666 6 2680
spec 2659 1 2681
spec 91 353 1014
mp 2649 2682 2683
spec 467 1 1014
spec 466 5 2685
mp 2281 2686 1014
mp 185 2684 2687
mp 2618 2644 2688
= 843 1
imp 2690 2626
spec 109 365 1014
spec 2691 844 2692
mp 845 2693 1014
mp 2614 2689 2694
mp 2336 2610 2695
mp 2287 2330 2696
spec 91 844 1014
mp 2293 2697 2698
mp 2287 2288 2699
mp 83 1014 2700
intro 2701
s 2113
+ 2703 1
= 2704 2113
imp 2705 83
all 2706
imp 2707 83
spec 180 843 1014
= 2118 2113
imp 2710 83
all 2711
imp 2712 83
s 2131
+ 2714 1
= 2715 2131
imp 2716 83
all 2717
imp 2718 83
= 2132 5
imp 2720 83
all 2721
imp 2722 83
= 2715 5
imp 2724 83
all 2725
imp 2726 83
imp 2723 2727
imp 2719 2728
s 2312
+ 2730 1
= 2731 17
imp 2732 83
all 2733
imp 2734 83
= 2731 5
imp 2736 83
all 2737
imp 2738 83
imp 107 2739
imp 2735 2740
all 2741
s 843
spec 124 2743 1014
spec 2742 843 2744
spec 2729 843 2745
= 2095 2113
imp 2747 83
all 2748
imp 2749 83
= 2704 843
imp 2751 83
all 2752
imp 2753 83
= 2715 2113
imp 2755 83
all 2756
imp 2757 83
imp 2626 2727
imp 2758 2759
spec 2742 365 2744
spec 2760 843 2761
= 2743 365
= 2703 1
imp 2764 2727
spec 109 2743 1014
spec 2765 365 2766
= 1 843
refl 365
law 2769
subst 2768 365 844 1014 2770
subst 2115 844 2362 2602 2211
s 2361
= 1 2525
+ 2361 0
s 2775
+ 2519 0
s 2777
= 2778 192
add0 2361
law 2780
refl 2776
law 2782
subst 2779 2775 2361 2781 2783
addS 2361 0
law 2785
subst 2528 2776 2773 2784 2786
refl 2523
law 2788
subst 2774 2523 2773 2787 2789
= 2703 192
refl 2743
law 2792
subst 2791 843 2361 2600 2793
subst 2764 2773 2523 2790 2794
subst 2764 2523 2362 2544 2795
subst 2764 2362 844 2772 2796
subst 2764 844 365 2771 2797
mp 2763 2767 2798
mp 2754 2762 2799
spec 2666 1 2680
spec 2665 5 2801
mp 2649 2802 2683
mp 203 2803 1014
mp 2750 2800 2804
mp 2708 2746 2805
spec 91 843 1014
mp 2713 2806 2807
mp 2708 2709 2808
mp 83 1014 2809
intro 2810
mp 2281 2702 2811
intro 2812
dne 2813
intro 2814
gen 2815
gen 2816
mp 848 2280 2817
intro 2818
imp 1764 379
spec 381 5 1014
spec 2820 1 2821
mp 377 2822 1014
imp 190 1675
imp 1675 190
imp 2825 83
imp 2824 2826
= 365 111
imp 2828 83
all 2829
imp 2830 83
imp 190 2831
imp 2831 190
imp 2833 83
imp 2832 2834
imp 2835 83
imp 1764 2836
= 70 126
imp 2838 83
all 2839
imp 2840 83
imp 190 2841
imp 2841 190
imp 2843 83
imp 2842 2844
imp 2845 83
imp 818 2846
all 2847
spec 796 5 1014
spec 2848 353 2849
spec 2837 1 2850
mp 377 2851 1014
mp 2824 1014 1014
intro 2853
intro 2854
mp 2827 2852 2855
intro 2856
dne 2857
mp 190 2858 1014
mp 1675 1702 2859
mp 872 1014 2860
intro 2861
mp 191 2823 2862
intro 2863
gen 2864
intro 2865
mp 837 1014 2866
= 0 51
= 215 51
imp 2869 83
all 2870
imp 2871 83
= 0 1
imp 2873 83
imp 219 2874
spec 188 0 1014
spec 2875 51 2876
spec 225 0 1014
mp 2872 2877 2878
spec 1851 1 1014
mp 377 2880 1014
imp 1764 190
all 2882
imp 872 2883
imp 2883 872
imp 2885 83
imp 2884 2886
spec 832 5 1014
mp 2884 1014 1014
intro 2889
intro 2890
mp 2887 2888 2891
intro 2892
dne 2893
mp 872 2894 1014
spec 2882 1 2895
mp 377 2896 1014
subst 355 1 0 2897 1336
subst 2873 1 51 2881 2898
mp 2868 2879 2899
mp 83 1014 2900
intro 2901
gen 2902
mp 1848 1850 2903
intro 2904
dne 2905
intro 2906
intro 2907
mp 838 2867 2908
intro 2909
gen 2910
mp 842 2819 2911
intro 2912
+ 111 69
+ 0 70
= 2914 2915
imp 2916 83
all 2917
imp 2918 83
imp 2919 83
all 2920
imp 2921 83
imp 344 190
all 2923
imp 219 2924
imp 2922 2925
spec 824 1 1014
spec 823 0 2927
spec 2926 353 2928
mp 1648 2929 1716
= 2366 353
spec 358 51 1014
= 1 353
refl 353
law 2934
subst 2933 353 2366 2511 2935
mp 2931 2932 2936
intro 2937
mp 360 2930 2938
intro 2939
mp 828 1014 2940
spec 2882 1 1014
mp 377 2942 1014
subst 1407 1 0 2943 1891
mp 1658 1014 2944
intro 2945
gen 2946
mp 1848 1850 2947
intro 2948
dne 2949
mp 1648 1651 2950
mp 391 1513 2951
intro 2952
mp 829 2941 2953
intro 2954
gen 2955
mp 833 2913 2956
intro 2957
= 492 17
imp 2959 83
all 2960
imp 2961 83
= 168 126
imp 2963 83
all 2964
imp 2965 83
imp 274 103
imp 2966 2967
imp 651 2968
all 2969
spec 641 5 1014
spec 2970 1 2971
spec 639 17 2972
+ 471 147
= 2974 538
imp 2975 83
all 2976
imp 2977 83
imp 2978 83
all 2979
imp 2980 83
+ 728 444
= 443 2982
imp 2983 83
all 2984
imp 2985 83
imp 2986 83
all 2987
imp 2988 83
+ 728 442
= 2990 445
imp 2991 83
all 2992
imp 2993 83
imp 2994 83
all 2995
imp 2996 83
imp 2997 452
imp 2989 2998
+ 126 729
+ 111 731
= 3000 3001
imp 3002 83
all 3003
imp 3004 83
imp 3005 83
all 3006
imp 3007 83
+ 111 729
= 3009 1610
imp 3010 83
all 3011
imp 3012 83
imp 3013 83
all 3014
imp 3015 83
= 3000 1610
imp 3017 83
all 3018
imp 3019 83
imp 3020 83
all 3021
imp 3022 83
imp 3016 3023
imp 3008 3024
all 3025
all 3026
spec 663 5 1014
spec 3027 1 3028
spec 661 111 3029
spec 2999 17 3030
imp 264 1803
= 310 471
imp 3033 83
all 3034
imp 3035 83
imp 3036 83
imp 249 3037
imp 3038 83
imp 270 3039
imp 3040 83
imp 3032 3041
imp 3042 83
= 453 2982
imp 3044 83
all 3045
imp 3046 83
imp 3047 83
all 3048
imp 3049 83
imp 3043 3050
imp 265 2184
= 333 728
imp 3053 83
all 3054
imp 3055 83
imp 3056 83
imp 332 3057
imp 3058 83
imp 297 3059
imp 3060 83
imp 3052 3061
imp 3062 83
+ 1234 309
= 426 3064
imp 3065 83
all 3066
imp 3067 83
imp 3068 83
all 3069
imp 3070 83
imp 3063 3071
all 3072
spec 548 111 1014
spec 3073 5 3074
spec 3051 1 3075
mp 818 3076 1014
mp 1884 3031 3077
mp 2981 3078 1014
mp 545 2973 3079
mp 815 1014 1014
intro 3081
intro 3082
mp 817 1014 3083
intro 3084
dne 3085
= 215 227
imp 3087 83
all 3088
imp 3089 83
= 215 469
imp 3091 83
all 3092
imp 3093 83
= 470 5
imp 3095 83
all 3096
imp 3097 83
imp 3098 219
imp 3094 3099
imp 107 219
imp 297 3101
all 3102
spec 124 51 1014
spec 3103 167 3104
spec 3100 5 3105
= 2 111
imp 3107 83
all 3108
imp 3109 83
imp 96 225
spec 174 0 1014
spec 3111 17 3112
spec 96 17 1014
mp 3110 3113 3114
mp 3090 3106 3115
mp 2962 3116 1014
mp 297 3086 3117
mp 332 1014 1014
intro 3119
intro 3120
mp 813 3118 3121
intro 3122
dne 3123
mp 332 3080 3124
mp 2962 3125 1014
intro 3126
gen 3127
intro 3128
intro 3129
gen 3130
gen 3131
gen 3132
mp 825 2958 3133
intro 3134
+ 126 147
= 3136 427
imp 3137 83
all 3138
imp 3139 83
imp 3140 83
all 3141
imp 3142 83
+ 0 444
= 453 3144
imp 3145 83
all 3146
imp 3147 83
imp 3148 83
all 3149
imp 3150 83
imp 3151 415
spec 440 5 1014
spec 3152 17 3153
+ 471 442
= 3155 445
imp 3156 83
all 3157
imp 3158 83
imp 3159 83
all 3160
imp 3161 83
+ 17 562
= 3163 575
imp 3164 83
all 3165
imp 3166 83
imp 3167 83
all 3168
imp 3169 83
imp 651 3170
all 3171
spec 464 5 1014
spec 3172 1 3173
spec 462 17 3174
+ 471 444
= 453 3176
imp 3177 83
all 3178
imp 3179 83
imp 3180 83
all 3181
imp 3182 83
imp 321 3183
spec 1825 5 1826
spec 3184 1 3185
mp 344 3186 1014
mp 545 3175 3187
subst 3162 1 0 1014 3188
mp 3143 3154 3189
intro 3190
mp 789 1014 3191
imp 264 190
= 310 0
imp 3194 83
all 3195
imp 3196 83
imp 3197 83
imp 249 3198
imp 3199 83
imp 270 3200
imp 3201 83
imp 3193 3202
imp 3203 83
imp 3204 83
all 3205
imp 781 83
all 3207
imp 3208 83
spec 348 0 1014
spec 3209 5 3210
= 111 0
imp 3212 190
= 215 126
imp 3214 83
all 3215
imp 3216 83
+ 444 5
= 3218 0
imp 3219 83
all 3220
imp 3221 83
imp 3222 83
imp 274 3223
imp 3224 83
imp 3217 3225
imp 3226 83
imp 3213 3227
imp 3228 83
imp 3229 190
spec 783 17 1014
spec 3230 1 3231
mp 3204 3232 1014
= 3155 3144
imp 3234 83
all 3235
imp 3236 83
imp 3237 83
all 3238
imp 3239 83
imp 3240 103
imp 103 3240
imp 3242 83
imp 3241 3243
= 17 126
imp 3212 3245
= 492 126
imp 3247 83
all 3248
imp 3249 83
+ 444 111
= 3251 471
imp 3252 83
all 3253
imp 3254 83
imp 3255 83
imp 3250 3256
imp 3257 83
imp 3217 3258
imp 3259 83
imp 3246 3260
imp 3261 83
+ 728 562
+ 0 565
= 3263 3264
imp 3265 83
all 3266
imp 3267 83
imp 3268 83
all 3269
imp 3270 83
imp 3271 513
imp 513 3271
imp 3273 83
imp 3272 3274
imp 3275 83
imp 3229 3276
imp 3262 3277
= 5 471
imp 692 3279
= 703 728
imp 3281 83
all 3282
imp 3283 83
imp 3284 83
imp 702 3285
imp 3286 83
imp 698 3287
imp 3288 83
imp 3280 3289
imp 3290 83
imp 692 190
= 716 0
imp 3293 83
all 3294
imp 3295 83
imp 3296 83
imp 506 3297
imp 3298 83
imp 698 3299
imp 3300 83
imp 3292 3301
imp 3302 83
+ 1234 729
+ 0 731
= 3304 3305
imp 3306 83
all 3307
imp 3308 83
imp 3309 83
all 3310
imp 3311 83
imp 3312 103
imp 103 3312
imp 3314 83
imp 3313 3315
imp 3316 83
imp 3303 3317
imp 3291 3318
all 3319
= 471 0
= 5 728
imp 3321 3322
= 215 728
imp 3324 83
all 3325
imp 3326 83
= 168 728
imp 3328 83
all 3329
imp 3330 83
+ 731 17
= 3332 1234
imp 3333 83
all 3334
imp 3335 83
imp 3336 83
imp 3331 3337
imp 3338 83
imp 3327 3339
imp 3340 83
imp 3323 3341
imp 3342 83
imp 3321 327
= 7 728
imp 3345 83
all 3346
imp 3347 83
+ 731 5
= 3349 111
imp 3350 83
all 3351
imp 3352 83
imp 3353 83
imp 3348 3354
imp 3355 83
imp 3327 3356
imp 3357 83
imp 3344 3358
imp 3359 83
v n8
+ 3361 1580
+ 126 1582
= 3362 3363
imp 3364 83
all 3365
imp 3366 83
imp 3367 83
all 3368
imp 3369 83
imp 3370 103
imp 103 3370
imp 3372 83
imp 3371 3373
imp 3374 83
imp 3360 3375
imp 3343 3376
all 3377
all 3378
= 728 0
imp 3380 693
= 215 1234
imp 3382 83
all 3383
imp 3384 83
= 168 1234
imp 3386 83
all 3387
imp 3388 83
+ 1582 17
= 3390 126
imp 3391 83
all 3392
imp 3393 83
imp 3394 83
imp 3389 3395
imp 3396 83
imp 3385 3397
imp 3398 83
imp 3381 3399
imp 3400 83
imp 3380 327
= 7 1234
imp 3403 83
all 3404
imp 3405 83
+ 1582 5
= 3407 111
imp 3408 83
all 3409
imp 3410 83
imp 3411 83
imp 3406 3412
imp 3413 83
imp 3385 3414
imp 3415 83
imp 3402 3416
imp 3417 83
* 3361 5
+ 471 3419
* 3361 1
+ 126 3421
= 3420 3422
imp 3423 83
all 3424
imp 3425 83
imp 3426 83
all 3427
imp 3428 83
imp 3429 103
imp 103 3429
imp 3431 83
imp 3430 3432
imp 3433 83
imp 3418 3434
imp 3401 3435
all 3436
all 3437
all 3438
spec 750 17 1014
spec 3439 111 3440
spec 3379 0 3441
spec 3320 5 3442
spec 3278 1 3443
mp 764 3444 1014
mp 3204 3445 1014
mp 3241 1014 1014
intro 3447
intro 3448
mp 3244 3446 3449
intro 3450
dne 3451
= 309 126
imp 3453 83
all 3454
imp 3455 83
= 3163 3264
imp 3457 83
all 3458
imp 3459 83
imp 3460 83
all 3461
imp 3462 83
imp 928 3463
spec 594 17 1014
spec 3464 111 3465
mp 3456 3466 1014
mp 3240 3452 3467
subst 513 1 0 3233 3468
mp 265 1014 3469
intro 3470
gen 3471
mp 3206 3211 3472
intro 3473
dne 3474
intro 3475
mp 790 3192 3476
intro 3477
intro 3478
gen 3479
gen 3480
gen 3481
mp 797 3135 3482
intro 3483
imp 265 1976
+ 70 0
= 3486 0
imp 3487 83
all 3488
imp 3489 83
imp 3490 83
imp 297 3491
imp 3492 83
imp 297 3493
imp 3494 83
imp 3485 3495
imp 3496 83
= 753 0
imp 3498 83
all 3499
imp 3500 83
imp 3501 83
imp 636 3502
imp 3503 83
imp 270 3504
imp 3505 83
imp 266 3506
imp 3507 83
imp 3204 103
imp 3508 3509
imp 3212 265
+ 444 17
= 3512 0
imp 3513 83
all 3514
imp 3515 83
imp 3516 83
imp 2966 3517
imp 3518 83
imp 3217 3519
imp 3520 83
imp 3511 3521
imp 3522 83
imp 3229 103
imp 3523 3524
all 3525
all 3510
all 3527
spec 769 0 1014
spec 3528 5 3529
spec 3526 1 3530
spec 3510 0 3531
mp 781 3532 1014
mp 3485 1014 1995
mp 297 1014 1014
* 5 0
+ 3536 0
= 3537 0
spec 3488 0 1014
* 17 0
+ 3540 0
= 3541 1
+ 0 0
add0 0
law 3544
= 3541 1973
mul0 5
law 3547
refl 3537
law 3549
subst 3546 3536 0 3548 3550
subst 3542 3543 0 3545 3551
mp 3538 3539 3552
intro 3553
mp 3490 3535 3554
intro 3555
intro 3556
mp 3494 3534 3557
intro 3558
mp 3497 3533 3559
intro 3560
gen 3561
gen 3562
mp 784 3484 3563
intro 3564
imp 264 83
imp 3250 755
imp 3567 83
= 3512 471
imp 3569 83
all 3570
imp 3571 83
imp 3572 83
imp 2966 3573
imp 3574 83
= 111 17
imp 496 3570
imp 3577 83
imp 3576 83
imp 103 3579
= 470 471
imp 3581 83
all 3582
imp 3583 83
+ 442 111
= 3585 471
imp 3586 83
imp 3584 3587
imp 3588 83
+ 472 1
= 3590 728
imp 3591 83
all 3592
imp 3593 83
* 471 17
+ 3595 126
= 3596 728
imp 3597 83
imp 3594 3598
imp 3599 83
+ 562 1
= 3601 728
imp 3602 83
imp 3348 3603
imp 3604 83
= 126 1
imp 3606 83
imp 37 3607
imp 3608 83
imp 3605 3609
imp 3600 3610
s 728
+ 3612 1
= 3613 1234
imp 3614 83
all 3615
imp 3616 83
* 728 111
+ 3618 471
= 3619 1234
imp 3620 83
imp 3617 3621
imp 3622 83
+ 729 1
= 3624 1234
imp 3625 83
imp 3406 3626
imp 3627 83
= 471 1
imp 3629 83
imp 512 3630
imp 3631 83
imp 3628 3632
imp 3623 3633
all 3634
= 492 3361
imp 3636 83
all 3637
imp 3638 83
* 1234 126
+ 3640 17
= 3641 3361
imp 3642 83
imp 3639 3643
imp 3644 83
= 7 3361
imp 3646 83
all 3647
imp 3648 83
+ 1580 1
= 3650 3361
imp 3651 83
imp 3649 3652
imp 3653 83
= 126 5
imp 3655 514
imp 3656 83
imp 3654 3657
imp 3645 3658
all 3659
all 3660
v n9
= 492 3662
imp 3663 83
all 3664
imp 3665 83
* 3361 111
+ 3667 17
= 3668 3662
imp 3669 83
imp 3666 3670
imp 3671 83
= 7 3662
imp 3673 83
all 3674
imp 3675 83
+ 3419 1
= 3677 3662
imp 3678 83
imp 3676 3679
imp 3680 83
imp 3681 516
imp 3672 3682
all 3683
all 3684
all 3685
v n10
= 498 3687
imp 3688 83
imp 496 3689
imp 3690 83
= 507 3687
imp 3692 83
imp 506 3693
imp 3694 83
imp 3695 516
imp 3691 3696
all 3697
all 3698
all 3699
all 3700
spec 523 471 1014
spec 3701 126 3702
spec 3686 5 3703
spec 3661 111 3704
spec 3635 1 3705
spec 3611 17 3706
mp 3589 3707 1014
mp 3578 3708 1014
mp 3576 1014 1014
intro 3710
intro 3711
mp 3580 3709 3712
intro 3713
dne 3714
intro 3715
mp 496 1014 1014
mp 3569 3717 1014
intro 3718
mp 3578 3716 3719
mp 3576 1014 3720
intro 3721
gen 3722
mp 3571 1014 3723
intro 3724
dne 3725
intro 3726
mp 3572 1014 1014
intro 3728
intro 3729
mp 3574 1014 3730
intro 3731
dne 3732
mp 3572 3727 3733
intro 3734
mp 2966 1014 1014
intro 3736
intro 3737
mp 3574 1014 3738
intro 3739
dne 3740
mp 2966 3735 3741
intro 3742
= 5 126
imp 3212 3744
imp 3217 3575
imp 3746 83
imp 3745 3747
mp 3746 1014 1014
intro 3749
intro 3750
mp 3748 1014 3751
intro 3752
dne 3753
= 0 111
imp 3755 83
= 2 126
imp 3757 83
all 3758
imp 3759 83
imp 2874 219
imp 96 3761
spec 209 0 1014
spec 3762 111 3763
spec 96 111 1014
mp 3760 3764 3765
subst 190 0 111 1014 1994
mp 3212 1014 3767
intro 3768
mp 3756 3766 3769
mp 3217 3754 3770
mp 3575 3743 3771
intro 3772
mp 3250 1014 1014
mp 754 3774 1014
intro 3775
mp 3568 3773 3776
mp 37 1014 3777
intro 3778
gen 3779
mp 756 1014 3780
intro 3781
dne 3782
intro 3783
mp 757 1014 1014
intro 3785
intro 3786
mp 759 1014 3787
intro 3788
dne 3789
mp 757 3784 3790
intro 3791
mp 636 1014 1014
intro 3793
intro 3794
mp 759 1014 3795
intro 3796
dne 3797
mp 636 3792 3798
intro 3799
mp 761 1014 1014
intro 3801
intro 3802
mp 763 1014 3803
intro 3804
dne 3805
= 0 17
imp 3807 83
spec 3762 17 3763
mp 3110 3809 3114
subst 190 0 17 1014 1994
mp 264 1014 3811
intro 3812
mp 3808 3810 3813
mp 270 3806 3814
mp 760 3800 3815
mp 103 1014 3816
intro 3817
mp 308 1014 1014
intro 3819
intro 3820
mp 320 1014 3821
intro 3822
dne 3823
mp 264 3824 1014
subst 355 1 111 3825 1336
mp 752 1014 1014
intro 3827
intro 3828
mp 763 1014 3829
intro 3830
dne 3831
mp 264 3832 1014
subst 513 111 1 3826 3833
mp 103 1014 3834
intro 3835
mp 3566 3818 3836
intro 3837
dne 3838
intro 3839
intro 3840
gen 3841
gen 3842
gen 3843
gen 3844
mp 770 3565 3845
intro 3846
imp 692 83
+ 126 1580
+ 17 1582
= 3849 3850
imp 3851 83
all 3852
imp 3853 83
imp 3854 83
all 3855
imp 3856 83
= 492 728
imp 3858 83
all 3859
imp 3860 83
imp 3348 513
imp 3861 3862
imp 3857 3863
+ 111 3419
+ 17 3421
= 3865 3866
imp 3867 83
all 3868
imp 3869 83
imp 3870 83
all 3871
imp 3872 83
imp 3406 103
imp 3389 3874
imp 3873 3875
all 3876
spec 641 126 1014
spec 3877 5 3878
spec 3864 1 3879
+ 471 731
= 3009 3881
imp 3882 83
all 3883
imp 3884 83
imp 3885 83
all 3886
imp 3887 83
+ 728 1582
= 3849 3889
imp 3890 83
all 3891
imp 3892 83
imp 3893 83
all 3894
imp 3895 83
+ 728 1580
= 3897 3850
imp 3898 83
all 3899
imp 3900 83
imp 3901 83
all 3902
imp 3903 83
imp 3904 3857
imp 3896 3905
+ 111 3421
= 3420 3907
imp 3908 83
all 3909
imp 3910 83
imp 3911 83
all 3912
imp 3913 83
= 3420 3866
imp 3915 83
all 3916
imp 3917 83
imp 3918 83
all 3919
imp 3920 83
imp 3873 3921
imp 3914 3922
all 3923
* 3662 5
+ 126 3925
* 3662 1
+ 111 3927
= 3926 3928
imp 3929 83
all 3930
imp 3931 83
imp 3932 83
all 3933
imp 3934 83
+ 111 3925
+ 17 3927
= 3936 3937
imp 3938 83
all 3939
imp 3940 83
imp 3941 83
all 3942
imp 3943 83
= 3926 3937
imp 3945 83
all 3946
imp 3947 83
imp 3948 83
all 3949
imp 3950 83
imp 3944 3951
imp 3935 3952
all 3953
all 3954
spec 663 126 1014
spec 3955 5 3956
spec 3924 111 3957
spec 3906 1 3958
imp 3321 1803
= 3349 471
imp 3961 83
all 3962
imp 3963 83
imp 3964 83
imp 3348 3965
imp 3966 83
imp 3327 3967
imp 3968 83
imp 3960 3969
imp 3970 83
+ 17 1580
= 3972 3889
imp 3973 83
all 3974
imp 3975 83
imp 3976 83
all 3977
imp 3978 83
imp 3971 3979
spec 3073 126 3074
spec 3980 5 3981
mp 714 3982 1014
mp 3888 3959 3983
+ 471 1582
= 3897 3985
imp 3986 83
all 3987
imp 3988 83
imp 3989 83
all 3990
imp 3991 83
+ 471 1580
= 3993 3850
imp 3994 83
all 3995
imp 3996 83
imp 3997 83
all 3998
imp 3999 83
imp 4000 3904
imp 3992 4001
+ 1234 3419
= 4003 3907
imp 4004 83
all 4005
imp 4006 83
imp 4007 83
all 4008
imp 4009 83
= 4003 3866
imp 4011 83
all 4012
imp 4013 83
imp 4014 83
all 4015
imp 4016 83
imp 3873 4017
imp 4010 4018
all 4019
spec 3955 111 3956
spec 4020 17 4021
spec 4002 1 4022
mp 739 4023 1014
+ 17 729
= 4025 732
imp 4026 83
all 4027
imp 4028 83
imp 4029 83
all 4030
imp 4031 83
= 1581 3850
imp 4033 83
all 4034
imp 4035 83
imp 4036 83
all 4037
imp 4038 83
+ 111 1582
= 3972 4040
imp 4041 83
all 4042
imp 4043 83
imp 4044 83
all 4045
imp 4046 83
imp 4039 4047
+ 17 3419
= 4049 3907
imp 4050 83
all 4051
imp 4052 83
imp 4053 83
all 4054
imp 4055 83
imp 3873 4056
all 4057
spec 464 126 1014
spec 4058 1 4059
spec 4048 17 4060
imp 3321 307
= 3349 126
imp 4063 83
all 4064
imp 4065 83
imp 4066 83
imp 3348 4067
imp 4068 83
imp 3327 4069
imp 4070 83
imp 4062 4071
imp 4072 83
= 3972 3985
imp 4074 83
all 4075
imp 4076 83
imp 4077 83
all 4078
imp 4079 83
imp 4073 4080
spec 1825 126 1826
spec 4081 1 4082
mp 727 4083 1014
mp 4032 4061 4084
mp 3023 4024 4085
mp 1617 3984 4086
mp 3016 3880 4087
mp 711 1014 1014
intro 4089
intro 4090
mp 713 1014 4091
intro 4092
dne 4093
= 0 126
imp 4095 83
= 2 471
imp 4097 83
all 4098
imp 4099 83
spec 3762 126 3763
spec 96 126 1014
mp 4100 4101 4102
subst 190 0 126 1014 1994
mp 692 1014 4104
intro 4105
mp 4096 4103 4106
mp 698 4094 4107
mp 702 1014 1014
intro 4109
intro 4110
mp 709 4108 4111
intro 4112
dne 4113
mp 702 4088 4114
mp 724 1014 1014
intro 4116
intro 4117
mp 726 1014 4118
intro 4119
dne 4120
mp 698 4121 4107
mp 506 1014 1014
intro 4123
intro 4124
mp 722 4122 4125
intro 4126
dne 4127
mp 506 4115 4128
mp 103 1014 4129
intro 4130
mp 715 1014 1014
intro 4132
intro 4133
mp 726 1014 4134
intro 4135
dne 4136
mp 692 4137 1014
subst 355 1 17 4138 1336
+ 471 675
+ 126 48
= 4140 4141
imp 4142 83
all 4143
imp 4144 83
imp 4145 83
all 4146
imp 4147 83
imp 4148 3576
imp 3576 4148
imp 4150 83
imp 4149 4151
+ 728 675
= 4153 677
imp 4154 83
all 4155
imp 4156 83
imp 4157 83
all 4158
imp 4159 83
imp 4160 3606
imp 3606 4160
imp 4162 83
imp 4161 4163
imp 4164 83
spec 690 111 1014
spec 4165 17 4166
mp 4149 1014 1014
intro 4168
intro 4169
mp 4152 4167 4170
intro 4171
dne 4172
+ 728 69
+ 471 70
= 4174 4175
imp 4176 83
all 4177
imp 4178 83
imp 4179 83
all 4180
imp 4181 83
subst 4182 126 0 1014 1014
mp 4148 4173 4183
subst 3606 17 1 4139 4184
mp 694 1014 1014
intro 4186
intro 4187
mp 713 1014 4188
intro 4189
dne 4190
mp 692 4191 1014
subst 513 111 1 4185 4192
mp 103 1014 4193
intro 4194
mp 3848 4131 4195
intro 4196
dne 4197
intro 4198
mp 740 1014 4199
= 3009 732
imp 4201 83
all 4202
imp 4203 83
imp 4204 83
all 4205
imp 4206 83
= 730 3001
imp 4208 83
all 4209
imp 4210 83
imp 4211 83
all 4212
imp 4213 83
= 3897 3363
imp 4215 83
all 4216
imp 4217 83
imp 4218 83
all 4219
imp 4220 83
imp 3857 3904
imp 4221 4222
spec 4020 5 4021
spec 4223 17 4224
= 3972 3363
imp 4226 83
all 4227
imp 4228 83
imp 4229 83
all 4230
imp 4231 83
imp 3857 4232
spec 4058 5 4059
spec 4233 111 4234
mp 3888 4235 3983
mp 4214 4225 4236
subst 327 5 1 1014 2232
subst 4080 1 5 4238 4084
mp 4207 4237 4239
intro 4240
mp 741 4200 4241
intro 4242
intro 4243
intro 4244
gen 4245
gen 4246
gen 4247
gen 4248
gen 4249
mp 751 3847 4250
intro 4251
* 0 17
+ 126 4253
= 4254 1
= 676 1
add0 17
law 4257
= 676 112
spec 49 1 1014
refl 677
law 4261
subst 4259 48 0 4260 4262
subst 4256 2476 17 4258 4263
subst 4255 677 17 4264 1014
= 1 4254
+ 111 0
add0 111
law 4268
= 4254 127
spec 49 5 1014
refl 676
law 4272
subst 4270 675 0 4271 4273
subst 4255 4267 111 4269 4274
subst 4266 676 111 4275 4273
subst 3606 676 17 4265 4276
mp 3576 1014 4277
intro 4278
gen 4279
mp 680 1014 4280
intro 4281
dne 4282
mp 37 1014 4283
intro 4284
gen 4285
mp 683 1014 4286
intro 4287
dne 4288
intro 4289
mp 685 1014 4290
+ 126 675
= 4292 677
imp 4293 83
all 4294
imp 4295 83
imp 4296 83
all 4297
imp 4298 83
+ 17 675
= 4300 677
imp 4301 83
all 4302
imp 4303 83
imp 4304 83
all 4305
imp 4306 83
spec 673 0 1014
spec 4307 5 4308
subst 4299 5 1 1014 4309
intro 4310
mp 686 4291 4311
intro 4312
gen 4313
gen 4314
mp 691 4252 4315
intro 4316
+ 5 3540
+ 5 70
= 4318 4319
imp 4320 83
all 4321
imp 4322 83
spec 670 0 1014
+ 1 3536
= 4325 4325
spec 4321 0 1014
refl 4325
law 4328
mp 4326 4327 4329
intro 4330
mp 4323 4324 4331
intro 4332
gen 4333
gen 4334
mp 674 4317 4335
intro 4336
= 3993 3363
imp 4338 83
all 4339
imp 4340 83
imp 4341 83
all 4342
+ 471 3421
= 4003 4344
imp 4345 83
all 4346
imp 4347 83
imp 4348 83
all 4349
imp 4350 83
+ 3361 3925
+ 728 3927
= 4352 4353
imp 4354 83
all 4355
imp 4356 83
imp 4357 83
all 4358
imp 4359 83
* 3361 132
+ 1234 4361
= 4362 4344
imp 4363 83
all 4364
imp 4365 83
spec 4358 134 1014
* 1234 134
+ 728 4368
* 1234 25
+ 126 4370
= 4369 4371
spec 4364 25 1014
= 4362 1
* 1234 111
+ 728 4375
+ 4376 1580
* 3361 126
+ 1234 4378
* 3361 17
+ 4379 4380
= 4381 1
* 1234 17
+ 471 4383
+ 4384 1580
+ 728 3667
+ 4386 4380
= 4387 1
+ 3993 4383
+ 728 4380
+ 4390 3667
= 4391 1
+ 3363 4383
+ 3420 3667
= 4394 1
* 1 1234
* 17 1234
+ 4397 126
+ 4396 4398
* 3361 134
+ 471 4400
= 1 4401
= 4401 1
+ 4396 4397
+ 126 4404
* 5 3361
* 111 3361
+ 4406 4407
+ 471 4408
= 4409 1
+ 126 4397
+ 4396 4411
+ 471 4407
+ 4406 4413
+ 4406 1
= 4414 4415
+ 1 471
= 1094 4417
spec 15 126 1014
spec 4418 4397 4419
refl 4412
law 4421
subst 4416 4411 4398 4420 4422
+ 471 4415
+ 4406 1094
= 4424 4425
+ 728 8
+ 5 1217
= 4427 4428
all 4429
spec 34 126 1014
spec 4430 4396 4431
spec 4426 4397 4432
subst 4410 4412 4399 4423 4433
= 4401 1094
= 4400 1
* 1234 42
* 3361 623
= 4438 1
+ 1582 4383
+ 3419 3667
= 4441 1
+ 4396 4383
+ 4406 3667
= 4444 4415
* 1 3361
= 3421 4446
spec 66 1234 1014
spec 4447 17 4448
refl 4443
law 4450
subst 4445 4383 4397 4449 4451
+ 1 3667
= 4441 4453
spec 4447 1 4448
refl 4440
law 4456
subst 4454 1582 4396 4455 4457
subst 4442 4443 4404 4452 4458
* 3361 8
+ 3419 3421
= 4460 4461
* 3662 8
+ 3925 3927
= 4463 4464
all 4465
spec 74 1234 1014
spec 4466 1 4467
spec 4462 17 4468
subst 4439 4440 4404 4459 4469
= 4400 3421
= 112 1285
spec 15 17 1014
spec 4472 1 4473
refl 4370
law 4475
subst 4471 25 42 4474 4476
subst 4436 4437 4404 4470 4477
refl 4371
law 4479
subst 4435 4370 4404 4478 4480
subst 4403 4405 4399 4434 4481
subst 4402 4371 4399 4482 4480
+ 4396 126
+ 4484 4397
+ 4406 471
+ 4486 4407
= 4487 1
+ 4486 1
= 4489 4425
* 17 3662
+ 4491 5
+ 4492 1
+ 4491 8
= 4493 4494
all 4495
spec 23 4396 1014
spec 4496 126 4497
spec 4490 4397 4498
subst 4488 4412 4399 4423 4499
+ 4484 4383
+ 4486 3667
= 4502 4489
refl 4501
law 4504
subst 4503 4383 4397 4449 4505
= 4394 4453
= 3420 1
+ 126 4396
spec 4418 4396 4419
= 3420 1094
refl 3363
law 4512
subst 4511 1582 4396 4455 4513
subst 4508 4509 4484 4510 4514
refl 4393
law 4516
subst 4507 3363 4484 4515 4517
subst 4395 4501 4485 4506 4518
subst 4395 4485 4399 4500 4519
subst 4395 4399 4371 4483 4520
= 4391 4453
refl 4389
law 4523
subst 4522 3993 3363 1014 4524
subst 4392 4393 4371 4521 4525
* 5 1234
+ 4397 471
+ 4527 4528
= 1 4391
+ 4527 471
+ 4531 4397
* 17 3361
+ 4533 728
+ 4534 4407
= 4535 1
+ 471 4397
+ 4527 4537
+ 728 4407
+ 4533 4539
+ 4533 1
= 4540 4541
+ 1 728
= 1217 4543
spec 15 471 1014
spec 4544 4397 4545
refl 4538
law 4547
subst 4542 4537 4528 4546 4548
+ 4534 1
+ 4533 1217
= 4550 4551
* 111 3662
+ 4553 5
+ 4554 1
+ 4553 8
= 4555 4556
all 4557
spec 23 4527 1014
spec 4558 471 4559
spec 4552 4397 4560
subst 4536 4538 4529 4549 4561
+ 4531 4383
+ 4534 3667
= 4564 4550
refl 4563
law 4566
subst 4565 4383 4397 4449 4567
= 4390 1
+ 471 4527
spec 4544 4527 4545
= 4390 1217
spec 4447 5 4448
refl 3993
law 4574
subst 4572 1580 4527 4573 4575
subst 4569 4570 4531 4571 4576
subst 4522 3993 4531 4577 4524
subst 4392 4563 4532 4568 4578
subst 4392 4532 4529 4562 4579
subst 4530 4389 4529 4580 4524
+ 4528 4527
+ 4407 728
+ 4583 4533
= 4584 1
+ 4397 4531
+ 4407 4541
+ 4407 1
+ 4533 4588
= 4587 4589
* 126 3662
+ 4591 8
+ 4591 1
+ 5 4593
= 4592 4594
all 4595
spec 34 4397 1014
spec 4596 4527 4597
spec 4590 471 4598
+ 4397 4570
+ 728 4533
+ 4407 4601
= 4602 4588
refl 4600
law 4604
subst 4603 4570 4531 4571 4605
+ 4583 1
+ 4407 1217
= 4607 4608
+ 4591 5
+ 4610 1
= 4611 4592
all 4612
spec 23 4397 1014
spec 4613 471 4614
spec 4609 4527 4615
subst 4585 4600 4586 4606 4616
subst 4585 4586 4529 4599 4617
+ 4528 1580
+ 4583 4380
= 4620 4607
refl 4619
law 4622
subst 4621 1580 4527 4573 4623
+ 1 4380
= 4387 4625
= 4386 1
= 4386 1217
refl 4384
law 4629
subst 4628 4383 4397 4449 4630
subst 4627 4537 4528 4546 4631
refl 4385
law 4633
subst 4626 4384 4528 4632 4634
subst 4388 4619 4582 4624 4635
subst 4388 4582 4529 4618 4636
subst 4388 4529 4389 4581 4637
subst 4388 4389 4371 4526 4638
= 4381 4625
refl 4377
law 4641
subst 4640 4376 4384 1014 4642
subst 4382 4385 4371 4639 4643
* 111 1234
+ 4645 728
+ 4527 4646
= 1 4381
+ 4646 4527
* 126 3361
+ 4650 1234
+ 4651 4533
= 4652 1
+ 4527 728
+ 4645 4654
+ 4650 4541
+ 4650 1
+ 4533 4657
= 4656 4658
* 471 3662
+ 4660 8
+ 4660 1
+ 5 4662
= 4661 4663
all 4664
spec 34 4645 1014
spec 4665 4527 4666
spec 4659 728 4667
+ 728 4527
+ 4645 4669
+ 1234 4533
+ 4650 4671
= 4672 4657
+ 1 1234
= 1241 4674
spec 15 728 1014
spec 4675 4527 4676
refl 4670
law 4678
subst 4673 4669 4654 4677 4679
+ 4651 1
+ 4650 1241
= 4681 4682
+ 4660 5
+ 4684 1
= 4685 4661
all 4686
spec 23 4645 1014
spec 4687 728 4688
spec 4683 4527 4689
subst 4653 4670 4655 4680 4690
subst 4653 4655 4647 4668 4691
+ 4646 1580
+ 4651 4380
= 4694 4681
refl 4693
law 4696
subst 4695 1580 4527 4573 4697
= 4379 1
+ 728 4645
spec 4675 4645 4676
= 4379 1241
spec 4447 111 4448
refl 4376
law 4704
subst 4702 4375 4645 4703 4705
subst 4699 4700 4646 4701 4706
subst 4640 4376 4646 4707 4642
subst 4382 4693 4649 4698 4708
subst 4382 4649 4647 4692 4709
subst 4648 4377 4647 4710 4642
+ 4527 4645
+ 728 4712
+ 4533 4650
+ 1234 4714
= 4715 1
+ 4527 4700
+ 1234 4650
+ 4533 4718
= 4719 4541
refl 4717
law 4721
subst 4720 4700 4646 4701 4722
+ 1234 4541
+ 4533 1241
= 4724 4725
+ 3361 8
+ 3361 1
+ 5 4728
= 4727 4729
all 4730
spec 34 728 1014
spec 4731 4527 4732
spec 4726 4645 4733
subst 4716 4717 4647 4723 4734
= 4362 1241
= 4361 1
* 1234 623
* 3361 561
= 4739 1
+ 1580 4375
+ 4380 4378
= 4742 1
+ 4527 4375
+ 4533 4378
= 4745 4541
refl 4744
law 4747
subst 4746 4375 4645 4703 4748
+ 1 4378
= 4742 4750
refl 4741
law 4752
subst 4751 1580 4527 4573 4753
subst 4743 4744 4712 4749 4754
* 3361 25
+ 4380 3421
= 4756 4757
spec 4466 5 4467
spec 4758 111 4759
subst 4740 4741 4712 4755 4760
= 4361 3421
+ 1 126
= 127 4763
spec 15 111 1014
spec 4764 5 4765
refl 4368
law 4767
subst 4762 134 623 4766 4768
subst 4737 4738 4712 4761 4769
refl 4369
law 4771
subst 4736 4368 4712 4770 4772
subst 4374 4713 4647 4735 4773
subst 4374 4647 4377 4711 4774
subst 4374 4377 4371 4644 4775
mp 4372 4373 4776
intro 4777
mp 4366 4367 4778
intro 4779
mp 4360 1014 4780
intro 4781
gen 4782
mp 4340 1014 4783
intro 4784
dne 4785
mp 4351 1014 4786
intro 4787
gen 4788
mp 4343 1014 4789
intro 4790
dne 4791
mp 4221 1014 4792
intro 4793
gen 4794
mp 578 1014 4795
intro 4796
dne 4797
mp 4214 1014 4798
intro 4799
gen 4800
mp 581 1014 4801
intro 4802
dne 4803
intro 4804
intro 4805
gen 4806
gen 4807
gen 4808
gen 4809
mp 664 4337 4810
intro 4811
imp 983 513
imp 120 4813
spec 213 5 1014
spec 4814 1 4815
+ 5 126
= 492 4817
imp 4818 83
all 4819
imp 4820 83
imp 4821 120
imp 658 4822
+ 5 471
= 168 4824
imp 4825 83
all 4826
imp 4827 83
imp 4828 107
imp 3016 4829
all 4830
spec 631 17 1014
spec 4831 5 4832
spec 4823 1 4833
mp 452 4834 1014
= 112 623
imp 4836 83
all 4837
imp 4838 83
= 127 5
imp 4840 83
all 4841
imp 4842 83
imp 4843 2653
imp 3250 4844
= 470 17
imp 4846 83
all 4847
imp 4848 83
imp 107 3098
imp 4849 4850
all 4851
spec 124 6 1014
spec 4852 17 4853
spec 4845 42 4854
mp 636 4855 1014
spec 4837 1 1014
mp 2469 4857 4474
intro 4858
mp 4839 4856 4859
mp 627 4835 4860
mp 107 4816 4861
= 7 564
imp 4863 83
all 4864
imp 4865 83
= 168 4817
imp 4867 83
all 4868
imp 4869 83
imp 4870 107
imp 651 4871
spec 4831 1 4832
spec 4872 5 4873
+ 126 565
= 3163 4875
imp 4876 83
all 4877
imp 4878 83
imp 4879 83
all 4880
imp 4881 83
imp 658 4882
= 4025 3001
imp 4884 83
all 4885
imp 4886 83
imp 4887 83
all 4888
imp 4889 83
imp 3016 4890
all 4891
spec 464 17 1014
spec 4892 5 4893
spec 4883 1 4894
mp 452 4895 1014
mp 461 4874 4896
= 112 564
imp 4898 83
all 4899
imp 4900 83
imp 4843 185
imp 2966 4902
+ 5 17
imp 107 2653
imp 2962 4905
all 4906
spec 124 192 1014
spec 4907 17 4908
spec 4903 4904 4909
mp 249 4910 1014
= 18 4904
spec 4899 5 1014
spec 4472 5 4473
mp 4912 4913 4914
intro 4915
mp 4901 4911 4916
mp 4866 4897 4917
mp 203 4862 4918
intro 4919
intro 4920
intro 4921
gen 4922
gen 4923
gen 4924
mp 642 4812 4925
intro 4926
= 168 17
imp 4928 83
all 4929
imp 4930 83
spec 180 5 1014
+ 623 1
= 4933 17
imp 4934 83
all 4935
imp 4936 83
= 492 561
imp 4938 83
all 4939
imp 4940 83
+ 561 1
= 4942 5
imp 4943 83
all 4944
imp 4945 83
imp 4946 2653
imp 4941 4947
spec 4852 42 4853
spec 4948 5 4949
mp 627 4950 1014
imp 185 4946
imp 651 4952
+ 17 471
+ 4954 1
= 4955 5
imp 4956 83
all 4957
imp 4958 83
imp 185 4959
imp 3016 4960
all 4961
spec 621 17 1014
spec 4962 1 4963
spec 4953 5 4964
mp 461 4965 4896
imp 1947 249
spec 467 5 1014
spec 4967 1 4968
mp 199 4969 1014
mp 332 4966 4970
mp 4937 4951 4971
mp 4931 4932 4972
intro 4973
dne 4974
intro 4975
intro 4976
gen 4977
gen 4978
gen 4979
mp 632 4927 4980
intro 4981
= 25 167
imp 4983 83
all 4984
imp 4985 83
= 112 227
imp 4987 83
all 4988
imp 4989 83
imp 2653 120
imp 4990 4991
imp 107 4843
imp 992 4993
all 4994
spec 124 5 1014
spec 4995 6 4996
spec 4992 1 4997
spec 101 5 1014
mp 4986 4998 4999
mp 185 5000 1014
+ 111 126
+ 5002 1
= 5003 17
imp 5004 83
all 5005
imp 5006 83
= 158 17
imp 5008 83
all 5009
imp 5010 83
= 5003 134
imp 5012 83
all 5013
imp 5014 83
+ 126 471
+ 5016 1
= 5017 132
imp 5018 83
all 5019
imp 5020 83
= 133 5
imp 5022 83
all 5023
imp 5024 83
= 5017 5
imp 5026 83
all 5027
imp 5028 83
imp 5025 5029
imp 5021 5030
+ 471 728
+ 5032 1
= 5033 17
imp 5034 83
all 5035
imp 5036 83
= 5033 5
imp 5038 83
all 5039
imp 5040 83
imp 107 5041
imp 5037 5042
all 5043
spec 124 564 1014
spec 5044 25 5045
spec 5031 5 5046
= 112 111
imp 5048 83
all 5049
imp 5050 83
= 127 126
imp 5052 83
all 5053
imp 5054 83
= 5017 1214
imp 5056 83
all 5057
imp 5058 83
imp 1303 5059
imp 5055 5060
= 1094 471
imp 5062 83
all 5063
imp 5064 83
+ 1562 1
+ 471 5
= 5066 5067
imp 5068 83
all 5069
imp 5070 83
imp 107 5071
imp 5065 5072
all 5073
= 1217 111
imp 5075 83
all 5076
imp 5077 83
+ 728 17
+ 5079 1
= 5080 134
imp 5081 83
all 5082
imp 5083 83
imp 107 5084
imp 5078 5085
all 5086
all 5087
spec 143 17 1014
spec 5088 17 5089
spec 5074 111 5090
spec 5061 1 5091
spec 91 17 1014
mp 5051 5092 5093
imp 191 1303
imp 1574 5095
spec 559 111 1014
spec 5096 1 5097
mp 928 5098 1620
mp 191 5099 1014
mp 4843 5094 5100
mp 5015 5047 5101
= 134 1
imp 5103 5025
spec 109 25 1014
spec 5104 5 5105
mp 104 5106 1014
mp 5011 5102 5107
intro 5108
= 111 1
imp 5110 83
imp 3098 5111
spec 188 17 1014
spec 5112 5 5113
mp 2962 5114 1014
= 4267 1
= 4267 112
subst 355 1 0 1014 1336
refl 2476
law 5119
subst 5117 0 1 5118 5120
subst 5116 25 5 1014 5121
= 1 4267
subst 5123 2476 17 4258 5120
subst 5110 2476 5 5122 5124
mp 37 5115 5125
intro 5126
mp 191 5109 5127
mp 5007 1014 5128
intro 5129
gen 5130
mp 106 5001 5131
intro 5132
dne 5133
intro 5134
intro 5135
gen 5136
gen 5137
gen 5138
mp 622 4982 5139
intro 5140
imp 3463 928
spec 440 17 1014
spec 5142 1 5143
+ 596 442
+ 4267 444
= 5145 5146
imp 5147 83
all 5148
imp 5149 83
imp 5150 83
all 5151
imp 5152 83
+ 564 562
+ 2476 565
= 5154 5155
imp 5156 83
all 5157
imp 5158 83
imp 5159 83
all 5160
imp 5161 83
= 643 3264
imp 5163 83
all 5164
imp 5165 83
imp 5166 83
all 5167
imp 5168 83
imp 5162 5169
+ 561 729
+ 564 731
= 5171 5172
imp 5173 83
all 5174
imp 5175 83
imp 5176 83
all 5177
imp 5178 83
imp 5179 3008
all 5180
+ 561 1580
+ 564 1582
= 5182 5183
imp 5184 83
all 5185
imp 5186 83
imp 5187 83
all 5188
imp 5189 83
= 3849 4040
imp 5191 83
all 5192
imp 5193 83
imp 5194 83
all 5195
imp 5196 83
imp 5190 5197
all 5198
all 5199
spec 586 17 1014
spec 5200 1 5201
spec 5181 0 5202
spec 5170 5 5203
+ 126 111
+ 5205 562
= 5206 644
imp 5207 83
all 5208
imp 5209 83
imp 5210 83
all 5211
imp 5212 83
= 1 2476
refl 1982
law 5215
subst 5214 1982 5 2480 5216
refl 8
law 5218
spec 4883 8 4894
mp 604 5220 1014
subst 4882 8 8 5219 5221
subst 5213 5 1982 5217 5222
mp 5153 5204 5223
mp 3151 5144 5224
intro 5225
mp 605 1014 5226
= 5145 454
imp 5228 83
all 5229
imp 5230 83
imp 5231 83
all 5232
imp 5233 83
+ 5205 565
= 3163 5235
imp 5236 83
all 5237
imp 5238 83
imp 5239 83
all 5240
imp 5241 83
imp 5213 5242
spec 4892 8 4893
spec 5243 5 5244
+ 126 0
+ 5246 565
= 3163 5247
imp 5248 83
all 5249
imp 5250 83
imp 5251 83
all 5252
imp 5253 83
imp 5169 5162
imp 3008 5179
all 5256
imp 5197 5190
all 5258
all 5259
spec 591 17 1014
spec 5260 1 5261
spec 5257 0 5262
spec 5255 5 5263
spec 3464 1 3465
mp 415 5265 1014
mp 3151 5264 5266
subst 5254 8 8 5219 5267
subst 5213 1982 5 2480 5268
mp 5234 5245 5269
intro 5270
mp 606 5227 5271
intro 5272
gen 5273
gen 5274
gen 5275
mp 612 5141 5276
intro 5277
= 443 3144
imp 5279 83
all 5280
imp 5281 83
imp 5282 83
all 5283
imp 5284 83
* 111 0
+ 17 5286
= 5287 427
imp 5288 83
all 5289
imp 5290 83
spec 5283 0 1014
= 4318 2915
spec 5289 1 1014
= 5287 1
= 147 1
+ 0 147
= 1 5297
= 5297 1
+ 0 2595
spec 3 2595 1014
= 5297 2
* 1 111
= 309 5303
spec 66 17 1014
spec 5304 1 5305
refl 2915
law 5307
subst 5302 70 2595 5306 5308
subst 5299 5300 2595 5301 5309
subst 5298 2915 2595 5310 5308
subst 5296 2595 2915 5311 5306
= 1 147
refl 70
law 5314
subst 5313 70 5 1014 5315
subst 513 70 2915 5312 5316
= 5287 25
mul0 17
law 5319
refl 4318
law 5321
subst 5318 3540 0 5320 5322
subst 5295 1982 5 2480 5323
subst 5295 5 2915 5317 5324
mp 5293 5294 5325
intro 5326
mp 5291 5292 5327
intro 5328
mp 5285 1014 5329
intro 5330
gen 5331
mp 437 1014 5332
intro 5333
dne 5334
intro 5335
gen 5336
gen 5337
mp 595 5278 5338
intro 5339
+ 111 471
+ 5341 729
+ 5002 731
= 5342 5343
imp 5344 83
all 5345
imp 5346 83
imp 5347 83
all 5348
imp 5349 83
+ 126 728
+ 5351 1580
+ 5016 1582
= 5352 5353
imp 5354 83
all 5355
imp 5356 83
imp 5357 83
all 5358
imp 5359 83
* 728 17
+ 5341 5361
= 5362 5343
imp 5363 83
all 5364
imp 5365 83
spec 5358 5 1014
spec 5364 1 1014
= 5362 1
+ 17 574
+ 471 5361
+ 111 5371
= 5372 1
+ 17 575
+ 111 3000
= 5375 1
* 1 471
+ 5377 564
+ 5002 729
= 1 5379
= 5379 1
+ 564 5377
* 5 728
+ 5002 5383
= 5384 1
+ 5377 111
+ 17 5386
+ 5383 1
+ 111 5388
+ 5383 112
= 5389 5390
+ 126 8
+ 5 127
= 5392 5393
all 5394
spec 34 17 1014
spec 5395 5377 5396
spec 5391 111 5397
+ 111 5377
+ 17 5399
+ 126 5383
+ 111 5401
= 5402 112
spec 4764 5377 4765
refl 5400
law 5405
subst 5403 5399 5386 5404 5406
+ 111 127
= 5003 5408
+ 1214 1
= 5410 5392
all 5411
spec 23 17 1014
spec 5412 111 5413
spec 5409 5377 5414
subst 5385 5400 5387 5407 5415
subst 5385 5387 5378 5398 5416
= 5379 5003
* 1 728
= 731 5419
spec 66 471 1014
spec 5420 1 5421
refl 566
law 5423
subst 5418 565 5377 5422 5424
subst 5381 5382 5378 5417 5425
subst 5380 566 5378 5426 5424
= 5375 112
= 3000 1
= 3000 127
refl 575
law 5431
subst 5430 565 5377 5422 5432
subst 5429 5399 5386 5404 5433
refl 5374
law 5435
subst 5428 575 5386 5434 5436
subst 5376 5387 5378 5398 5437
subst 5376 5378 566 5427 5438
= 5372 112
refl 5370
law 5441
subst 5440 574 575 1014 5442
subst 5373 5374 566 5439 5443
* 5 471
+ 5445 561
= 1 5372
+ 5445 126
+ 17 5448
* 17 728
+ 5450 1
+ 111 5451
+ 5450 112
= 5452 5453
spec 5395 5445 5396
spec 5454 126 5455
= 5371 1
+ 126 5445
spec 4418 5445 4419
= 5371 1094
spec 5420 5 5421
refl 574
law 5462
subst 5460 562 5445 5461 5463
subst 5457 5458 5448 5459 5464
subst 5440 574 5448 5465 5442
subst 5373 5449 5446 5456 5466
subst 5447 5370 5446 5467 5442
+ 561 5445
+ 5341 5450
= 5470 1
+ 17 5458
+ 471 5450
+ 111 5473
= 5474 112
refl 5472
law 5476
subst 5475 5458 5448 5459 5477
+ 5341 1
+ 111 1094
= 5479 5480
spec 5412 126 5413
spec 5481 5445 5482
subst 5471 5472 5449 5478 5483
subst 5471 5449 5446 5456 5484
= 5362 5479
refl 563
law 5487
subst 5486 562 5445 5461 5488
subst 5369 5469 5446 5485 5489
subst 5369 5446 5370 5468 5490
subst 5369 5370 566 5444 5491
mp 567 5368 5492
intro 5493
mp 5366 5367 5494
intro 5495
mp 5360 1014 5496
intro 5497
gen 5498
mp 578 1014 5499
intro 5500
dne 5501
mp 5350 1014 5502
intro 5503
gen 5504
mp 581 1014 5505
intro 5506
dne 5507
intro 5508
gen 5509
gen 5510
gen 5511
gen 5512
mp 592 5340 5513
intro 5514
= 5371 732
imp 5516 83
all 5517
imp 5518 83
spec 3990 5 1014
spec 5517 1 1014
= 5370 5374
+ 1 5371
+ 1 3000
= 5523 5524
= 5371 3000
imp 5525 5526
+ 1 4376
= 5528 13
= 4376 5
imp 5529 5530
all 5531
spec 46 574 1014
spec 5532 575 5533
spec 5527 17 5534
= 1 5375
subst 5536 5374 5378 5438 5436
subst 5381 5378 5374 5537 5426
subst 5369 566 5374 5538 1014
= 1 5362
subst 5540 563 5446 5490 5488
subst 5373 5446 563 5541 5467
subst 5373 563 5374 5539 5542
mp 5522 5535 5543
mp 576 5521 5544
intro 5545
mp 5519 5520 5546
intro 5547
mp 3992 1014 5548
intro 5549
gen 5550
mp 569 1014 5551
intro 5552
dne 5553
mp 739 1014 5554
intro 5555
gen 5556
mp 572 1014 5557
intro 5558
dne 5559
intro 5560
gen 5561
gen 5562
gen 5563
gen 5564
mp 587 5515 5565
intro 5566
+ 147 1
= 5568 17
imp 5569 83
all 5570
imp 5571 83
= 112 147
imp 5573 83
all 5574
imp 5575 83
= 127 145
imp 5577 83
all 5578
imp 5579 83
= 146 5
imp 5581 83
all 5582
imp 5583 83
imp 5584 4843
imp 5580 5585
imp 107 1303
imp 1098 5587
all 5588
spec 124 17 1014
spec 5589 70 5590
spec 5586 5 5591
= 127 442
imp 5593 83
all 5594
imp 5595 83
imp 219 5596
spec 555 17 1014
spec 5597 1 5598
spec 3762 1 3763
spec 96 1 1014
mp 96 5600 5601
subst 190 0 1 1014 1994
mp 190 1014 5603
intro 5604
mp 2874 5602 5605
mp 219 5599 5606
mp 5576 5592 5607
imp 5296 5584
spec 109 70 1014
spec 5609 5 5610
mp 435 5611 1014
mp 5572 5608 5612
intro 5613
= 147 309
subst 5615 1 0 1014 5315
subst 5296 3540 0 5320 5616
subst 513 70 0 5617 5316
mp 265 1014 5618
intro 5619
mp 191 5614 5620
mp 116 1014 5621
intro 5622
gen 5623
mp 437 1014 5624
intro 5625
dne 5626
intro 5627
intro 5628
gen 5629
gen 5630
mp 560 5567 5631
intro 5632
* 17 51
+ 5634 1
= 5635 69
imp 5636 83
all 5637
imp 5638 83
= 25 5634
imp 5640 83
all 5641
imp 5642 83
* 111 51
= 112 5644
imp 5645 83
all 5646
imp 5647 83
+ 5644 1
= 5649 5
imp 5650 83
all 5651
imp 5652 83
imp 5653 120
imp 5648 5654
* 5 51
spec 4995 5656 4996
spec 5655 59 5657
= 5 5656
imp 513 120
spec 109 5 1014
spec 5660 5656 5661
= 1 5634
spec 53 5 1014
refl 5656
law 5665
subst 5663 5656 5 5664 5666
mp 5659 5662 5667
mp 5643 5658 5668
= 25 17
imp 5670 83
all 5671
imp 5672 83
= 5649 147
imp 5674 83
all 5675
imp 5676 83
imp 219 5677
imp 5051 5678
= 146 442
imp 5680 83
all 5681
imp 5682 83
imp 107 5683
imp 5055 5684
all 5685
= 1094 111
imp 5687 83
all 5688
imp 5689 83
+ 3595 1
= 5691 147
imp 5692 83
all 5693
imp 5694 83
imp 107 5695
imp 5690 5696
all 5697
all 5698
spec 156 5 1014
spec 5699 5 5700
spec 5686 51 5701
spec 5679 1 5702
spec 91 5 1014
mp 5673 5703 5704
mp 219 5705 1014
mp 5639 5669 5706
intro 5707
gen 5708
gen 5709
mp 556 5633 5710
intro 5711
= 5568 126
imp 5713 83
imp 274 5714
imp 5715 83
imp 5716 83
all 5717
imp 5718 83
imp 270 5719
imp 5720 83
imp 3193 5721
imp 5722 83
imp 5723 83
all 5724
imp 2197 83
imp 249 5726
imp 5727 83
imp 5728 83
all 5729
imp 5730 83
imp 297 5731
imp 5732 83
imp 293 5733
imp 5734 83
imp 5735 83
all 5736
imp 5737 83
spec 305 17 1014
spec 5738 5 5739
= 443 3176
imp 5741 83
all 5742
imp 5743 83
imp 5744 83
all 5745
imp 5746 83
spec 5745 1 1014
+ 111 3540
= 4319 5749
spec 540 0 1014
= 426 1
+ 147 17
= 5753 1
+ 126 5286
= 1 5755
= 5755 1
= 5755 127
refl 5749
law 5759
subst 5758 3540 0 5320 5760
subst 5757 4267 111 4269 5761
subst 5756 5749 111 5762 5760
= 146 471
imp 5764 83
imp 506 5765
imp 5766 83
imp 5767 83
all 5768
imp 5769 83
imp 3217 5770
imp 5771 83
imp 3511 5772
imp 5773 83
imp 3212 1803
= 3218 471
imp 5776 83
all 5777
imp 5778 83
imp 5779 83
imp 274 5780
imp 5781 83
imp 3217 5782
imp 5783 83
imp 5775 5784
imp 5785 83
imp 5786 5713
imp 5774 5787
imp 692 265
= 5691 728
imp 5790 83
imp 3348 5791
imp 5792 83
imp 5793 83
all 5794
imp 5795 83
imp 698 5796
imp 5797 83
imp 5789 5798
imp 5799 83
imp 692 2184
= 716 728
imp 5802 83
all 5803
imp 5804 83
imp 5805 83
imp 506 5806
imp 5807 83
imp 698 5808
imp 5809 83
imp 5801 5810
imp 5811 83
imp 5812 508
imp 5800 5813
all 5814
= 276 1234
imp 5816 83
imp 274 5817
imp 5818 83
imp 5819 83
all 5820
imp 5821 83
imp 270 5822
imp 5823 83
imp 266 5824
imp 5825 83
= 1 728
imp 264 5827
= 310 1234
imp 5829 83
all 5830
imp 5831 83
imp 5832 83
imp 249 5833
imp 5834 83
imp 270 5835
imp 5836 83
imp 5828 5837
imp 5838 83
= 250 728
imp 5839 5840
imp 5826 5841
all 5842
all 5843
spec 536 111 1014
spec 5844 17 5845
spec 5815 1 5846
spec 5788 5 5847
mp 5723 5848 1014
mp 764 5849 1014
subst 5754 111 5749 5763 5850
+ 2595 5
= 1 5753
= 5753 42
refl 333
law 5855
subst 5854 70 2595 5306 5856
subst 5853 333 5852 5857 5856
+ 5 2595
spec 2469 2595 2470
= 426 25
refl 4319
law 5862
subst 5861 70 2595 5306 5863
subst 5752 5859 5852 5860 5864
subst 5752 5852 333 5858 5865
subst 5752 333 5749 5851 5866
mp 5750 5751 5867
intro 5868
mp 542 5748 5869
intro 5870
mp 5747 1014 5871
intro 5872
gen 5873
mp 5725 5740 5874
intro 5875
dne 5876
intro 5877
gen 5878
gen 5879
gen 5880
mp 549 5712 5881
intro 5882
imp 3212 264
+ 497 1
= 5885 471
imp 5886 83
imp 506 5887
imp 5888 83
imp 5889 83
all 5890
imp 5891 83
imp 3217 5892
imp 5893 83
imp 5884 5894
imp 5895 83
imp 5786 280
imp 5896 5897
imp 3217 5898
imp 5812 511
imp 5800 5900
imp 698 5901
all 5902
imp 5840 83
imp 249 5904
imp 5905 83
imp 5839 5906
imp 5826 5907
imp 270 5908
all 5909
all 5910
spec 530 111 1014
spec 5911 17 5912
spec 5903 5 5913
spec 5899 1 5914
mp 270 5915 3814
mp 287 5916 1014
mp 321 5917 1014
mp 251 1014 1014
intro 5919
intro 5920
mp 253 5918 5921
intro 5922
dne 5923
mp 251 1014 5924
intro 5925
+ 275 5
= 5927 1
spec 3 1 1014
= 5927 13
= 275 1
= 275 2595
refl 69
law 5933
subst 5932 17 0 1014 5934
subst 5931 675 0 4271 5935
refl 250
law 5937
subst 5930 69 0 5936 5938
subst 5928 2 1 5929 5939
subst 5928 1 111 3825 5940
mp 251 1014 5941
intro 5942
mp 3566 5926 5943
intro 5944
dne 5945
intro 5946
intro 5947
gen 5948
gen 5949
gen 5950
gen 5951
mp 537 5883 5952
intro 5953
mp 284 1014 1014
intro 5955
intro 5956
mp 286 1014 5957
intro 5958
dne 5959
mp 270 5960 1014
= 5927 126
imp 5962 83
imp 2966 5963
imp 5964 83
* 471 126
+ 5966 1
= 5967 728
imp 5968 83
imp 3348 5969
imp 5970 83
= 5 17
imp 5972 83
imp 5110 5973
+ 497 5
= 5975 471
imp 5976 83
imp 702 5977
imp 5978 83
+ 5966 17
= 5980 728
imp 5981 83
imp 3861 5982
imp 5983 83
imp 3605 3657
imp 5984 5985
= 470 1234
imp 5987 83
all 5988
imp 5989 83
* 728 471
+ 5991 111
= 5992 1234
imp 5993 83
imp 5990 5994
imp 5995 83
= 471 5
imp 5997 5111
imp 5998 83
imp 3628 5999
imp 5996 6000
all 6001
* 1234 728
+ 6003 17
= 6004 3361
imp 6005 83
imp 3639 6006
imp 6007 83
= 728 5
imp 6009 514
imp 6010 83
imp 3654 6011
imp 6008 6012
all 6013
all 6014
spec 3686 111 3703
spec 6015 5 6016
spec 6002 1 6017
spec 5986 17 6018
mp 5979 6019 1014
mp 3578 6020 1014
mp 5972 1014 1014
intro 6022
intro 6023
mp 5974 6021 6024
intro 6025
dne 6026
subst 5971 5 17 6027 1014
intro 6028
mp 3578 6029 3719
mp 502 1014 6030
intro 6031
gen 6032
mp 3571 1014 6033
intro 6034
dne 6035
intro 6036
mp 3572 6037 3733
intro 6038
mp 2966 6039 3741
intro 6040
mp 3217 3754 1014
mp 3575 6041 6042
intro 6043
mp 277 1014 1014
intro 6045
intro 6046
mp 279 1014 6047
intro 6048
dne 6049
mp 277 6044 6050
intro 6051
mp 274 1014 1014
intro 6053
intro 6054
mp 279 1014 6055
intro 6056
dne 6057
mp 274 6052 6058
intro 6059
mp 280 6060 1014
mp 5965 1014 6061
intro 6062
gen 6063
mp 282 5961 6064
intro 6065
dne 6066
intro 6067
intro 6068
intro 6069
gen 6070
gen 6071
gen 6072
gen 6073
mp 531 5954 6074
intro 6075
= 471 192
imp 6077 83
all 6078
spec 220 126 1014
spec 3100 126 3105
mp 3090 6081 3115
intro 3717
intro 6083
mp 501 1014 6084
intro 6085
dne 6086
mp 496 6082 6087
mp 698 6080 6088
= 126 17
imp 512 83
imp 6090 6091
imp 6092 83
= 470 6
imp 6094 83
all 6095
imp 6096 83
* 192 126
+ 6098 111
= 6099 728
imp 6100 83
imp 6097 6101
imp 6102 83
* 192 17
+ 6104 5
= 6105 728
imp 6106 83
imp 172 6107
imp 6108 83
= 112 471
imp 6110 83
all 6111
imp 6112 83
= 1217 5
imp 6114 83
all 6115
imp 6116 83
= 8 728
imp 6118 83
all 6119
imp 6120 83
imp 6121 3629
imp 6117 6122
spec 213 126 1014
spec 6123 17 6124
= 492 167
imp 6126 83
all 6127
imp 6128 83
* 6 111
+ 6130 17
= 6131 1234
+ 58 126
= 6133 1234
imp 6134 1088
imp 6132 6135
imp 6129 6136
= 470 227
imp 6138 83
all 6139
imp 6140 83
* 167 5
+ 6142 111
= 6143 3361
* 167 1
+ 6145 471
= 6146 3361
imp 6147 203
imp 6144 6148
imp 6141 6149
all 6150
= 3590 469
imp 6152 83
all 6153
imp 6154 83
* 227 5
+ 6156 126
= 6157 3662
+ 232 17
= 6159 3662
imp 6160 203
imp 6158 6161
imp 6155 6162
all 6163
all 6164
= 478 3687
= 481 3687
imp 6167 203
imp 6166 6168
imp 476 6169
all 6170
all 6171
all 6172
v n11
= 478 6174
= 481 6174
imp 6176 203
imp 6175 6177
imp 476 6178
all 6179
all 6180
all 6181
all 6182
spec 490 728 1014
spec 6183 1 6184
spec 6173 5 6185
spec 6165 111 6186
spec 6151 17 6187
spec 6137 126 6188
mp 172 6189 1014
mp 6106 6190 1014
mp 6100 6191 1014
mp 5690 6125 6192
= 3590 167
imp 6194 83
all 6195
imp 6196 83
* 6 471
+ 6198 126
= 6199 1234
+ 58 17
= 6201 1234
imp 6202 6121
imp 6200 6203
imp 6197 6204
= 3613 227
imp 6206 83
all 6207
imp 6208 83
+ 6142 471
= 6210 3361
+ 6145 111
= 6212 3361
imp 6213 203
imp 6211 6214
imp 6209 6215
all 6216
s 1234
+ 6218 1
= 6219 469
imp 6220 83
all 6221
imp 6222 83
+ 6156 728
= 6224 3662
imp 6225 6161
imp 6223 6226
all 6227
all 6228
spec 6173 111 6185
spec 6229 5 6230
spec 6217 126 6231
spec 6205 17 6232
mp 6097 6233 1014
mp 6100 6234 1014
mp 6106 6235 1014
mp 6113 6193 6236
mp 6090 1014 6237
+ 6098 5
= 6099 6239
= 4763 42
imp 6241 6090
= 4417 13
imp 6243 5997
all 6244
spec 46 111 1014
spec 6245 5 6246
spec 6242 6098 6247
= 6199 1
= 1234 1
= 6131 6201
refl 126
law 6252
subst 2184 126 17 6237 6253
refl 6105
law 6255
subst 6251 17 126 6254 6256
= 1 6131
subst 6258 6105 728 1014 6256
subst 6250 6105 6239 6257 6259
subst 6249 728 6239 6260 1014
mp 6240 6248 6261
mp 512 6238 6262
intro 6263
intro 6264
mp 6106 1014 1014
intro 6266
intro 6267
mp 6108 1014 6268
intro 6269
dne 6270
mp 6106 6265 6271
intro 6272
mp 172 1014 1014
intro 6274
intro 6275
mp 6108 1014 6276
intro 6277
dne 6278
mp 172 6273 6279
intro 6280
+ 5303 17
= 6282 1234
imp 6283 83
imp 2653 6284
imp 6285 83
subst 6286 471 192 1014 1014
mp 6109 6281 6287
intro 6288
mp 6100 1014 1014
intro 6290
intro 6291
mp 6102 1014 6292
intro 6293
dne 6294
mp 6100 6289 6295
intro 6296
mp 6097 1014 1014
intro 6298
intro 6299
mp 6102 1014 6300
intro 6301
dne 6302
mp 6097 6297 6303
intro 6304
= 3590 5
imp 6306 83
all 6307
imp 6308 83
+ 5377 126
= 6310 1234
imp 6311 83
imp 6309 6312
imp 6313 83
subst 6314 471 192 1014 1014
mp 6103 6305 6315
mp 6093 1014 6316
intro 6317
gen 6318
mp 6079 6089 6319
intro 6320
dne 6321
intro 6322
intro 6323
gen 6324
gen 6325
gen 6326
gen 6327
gen 6328
gen 6329
mp 524 6076 6330
intro 6331
* 472 17
+ 6333 126
s 6334
+ 6335 1
= 6336 6334
imp 6337 83
all 6338
imp 6339 83
spec 180 478 1014
* 472 5
+ 6342 111
+ 6343 1
= 6344 6334
imp 6345 83
all 6346
imp 6347 83
= 6336 6343
imp 6349 83
all 6350
imp 6351 83
* 3612 111
+ 6353 471
s 6354
+ 6355 1
* 3612 17
+ 6357 126
= 6356 6358
imp 6359 83
all 6360
imp 6361 83
+ 6358 1
= 6363 5
imp 6364 83
all 6365
imp 6366 83
= 6356 5
imp 6368 83
all 6369
imp 6370 83
imp 6367 6371
imp 6362 6372
* 6218 126
+ 6374 728
s 6375
+ 6376 1
= 6377 17
imp 6378 83
all 6379
imp 6380 83
= 6377 5
imp 6382 83
all 6383
imp 6384 83
imp 107 6385
imp 6381 6386
all 6387
s 478
spec 124 6389 1014
spec 6388 481 6390
spec 6373 478 6391
+ 6333 472
+ 6393 1
= 6394 6343
imp 6395 83
all 6396
imp 6397 83
= 6336 6393
imp 6399 83
all 6400
imp 6401 83
+ 6353 3612
= 6356 6403
imp 6404 83
all 6405
imp 6406 83
+ 6403 1
= 6408 5
imp 6409 83
all 6410
imp 6411 83
imp 6412 6371
imp 6407 6413
+ 477 469
spec 6388 6415 6390
spec 6414 481 6416
+ 6333 469
+ 6418 1
= 6419 6393
imp 6420 83
all 6421
imp 6422 83
= 6336 6418
imp 6424 83
all 6425
imp 6426 83
+ 6353 472
= 6356 6428
imp 6429 83
all 6430
imp 6431 83
+ 6428 1
= 6433 5
imp 6434 83
all 6435
imp 6436 83
imp 6437 6371
imp 6432 6438
+ 477 227
spec 6388 6440 6390
spec 6439 6415 6441
= 6389 6440
= 6335 1
imp 6444 6371
spec 109 6389 1014
spec 6445 6440 6446
= 1 6418
addS 477 111
law 6449
refl 6440
law 6451
subst 6448 6440 6389 6450 6452
mp 6443 6447 6453
mp 6427 6442 6454
+ 6333 1
= 6456 6333
imp 6457 83
all 6458
imp 6459 83
+ 6353 1
= 6461 6353
imp 6462 83
all 6463
imp 6464 83
+ 6353 5
= 6433 6466
imp 6467 83
all 6468
imp 6469 83
imp 6309 6470
imp 6465 6471
+ 6374 1
= 6473 6374
imp 6474 83
all 6475
imp 6476 83
+ 6374 17
+ 6478 1
+ 6374 5
= 6479 6480
imp 6481 83
all 6482
imp 6483 83
imp 107 6484
imp 6477 6485
all 6486
s 3361
* 6488 471
+ 6489 1
= 6490 111
imp 6491 83
all 6492
imp 6493 83
+ 6489 17
+ 6495 1
= 6496 134
imp 6497 83
all 6498
imp 6499 83
imp 107 6500
imp 6494 6501
all 6502
all 6503
spec 143 477 1014
spec 6504 477 6505
spec 6487 227 6506
spec 6472 469 6507
spec 91 477 1014
mp 6460 6508 6509
mp 476 6510 1014
mp 6423 6455 6511
mp 6402 6417 6512
+ 6342 1
= 6514 6343
imp 6515 83
all 6516
imp 6517 83
= 6394 6342
imp 6519 83
all 6520
imp 6521 83
= 6408 6357
imp 6523 83
all 6524
imp 6525 83
+ 6357 1
= 6527 5
imp 6528 83
all 6529
imp 6530 83
imp 6531 6412
imp 6526 6532
+ 6374 6218
+ 6534 1
= 6535 17
imp 6536 83
all 6537
imp 6538 83
= 6535 5
imp 6540 83
all 6541
imp 6542 83
imp 107 6543
imp 6539 6544
all 6545
spec 124 6415 1014
spec 6546 480 6547
spec 6533 481 6548
* 472 167
+ 6550 1
= 6551 6342
imp 6552 83
all 6553
imp 6554 83
= 6394 6550
imp 6556 83
all 6557
imp 6558 83
* 3612 227
= 6408 6560
imp 6561 83
all 6562
imp 6563 83
+ 6560 1
= 6565 5
imp 6566 83
all 6567
imp 6568 83
imp 6569 6412
imp 6564 6570
* 469 6
spec 6546 6572 6547
spec 6571 480 6573
= 6415 6572
= 6393 1
imp 6576 6412
spec 109 6415 1014
spec 6577 6572 6578
= 1 6550
mulS 469 5
law 6581
refl 6572
law 6583
subst 6580 6572 6415 6582 6584
mp 6575 6579 6585
mp 6559 6574 6586
= 3590 472
imp 6588 83
all 6589
imp 6590 83
= 3613 3612
imp 6592 83
all 6593
imp 6594 83
* 3612 5
= 6565 6596
imp 6597 83
all 6598
imp 6599 83
imp 2653 6600
imp 6595 6601
= 6219 6218
imp 6603 83
all 6604
imp 6605 83
* 6218 17
+ 6607 1
* 6218 5
= 6608 6609
imp 6610 83
all 6611
imp 6612 83
imp 107 6613
imp 6606 6614
all 6615
+ 6488 1
= 6617 111
imp 6618 83
all 6619
imp 6620 83
* 6488 17
+ 6622 1
= 6623 147
imp 6624 83
all 6625
imp 6626 83
imp 107 6627
imp 6621 6628
all 6629
all 6630
spec 156 469 1014
spec 6631 469 6632
spec 6616 6 6633
spec 6602 1 6634
spec 91 469 1014
mp 6591 6635 6636
mp 185 6637 1014
mp 6555 6587 6638
mp 6522 6549 6639
= 481 481
spec 6516 17 1014
refl 481
law 6643
mp 6641 6642 6644
intro 6645
mp 6518 6640 6646
mp 6398 6513 6647
mp 6352 6392 6648
= 481 478
= 6343 1
imp 6651 6367
spec 109 481 1014
spec 6652 478 6653
= 1 6334
refl 478
law 6656
subst 6655 478 471 1014 6657
subst 6651 471 478 6658 1014
mp 6650 6654 6659
mp 6348 6649 6660
mp 6340 6341 6661
intro 6662
mp 185 6663 2687
intro 6664
dne 6665
intro 6666
intro 6667
intro 6668
gen 6669
gen 6670
gen 6671
gen 6672
gen 6673
gen 6674
mp 491 6332 6675
intro 6676
imp 355 83
spec 209 1 1014
spec 208 5 6679
mp 203 6680 1951
spec 5660 1 5661
subst 355 1 5 1014 1336
mp 103 6682 6683
mp 107 1014 6684
intro 6685
mp 6678 6681 6686
intro 6687
gen 6688
gen 6689
mp 468 6677 6690
intro 6691
= 643 4875
imp 6693 83
all 6694
imp 6695 83
imp 6696 83
all 6697
imp 6698 83
= 3000 3881
imp 6700 83
all 6701
imp 6702 83
imp 6703 83
all 6704
imp 6705 83
spec 6704 1 1014
= 445 443
spec 6694 5 1014
+ 126 3595
= 1 6710
refl 443
law 6712
subst 6711 443 445 1014 6713
mp 6708 6709 6714
intro 6715
mp 6696 6707 6716
intro 6717
mp 6706 1014 6718
intro 6719
gen 6720
mp 448 1014 6721
intro 6722
dne 6723
mp 6699 1014 6724
intro 6725
gen 6726
mp 451 1014 6727
intro 6728
dne 6729
intro 6730
gen 6731
gen 6732
gen 6733
mp 465 6692 6734
intro 6735
= 444 111
imp 6737 83
all 6738
imp 6739 83
+ 111 145
= 444 6741
imp 6742 83
all 6743
imp 6744 83
= 444 145
imp 6746 83
all 6747
imp 6748 83
= 565 1214
imp 6750 83
all 6751
imp 6752 83
= 565 126
imp 6754 83
all 6755
imp 6756 83
imp 6753 6757
imp 1574 6758
= 731 18
imp 6760 83
all 6761
imp 6762 83
= 731 17
imp 6764 83
all 6765
imp 6766 83
imp 6763 6767
imp 1594 6768
all 6769
spec 424 111 1014
spec 6770 17 6771
spec 6759 147 6772
= 147 147
spec 6747 5 1014
refl 147
law 6776
mp 6774 6775 6777
intro 6778
mp 6749 6773 6779
= 309 426
spec 6743 1 1014
= 442 1
= 1 6741
refl 426
law 6785
subst 6784 426 427 1014 6786
+ 0 442
= 1 6788
= 6788 1
+ 0 5303
spec 3 5303 1014
= 6788 2
* 1 126
= 444 6794
spec 66 111 1014
spec 6795 1 6796
refl 427
law 6798
subst 6793 309 5303 6797 6799
subst 6790 6791 5303 6792 6800
subst 6789 427 5303 6801 6799
subst 6783 5303 427 6802 6797
subst 6783 427 426 6787 6803
mp 6781 6782 6804
intro 6805
mp 6745 6780 6806
mp 6740 1014 6807
intro 6808
gen 6809
mp 430 1014 6810
intro 6811
dne 6812
mp 407 1014 6813
intro 6814
gen 6815
mp 433 1014 6816
intro 6817
dne 6818
intro 6819
gen 6820
gen 6821
mp 441 6736 6822
intro 6823
= 309 4904
imp 6825 83
all 6826
imp 6827 83
= 444 17
imp 6829 83
all 6830
imp 6831 83
= 444 18
imp 6833 83
all 6834
imp 6835 83
imp 6836 928
imp 6832 6837
= 565 17
imp 6839 83
all 6840
imp 6841 83
= 565 18
imp 6843 83
all 6844
imp 6845 83
imp 6846 1574
imp 6842 6847
all 6848
spec 419 17 1014
spec 6849 1 6850
spec 6838 5 6851
mp 415 6852 1014
spec 2469 1 2470
subst 928 8 13 6854 1014
mp 6828 6853 6855
intro 6856
intro 6857
gen 6858
gen 6859
gen 6860
mp 425 6824 6861
intro 6862
= 444 596
imp 6864 83
all 6865
= 565 111
imp 6867 83
all 6868
imp 6869 83
+ 5205 1
= 6871 126
imp 6872 83
all 6873
imp 6874 83
refl 17
law 6876
subst 307 17 0 1014 6877
spec 86 126 1014
subst 1594 0 17 6878 6879
intro 6880
= 112 0
imp 6882 83
all 6883
imp 6884 83
spec 402 17 1014
+ 0 126
= 5003 6887
imp 6888 83
all 6889
imp 6890 83
+ 0 5
= 5410 6892
imp 6893 83
all 6894
imp 6895 83
= 127 0
imp 6897 83
all 6898
imp 6899 83
imp 6896 6900
+ 5067 1
= 6902 18
imp 6903 83
all 6904
imp 6905 83
imp 6906 1098
all 6907
spec 165 17 1014
spec 6908 0 6909
spec 6901 111 6910
= 6871 6887
imp 6912 83
all 6913
imp 6914 83
= 5003 5205
imp 6916 83
all 6917
imp 6918 83
+ 471 126
= 5017 6920
imp 6921 83
all 6922
imp 6923 83
+ 6920 1
= 6925 5
imp 6926 83
all 6927
imp 6928 83
imp 6929 5029
imp 6924 6930
+ 0 111
spec 5044 596 5045
spec 6931 6932 6933
= 564 596
= 5002 1
imp 6936 5029
spec 109 564 1014
spec 6937 596 6938
= 1 5205
spec 4764 17 4765
refl 596
law 6942
subst 6940 596 564 6941 6943
mp 6935 6939 6944
mp 6919 6934 6945
= 127 6887
imp 6947 83
all 6948
imp 6949 83
= 6925 471
imp 6951 83
all 6952
imp 6953 83
imp 1303 6929
imp 6954 6955
+ 728 471
+ 6957 1
= 6958 17
imp 6959 83
all 6960
imp 6961 83
= 6958 5
imp 6963 83
all 6964
imp 6965 83
imp 107 6966
imp 6962 6967
all 6968
spec 124 596 1014
spec 6969 111 6970
spec 6956 6932 6971
mp 6875 6972 1014
= 111 6932
imp 3606 1303
spec 109 111 1014
spec 6975 6932 6976
= 1 6887
spec 3 111 1014
refl 6932
law 6980
subst 6978 6932 111 6979 6981
mp 6974 6977 6982
mp 6950 6973 6983
mp 6915 6946 6984
mp 6891 6911 6985
mp 6885 6886 6986
mp 264 6881 6987
intro 6988
= 3601 126
imp 6990 83
all 6991
imp 6992 83
= 6871 562
imp 6994 83
all 6995
imp 6996 83
= 6925 5361
imp 6998 83
all 6999
imp 7000 83
+ 5361 1
= 7002 5
imp 7003 83
all 7004
imp 7005 83
imp 7006 6929
imp 7001 7007
spec 6969 444 6970
spec 7008 111 7009
= 596 444
= 5205 1
imp 7012 6929
spec 109 596 1014
spec 7013 444 7014
= 1 562
refl 444
law 7017
subst 7016 444 596 1014 7018
mp 7011 7015 7019
mp 6997 7010 7020
= 5691 126
imp 7022 83
all 7023
imp 7024 83
= 3601 3595
imp 7026 83
all 7027
imp 7028 83
= 7002 3618
imp 7030 83
all 7031
imp 7032 83
+ 3618 1
= 7034 5
imp 7035 83
all 7036
imp 7037 83
imp 7038 7006
imp 7033 7039
+ 4375 1
= 7041 17
imp 7042 83
all 7043
imp 7044 83
= 7041 5
imp 7046 83
all 7047
imp 7048 83
imp 107 7049
imp 7045 7050
all 7051
spec 124 444 1014
spec 7052 442 7053
spec 7040 111 7054
= 1217 728
imp 7056 83
all 7057
imp 7058 83
= 7002 729
imp 7060 83
all 7061
imp 7062 83
imp 107 7063
imp 7059 7064
= 1241 1234
imp 7066 83
all 7067
imp 7068 83
+ 4383 1
= 7070 1580
imp 7071 83
all 7072
imp 7073 83
imp 107 7074
imp 7069 7075
all 7076
= 4728 111
imp 7078 83
all 7079
imp 7080 83
+ 4380 1
= 7082 147
imp 7083 83
all 7084
imp 7085 83
imp 107 7086
imp 7081 7087
all 7088
all 7089
spec 156 126 1014
spec 7090 126 7091
spec 7077 1 7092
spec 7065 5 7093
spec 91 126 1014
mp 5065 7094 7095
mp 203 7096 1951
mp 7029 7055 7097
= 442 111
= 3595 1
imp 7100 7038
spec 109 442 1014
spec 7101 111 7102
mp 7099 7103 1014
mp 7025 7098 7104
mp 6993 7021 7105
mp 6875 6989 7106
mp 6870 1014 7107
intro 7108
= 731 126
imp 7110 83
all 7111
imp 7112 83
spec 7111 1 1014
= 4875 5205
+ 1 729
= 7116 4763
= 729 126
imp 7117 7118
+ 1 4383
= 7120 13
= 4383 5
imp 7121 7122
all 7123
spec 46 565 1014
spec 7124 111 7125
spec 7119 126 7126
= 730 1
+ 3595 565
+ 3618 729
= 7130 1
* 471 25
* 728 134
= 7133 1
= 7133 731
refl 7132
law 7136
subst 7135 25 5 1014 7137
subst 7134 562 5205 1014 7138
= 1 7133
* 728 112
+ 3618 731
= 7141 7142
* 1234 8
+ 1580 1582
= 7144 7145
all 7146
spec 74 471 1014
spec 7147 17 7148
spec 7143 1 7149
subst 7140 7132 7129 7150 7137
subst 7131 7132 5205 7139 7151
= 730 7116
= 1 3618
refl 3595
law 7155
subst 7154 3595 126 1014 7156
refl 4875
law 7158
subst 7153 126 3595 7157 7159
subst 7128 7129 5205 7152 7160
mp 7115 7127 7161
mp 6867 7114 7162
intro 7163
mp 7113 1014 7164
intro 7165
gen 7166
mp 106 1014 7167
intro 7168
dne 7169
mp 6870 1014 7170
intro 7171
mp 199 7109 7172
intro 7173
dne 7174
mp 6870 1014 7175
intro 7176
gen 7177
mp 6866 1014 7178
intro 7179
dne 7180
mp 6832 1014 7181
intro 7182
gen 7183
mp 406 1014 7184
intro 7185
dne 7186
intro 7187
intro 7188
gen 7189
gen 7190
gen 7191
mp 420 6863 7192
intro 7193
spec 212 0 1984
mp 401 7195 1014
mp 96 7196 5601
intro 7197
gen 7198
mp 403 7194 7199
intro 7200
spec 1673 1 1014
subst 327 5 383 1014 2232
= 2576 1
= 2579 1
+ 1 55
= 2582 8
spec 56 1 1014
refl 7206
law 7209
subst 7207 55 1 7208 7210
+ 1 2413
= 2579 7212
refl 2453
law 7214
subst 7213 55 1 7208 7215
subst 7205 7206 383 7211 7216
spec 2454 1 2460
subst 7204 2453 383 7217 7218
= 843 64
subst 7220 353 2366 2511 2770
subst 2690 2452 383 7219 7221
subst 2690 383 5 7203 7222
mp 388 7202 7223
intro 7224
mp 1675 1014 7225
intro 7226
gen 7227
mp 386 1014 7228
intro 7229
dne 7230
intro 7231
mp 392 1014 7232
spec 870 1 1014
subst 2768 365 5 1014 2770
subst 513 365 383 7222 7235
mp 384 7234 7236
intro 7237
mp 872 1014 7238
intro 7239
gen 7240
mp 390 1014 7241
intro 7242
dne 7243
intro 7244
mp 393 7233 7245
intro 7246
gen 7247
mp 397 7201 7248
intro 7249
= 8 51
imp 7251 83
all 7252
imp 7253 83
spec 212 51 1984
spec 351 1 1014
spec 350 51 7256
mp 374 1014 1014
intro 7258
intro 7259
mp 376 1014 7260
intro 7261
dne 7262
spec 225 51 1014
mp 360 7263 7264
mp 364 1014 1014
intro 7266
intro 7267
mp 372 7265 7268
intro 7269
dne 7270
mp 364 7257 7271
mp 7254 7255 7272
mp 219 7273 5606
intro 7274
intro 7275
gen 7276
gen 7277
mp 382 7250 7278
intro 7279
+ 2472 1
= 7281 2468
imp 7282 83
all 7283
imp 7284 83
= 5410 18
imp 7286 83
all 7287
imp 7288 83
imp 7289 992
all 7290
spec 165 5 1014
spec 7291 1 7292
spec 163 51 7293
= 168 2468
imp 7295 83
all 7296
imp 7297 83
= 7281 167
imp 7299 83
all 7300
imp 7301 83
+ 111 51
+ 7303 1
= 7304 227
imp 7305 83
all 7306
imp 7307 83
= 7304 5
imp 7309 83
all 7310
imp 7311 83
imp 2653 7312
imp 7308 7313
+ 126 51
+ 7315 1
= 7316 17
imp 7317 83
all 7318
imp 7319 83
= 7316 5
imp 7321 83
all 7322
imp 7323 83
imp 107 7324
imp 7320 7325
all 7326
spec 124 2468 1014
spec 7327 6 7328
spec 7314 2573 7329
= 2468 6
imp 2474 7312
spec 109 2468 1014
spec 7332 6 7333
= 1 167
refl 6
law 7336
subst 7335 6 2367 2490 7337
subst 2474 2367 6 7338 2471
mp 7331 7334 7339
mp 7302 7330 7340
= 7 2468
imp 7342 83
all 7343
imp 7344 83
imp 185 2653
imp 6129 7346
spec 4852 192 4853
spec 7347 2573 7348
mp 172 7349 1014
= 192 2573
= 6 1
imp 7352 185
spec 109 192 1014
spec 7353 2573 7354
= 1 2468
spec 15 1 1014
spec 14 51 7357
refl 2573
law 7359
subst 7356 2573 215 7358 7360
= 2468 1
s 1973
= 2475 192
refl 7363
law 7365
subst 7364 1973 1 1989 7366
addS 1 0
law 7368
subst 7362 7363 192 7367 7369
subst 7356 2573 192 7370 7360
subst 7352 2573 215 7358 7371
subst 7352 215 2573 7361 7372
mp 7351 7355 7373
mp 7345 7350 7374
mp 7298 7341 7375
mp 7285 7294 7376
intro 7377
gen 7378
gen 7379
mp 352 7280 7380
intro 7381
= 250 126
imp 7383 83
imp 249 7384
imp 7385 83
imp 7386 83
all 7387
imp 7388 83
imp 7389 83
all 7390
imp 7391 83
imp 219 7392
spec 262 5 1014
spec 7393 1 7394
mp 219 7395 5606
imp 321 83
all 7397
imp 7398 83
imp 5786 83
all 7400
imp 7401 83
spec 7400 1 1014
imp 280 5786
imp 511 5812
all 7405
imp 5906 5839
all 7407
all 7408
spec 325 111 1014
spec 7409 17 7410
spec 7406 5 7411
spec 7404 1 7412
mp 254 7413 1014
mp 321 7403 7414
intro 7415
mp 7402 1014 7416
intro 7417
gen 7418
mp 256 1014 7419
intro 7420
dne 7421
mp 7399 1014 7422
intro 7423
gen 7424
mp 259 7396 7425
intro 7426
dne 7427
mp 347 1014 7428
intro 7429
= 5 5
imp 190 7431
+ 59 17
= 7433 17
imp 7434 83
all 7435
imp 7436 83
imp 7437 83
imp 185 7438
imp 7439 83
imp 219 7440
imp 7441 83
imp 7432 7442
imp 7443 83
spec 345 5 1014
intro 2232
mp 7432 1014 7446
spec 2875 1 2876
mp 219 7448 1014
mp 2873 7449 5118
intro 7450
dne 7451
intro 7452
mp 7441 7447 7453
intro 7454
mp 7444 7445 7455
intro 7456
mp 347 1014 7457
intro 7458
mp 191 7430 7459
intro 7460
dne 7461
gen 7462
gen 7463
mp 349 7382 7464
intro 7465
spec 2875 17 2876
= 215 167
imp 7468 83
all 7469
imp 7470 83
imp 185 219
imp 7471 7472
spec 3103 192 3104
spec 7473 17 7474
spec 3111 1 3112
mp 96 7476 5601
mp 225 7475 7477
mp 249 1014 1014
intro 7479
intro 7480
mp 253 1014 7481
intro 7482
dne 7483
mp 249 7478 7484
mp 270 7467 7485
mp 3807 7486 6878
intro 7487
dne 7488
intro 7489
mp 308 1014 7490
mp 249 1014 7484
spec 312 5 1014
mp 253 1014 5921
intro 7494
dne 7495
mp 251 7493 7496
intro 7497
mp 314 7492 7498
intro 7499
intro 7500
mp 318 7491 7501
intro 7502
intro 7503
gen 7504
gen 7505
gen 7506
gen 7507
mp 326 7466 7508
intro 7509
imp 5725 83
imp 511 83
all 7512
imp 7513 83
imp 3217 7514
imp 7515 83
imp 3213 7516
imp 7517 83
imp 7518 83
all 7519
imp 7520 83
spec 7519 5 1014
imp 280 5896
imp 511 5800
all 7524
imp 5906 5826
all 7526
all 7527
spec 291 111 1014
spec 7528 17 7529
spec 7525 5 7530
spec 7523 1 7531
mp 254 7532 1014
mp 287 7522 7533
intro 7534
mp 7521 1014 7535
intro 7536
gen 7537
mp 256 1014 7538
intro 7539
dne 7540
mp 7511 1014 7541
intro 7542
gen 7543
mp 259 7396 7544
intro 7545
dne 7546
mp 304 1014 7547
intro 7548
imp 190 1976
+ 3536 1
= 7551 17
imp 7552 83
imp 332 7553
imp 7554 83
imp 7555 83
all 7556
imp 7557 83
imp 219 7558
imp 7559 83
imp 7550 7560
imp 7561 83
spec 302 0 1014
mp 7550 1014 1995
mp 7559 7564 7453
intro 7565
mp 7562 7563 7566
intro 7567
mp 304 1014 7568
intro 7569
mp 191 7549 7570
intro 7571
dne 7572
gen 7573
gen 7574
mp 306 7510 7575
intro 7576
mp 266 1014 7490
spec 281 1 1014
mp 254 7579 1014
intro 7580
intro 7581
mp 284 7578 7582
intro 7583
intro 7584
gen 7585
gen 7586
gen 7587
gen 7588
mp 292 7577 7589
intro 7590
spec 220 1 1014
mp 219 7592 1014
imp 5719 83
all 7594
imp 7595 83
imp 5731 83
all 7597
imp 7598 83
subst 327 5 192 1014 2232
= 7 167
imp 7601 83
all 7602
imp 7603 83
+ 6145 5
= 7605 126
imp 7606 83
all 7607
imp 7608 83
imp 7609 83
imp 7604 7610
imp 7611 83
imp 7612 83
all 7613
spec 244 1 1014
spec 243 17 7615
= 7 469
imp 7617 83
all 7618
imp 7619 83
+ 6156 1
= 7621 471
imp 7622 83
imp 7620 7623
imp 7624 83
imp 7625 83
all 7626
imp 7627 83
imp 7628 83
all 7629
imp 7630 83
= 7 472
imp 7632 83
all 7633
imp 7634 83
+ 477 1
= 7636 728
imp 7637 83
imp 7635 7638
imp 7639 83
imp 7640 83
all 7641
imp 7642 83
imp 7643 83
all 7644
imp 7645 83
spec 7644 1 1014
= 168 227
imp 7648 83
all 7649
imp 7650 83
imp 7651 7607
imp 7652 83
spec 7626 5 1014
mp 7651 1014 1014
mp 7606 7655 1014
intro 7656
mp 7653 7654 7657
intro 7658
mp 7628 7647 7659
intro 7660
mp 7646 1014 7661
intro 7662
gen 7663
mp 7608 1014 7664
intro 7665
dne 7666
intro 7667
mp 7609 1014 1014
intro 7669
intro 7670
mp 7611 1014 7671
intro 7672
dne 7673
mp 7609 7668 7674
intro 7675
mp 7604 1014 1014
intro 7677
intro 7678
mp 7611 1014 7679
intro 7680
dne 7681
mp 7604 7676 7682
intro 7683
mp 7612 7684 1014
mp 7631 1014 7685
intro 7686
gen 7687
mp 7614 7616 7688
intro 7689
dne 7690
subst 7599 192 5 7600 7691
mp 7596 1014 7692
intro 7693
gen 7694
mp 195 7593 7695
intro 7696
dne 7697
intro 7698
gen 7699
gen 7700
mp 263 7591 7701
intro 7702
= 233 167
imp 7704 83
all 7705
imp 7706 83
imp 7707 83
imp 231 7708
imp 7709 83
imp 7710 83
all 7711
imp 7712 83
imp 243 7713
all 7714
= 7605 0
imp 7716 83
all 7717
imp 7718 83
imp 7719 83
imp 7604 7720
imp 7721 83
imp 7722 83
all 7723
imp 7724 83
ind 243
+ 58 0
= 7727 0
imp 7728 83
all 7729
imp 7730 83
imp 7731 83
imp 225 7732
imp 7733 83
spec 7723 0 1014
spec 225 1 1014
mp 225 1014 7736
* 192 0
+ 7738 0
= 7739 0
spec 7729 0 1014
* 6 0
+ 7742 0
= 7743 1
mul0 192
law 7745
add0 7738
law 7747
subst 7744 7738 0 7746 7748
mp 7740 7741 7749
intro 7750
mp 7731 7737 7751
intro 7752
mp 7734 7735 7753
intro 7754
mp 7725 7726 7755
+ 480 5
= 7757 227
imp 7758 83
all 7759
imp 7760 83
imp 7761 83
imp 7620 7762
imp 7763 83
imp 7764 83
all 7765
imp 7766 83
mp 237 1014 1014
intro 7768
intro 7769
mp 239 1014 7770
intro 7771
dne 7772
* 472 1
+ 7774 5
= 7775 469
imp 7776 83
all 7777
imp 7778 83
imp 7779 83
imp 7635 7780
imp 7781 83
imp 7782 83
all 7783
imp 7784 83
= 6 227
imp 7786 83
s 167
+ 7788 1
= 7789 469
imp 7790 83
all 7791
imp 7792 83
+ 480 167
= 7794 227
imp 7795 83
all 7796
imp 7797 83
imp 7798 83
imp 7793 7799
imp 7800 83
spec 7783 6 1014
= 168 469
imp 7803 83
all 7804
imp 7805 83
imp 2467 83
s 227
+ 7808 1
= 7809 5
imp 7810 83
all 7811
imp 7812 83
imp 7807 7813
imp 2653 7814
spec 209 6 1014
spec 7815 227 7816
mp 7806 7817 1014
mp 7787 7818 1014
mp 7793 1014 7819
+ 232 6
= 7821 167
spec 7796 1 1014
+ 477 167
= 7824 1
s 233
+ 477 17
s 7827
= 7828 192
refl 7826
law 7830
subst 7829 233 17 1014 7831
addS 232 5
law 7833
subst 7825 7826 167 7832 7834
mp 7822 7823 7835
intro 7836
mp 7798 7820 7837
intro 7838
mp 7801 7802 7839
intro 7840
mp 7785 1014 7841
intro 7842
+ 480 0
= 7844 227
imp 7845 83
all 7846
imp 7847 83
imp 7848 83
imp 3094 7849
imp 7850 83
spec 7783 0 1014
spec 225 111 1014
mp 3094 1014 7853
* 227 192
+ 7855 0
= 7856 167
spec 7846 192 1014
+ 6572 0
= 7859 1
+ 232 227
= 6415 1
+ 64 1
+ 64 167
= 7863 7864
= 1 469
subst 7335 6 227 1014 7337
refl 227
law 7868
subst 7866 227 6 7867 7869
+ 58 6
refl 7871
law 7872
subst 7865 6 227 7870 7873
subst 7862 7821 167 7835 7874
mulS 227 1
law 7876
add0 7855
law 7878
subst 7860 7855 7861 7877 7879
subst 7860 7861 167 7875 7880
mp 7857 7858 7881
intro 7882
mp 7848 7854 7883
intro 7884
mp 7851 7852 7885
intro 7886
mp 7785 1014 7887
intro 7888
mp 7787 7843 7889
intro 7890
dne 7891
mp 7785 1014 7892
intro 7893
gen 7894
mp 236 7773 7895
intro 7896
dne 7897
intro 7898
mp 231 1014 1014
intro 7900
intro 7901
mp 239 1014 7902
intro 7903
dne 7904
mp 231 7899 7905
mp 7767 1014 7906
intro 7907
gen 7908
mp 242 1014 7909
intro 7910
dne 7911
intro 7912
gen 7913
mp 7715 7756 7914
gen 7915
mp 245 7703 7916
intro 7917
gen 7477
mp 226 7918 7919
intro 7920
spec 197 1 1014
mp 191 7922 7451
intro 7923
gen 7924
mp 221 7921 7925
intro 7926
spec 4852 1 4853
spec 4906 5 7928
imp 514 2653
imp 120 7930
spec 209 5 1014
spec 7931 1 7932
mp 107 7933 1014
mp 186 7934 1014
mp 185 7929 7935
mp 203 7936 1014
mp 4931 4932 7937
intro 7938
dne 7939
intro 7940
intro 7941
gen 7942
gen 7943
mp 214 7927 7944
intro 7945
mp 191 7922 1014
= 470 111
imp 7948 83
all 7949
imp 7950 83
spec 7949 1 1014
+ 469 5
= 7953 1
= 1 132
refl 134
law 7956
subst 7955 134 17 1014 7957
subst 307 17 134 7958 6877
= 7953 127
+ 51 1285
+ 111 192
+ 126 6
= 1 7963
= 7963 1
+ 111 215
+ 126 2367
= 7967 1
+ 51 112
+ 51 1214
= 7970 215
spec 4764 1 4765
refl 7969
law 7973
subst 7971 112 1285 7972 7974
+ 126 215
+ 51 127
= 7976 7977
+ 471 8
+ 5 1094
= 7979 7980
all 7981
spec 34 111 1014
spec 7982 51 7983
spec 7978 1 7984
subst 7968 7969 7961 7975 7985
= 7963 127
refl 7962
law 7988
subst 7987 192 215 7372 7989
subst 7965 7966 7961 7986 7990
subst 7964 7962 7961 7991 7989
+ 51 111
+ 7993 1
+ 51 126
+ 7995 5
= 7996 1
+ 7995 1
= 7998 7977
spec 2398 111 2399
spec 7999 1 8000
subst 7997 7969 7961 7975 8001
= 7953 13
= 469 1
spec 4764 51 4765
= 1 7315
= 7315 1
s 4267
s 5246
= 8009 192
refl 8008
law 8011
subst 8010 4267 111 4269 8012
addS 111 0
law 8014
subst 8007 8008 227 8013 8015
refl 7303
law 8017
subst 8006 7303 227 8016 8018
subst 8004 7303 7993 8005 8019
refl 492
law 8021
subst 8003 227 7993 8020 8022
subst 7954 7994 7961 8002 8023
subst 7954 7961 7962 7992 8024
subst 7960 192 5 7600 8025
subst 7954 134 17 7959 8026
mp 2959 7952 8027
intro 8028
mp 7951 1014 8029
intro 8030
gen 8031
mp 195 7947 8032
intro 8033
dne 8034
mp 2962 1014 8035
intro 8036
= 111 112
subst 8038 0 1 5118 5124
subst 5110 25 5 1014 8039
mp 37 1014 8040
intro 8041
dne 8042
mp 2962 1014 8043
intro 8044
mp 191 8037 8045
intro 8046
dne 8047
mp 2962 1014 8048
intro 8049
gen 8050
mp 106 1014 8051
intro 8052
dne 8053
intro 8054
intro 8055
gen 8056
gen 8057
mp 210 7946 8058
intro 8059
imp 185 83
= 8 167
imp 8062 83
all 8063
imp 8064 83
imp 8061 8065
all 8066
imp 205 8067
all 8068
imp 96 83
imp 8070 401
all 8071
ind 205
mp 96 1014 5601
intro 8074
dne 8075
intro 8076
gen 8077
mp 8072 8073 8078
= 25 227
imp 8080 83
all 8081
imp 8082 83
= 8 469
imp 8084 83
all 8085
imp 8086 83
spec 174 1 1014
spec 173 17 8088
imp 4843 83
imp 8090 1088
spec 8091 1 1014
imp 4843 6097
spec 174 17 1014
spec 8093 1 8094
mp 120 8095 1014
subst 3098 192 5 7600 8096
mp 2962 1014 8097
intro 8098
mp 1947 8092 8099
mp 983 8089 8100
subst 8087 192 5 7600 8101
mp 8083 1014 8102
intro 8103
gen 8104
mp 195 7947 8105
intro 8106
dne 8107
mp 8065 1014 8108
intro 8109
= 8 227
imp 8111 83
all 8112
imp 8113 83
spec 96 6 1014
subst 8114 0 1 5118 8115
mp 8065 1014 8116
intro 8117
mp 191 8110 8118
intro 8119
dne 8120
intro 8121
gen 8122
intro 8123
gen 8124
mp 8069 8079 8125
mp 206 8060 8126
intro 8127
= 192 0
imp 8129 83
= 6 192
imp 8131 83
all 8132
imp 8133 83
imp 8130 8134
imp 197 8135
all 8136
imp 1976 83
= 0 192
imp 8139 83
all 8140
imp 8141 83
imp 8138 8142
ind 197
mp 1976 1014 1994
intro 8145
dne 8146
intro 8147
mp 8143 8144 8148
= 192 192
spec 8132 1 1014
refl 192
law 8152
mp 8150 8151 8153
intro 8154
intro 8155
intro 8156
gen 8157
mp 8137 8149 8158
mp 198 8128 8159
intro 8160
mp 185 7929 1014
spec 109 1 1014
spec 108 5 8163
mp 355 8164 4238
mp 203 8162 8165
mp 4931 4932 8166
intro 8167
intro 8168
gen 8169
gen 8170
mp 189 8161 8171
intro 8172
nz 1
law 8174
+ 5 192
= 8176 1982
+ 1 6
= 8178 1973
= 6 0
imp 8179 8180
+ 1 167
= 8182 13
= 167 5
imp 8183 8184
all 8185
spec 46 192 1014
spec 8186 0 8187
spec 8181 5 8188
+ 17 6
= 8190 1
+ 167 5
= 8192 1
subst 8193 5 1982 5217 1014
+ 51 13
= 1 8192
+ 2369 5
= 8197 1
+ 51 18
= 8199 215
refl 2396
law 8201
subst 8200 8 13 6854 8202
spec 2394 1 2400
subst 8198 2396 8195 8203 8204
= 8192 13
refl 7
law 8207
subst 8206 6 2367 2490 8208
subst 8193 2395 8195 8205 8209
subst 8196 7 8195 8210 8208
+ 5 215
+ 17 2367
= 8213 1
spec 2382 1 2388
subst 8214 2396 8195 8203 8215
= 8190 25
refl 8176
law 8218
subst 8217 192 215 7372 8219
subst 8191 8212 8195 8216 8220
subst 8191 8195 7 8211 8221
subst 8191 7 1982 8194 8222
mp 8177 8189 8223
mp 8129 8175 8224
mp 83 1014 8225
intro 8226
gen 8227
mp 178 1014 8228
intro 8229
dne 8230
intro 8231
gen 8232
mp 181 8173 8233
intro 8234
spec 6127 1 1014
+ 227 5
= 8237 192
subst 327 5 25 1618 2232
= 8237 1
+ 51 42
s 25
s 134
= 1 8243
= 8243 1
+ 42 51
+ 623 51
= 8247 1
+ 1 2369
= 8212 2396
spec 34 1 1014
spec 33 51 8251
spec 8250 17 8252
+ 1 2472
+ 5 7303
= 8255 8
spec 4472 51 4473
refl 8254
law 8258
subst 8256 2472 2369 8257 8259
= 4933 2384
spec 23 1 1014
spec 22 17 8262
spec 8261 51 8263
subst 8248 8254 8249 8260 8264
subst 8248 8249 8241 8253 8265
s 42
= 1 8247
+ 42 0
s 8269
+ 623 0
s 8271
= 8272 192
add0 42
law 8274
refl 8270
law 8276
subst 8273 8269 42 8275 8277
addS 42 0
law 8279
subst 8248 8270 8267 8278 8280
refl 8246
law 8282
subst 8268 8246 8267 8281 8283
= 8243 192
refl 8242
law 8286
subst 8285 25 42 4474 8287
subst 8245 8267 8246 8284 8288
subst 8245 8246 8241 8266 8289
subst 8244 8242 8241 8290 8287
+ 7993 5
= 8292 1
+ 51 134
= 8294 215
refl 2381
law 8296
subst 8295 25 42 4474 8297
= 7994 7969
spec 2398 17 2399
spec 8299 1 8300
subst 8293 2381 8241 8298 8301
= 8237 13
= 227 1
= 1 7303
= 7303 1
= 8008 192
refl 2477
law 8308
subst 8307 2476 17 4258 8309
addS 17 0
law 8311
subst 8306 2477 167 8310 8312
refl 2472
law 8314
subst 8305 2472 167 8313 8315
subst 8304 2472 2369 8257 8316
refl 168
law 8318
subst 8303 167 2369 8317 8319
subst 8240 2393 8241 8302 8320
subst 8240 8241 8242 8291 8321
subst 8238 25 5 8239 8322
mp 169 8236 8323
intro 8324
mp 6129 1014 8325
intro 8326
gen 8327
mp 106 1014 8328
intro 8329
dne 8330
intro 8331
gen 8332
gen 8333
mp 175 8235 8334
intro 8335
spec 129 1 1014
+ 112 5
= 8338 18
= 5410 112
= 1214 111
imp 8340 8341
= 5066 8
= 1562 5
imp 8343 8344
all 8345
spec 40 112 1014
spec 8346 17 8347
spec 8342 5 8348
+ 1214 17
= 8350 1
+ 1 623
+ 132 5
= 1 8353
= 8353 1
+ 561 5
= 8356 1
+ 5 1285
spec 2386 1 2387
spec 32 111 8359
+ 17 1214
= 8361 25
refl 2384
law 8363
subst 8362 112 1285 7972 8364
+ 17 127
= 4942 8366
spec 2539 111 2540
spec 8367 1 8368
subst 8357 2384 8358 8365 8369
subst 8357 8358 8352 8360 8370
= 8353 13
refl 158
law 8373
subst 8372 134 623 4766 8374
subst 8355 4933 8352 8371 8375
subst 8354 158 8352 8376 8374
+ 1285 5
+ 4817 17
= 8379 1
+ 1 134
+ 5 132
= 8382 8
refl 8381
law 8384
subst 8383 134 623 4766 8385
+ 4817 1
= 8387 5393
spec 22 111 8262
spec 8388 5 8389
subst 8380 8381 8352 8386 8390
= 8350 42
refl 8338
law 8393
subst 8392 112 1285 7972 8394
subst 8351 8378 8352 8391 8395
subst 8351 8352 158 8377 8396
subst 8351 158 18 1014 8397
mp 8339 8349 8398
mp 113 8337 8399
intro 8400
mp 131 1014 8401
intro 8402
gen 8403
mp 161 1014 8404
intro 8405
dne 8406
intro 8407
gen 8408
gen 8409
gen 8410
mp 166 8336 8411
intro 8412
* 471 111
+ 8414 1
= 8415 145
imp 8416 83
all 8417
imp 8418 83
* 728 126
+ 8420 1
= 8421 8414
imp 8422 83
all 8423
imp 8424 83
* 5 111
+ 8426 444
+ 8414 8427
= 8428 145
spec 8423 8427 1014
* 17 126
+ 8431 64
+ 8420 8432
= 8433 5303
= 1 5079
refl 5067
law 8436
subst 8435 5067 126 1014 8437
subst 2184 126 5067 8438 6253
* 5079 5
+ 8431 8440
+ 8420 8441
* 5079 1
= 8442 8443
= 1 1214
refl 112
law 8446
subst 8445 112 17 1014 8447
subst 307 17 112 8448 6877
= 8442 1
* 111 471
+ 8426 8451
+ 5377 8452
+ 64 8453
* 5067 112
* 5079 1214
= 1 8456
= 8456 1
* 4824 1285
+ 17 728
* 8460 4817
= 8461 1
+ 64 8426
+ 5377 8451
+ 8463 8464
* 5 17
+ 8466 8431
* 126 728
+ 5383 8468
+ 8467 8469
= 8470 1
+ 8426 8464
+ 64 8472
+ 8431 8469
+ 8466 8474
+ 8466 1
= 8475 8476
+ 8431 5388
+ 8431 1
+ 5383 8479
= 8478 8480
+ 8451 8
+ 8451 1
+ 5 8483
= 8482 8484
all 8485
spec 34 8426 1014
spec 8486 5377 8487
spec 8481 8451 8488
refl 8473
law 8490
subst 8477 8472 8453 8489 8491
+ 8467 1
+ 8466 8479
= 8493 8494
* 17 111
+ 8496 5
+ 8497 1
+ 8496 8
= 8498 8499
all 8500
spec 23 64 1014
spec 8501 8426 8502
spec 8495 8464 8503
subst 8471 8473 8454 8492 8504
* 5 1285
* 471 1285
+ 8506 8507
* 17 4817
* 728 4817
+ 8509 8510
= 8511 1
+ 8463 8507
+ 8467 8510
= 8514 8493
= 8510 1
+ 565 8414
+ 729 8420
= 8518 1
+ 5377 8414
+ 5383 8420
= 8521 5388
spec 5420 111 5421
refl 8520
law 8524
subst 8522 8414 8451 8523 8525
+ 1 8420
= 8518 8527
refl 8517
law 8529
subst 8528 565 5377 5422 8530
subst 8519 8520 8464 8526 8531
* 728 8
+ 729 731
= 8533 8534
spec 7147 1 7148
spec 8535 111 8536
subst 8516 8517 8464 8532 8537
refl 8513
law 8539
subst 8515 8507 8464 8538 8540
+ 1 8510
= 8511 8542
= 8509 1
+ 59 8426
+ 69 8431
+ 1 8431
= 8546 8547
= 70 2595
spec 66 5 1014
spec 8549 1 8550
refl 8545
law 8552
subst 8548 59 64 8551 8553
* 111 8
+ 147 309
= 8555 8556
all 8557
spec 74 5 1014
spec 8558 1 8559
spec 72 111 8560
subst 8544 8545 8463 8554 8561
refl 8508
law 8563
subst 8543 8506 8463 8562 8564
subst 8512 8513 8465 8541 8565
* 8460 1
+ 70 731
= 8567 8568
* 134 1
+ 309 59
= 8570 8571
all 8572
spec 80 5 1014
spec 8573 471 8574
spec 8569 1285 8575
subst 8462 8508 8465 8566 8576
subst 8462 8465 8454 8505 8577
* 4824 112
* 8460 1214
= 8580 8567
refl 8579
law 8582
subst 8581 112 1285 7972 8583
* 1 1214
= 8456 8585
spec 4544 5 4545
refl 8455
law 8588
subst 8586 5067 4824 8587 8589
subst 8458 8579 8459 8584 8590
subst 8458 8459 8454 8578 8591
subst 8457 8455 8454 8592 8589
+ 5377 8426
+ 64 8594
+ 8451 8595
+ 5383 8431
+ 8466 8597
+ 8468 8598
= 8599 1
+ 8451 8594
+ 64 8601
+ 8468 8597
+ 8466 8603
= 8604 8476
= 8603 1
+ 8451 8426
+ 5377 8607
+ 8468 8431
+ 5383 8609
= 8610 5388
+ 8468 1
+ 1 8468
= 8612 8613
spec 15 8451 1014
spec 8614 8426 8615
refl 8608
law 8617
subst 8611 8607 8452 8616 8618
+ 8468 5388
+ 5383 8612
= 8620 8621
* 471 1234
+ 8623 8
+ 8623 1
+ 5 8625
= 8624 8626
all 8627
spec 34 8451 1014
spec 8628 5377 8629
spec 8622 8426 8630
subst 8606 8608 8453 8619 8631
refl 8602
law 8633
subst 8605 8601 8453 8632 8634
+ 8468 8476
+ 8466 8612
= 8636 8637
spec 8628 64 8629
spec 8638 8594 8639
subst 8600 8602 8454 8635 8640
* 5067 1
+ 8426 8642
+ 8451 8643
+ 8468 8441
= 8645 8612
= 8441 1
+ 64 5377
+ 8426 8648
+ 8466 5383
+ 8431 8650
= 8651 1
+ 8426 5377
+ 64 8653
+ 8431 5383
+ 8466 8655
= 8656 8476
= 8479 8547
spec 15 8426 1014
spec 8658 5377 8659
refl 8654
law 8661
subst 8657 8653 8594 8660 8662
+ 8431 8476
= 8664 8494
spec 8486 64 8487
spec 8665 5377 8666
subst 8652 8654 8595 8663 8667
= 8441 8479
= 8440 1
* 4824 1
* 8460 5
= 8672 1
+ 59 565
+ 69 729
= 8675 1
+ 64 565
+ 8466 729
= 8678 8476
refl 8677
law 8680
subst 8679 565 5377 5422 8681
= 8675 7116
refl 8674
law 8684
subst 8683 59 64 8551 8685
subst 8676 8677 8648 8682 8686
spec 8569 1 8575
subst 8673 8674 8648 8687 8688
= 8440 64
refl 8642
law 8691
subst 8690 5067 4824 8587 8692
subst 8670 8671 8648 8689 8693
refl 8643
law 8695
subst 8669 8642 8648 8694 8696
subst 8647 8649 8595 8668 8697
refl 8644
law 8699
subst 8646 8643 8595 8698 8700
+ 1 8441
= 8442 8702
+ 8414 8643
refl 8704
law 8705
subst 8703 8414 8451 8523 8706
subst 8450 8644 8596 8701 8707
subst 8450 8596 8454 8641 8708
subst 8450 8454 8455 8593 8709
subst 8444 112 17 8449 8710
subst 8434 5067 126 8439 8711
mp 8429 8430 8712
intro 8713
mp 8425 1014 8714
intro 8715
gen 8716
mp 115 1014 8717
intro 8718
dne 8719
mp 8419 1014 8720
intro 8721
gen 8722
mp 130 1014 8723
intro 8724
dne 8725
intro 8726
intro 8727
gen 8728
gen 8729
gen 8730
gen 8731
mp 157 8413 8732
intro 8733
+ 471 111
+ 8735 1
= 8736 132
imp 8737 83
all 8738
imp 8739 83
+ 728 126
+ 8741 1
= 8742 8735
imp 8743 83
all 8744
imp 8745 83
+ 8735 8
= 8747 132
spec 8744 8 1014
+ 8741 18
= 8750 1285
= 8750 5080
= 8750 1
+ 5 5341
+ 1 8754
+ 5067 112
+ 5079 1214
= 1 8757
= 8757 1
+ 4824 1285
+ 8460 4817
= 8761 1
+ 1 5341
+ 5 8763
spec 32 5341 8359
+ 471 1285
+ 5 8766
+ 728 4817
+ 17 8768
= 8769 25
= 8768 1
+ 1 8735
+ 5 8741
= 8773 8
spec 4544 111 4545
refl 8772
law 8776
subst 8774 8735 5341 8775 8777
+ 1234 8
+ 5 1241
= 8779 8780
all 8781
spec 34 471 1014
spec 8782 1 8783
spec 4429 111 8784
subst 8771 8772 8763 8778 8785
refl 8767
law 8787
subst 8770 8766 8763 8786 8788
+ 8460 1
+ 17 1217
= 8790 8791
spec 2539 471 2540
spec 8792 1285 8793
subst 8762 8767 8764 8789 8794
subst 8762 8764 8755 8765 8795
+ 4824 112
+ 8460 1214
= 8798 8790
refl 8797
law 8800
subst 8799 112 1285 7972 8801
+ 1 1214
= 8757 8803
refl 8756
law 8805
subst 8804 5067 4824 8587 8806
subst 8759 8797 8760 8802 8807
subst 8759 8760 8755 8796 8808
subst 8758 8756 8755 8809 8806
+ 5341 13
+ 5351 4904
= 8812 1
+ 1 4824
+ 111 8814
+ 5 8460
+ 126 8816
= 8817 1
+ 111 4824
+ 1 8819
+ 126 8460
+ 5 8821
= 8822 8
+ 126 25
= 8824 8366
spec 7982 5 7983
spec 8825 471 8826
refl 8820
law 8828
subst 8823 8819 8754 8827 8829
spec 7982 1 7983
spec 5394 4824 8831
subst 8818 8820 8755 8830 8832
+ 471 13
+ 111 8834
+ 728 4904
+ 126 8836
= 8837 127
= 8836 1
+ 1 5067
+ 5 5079
= 8841 8
refl 8840
law 8843
subst 8842 5067 4824 8587 8844
spec 4429 5 8784
subst 8839 8840 8814 8845 8846
refl 8835
law 8848
subst 8838 8834 8814 8847 8849
+ 5351 1
+ 126 1217
= 8851 8852
= 6902 7979
all 8854
spec 23 111 1014
spec 8855 471 8856
spec 8853 13 8857
subst 8813 8835 8815 8850 8858
subst 8813 8815 8755 8833 8859
+ 5341 8
+ 5351 18
= 8862 8851
refl 8861
law 8864
subst 8863 8 13 6854 8865
+ 1 18
= 8750 8867
refl 8747
law 8869
subst 8868 8735 5341 8775 8870
subst 8753 8861 8811 8866 8871
subst 8753 8811 8755 8860 8872
subst 8753 8755 8756 8810 8873
subst 8752 112 17 8449 8874
subst 8751 5067 126 8439 8875
mp 8748 8749 8876
intro 8877
mp 8746 1014 8878
intro 8879
gen 8880
mp 115 1014 8881
intro 8882
dne 8883
mp 8740 1014 8884
intro 8885
gen 8886
mp 130 1014 8887
intro 8888
dne 8889
intro 8890
intro 8891
gen 8892
gen 8893
gen 8894
gen 8895
mp 144 8734 8896
intro 8897
= 5392 17
spec 5688 8 1014
+ 471 18
= 8901 1
= 8901 13
= 1 1562
refl 1214
law 8905
subst 8904 1214 111 1014 8906
refl 111
law 8908
subst 1803 111 1214 8907 8909
+ 1 4817
+ 1562 5
= 1 8912
= 8912 1
+ 4954 5
= 8915 1
+ 5 4763
spec 32 126 8359
+ 17 5067
= 8919 25
spec 4418 1 4419
refl 5393
law 8922
subst 8920 127 4763 8921 8923
+ 17 1094
= 4955 8925
spec 2539 126 2540
spec 8926 1 8927
subst 8916 5393 8917 8924 8928
subst 8916 8917 8911 8918 8929
= 8912 13
spec 4418 5 4419
refl 5410
law 8933
subst 8931 1214 4817 8932 8934
subst 8914 8387 8911 8930 8935
subst 8913 5410 8911 8936 8934
+ 126 13
+ 471 4904
= 8939 1
+ 5 1562
= 8941 8
refl 8803
law 8943
subst 8942 1214 4817 8932 8944
spec 4430 1 4431
spec 7981 5 8946
subst 8940 8803 8911 8945 8947
= 8901 1094
refl 5392
law 8950
subst 8949 8 13 6854 8951
subst 8902 8938 8911 8948 8952
subst 8902 8911 5410 8937 8953
subst 8903 1214 111 8910 8954
subst 8902 112 17 8449 8955
mp 8899 8900 8956
intro 8957
mp 5690 1014 8958
intro 8959
gen 8960
mp 115 1014 8961
intro 8962
dne 8963
mp 992 1014 8964
intro 8965
gen 8966
mp 115 1014 8967
intro 8968
dne 8969
intro 8970
intro 8971
gen 8972
gen 8973
gen 8974
mp 125 8898 8975
intro 8976
spec 105 0 1014
= 2476 1
subst 8979 5 1 1014 2480
mp 1983 8978 8980
intro 8981
intro 8982
gen 8983
gen 8984
mp 110 8977 8985
intro 8986
= 2573 192
spec 99 51 1014
= 1 6
subst 8990 192 215 7372 8153
subst 7362 215 192 8991 7358
mp 8988 8989 8992
intro 8993
gen 8994
mp 102 8987 8995
intro 8996
spec 94 1 1014
mp 3 8998 5929
intro 8999
gen 9000
mp 97 8997 9001
intro 9002
= 1973 1
spec 89 0 1014
mp 9004 9005 1989
intro 9006
gen 9007
mp 92 9003 9008
intro 9009
* 1 0
= 9011 0
spec 84 0 1014
mul0 1
law 9014
mp 9012 9013 9015
intro 9016
gen 9017
mp 87 9010 9018
intro 9019
* 596 5
= 9021 1
* 1 18
* 5 596
= 9024 1
+ 2595 64
+ 8426 8466
= 9027 1
+ 70 64
+ 147 8466
= 9030 5568
spec 66 1 1014
spec 65 5 9032
refl 9029
law 9034
subst 9031 64 59 9033 9035
+ 1 8466
= 9027 9037
spec 65 17 9032
refl 9026
law 9040
subst 9038 2595 70 9039 9041
subst 9028 9029 77 9036 9042
* 5 112
+ 8426 59
= 9044 9045
spec 74 1 1014
spec 73 17 9047
spec 9046 5 9048
subst 9025 9026 77 9043 9049
* 596 1
* 1 596
= 9051 9052
spec 66 18 1014
spec 9053 1 9054
subst 9022 9023 77 9050 9055
gen 9056
gen 9057
gen 9058
mp 81 9020 9059
intro 9060
* 17 8176
* 17 192
+ 69 9063
= 9062 9064
imp 72 9065
all 9066
* 5 1973
+ 59 3536
= 9068 9069
ind 72
* 17 1982
= 9072 1
= 69 1
+ 59 0
+ 69 0
= 9076 250
= 1 3540
refl 3536
law 9079
subst 9078 3536 0 3548 9080
refl 9075
law 9082
subst 9077 0 3536 9081 9083
= 1 9076
add0 59
law 9086
subst 9085 9075 59 9087 9083
subst 9074 9075 9069 9084 9088
= 9072 70
refl 9068
law 9091
subst 9090 1973 1 1989 9092
subst 9073 59 9069 9089 9093
mp 9070 9071 9094
* 111 8190
= 9096 1
* 17 9
s 18
* 111 9099
= 9100 1
+ 68 17
* 111 18
+ 9103 111
= 9104 1
+ 71 17
+ 275 147
+ 9107 111
= 9108 1
+ 70 17
+ 69 9110
+ 147 111
+ 275 9112
= 9113 276
* 111 6
= 1 9115
mulS 17 1
law 9117
refl 9063
law 9119
subst 9116 9063 9110 9118 9120
refl 9111
law 9122
subst 9114 9110 9063 9121 9123
+ 9107 1
+ 275 5568
= 9125 9126
+ 5975 1
+ 497 8
= 9128 9129
all 9130
spec 23 69 1014
spec 9131 70 9132
spec 9127 17 9133
subst 9109 9111 9064 9124 9134
= 9104 1285
refl 9102
law 9137
subst 9136 68 71 1014 9138
subst 9105 9106 9064 9135 9139
mulS 17 8
law 9141
subst 9101 9102 9064 9140 9142
= 9096 309
addS 5 1
law 9145
refl 9062
law 9147
subst 9144 8176 9 9146 9148
subst 9097 9098 9064 9143 9149
intro 9150
gen 9151
mp 9067 9095 9152
gen 9153
gen 9154
mp 75 9061 9155
intro 9156
* 5 192
* 192 5
= 9158 9159
imp 65 9160
all 9161
= 9011 48
ind 65
= 3536 1
= 1 675
refl 48
law 9167
subst 9166 48 0 4260 9168
subst 9165 0 48 9169 9015
mp 9163 9164 9170
* 17 6
= 9172 1
+ 59 5
+ 69 17
= 9175 1
+ 64 5
* 6 17
= 1 9178
spec 62 1 1014
spec 61 5 9180
refl 9159
law 9182
subst 9179 9159 9177 9181 9183
= 9175 42
refl 9174
law 9186
subst 9185 59 64 1014 9187
subst 9176 9177 9159 9184 9188
mulS 5 1
law 9190
subst 9173 9174 9159 9189 9191
intro 9192
gen 9193
mp 9162 9171 9194
gen 9195
mp 67 9157 9196
intro 9197
* 6 192
+ 9158 192
= 9199 9200
imp 61 9201
all 9202
+ 9011 0
= 7738 9204
ind 61
= 7742 1
= 1 3537
add0 9011
law 9209
refl 9204
law 9211
subst 9208 9204 9011 9210 9212
= 1 3536
refl 9011
law 9215
subst 9214 9011 0 9015 9216
subst 2873 9011 9204 9213 9217
subst 9207 0 9204 9218 7746
mp 9205 9206 9219
* 167 6
= 9221 1
+ 6142 167
= 9223 1
+ 60 6
+ 69 5
+ 9226 167
= 9227 1
+ 60 5
s 9229
+ 9226 17
s 9231
= 9232 1
+ 9174 1
s 9234
+ 9175 5
s 9236
= 9237 1
+ 9174 192
+ 9175 6
= 9240 8178
= 1 9172
refl 9158
law 9243
subst 9242 9158 9174 9191 9244
refl 9239
law 9246
subst 9241 9174 9158 9245 9247
= 1 9240
addS 9174 1
law 9250
subst 9249 9239 9235 9251 9247
subst 9238 9239 9200 9248 9252
= 9232 192
+ 9226 1
+ 250 5
= 9255 9256
+ 5927 1
+ 276 5
= 9258 9259
all 9260
spec 29 59 1014
spec 9261 1 9262
spec 9257 5 9263
refl 9230
law 9265
subst 9254 9229 9234 9264 9266
subst 9233 9235 9200 9253 9267
addS 60 5
law 9269
subst 9228 9230 9200 9268 9270
= 9223 8182
subst 9272 58 60 1014 7873
subst 9224 9225 9200 9271 9273
mulS 6 1
law 9275
subst 9222 7871 9200 9274 9276
intro 9277
gen 9278
mp 9203 9220 9279
gen 9280
mp 63 9198 9281
intro 9282
* 51 192
= 9284 192
imp 56 9285
all 9286
* 51 0
= 9288 0
ind 56
mul0 51
law 9291
mp 9289 9290 9292
* 51 6
= 9294 1
+ 55 51
+ 2413 51
= 9297 1
+ 55 0
s 9299
+ 2413 0
s 9301
= 9302 1
s 55
s 2413
= 9305 192
refl 9304
law 9307
subst 9306 55 1 1014 9308
= 9302 192
add0 55
law 9311
refl 9300
law 9313
subst 9310 9299 55 9312 9314
subst 9303 9304 192 9309 9315
addS 55 0
law 9317
subst 9298 9300 192 9316 9318
mulS 51 1
law 9320
subst 9295 9296 192 9319 9321
intro 9322
gen 9323
mp 9287 9293 9324
mp 57 9283 9325
intro 9326
= 5656 1
+ 9011 1
+ 3536 5
= 9330 1
= 9330 13
refl 9329
law 9333
subst 9332 9011 0 9015 9334
subst 9331 2 1 5929 9335
mulS 1 0
law 9337
subst 9328 9329 1 9336 9338
gen 9339
mp 54 9327 9340
intro 9341
* 0 192
= 9343 0
imp 49 9344
all 9345
* 0 0
= 9347 0
ind 49
mul0 0
law 9350
mp 9348 9349 9351
* 0 6
= 9353 1
+ 48 0
+ 675 0
= 9356 1
add0 48
law 9358
subst 9357 48 0 1014 9359
mulS 0 1
law 9361
subst 9354 9355 0 9360 9362
intro 9363
gen 9364
mp 9346 9352 9365
mp 50 9342 9366
intro 9367
= 112 25
imp 9369 3576
= 127 8
imp 9371 3655
all 9372
spec 40 17 1014
spec 9373 5 9374
spec 9370 1 9375
= 623 1
spec 14 5 7357
subst 9377 13 8 9378 1014
subst 5103 42 8 9379 4474
mp 36 9376 9380
intro 9381
gen 9382
gen 9383
gen 9384
mp 47 9368 9385
intro 9386
+ 17 192
= 9388 8176
imp 9389 37
imp 38 9390
all 9391
= 1982 1973
imp 9393 103
ind 38
subst 8979 1973 1 1989 1014
subst 513 1982 1 9396 5217
intro 9397
mp 9394 9395 9398
= 8242 9
inj 25 8
law 9401
+ 111 6
= 9403 1
subst 9404 8176 9 9146 1014
= 1 9403
addS 17 1
law 9407
refl 9388
law 9409
subst 9406 9388 8242 9408 9410
subst 8245 9388 9 9405 9411
mp 9400 9402 9412
mp 36 1014 9413
intro 9414
intro 9415
gen 9416
mp 9392 9399 9417
gen 9418
gen 9419
mp 41 9387 9420
intro 9421
+ 111 18
= 9423 1
+ 596 5
= 9425 1
+ 4904 1
+ 17 112
= 613 9428
spec 2539 17 2540
spec 9429 1 9430
= 9425 13
refl 19
law 9433
subst 9432 18 4904 4914 9434
subst 9426 9427 31 9431 9435
= 1 9425
+ 596 1
+ 111 25
= 9438 9439
spec 5412 5 5413
spec 9440 1 9441
subst 9437 19 20 9442 9434
subst 9424 19 31 9436 9443
gen 9444
gen 9445
gen 9446
mp 35 9422 9447
intro 9448
+ 17 13
+ 134 17
= 1 9451
spec 5412 1 5413
spec 2538 5 9453
refl 26
law 9455
subst 9452 26 9450 9454 9456
= 9423 112
refl 20
law 9459
subst 9458 8 13 6854 9460
subst 9424 9450 26 9457 9461
subst 9426 20 26 9462 9442
gen 9463
gen 9464
gen 9465
mp 30 9449 9466
intro 9467
+ 18 192
+ 17 8176
= 9469 9470
imp 21 9471
all 9472
+ 8 0
+ 5 1973
= 9474 9475
ind 21
+ 18 0
= 9478 1
= 1 1982
refl 1973
law 9481
subst 9480 1973 1 1989 9482
subst 1284 1 1973 9483 5219
add0 8
law 9485
subst 9479 8 9475 9484 9486
mp 9476 9477 9487
+ 596 6
= 9489 1
s 19
s 9425
= 9492 1
s 20
s 9423
= 9495 1
+ 17 9
+ 111 9099
= 9498 112
= 1 8190
subst 9500 8176 9 9146 8219
refl 9497
law 9502
subst 9499 9 8176 9501 9503
= 1 9498
addS 17 8
law 9506
subst 9505 9497 9494 9507 9503
subst 9496 9497 9470 9504 9508
= 9492 192
refl 9491
law 9511
subst 9510 19 20 1014 9512
subst 9493 9494 9470 9509 9513
addS 18 1
law 9515
subst 9490 9491 9470 9514 9516
intro 9517
gen 9518
mp 9473 9488 9519
gen 9520
gen 9521
mp 24 9468 9522
intro 9523
+ 192 5
= 8176 9525
imp 14 9526
all 9527
= 1973 2
ind 14
= 1 6892
refl 2
law 9532
subst 9531 2 1 5929 9533
subst 1983 1 2 9534 1989
mp 9529 9530 9535
= 9099 1
s 13
+ 6 17
= 1 9539
spec 11 1 1014
spec 10 5 9541
refl 9525
law 9543
subst 9540 9525 9538 9542 9544
= 9099 192
refl 9
law 9547
subst 9546 8 13 1014 9548
subst 9537 9538 9525 9545 9549
subst 8191 9 9525 9550 9146
intro 9551
gen 9552
mp 9528 9536 9553
gen 9554
mp 16 9524 9555
intro 9556
+ 6 192
s 8176
= 9558 9559
imp 10 9560
all 9561
+ 192 0
= 9563 7363
ind 10
+ 6 0
= 9566 1
subst 8131 1 1973 9483 8153
add0 192
law 9569
subst 9567 192 7363 9568 9570
mp 9564 9565 9571
+ 167 6
= 9573 1
s 7
s 8192
= 9576 1
s 9
s 9099
= 9579 192
refl 9578
law 9581
subst 9580 9 8176 9501 9582
= 9576 192
refl 9575
law 9585
subst 9584 7 9 1014 9586
subst 9577 9578 9559 9583 9587
addS 6 1
law 9589
subst 9574 9575 9559 9588 9590
intro 9591
gen 9592
mp 9562 9572 9593
gen 9594
mp 12 9557 9595
intro 9596
+ 0 192
= 9598 192
imp 3 9599
all 9600
= 3543 0
ind 3
mp 9602 9603 3545
+ 0 6
= 9605 1
s 2
s 6892
= 9608 192
refl 9607
law 9610
subst 9609 2 1 1014 9611
addS 0 1
law 9613
subst 9606 9607 192 9612 9614
intro 9615
gen 9616
mp 9601 9604 9617
mp 4 9597 9618"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False) → (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((∀ n3 : Nat, ((n2 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) → ((∃ n2 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → ((∃ n2 : Nat, (n1 = (n2 + n2))) → (∀ n2 : Nat, ((((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))) → (∃ n3 : Nat, (n2 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))))))))))) :=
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
