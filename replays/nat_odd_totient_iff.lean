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
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 12
+ 22 2
v n6
= 23 24
imp 25 8
all 26
imp 27 8
s 4
+ 29 2
v n3
* 22 31
s 32
= 30 33
imp 34 8
all 35
imp 36 8
v n4
* 2 33
+ 39 4
= 38 40
imp 41 8
all 42
imp 43 8
imp 44 8
imp 37 45
imp 46 8
* 4 2
v n7
= 48 49
imp 50 8
all 51
imp 52 8
= 48 31
imp 54 8
all 55
imp 56 8
= 2 1
imp 57 58
imp 53 59
all 60
s 29
+ 62 2
s 22
* 64 31
s 65
= 63 66
imp 67 8
all 68
imp 69 8
* 2 66
+ 71 29
= 38 72
imp 73 8
all 74
imp 75 8
imp 76 8
imp 70 77
imp 78 8
imp 61 79
imp 61 8
= 30 66
imp 82 8
all 83
imp 84 8
+ 71 4
= 38 86
imp 87 8
all 88
imp 89 8
imp 90 8
imp 85 91
imp 92 8
imp 81 93
imp 94 8
imp 80 95
imp 96 8
imp 47 97
imp 28 98
all 99
all 100
s 31
+ 102 2
s 38
* 104 4
s 105
= 103 106
imp 107 8
all 108
imp 109 8
* 2 106
+ 111 31
= 12 112
imp 113 8
all 114
imp 115 8
imp 116 8
imp 110 117
imp 118 8
imp 119 8
imp 101 120
imp 121 8
imp 122 8
imp 21 123
imp 124 8
imp 125 8
all 126
imp 127 8
imp 128 8
all 129
imp 130 8
s 1
* 132 2
+ 133 1
= 4 134
imp 135 8
all 136
imp 137 8
imp 131 138
all 139
imp 58 8
= 2 132
imp 141 142
imp 140 143
imp 143 140
imp 145 8
imp 144 146
imp 147 8
all 148"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
= 7 17
imp 246 89
all 247
imp 248 89
imp 215 249
all 250
all 251
imp 201 89
imp 253 219
all 254
all 255
+ 51 1
* 51 5
s 258
= 257 259
imp 260 89
all 261
imp 262 89
* 1 259
+ 264 0
= 17 265
imp 266 89
all 267
imp 268 89
imp 269 89
imp 263 270
imp 271 89
= 184 0
imp 273 89
all 274
imp 275 89
* 183 127
s 277
= 7 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 5
= 142 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
v n6
= 59 292
imp 293 89
all 294
imp 295 89
= 59 127
imp 297 89
all 298
imp 299 89
= 1 51
imp 300 301
imp 296 302
all 303
s 6
+ 305 1
s 183
* 307 127
s 308
= 306 309
imp 310 89
all 311
imp 312 89
* 1 309
+ 314 6
= 142 315
imp 316 89
all 317
imp 318 89
imp 319 89
imp 313 320
imp 321 89
imp 304 322
imp 304 89
= 7 309
imp 325 89
all 326
imp 327 89
+ 314 5
= 142 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 328 334
imp 335 89
imp 324 336
imp 337 89
imp 323 338
imp 339 89
imp 291 340
imp 276 341
all 342
all 343
imp 272 89
imp 344 345
imp 346 89
imp 347 89
imp 272 348
imp 349 89
imp 350 89
all 351
imp 352 89
imp 353 89
all 354
imp 355 89
all 356
= 257 6
imp 358 89
all 359
imp 360 89
all 361
= 257 17
imp 363 89
all 364
imp 365 89
= 257 5
imp 367 89
all 368
imp 369 89
= 257 69
imp 371 89
all 372
imp 373 89
imp 370 374
imp 366 375
all 376
all 377
* 127 1
= 379 17
imp 380 89
all 381
imp 382 89
= 379 69
imp 384 89
all 385
imp 386 89
imp 383 387
all 388
all 389
all 390
imp 188 123
all 392
all 393
= 25 69
imp 395 89
all 396
imp 397 89
imp 370 398
all 399
all 400
= 8 127
imp 402 89
all 403
imp 404 89
= 59 17
imp 406 89
all 407
imp 408 89
imp 405 409
imp 370 410
all 411
imp 136 89
imp 412 413
imp 414 89
imp 415 89
imp 370 416
imp 417 89
imp 418 89
all 419
imp 420 89
all 421
all 422
s 127
= 7 424
imp 425 89
all 426
imp 427 89
* 424 1
+ 429 5
= 430 17
imp 431 89
all 432
imp 433 89
imp 434 89
imp 428 435
imp 436 89
imp 437 89
all 438
imp 439 89
all 440
all 441
* 278 1
+ 443 5
= 444 142
imp 445 89
all 446
imp 447 89
imp 448 89
imp 282 449
imp 450 89
imp 451 291
all 452
all 453
all 454
all 455
imp 291 89
all 457
imp 458 89
all 459
all 460
all 461
imp 370 212
all 463
* 5 5
* 5 465
s 466
= 58 467
imp 468 89
all 469
imp 470 89
imp 370 471
all 472
* 127 17
* 474 59
* 163 70
= 475 476
all 477
all 478
all 479
all 480
= 257 142
imp 482 89
all 483
imp 484 89
= 8 142
imp 486 89
all 487
imp 488 89
v n5
= 59 490
imp 491 89
all 492
imp 493 89
imp 489 494
imp 370 495
all 496
= 25 127
imp 498 89
all 499
imp 500 89
* 183 490
s 502
* 503 5
* 424 490
s 505
* 506 1
s 507
= 504 508
imp 509 89
all 510
imp 511 89
imp 512 89
all 513
imp 514 89
imp 249 515
imp 501 516
imp 497 517
imp 485 518
all 519
all 520
all 521
all 522
s 70
* 5 524
+ 525 1
* 17 526
s 527
s 69
* 529 524
= 528 530
all 531
all 532
all 533
imp 219 300
imp 370 535
all 536
= 7 127
imp 538 89
all 539
imp 540 89
* 6 142
s 542
* 543 1
* 424 142
s 545
* 546 17
s 547
= 544 548
imp 549 89
all 550
imp 551 89
imp 541 552
all 553
imp 554 89
all 555
imp 556 89
imp 537 557
imp 366 558
all 559
all 560
s 429
+ 474 5
* 562 563
+ 17 564
* 1 563
+ 566 17
* 567 424
+ 568 5
= 565 569
all 570
all 571
all 572
all 573
= 184 546
imp 575 89
all 576
imp 577 89
* 1 546
+ 579 17
= 490 580
imp 581 89
all 582
imp 583 89
imp 584 89
imp 578 585
imp 586 89
* 546 1
= 588 5
imp 589 89
all 590
imp 591 89
+ 490 5
= 593 580
imp 594 89
all 595
imp 596 89
imp 597 89
imp 578 598
imp 599 89
imp 592 600
imp 587 601
all 602
all 603
all 604
all 605
all 606
= 257 127
imp 608 89
all 609
imp 610 89
= 59 142
imp 612 89
all 613
imp 614 89
imp 405 615
imp 370 616
all 617
= 5 580
imp 619 89
all 620
imp 621 89
imp 622 89
imp 578 623
imp 624 89
= 184 490
imp 626 89
all 627
imp 628 89
* 183 292
s 630
= 7 631
imp 632 89
all 633
imp 634 89
v n7
* 1 631
+ 637 5
= 636 638
imp 639 89
all 640
imp 641 89
imp 642 89
imp 635 643
imp 644 89
= 127 638
imp 646 89
all 647
imp 648 89
imp 649 89
imp 635 650
imp 651 89
imp 645 652
imp 629 653
all 654
all 655
imp 656 89
imp 625 657
imp 658 89
imp 659 89
all 660
imp 661 89
imp 405 662
imp 618 663
imp 611 664
all 665
all 666
all 667
all 668
imp 291 489
all 670
all 671
all 672
all 673
s 142
+ 675 1
s 490
= 676 677
imp 678 89
all 679
imp 680 89
* 675 5
+ 682 127
= 683 490
* 675 1
+ 685 17
= 686 490
imp 687 219
imp 684 688
imp 681 689
all 690
all 691
all 692
all 693
all 694
all 695
= 184 424
imp 697 89
all 698
imp 699 89
+ 429 17
= 701 142
imp 702 89
all 703
imp 704 89
imp 705 89
imp 700 706
imp 707 89
= 430 142
imp 709 89
all 710
imp 711 89
imp 712 89
imp 428 713
imp 714 89
imp 715 119
imp 708 716
all 717
all 718
all 719
all 720
imp 291 451
all 722
all 723
all 724
all 725
= 7 546
imp 727 89
all 728
imp 729 89
+ 579 5
= 490 731
imp 732 89
all 733
imp 734 89
imp 735 89
imp 730 736
imp 737 89
imp 738 119
imp 587 739
all 740
all 741
all 742
all 743
all 744
= 143 5
imp 746 89
all 747
imp 748 89
* 183 142
s 750
= 7 751
imp 752 89
all 753
imp 754 89
* 1 751
+ 756 5
= 127 757
imp 758 89
all 759
imp 760 89
imp 761 89
imp 755 762
imp 763 89
imp 645 764
imp 629 765
all 766
all 767
imp 768 89
all 769
imp 770 89
imp 749 771
imp 412 772
imp 370 773
all 774
all 775
all 776
all 777
+ 424 1
s 682
= 779 780
imp 781 89
all 782
imp 783 89
* 1 780
+ 785 127
= 17 786
imp 787 89
all 788
imp 789 89
imp 790 89
imp 784 791
imp 792 89
= 184 292
imp 794 89
all 795
imp 796 89
* 183 636
s 798
= 7 799
imp 800 89
all 801
imp 802 89
v n8
* 1 799
+ 805 5
= 804 806
imp 807 89
all 808
imp 809 89
imp 810 89
imp 803 811
imp 812 89
imp 813 291
imp 797 814
all 815
all 816
imp 817 89
imp 793 818
imp 819 89
imp 820 89
all 821
imp 822 89
imp 823 89
all 824
imp 825 89
all 826
all 827
all 828
all 829
* 183 804
s 831
= 7 832
imp 833 89
all 834
imp 835 89
v n9
* 1 832
+ 838 5
= 837 839
imp 840 89
all 841
imp 842 89
imp 843 89
imp 836 844
imp 845 89
imp 846 645
imp 629 847
all 848
all 849
= 184 127
imp 851 89
all 852
imp 853 89
= 490 757
imp 855 89
all 856
imp 857 89
imp 858 89
imp 755 859
imp 860 89
imp 861 645
imp 854 862
imp 850 863
all 864
all 865
all 866
all 867
all 868
all 869
all 870
= 59 804
imp 872 89
all 873
imp 874 89
imp 875 302
all 876
imp 877 322
imp 877 89
imp 879 336
imp 880 89
imp 878 881
imp 882 89
imp 291 883
imp 797 884
all 885
all 886
imp 793 89
imp 887 888
imp 889 89
imp 890 89
imp 272 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 615 302
all 900
imp 901 89
s 292
= 184 903
imp 904 89
all 905
imp 906 89
imp 907 884
all 908
all 909
s 675
* 911 5
s 912
= 779 913
imp 914 89
all 915
imp 916 89
* 1 913
+ 918 127
= 17 919
imp 920 89
all 921
imp 922 89
imp 923 89
imp 917 924
imp 925 89
imp 926 89
imp 910 927
imp 928 89
imp 929 89
imp 272 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 902 938
imp 899 939
all 940
all 941
all 942
s 424
+ 944 1
= 945 913
imp 946 89
all 947
imp 948 89
+ 918 424
= 17 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 949 955
imp 956 89
imp 957 89
imp 910 958
imp 959 89
imp 960 89
imp 272 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 901 969
imp 899 970
all 971
all 972
all 973
imp 899 89
all 975
imp 976 89
all 977
all 978
+ 69 1
= 980 127
imp 981 89
imp 541 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 370 990
all 991
all 992
= 17 0
= 5 0
imp 994 995
= 7 142
imp 997 89
all 998
imp 999 89
+ 474 1
= 1001 142
imp 1002 89
imp 1000 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
imp 611 1008
imp 1009 89
imp 996 1010
imp 1011 89
imp 984 1012
all 1013
all 1014
all 1015
all 1016
imp 995 206
imp 366 987
imp 1019 89
imp 1018 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
all 1025
all 1026
= 1 127
imp 994 1028
+ 379 5
= 1030 142
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
imp 541 1035
imp 1036 89
imp 611 1037
imp 1038 89
imp 1029 1039
imp 1040 89
imp 984 1041
all 1042
all 1043
all 1044
all 1045
= 1 17
imp 995 1047
+ 70 5
= 1049 127
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
imp 249 1054
imp 1055 89
imp 366 1056
imp 1057 89
imp 1048 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
all 1063
all 1064
s 51
= 1066 0
= 1 5
imp 1067 1068
= 257 1066
imp 1070 89
all 1071
imp 1072 89
= 7 1066
imp 1074 89
all 1075
imp 1076 89
* 1066 1
+ 1078 5
= 1079 17
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
imp 1077 1084
imp 1085 89
imp 1073 1086
imp 1087 89
imp 1069 1088
imp 1089 89
imp 207 301
imp 1090 1091
all 1092
all 1093
+ 1 1
= 5 1095
imp 1096 89
all 1097
imp 1098 89
= 1078 5
imp 1100 89
all 1101
imp 1102 89
imp 1099 1103
imp 1103 1099
imp 1105 89
imp 1104 1106
imp 1107 89
all 1108
imp 231 89
all 1110
imp 1111 89
imp 1112 206
all 1113
= 379 18
imp 1115 89
all 1116
imp 1117 89
= 379 5
imp 1119 89
all 1120
imp 1121 89
imp 1118 1122
imp 383 1123
all 1124
all 1125
all 1126
imp 1118 383
imp 1122 1128
all 1129
all 1130
all 1131
+ 17 163
+ 0 379
= 1133 1134
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
= 70 5
imp 1142 89
all 1143
imp 1144 89
imp 1141 1145
all 1146
all 1147
* 142 5
+ 127 1149
* 142 1
+ 17 1151
= 1150 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
+ 17 1149
+ 127 1151
= 1160 1161
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1159 1168
all 1169
all 1170
all 1171
= 779 490
imp 1173 89
all 1174
imp 1175 89
* 142 127
+ 1177 17
= 1178 490
imp 1179 89
imp 1176 1180
imp 1181 89
= 7 490
imp 1183 89
all 1184
imp 1185 89
+ 1149 1
= 1187 490
imp 1188 89
imp 1186 1189
imp 1190 89
= 127 5
= 17 1
imp 1193 89
imp 1192 1194
imp 1195 89
imp 1191 1196
imp 1182 1197
all 1198
all 1199
all 1200
all 1201
all 1202
all 1203
imp 1041 984
imp 1012 1205
imp 611 1206
all 1207
all 1208
all 1209
all 1210
imp 1041 981
imp 1012 1212
all 1213
all 1214
all 1215
all 1216
+ 142 379
= 1133 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1060 1225
all 1226
all 1227
all 1228
imp 207 123
imp 1145 1230
all 1231
all 1232
+ 17 142
* 490 5
+ 1234 1235
+ 17 127
* 490 1
+ 1237 1238
= 1236 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
+ 142 1235
+ 127 1238
= 1247 1248
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1246 1255
all 1256
all 1257
all 1258
all 1259
imp 1255 1246
all 1261
all 1262
all 1263
all 1264
imp 1145 1141
all 1266
all 1267
+ 127 17
+ 1269 1151
= 1150 1270
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 1277 1122
imp 1122 1277
imp 1279 89
imp 1278 1280
imp 1281 89
all 1282
all 1283
all 1284
+ 1237 1
= 1286 5
imp 1287 89
all 1288
imp 1289 89
imp 201 1290
imp 1159 1291
all 1292
all 1293
all 1294
+ 5 127
= 184 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 123
imp 1159 1301
all 1302
all 1303
all 1304
imp 541 119
imp 854 1306
imp 1159 1307
all 1308
all 1309
all 1310
+ 127 1235
+ 17 1238
= 1312 1313
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
= 1247 1313
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1320 1327
imp 1255 1328
all 1329
all 1330
all 1331
all 1332
+ 17 379
= 1133 1334
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
all 1341
all 1342
* 0 5
+ 127 1344
+ 17 48
= 1345 1346
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 119
imp 119 1353
imp 1355 89
imp 1354 1356
imp 1357 89
all 1358
all 1359
= 142 0
= 5 127
imp 1361 1362
= 257 490
imp 1364 89
all 1365
imp 1366 89
+ 1238 17
= 1368 142
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
imp 629 1373
imp 1374 89
imp 1367 1375
imp 1376 89
imp 1363 1377
imp 1378 89
imp 1361 1047
+ 1238 5
= 1381 127
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
imp 1186 1386
imp 1387 89
imp 1367 1388
imp 1389 89
imp 1380 1390
imp 1391 89
* 292 5
+ 490 1393
* 292 1
+ 142 1395
= 1394 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
imp 1403 119
imp 119 1403
imp 1405 89
imp 1404 1406
imp 1407 89
imp 1392 1408
imp 1379 1409
all 1410
all 1411
all 1412
all 1413
all 1414
imp 994 1362
+ 379 17
= 1417 142
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
imp 854 1422
imp 1423 89
imp 611 1424
imp 1425 89
imp 1416 1426
imp 1427 89
imp 1041 119
imp 1428 1429
all 1430
all 1431
all 1432
all 1433
= 1049 0
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
imp 249 1439
imp 1440 89
imp 366 1441
imp 1442 89
imp 1018 1443
imp 1444 89
imp 1445 206
all 1446
all 1447
= 70 127
imp 1449 89
all 1450
imp 1451 89
imp 206 1452
imp 1452 206
imp 1454 89
imp 1453 1455
imp 1456 89
imp 1060 1457
all 1458
all 1459
all 1460
+ 142 69
+ 127 70
= 1462 1463
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 995 1028
= 1049 142
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
imp 249 1476
imp 1477 89
imp 366 1478
imp 1479 89
imp 1471 1480
imp 1481 89
imp 1482 1047
all 1483
imp 201 1484
imp 1470 1485
all 1486
all 1487
all 1488
imp 1090 206
all 1490
imp 1099 1491
imp 1491 1099
imp 1493 89
imp 1492 1494
imp 1495 89
all 1496
imp 1099 89
imp 1090 301
all 1499
imp 1498 1500
imp 1500 1498
imp 1502 89
imp 1501 1503
imp 1504 89
all 1505
* 1066 5
+ 1507 51
= 1078 1508
imp 1509 89
all 1510
all 1511
imp 1511 89
imp 1513 89
all 1514
= 1508 1095
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
all 1520
+ 1078 51
= 5 1522
imp 1523 89
all 1524
imp 1525 89
imp 1498 1526
imp 1526 1498
imp 1528 89
imp 1527 1529
imp 1530 89
all 1531
+ 1066 1
= 1533 5
imp 1534 89
all 1535
imp 1536 89
imp 301 89
imp 1538 1068
imp 409 1539
all 1540
imp 1541 89
imp 1537 1542
imp 1543 89
imp 1544 89
imp 1068 89
imp 1546 89
imp 1538 1547
imp 1548 89
imp 1549 89
imp 409 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1545 1555
imp 1537 1556
all 1557
= 48 5
imp 1559 89
all 1560
imp 1561 89
imp 1562 206
all 1563
imp 995 89
imp 207 1565
imp 1145 1566
all 1567
all 1568
imp 249 89
imp 1537 1570
imp 1571 89
imp 1572 89
imp 409 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1545 1578
imp 1537 1579
all 1580
imp 1145 1122
imp 383 1582
all 1583
all 1584
all 1585
* 0 0
+ 1587 1
= 1588 0
imp 1589 89
all 1590
imp 1591 89
* 51 51
= 257 1593
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1592 1598
imp 1599 89
s 465
+ 1601 1
* 6 6
= 1602 1603
imp 1604 89
all 1605
imp 1606 89
all 1607
+ 465 1
= 1609 465
imp 1610 89
all 1611
imp 1612 89
imp 1607 89
imp 1613 1614
imp 1615 89
all 1616
= 1609 17
imp 1618 89
all 1619
imp 1620 89
= 184 1603
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
imp 1621 1626
imp 1627 89
= 1609 424
imp 1629 89
all 1630
imp 1631 89
= 945 1603
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
imp 1632 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1628 1642
all 1643
all 1644
imp 1628 89
all 1646
imp 1647 89
all 1648
= 5 51
imp 1650 89
imp 202 1545
imp 1651 1652
imp 1145 1653
all 1654
all 1655
= 1533 17
imp 1657 89
all 1658
imp 1659 89
imp 201 1545
imp 1660 1661
imp 1145 1662
all 1663
all 1664
= 676 127
imp 1666 89
all 1667
imp 1668 89
s 161
+ 1670 1
= 1671 163
imp 1672 89
all 1673
imp 1674 89
imp 123 1675
imp 366 1676
imp 1669 1677
all 1678
all 1679
all 1680
all 1681
= 7 465
imp 1683 89
all 1684
imp 1685 89
imp 1537 1686
all 1687
imp 1628 249
imp 1660 1689
all 1690
all 1691
all 1689
imp 1537 1693
all 1694
* 17 17
+ 1696 1
= 1697 127
imp 1698 89
all 1699
imp 1700 89
= 1609 127
imp 1702 89
all 1703
imp 1704 89
= 779 1603
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
imp 1705 1710
imp 1711 89
imp 1712 123
imp 1701 1713
all 1714
all 1715
all 1716
all 1713
imp 409 89
imp 1718 1719
imp 1537 1720
all 1721
imp 1722 89
imp 1537 1723
imp 1724 89
imp 1544 1725
imp 1725 1544
imp 1727 89
imp 1726 1728
imp 1729 89
all 1730
imp 300 89
imp 219 1732
imp 1537 1733
all 1734
imp 1538 1047
imp 300 1736
all 1737
imp 1738 89
imp 1660 1739
imp 1740 89
imp 1735 1741
imp 1625 1742
imp 1660 1743
all 1744
all 1745
= 1533 1066
imp 1747 89
all 1748
imp 1749 89
= 59 1066
imp 1751 89
all 1752
imp 1753 89
= 1 1066
imp 1538 1755
imp 1754 1756
all 1757
imp 1758 89
imp 1750 1759
imp 1760 89
imp 1544 1719
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1538 1766
all 1767
imp 1103 89
imp 1526 1769
all 1770
= 17 1522
imp 1772 89
all 1773
imp 1774 89
imp 1145 1775
imp 1526 1776
all 1777
all 1778
imp 1755 89
imp 1780 1526
imp 1544 1781
all 1782
s 1066
+ 1784 1
= 1785 5
imp 1786 89
all 1787
imp 1788 89
s 1784
* 1790 1
= 1791 5
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 1526 89
imp 409 1797
imp 1798 89
imp 1799 89
imp 1544 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1796 1805
imp 1789 1806
all 1807
imp 501 216
imp 132 206
imp 1810 89
imp 1809 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
all 1816
all 1817
+ 127 1507
+ 17 1078
= 1819 1820
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
= 17 1095
imp 1828 89
all 1829
imp 1830 89
imp 1831 1099
imp 1099 1831
imp 1833 89
imp 1832 1834
imp 1835 89
imp 1827 1836
imp 1836 1827
imp 1838 89
imp 1837 1839
imp 1840 89
all 1841
all 1842
= 1151 5
imp 1844 89
all 1845
imp 1846 89
imp 1255 1847
imp 1847 1255
imp 1849 89
imp 1848 1850
imp 1851 89
imp 120 1852
all 1853
all 1854
all 1855
all 1856
imp 1813 1099
all 1858
imp 1859 1836
imp 1836 1859
imp 1861 89
imp 1860 1862
imp 1863 89
imp 219 1864
all 1865
all 1866
imp 1797 1099
imp 1099 1797
imp 1869 89
imp 1868 1870
imp 1871 89
all 1872
imp 1775 1526
imp 1526 1775
imp 1875 89
imp 1874 1876
imp 1877 89
imp 1859 1878
imp 1878 1859
imp 1880 89
imp 1879 1881
imp 1882 89
imp 219 1883
all 1884
all 1885
imp 1526 1859
imp 1775 1887
all 1888
all 1889
imp 366 367
= 25 51
imp 1892 89
all 1893
imp 1894 89
imp 1895 206
imp 1896 89
imp 1891 1897
imp 1898 89
imp 1899 1099
all 1900
imp 1780 1901
imp 1544 1902
all 1903
= 5 1066
imp 1905 89
imp 1145 1906
imp 1526 1907
all 1908
all 1909
= 7 69
imp 1911 89
all 1912
imp 1913 89
imp 207 1914
imp 1741 1915
all 1916
all 1917
= 59 636
imp 1919 89
all 1920
imp 1921 89
imp 1922 302
all 1923
imp 1924 322
imp 1924 89
imp 1926 336
imp 1927 89
imp 1925 1928
imp 1929 89
imp 291 1930
imp 276 1931
all 1932
all 1933
= 779 259
imp 1935 89
all 1936
imp 1937 89
+ 264 127
= 17 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1938 1944
imp 1945 89
imp 1946 89
imp 1934 1947
imp 1948 89
imp 1949 89
imp 272 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 206
all 1959
all 1960
= 184 636
imp 1962 89
all 1963
imp 1964 89
= 59 837
imp 1966 89
all 1967
imp 1968 89
imp 1969 302
all 1970
imp 1971 322
imp 1971 89
imp 1973 336
imp 1974 89
imp 1972 1975
imp 1976 89
imp 291 1977
imp 1965 1978
all 1979
all 1980
* 677 5
s 1982
= 779 1983
imp 1984 89
all 1985
imp 1986 89
* 1 1983
+ 1988 127
= 17 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1987 1994
imp 1995 89
imp 1996 89
imp 1981 1997
imp 1998 89
imp 1999 89
imp 272 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 615 301
imp 494 2009
all 2010
imp 2011 209
imp 2011 89
imp 2013 119
imp 2014 89
imp 2012 2015
imp 2016 89
imp 2017 89
imp 2008 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 938 2023
all 2024
all 2025
all 2026
= 676 1983
imp 2028 89
all 2029
imp 2030 89
+ 1988 142
= 17 2032
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
imp 2031 2037
imp 2038 89
imp 2039 89
imp 1981 2040
imp 2041 89
imp 2042 89
imp 272 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2008 119
imp 2051 2052
all 2053
all 2054
all 2055
all 2056
s 636
= 184 2058
imp 2059 89
all 2060
imp 2061 89
imp 2062 1978
all 2063
all 2064
s 677
* 2066 5
s 2067
= 779 2068
imp 2069 89
all 2070
imp 2071 89
* 1 2068
+ 2073 127
= 17 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 2072 2079
imp 2080 89
imp 2081 89
imp 2065 2082
imp 2083 89
imp 2084 89
imp 272 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
= 1 6
imp 2011 2094
imp 2013 1068
imp 2096 89
imp 2095 2097
imp 2098 89
imp 2093 2099
imp 2051 2100
all 2101
all 2102
all 2103
all 2104
imp 409 301
imp 300 2106
all 2107
imp 615 2106
all 2109
imp 2108 2110
imp 383 2111
all 2112
all 2113
all 2114
imp 409 302
all 2116
imp 2108 2117
all 2118
all 2119
imp 409 409
imp 102 2121
all 2122
imp 2123 89
imp 92 2124
imp 2125 89
imp 2126 89
imp 102 2127
imp 2128 89
all 2129
imp 300 409
imp 615 2131
all 2132
imp 2133 89
imp 409 2134
imp 2135 89
imp 2136 89
imp 300 2137
imp 2138 89
imp 615 409
imp 300 2140
all 2141
imp 2142 89
imp 300 2143
imp 2144 89
imp 2145 89
imp 409 2146
imp 2147 89
imp 2139 2148
all 2149
all 2150
all 2151
= 1151 127
imp 2153 89
all 2154
imp 2155 89
imp 1159 1320
imp 2156 2157
all 2158
all 2159
all 2160
all 2161
imp 494 409
imp 615 2163
all 2164
imp 2165 89
imp 615 2166
imp 2167 89
imp 2168 89
imp 300 2169
imp 2170 89
imp 300 2163
all 2172
imp 2173 89
imp 615 2174
imp 2175 89
imp 2176 89
imp 409 2177
imp 2178 89
imp 2171 2179
imp 1255 2180
all 2181
all 2182
all 2183
all 2184
= 127 0
= 5 17
imp 2186 2187
= 184 142
imp 2189 89
all 2190
imp 2191 89
+ 1151 17
= 2193 127
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
imp 2192 2198
imp 2199 89
imp 485 2200
imp 2201 89
imp 2188 2202
imp 2203 89
imp 494 2140
all 2205
imp 2206 89
imp 300 2207
imp 2208 89
imp 2209 89
imp 615 2210
imp 2211 89
imp 2179 2212
imp 2204 2213
all 2214
all 2215
all 2216
all 2217
imp 2139 89
all 2219
imp 2220 89
imp 501 2221
all 2222
all 2223
all 2224
all 2221
all 2226
* 474 1
= 2228 163
imp 2229 89
all 2230
imp 2231 89
imp 1145 2232
all 2233
all 2234
all 2235
imp 994 89
imp 2232 1145
imp 2237 2238
all 2239
all 2240
all 2241
= 379 490
imp 2243 89
all 2244
imp 2245 89
= 379 142
imp 2247 89
all 2248
imp 2249 89
imp 494 615
imp 296 2251
all 2252
imp 2253 89
imp 2250 2254
imp 2255 89
imp 2256 89
imp 2246 2257
imp 2258 89
* 17 490
= 59 2260
imp 2261 89
all 2262
imp 2263 89
* 17 142
= 59 2265
imp 2266 89
all 2267
imp 2268 89
* 17 127
= 59 2270
imp 2271 89
all 2272
imp 2273 89
imp 2269 2274
imp 2264 2275
imp 2259 2276
all 2277
all 2278
all 2279
all 2280
all 2281
imp 119 1145
all 2283
all 2284
= 55 17
imp 2286 89
all 2287
imp 2288 89
= 59 51
imp 2290 89
all 2291
imp 2292 89
imp 409 2293
imp 300 2294
all 2295
imp 2296 89
imp 97 2297
imp 2298 89
imp 2299 89
imp 2289 2300
imp 2301 89
imp 2108 2302
all 2303
all 2304
= 59 474
imp 2306 89
all 2307
imp 2308 89
imp 2309 300
imp 300 2309
imp 2311 89
imp 2310 2312
imp 2313 89
imp 2117 2314
all 2315
all 2316
all 2317
imp 409 2009
all 2319
imp 2309 409
imp 409 2309
imp 2322 89
imp 2321 2323
imp 2324 89
imp 2320 2325
all 2326
all 2327
all 2328
= 59 1177
imp 2330 89
all 2331
imp 2332 89
imp 2333 2106
all 2334
imp 2108 89
imp 2110 2336
imp 2337 89
imp 2335 2338
imp 2338 2335
imp 2340 89
imp 2339 2341
imp 2342 89
all 2343
all 2344
all 2345
= 1533 127
imp 2347 89
all 2348
imp 2349 89
imp 1538 1028
imp 615 2351
all 2352
imp 2353 89
imp 2350 2354
imp 2355 89
imp 383 89
* 837 636
= 184 2358
imp 2359 89
all 2360
imp 2361 89
v n10
* 2363 837
= 59 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 302
all 2369
imp 2370 322
imp 2370 89
imp 2372 336
imp 2373 89
imp 2371 2374
imp 2375 89
imp 291 2376
imp 2362 2377
all 2378
all 2379
* 636 490
s 2381
* 2382 5
s 2383
= 676 2384
imp 2385 89
all 2386
imp 2387 89
* 1 2384
+ 2389 142
= 17 2390
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 2388 2395
imp 2396 89
imp 2397 89
imp 2380 2398
imp 2399 89
imp 2400 89
imp 272 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2362 1978
all 2410
all 2411
+ 142 127
s 2413
+ 2414 1
= 2415 2384
imp 2416 89
all 2417
imp 2418 89
+ 2389 2413
= 17 2420
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
imp 2419 2425
imp 2426 89
imp 2427 89
imp 2412 2428
imp 2429 89
imp 2430 89
imp 272 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2008 2439
imp 2409 2440
all 2441
all 2442
s 2358
= 184 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 2377
all 2449
all 2450
s 2382
* 2452 5
s 2453
= 676 2454
imp 2455 89
all 2456
imp 2457 89
* 1 2454
+ 2459 142
= 17 2460
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 2458 2465
imp 2466 89
imp 2467 89
imp 2451 2468
imp 2469 89
imp 2470 89
imp 272 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2448 1978
all 2480
all 2481
= 2415 2454
imp 2483 89
all 2484
imp 2485 89
+ 2459 2413
= 17 2487
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
imp 2486 2492
imp 2493 89
imp 2494 89
imp 2482 2495
imp 2496 89
imp 2497 89
imp 272 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2093 2506
imp 2479 2507
all 2508
all 2509
imp 2443 2510
imp 2357 2511
imp 2356 2512
all 2513
all 2514
all 2515
imp 494 302
all 2517
= 184 804
imp 2519 89
all 2520
imp 2521 89
v n11
* 2523 2363
= 59 2524
imp 2525 89
all 2526
imp 2527 89
imp 2528 302
all 2529
imp 2530 322
imp 2530 89
imp 2532 336
imp 2533 89
imp 2531 2534
imp 2535 89
imp 291 2536
imp 2522 2537
all 2538
all 2539
* 903 5
s 2541
= 676 2542
imp 2543 89
all 2544
imp 2545 89
* 1 2542
+ 2547 142
= 17 2548
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
imp 2546 2553
imp 2554 89
imp 2555 89
imp 2540 2556
imp 2557 89
imp 2558 89
imp 272 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
= 59 2363
imp 2568 89
all 2569
imp 2570 89
imp 2571 302
all 2572
imp 2573 322
imp 2573 89
imp 2575 336
imp 2576 89
imp 2574 2577
imp 2578 89
imp 291 2579
imp 1965 2580
all 2581
all 2582
imp 2583 1997
imp 2584 89
imp 2585 89
imp 272 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2522 2580
all 2595
all 2596
= 2415 2542
imp 2598 89
all 2599
imp 2600 89
+ 2547 2413
= 17 2602
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
imp 2601 2607
imp 2608 89
imp 2609 89
imp 2597 2610
imp 2611 89
imp 2612 89
imp 272 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2594 2621
imp 2567 2622
all 2623
all 2624
s 804
= 184 2626
imp 2627 89
all 2628
imp 2629 89
imp 2630 2537
all 2631
all 2632
s 903
* 2634 5
s 2635
= 676 2636
imp 2637 89
all 2638
imp 2639 89
* 1 2636
+ 2641 142
= 17 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 2640 2647
imp 2648 89
imp 2649 89
imp 2633 2650
imp 2651 89
imp 2652 89
imp 272 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2630 2580
all 2662
all 2663
= 2415 2636
imp 2665 89
all 2666
imp 2667 89
+ 2641 2413
= 17 2669
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
imp 2668 2674
imp 2675 89
imp 2676 89
imp 2664 2677
imp 2678 89
imp 2679 89
imp 272 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2594 2688
imp 2661 2689
all 2690
all 2691
imp 2625 2692
imp 2518 2693
all 2694
all 2695
all 2696
all 2697
* 2363 804
+ 2699 2058
= 184 2700
imp 2701 89
all 2702
imp 2703 89
imp 2704 2537
all 2705
all 2706
* 804 292
+ 2708 677
s 2709
* 2710 5
s 2711
= 676 2712
imp 2713 89
all 2714
imp 2715 89
* 1 2712
+ 2717 142
= 17 2718
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
imp 2716 2723
imp 2724 89
imp 2725 89
imp 2707 2726
imp 2727 89
imp 2728 89
imp 272 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
= 779 2636
imp 2738 89
all 2739
imp 2740 89
+ 2641 127
= 17 2742
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
imp 2741 2747
imp 2748 89
imp 2749 89
imp 2664 2750
imp 2751 89
imp 2752 89
imp 272 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2704 2580
all 2762
all 2763
= 2415 2712
imp 2765 89
all 2766
imp 2767 89
+ 2717 2413
= 17 2769
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
imp 2768 2774
imp 2775 89
imp 2776 89
imp 2764 2777
imp 2778 89
imp 2779 89
imp 272 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2761 2788
imp 2737 2789
all 2790
all 2791
imp 1000 2792
all 2793
imp 2443 2794
imp 2357 2795
imp 2356 2796
all 2797
all 2798
all 2799
imp 1145 89
all 2443
imp 2801 2802
imp 1741 2803
all 2804
all 2805
imp 1122 1118
imp 383 2807
all 2808
all 2809
all 2810
= 59 1269
imp 2812 89
all 2813
imp 2814 89
imp 2815 301
imp 300 2816
all 2817
imp 2818 2108
imp 2108 2818
imp 2820 89
imp 2819 2821
imp 2822 89
all 2823
all 2824
imp 797 1931
all 2826
all 2827
imp 2828 888
imp 2829 89
imp 2830 89
imp 272 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 797 1978
all 2840
all 2841
imp 2842 888
imp 2843 89
imp 2844 89
imp 272 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
+ 804 292
= 184 2854
imp 2855 89
all 2856
imp 2857 89
imp 2858 1978
all 2859
all 2860
+ 490 127
s 2862
+ 2863 1
+ 292 142
s 2865
* 2866 5
s 2867
= 2864 2868
imp 2869 89
all 2870
imp 2871 89
* 1 2868
+ 2873 2862
= 17 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
imp 2872 2879
imp 2880 89
imp 2881 89
imp 2861 2882
imp 2883 89
imp 2884 89
imp 272 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2853 2893
all 2894
all 2895
imp 2839 2896
all 2897
all 2898
* 490 636
= 184 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 884
all 2905
all 2906
* 127 142
s 2908
+ 2909 1
* 127 490
s 2911
* 2912 5
s 2913
= 2910 2914
imp 2915 89
all 2916
imp 2917 89
* 1 2914
+ 2919 2908
= 17 2920
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 2918 2925
imp 2926 89
imp 2927 89
imp 2907 2928
imp 2929 89
imp 2930 89
imp 272 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
all 2939
imp 2839 2940
all 2941
all 2942
= 1533 142
imp 2944 89
all 2945
imp 2946 89
= 1 142
imp 1538 2948
imp 494 2949
all 2950
imp 2951 89
imp 2947 2952
imp 2953 89
imp 2156 89
imp 1965 884
all 2956
all 2957
imp 2958 2040
imp 2959 89
imp 2960 89
imp 272 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
* 804 636
= 184 2970
imp 2971 89
all 2972
imp 2973 89
* 837 804
= 59 2975
imp 2976 89
all 2977
imp 2978 89
imp 2979 302
all 2980
imp 2981 322
imp 2981 89
imp 2983 336
imp 2984 89
imp 2982 2985
imp 2986 89
imp 291 2987
imp 2974 2988
all 2989
all 2990
* 292 490
s 2992
* 2993 5
s 2994
= 779 2995
imp 2996 89
all 2997
imp 2998 89
* 1 2995
+ 3000 127
= 17 3001
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
imp 2999 3006
imp 3007 89
imp 3008 89
imp 2991 3009
imp 3010 89
imp 3011 89
imp 272 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
= 13 163
imp 3020 3021
imp 2969 3022
imp 2955 3023
imp 2954 3024
all 3025
all 3026
all 3027
all 3028
= 208 127
= 2910 2995
imp 3031 89
all 3032
imp 3033 89
+ 3000 2908
= 17 3035
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
imp 3034 3040
imp 3041 89
imp 3042 89
imp 2991 3043
imp 3044 89
imp 3045 89
imp 272 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3030 3054
imp 2969 3055
imp 2955 3056
imp 2954 3057
all 3058
all 3059
all 3060
all 3061
imp 797 2988
all 3063
all 3064
imp 3065 888
imp 3066 89
imp 3067 89
imp 272 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 899 3076
all 3077
all 3078
imp 1145 3079
all 3080
all 3081
imp 102 302
all 3083
imp 3084 322
imp 3084 89
imp 3086 336
imp 3087 89
imp 3085 3088
imp 3089 89
imp 291 3090
imp 276 3091
all 3092
all 3093
imp 3094 1947
imp 3095 89
imp 3096 89
imp 272 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 206
all 3106
imp 3020 1145
imp 2969 3108
all 3109
all 3110
all 3111
all 3112
imp 2522 1978
all 3114
all 3115
imp 3116 2556
imp 3117 89
imp 3118 89
imp 272 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 2958 1997
imp 3128 89
imp 3129 89
imp 272 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 1145
imp 3127 3139
all 3140
all 3141
imp 1145 3142
all 3143
all 3144
imp 409 119
imp 1145 3146
all 3147
all 3148
imp 2293 301
all 3150
imp 2293 89
imp 1544 3152
all 3153
imp 2293 2106
all 3155
imp 89 89
imp 3156 3157
imp 3157 3156
imp 3159 89
imp 3158 3160
imp 3161 89
all 3162
imp 409 3150
all 3164
imp 3165 3157
imp 3157 3165
imp 3167 89
imp 3166 3168
imp 3169 89
all 3170
imp 2839 1099
all 3172
imp 1789 3173
all 3174
= 0 1522
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
= 184 1066
imp 3181 89
all 3182
imp 3183 89
imp 1754 302
all 3185
imp 3186 322
imp 3186 89
imp 3188 336
imp 3189 89
imp 3187 3190
imp 3191 89
imp 291 3192
imp 3184 3193
all 3194
all 3195
* 1784 5
s 3197
= 779 3198
imp 3199 89
all 3200
imp 3201 89
* 1 3198
+ 3203 127
= 17 3204
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
imp 3202 3209
imp 3210 89
imp 3211 89
imp 3196 3212
imp 3213 89
imp 3214 89
imp 272 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 301
all 3224
= 184 51
imp 3226 89
all 3227
imp 3228 89
imp 2293 302
all 3230
imp 3231 322
imp 3231 89
imp 3233 336
imp 3234 89
imp 3232 3235
imp 3236 89
imp 291 3237
imp 3229 3238
all 3239
all 3240
s 1507
= 779 3242
imp 3243 89
all 3244
imp 3245 89
* 1 3242
+ 3247 127
= 17 3248
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
imp 3246 3253
imp 3254 89
imp 3255 89
imp 3241 3256
imp 3257 89
imp 3258 89
imp 272 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 301
all 3268
imp 1651 1905
imp 2839 301
imp 3270 3271
all 3272
all 3273
imp 2839 1526
all 3275
imp 1756 3276
imp 3276 1756
hyp
= 8 1066
imp 3280 89
all 3281
imp 3282 89
spec 229 1 3279
spec 228 1066 3284
imp 1789 89
imp 3286 3283
spec 255 1066 3279
spec 3287 1 3288
imp 2839 89
all 3290
spec 978 1 3279
spec 977 1 3292
spec 1531 1 3279
mp 1528 3279 3279
intro 3295
intro 3296
mp 1530 3294 3297
intro 3298
dne 3299
imp 3138 1526
spec 3301 1 3279
mp 2839 3302 3279
mp 1526 3300 3303
imp 3138 1099
= 1785 17
imp 3306 89
all 3307
imp 3308 89
spec 3174 5 3279
mp 3309 3310 3279
spec 3305 1 3311
mp 2839 3312 3279
mp 1099 3304 3313
mp 89 3279 3314
intro 3315
gen 3316
mp 3291 3293 3317
intro 3318
dne 3319
intro 3320
mp 3286 3289 3321
mp 3283 3285 3322
= 51 1
imp 3324 89
imp 3325 1537
imp 370 3326
spec 225 51 3279
spec 3327 1 3328
= 0 1
imp 3330 89
imp 3331 370
imp 112 3332
spec 225 0 3279
spec 3333 1 3334
spec 112 1 3279
mp 112 3335 3336
imp 629 341
all 3338
all 3339
* 424 5
s 3341
= 257 3342
imp 3343 89
all 3344
imp 3345 89
* 1 3342
+ 3347 0
= 17 3348
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
imp 3346 3353
imp 3354 89
imp 3355 89
imp 3340 3356
imp 3357 89
imp 3358 89
imp 272 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
spec 3275 0 3279
refl 1
law 3369
subst 1068 1 0 3279 3370
spec 356 0 3279
subst 3367 0 1 3371 3372
mp 3367 3368 3373
mp 3179 3279 3374
intro 3375
refl 0
law 3377
subst 206 0 1 3279 3378
mp 206 3376 3379
intro 3380
mp 3331 3337 3381
mp 370 3329 3382
refl 51
law 3384
subst 301 51 1 3279 3385
mp 301 3279 3386
intro 3387
mp 3325 3383 3388
mp 1537 3323 3389
intro 3390
intro 3391
mp 3278 3279 3392
= 17 51
imp 3394 89
= 17 1066
imp 3395 3396
imp 3138 301
imp 3397 3398
spec 3273 5 3279
spec 3399 1 3400
mp 3270 3401 3279
mp 2839 3402 3279
subst 1068 1 51 3403 3370
* 1066 0
+ 3405 51
= 51 3406
= 51 1522
imp 3408 89
spec 3409 0 3279
= 1 3406
= 3406 1
+ 0 51
spec 3 51 3279
+ 1 51
= 3406 3415
= 3405 1
+ 51 51
* 3418 0
mul0 3418
law 3420
* 1 0
= 3405 3422
= 1 3418
= 3418 1
+ 51 0
s 3426
= 3427 208
add0 51
law 3429
refl 3427
law 3431
subst 3428 3426 51 3430 3432
addS 51 0
law 3434
subst 3425 3427 1066 3433 3435
refl 3418
law 3437
subst 3424 3418 1066 3436 3438
refl 3405
law 3440
subst 3423 1066 3418 3439 3441
subst 3417 3419 0 3421 3442
refl 3406
law 3444
subst 3416 3405 0 3443 3445
subst 3412 3413 51 3414 3446
subst 3411 3406 51 3447 3445
mp 3407 3410 3448
intro 3449
subst 1526 51 1 3404 3450
intro 3451
gen 3452
intro 3453
mp 3277 3393 3454
intro 3455
gen 3456
intro 3457
spec 3224 1 3279
= 676 3342
imp 3460 89
all 3461
imp 3462 89
+ 3347 142
= 17 3464
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 3463 3469
imp 3470 89
imp 3471 89
imp 3340 3472
imp 3473 89
imp 3474 89
imp 272 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
mp 1651 3279 3279
subst 3483 5 1066 3484 3279
mp 3223 3459 3485
mp 301 3279 3486
intro 3487
spec 3268 1 3279
subst 3483 5 51 3279 3279
mp 3267 3489 3490
mp 301 3279 3491
intro 3492
mp 1651 3488 3493
intro 3494
dne 3495
intro 3496
intro 3497
gen 3498
gen 3499
mp 3274 3458 3500
intro 3501
= 1533 3242
imp 3503 89
all 3504
imp 3505 89
+ 3247 51
= 17 3507
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
imp 3506 3512
imp 3513 89
imp 3514 89
imp 3241 3515
imp 3516 89
imp 3517 89
imp 272 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
= 676 3242
imp 3527 89
all 3528
imp 3529 89
+ 3247 142
= 17 3531
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
imp 3530 3536
imp 3537 89
imp 3538 89
imp 3241 3539
imp 3540 89
imp 3541 89
imp 272 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3267 119
imp 3550 3551
all 3552
imp 1965 3238
all 3554
all 3555
imp 3556 2040
imp 3557 89
imp 3558 89
imp 272 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3556 1997
imp 3568 89
imp 3569 89
imp 272 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 119
imp 3567 3579
all 3580
all 3581
spec 2056 51 3279
spec 3582 51 3583
spec 3553 1 3584
spec 3552 51 3585
mp 3267 3586 3279
imp 102 301
imp 2293 3588
all 3589
imp 276 3238
all 3591
all 3592
imp 3593 345
imp 3594 89
imp 3595 89
imp 272 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3593 1947
imp 3605 89
imp 3606 89
imp 272 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
= 945 3242
imp 3616 89
all 3617
imp 3618 89
+ 3247 424
= 17 3620
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 3619 3625
imp 3626 89
imp 3627 89
imp 3241 3628
imp 3629 89
imp 3630 89
imp 272 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3590 3639
imp 3615 3640
imp 797 3238
all 3642
all 3643
imp 3644 888
imp 3645 89
imp 3646 89
imp 272 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 907 3238
all 3656
all 3657
imp 3658 958
imp 3659 89
imp 3660 89
imp 272 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3231 3669
imp 3655 3670
all 3671
spec 973 51 3279
spec 3672 0 3673
spec 3641 0 3674
spec 356 51 3279
mp 3604 3675 3676
imp 3590 3157
imp 3157 3590
imp 3679 89
imp 3678 3680
spec 3162 0 3279
mp 3679 3279 3279
intro 3683
intro 3684
mp 3681 3682 3685
intro 3686
dne 3687
intro 3279
mp 3157 3688 3689
mp 3590 3677 3690
mp 3526 3587 3691
intro 3692
gen 3693
mp 3269 3502 3694
intro 3695
= 1533 3198
imp 3697 89
all 3698
imp 3699 89
+ 3203 51
= 17 3701
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 3700 3706
imp 3707 89
imp 3708 89
imp 3196 3709
imp 3710 89
imp 3711 89
imp 272 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
= 676 3198
imp 3721 89
all 3722
imp 3723 89
+ 3203 142
= 17 3725
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
imp 3724 3730
imp 3731 89
imp 3732 89
imp 3196 3733
imp 3734 89
imp 3735 89
imp 272 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3223 119
imp 3744 3745
all 3746
imp 1965 3193
all 3748
all 3749
imp 3750 2040
imp 3751 89
imp 3752 89
imp 272 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3750 1997
imp 3762 89
imp 3763 89
imp 272 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 119
imp 3761 3773
all 3774
all 3775
spec 2056 1066 3279
spec 3776 1066 3777
spec 3747 1 3778
spec 3746 51 3779
mp 3223 3780 3279
imp 1754 3150
all 3782
imp 3229 3193
all 3784
all 3785
= 257 3242
imp 3787 89
all 3788
imp 3789 89
+ 3247 0
= 17 3791
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
imp 3790 3796
imp 3797 89
imp 3798 89
imp 3786 3799
imp 3800 89
imp 3801 89
imp 272 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
imp 3786 3256
imp 3811 89
imp 3812 89
imp 272 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
= 945 3198
imp 3822 89
all 3823
imp 3824 89
+ 3203 424
= 17 3826
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
imp 3825 3831
imp 3832 89
imp 3833 89
imp 3196 3834
imp 3835 89
imp 3836 89
imp 272 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3783 3845
imp 3821 3846
imp 797 3193
all 3848
all 3849
imp 3850 888
imp 3851 89
imp 3852 89
imp 272 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 907 3193
all 3862
all 3863
imp 3864 958
imp 3865 89
imp 3866 89
imp 272 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3186 3875
imp 3861 3876
all 3877
spec 973 1066 3279
spec 3878 51 3879
spec 3847 0 3880
imp 1754 3588
all 3882
imp 3883 89
imp 276 3193
all 3885
all 3886
imp 3887 345
imp 3888 89
imp 3889 89
imp 272 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3887 1947
imp 3899 89
imp 3900 89
imp 272 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3884 3821
imp 3909 3910
imp 3864 927
imp 3912 89
imp 3913 89
imp 272 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3188 3922
imp 3861 3923
all 3924
spec 942 1066 3279
spec 3925 0 3926
spec 3911 0 3927
spec 356 1066 3279
mp 3898 3928 3929
= 1066 51
= 51 1066
imp 1537 3325
spec 204 51 3279
spec 3933 1066 3934
spec 107 1066 3279
mp 1750 3935 3936
refl 1066
law 3938
subst 1755 1066 51 3279 3939
mp 3932 3937 3940
intro 3941
= 1078 0
imp 3943 89
all 3944
imp 3945 89
= 1078 1066
imp 3947 89
all 3948
imp 3949 89
spec 3882 1066 3279
spec 92 1066 3279
mp 3950 3951 3952
spec 102 1066 3279
mp 3946 3953 3954
mp 3931 3942 3955
intro 3956
mp 3884 3930 3957
mp 3810 3881 3958
imp 3783 3157
imp 3157 3783
imp 3961 89
imp 3960 3962
spec 3170 1066 3279
mp 3961 3279 3279
intro 3965
intro 3966
mp 3963 3964 3967
intro 3968
dne 3969
mp 3157 3970 3689
mp 3783 3959 3971
mp 3720 3781 3972
intro 3973
gen 3974
mp 3225 3696 3975
intro 3976
= 0 1095
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
imp 3982 3179
imp 3179 3982
imp 3984 89
imp 3983 3985
spec 1531 0 3279
mp 3984 3279 3279
intro 3988
intro 3989
mp 3986 3987 3990
intro 3991
dne 3992
mp 3179 3993 3279
+ 0 0
= 0 3995
spec 3979 0 3279
= 1 3995
add0 0
law 3999
refl 3995
law 4001
subst 3998 3995 0 4000 4002
mp 3996 3997 4003
intro 4004
mp 3981 3994 4005
intro 4006
mp 3180 3977 4007
intro 4008
= 1791 17
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 300 1797
imp 4015 89
imp 4016 89
imp 1544 4017
imp 4018 89
imp 4019 89
all 4020
spec 1807 5 3279
mp 3309 4022 3279
mp 4014 4023 3279
imp 1899 89
all 4025
spec 1817 1 3279
spec 1816 51 4027
= 127 1095
imp 4029 89
all 4030
imp 4031 89
= 1078 127
imp 4033 89
all 4034
imp 4035 89
imp 4032 4036
imp 4036 4032
imp 4038 89
imp 4037 4039
spec 1108 17 3279
mp 4038 3279 3279
intro 4042
intro 4043
mp 4040 4041 4044
intro 4045
dne 4046
= 1078 17
imp 4048 89
all 4049
imp 4050 89
imp 1145 1103
imp 4051 4052
all 4053
spec 1585 1066 3279
spec 4054 1 4055
spec 4053 17 4056
spec 1108 1 3279
mp 1104 3279 3279
intro 4059
intro 4060
mp 1107 4058 4061
intro 4062
dne 4063
imp 611 363
= 128 51
imp 4066 89
all 4067
imp 4068 89
imp 4069 206
imp 4070 89
imp 4065 4071
imp 4072 89
imp 4073 1099
spec 1903 5 3279
mp 1741 4075 3279
= 70 17
imp 4077 89
all 4078
imp 4079 89
imp 3396 89
imp 1122 4081
imp 1526 4082
spec 1909 5 3279
spec 4083 5 4084
mp 1775 4085 3279
spec 92 5 3279
mp 4080 4086 4087
mp 1906 4076 4088
spec 4074 1 4089
mp 1899 4090 3279
mp 1099 4064 4091
mp 1103 4057 4092
+ 677 1
= 4094 2542
imp 4095 89
all 4096
imp 4097 89
+ 2547 490
= 17 4099
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
imp 4098 4104
imp 4105 89
imp 4106 89
imp 3116 4107
imp 4108 89
imp 4109 89
imp 272 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
= 184 837
imp 4119 89
all 4120
imp 4121 89
imp 4122 2580
all 4123
all 4124
* 2058 5
s 4126
= 779 4127
imp 4128 89
all 4129
imp 4130 89
* 1 4127
+ 4132 127
= 17 4133
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
imp 4131 4138
imp 4139 89
imp 4140 89
imp 4125 4141
imp 4142 89
imp 4143 89
imp 272 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 4152 1145
imp 2969 4153
= 184 2363
imp 4155 89
all 4156
imp 4157 89
= 59 2523
imp 4159 89
all 4160
imp 4161 89
imp 4162 302
all 4163
imp 4164 322
imp 4164 89
imp 4166 336
imp 4167 89
imp 4165 4168
imp 4169 89
imp 291 4170
imp 4158 4171
all 4172
all 4173
* 2626 5
s 4175
= 779 4176
imp 4177 89
all 4178
imp 4179 89
* 1 4176
+ 4181 127
= 17 4182
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
imp 4180 4187
imp 4188 89
imp 4189 89
imp 4174 4190
imp 4191 89
imp 4192 89
imp 272 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 1145
imp 3127 4202
all 4203
= 70 142
imp 4205 89
all 4206
imp 4207 89
= 676 4127
imp 4209 89
all 4210
imp 4211 89
+ 4132 142
= 17 4213
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 4212 4218
imp 4219 89
imp 4220 89
imp 4125 4221
imp 4222 89
imp 4223 89
imp 272 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 3139
all 4233
all 4234
imp 1122 4235
spec 3144 5 3279
spec 4236 127 4237
mp 4208 4238 3279
spec 4204 1 4239
spec 4154 17 4240
* 5 51
spec 53 5 3279
* 636 51
= 184 4244
imp 4245 89
all 4246
imp 4247 89
* 804 51
= 59 4249
imp 4250 89
all 4251
imp 4252 89
imp 4253 302
all 4254
imp 4255 322
imp 4255 89
imp 4257 336
imp 4258 89
imp 4256 4259
imp 4260 89
imp 291 4261
imp 4248 4262
all 4263
all 4264
* 490 51
s 4266
* 4267 5
s 4268
= 779 4269
imp 4270 89
all 4271
imp 4272 89
* 1 4269
+ 4274 127
= 17 4275
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
imp 4273 4280
imp 4281 89
imp 4282 89
imp 4265 4283
imp 4284 89
imp 4285 89
imp 272 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
spec 53 1 3279
= 208 5
= 70 51
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
= 379 51
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
= 208 17
* 127 51
s 4308
+ 4309 1
= 4310 4269
imp 4311 89
all 4312
imp 4313 89
+ 4274 4308
= 17 4315
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
imp 4314 4320
imp 4321 89
imp 4322 89
imp 4265 4323
imp 4324 89
imp 4325 89
imp 272 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 4307 4334
imp 3526 4335
imp 4306 4336
imp 2356 4337
= 1151 51
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
= 184 4249
imp 4344 89
all 4345
imp 4346 89
* 837 51
= 59 4348
imp 4349 89
all 4350
imp 4351 89
imp 4352 302
all 4353
imp 4354 322
imp 4354 89
imp 4356 336
imp 4357 89
imp 4355 4358
imp 4359 89
imp 291 4360
imp 4347 4361
all 4362
all 4363
* 292 51
s 4365
* 4366 5
s 4367
= 2910 4368
imp 4369 89
all 4370
imp 4371 89
* 1 4368
+ 4373 2908
= 17 4374
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
imp 4372 4379
imp 4380 89
imp 4381 89
imp 4364 4382
imp 4383 89
imp 4384 89
imp 272 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 3030 4393
imp 3550 4394
imp 4343 4395
imp 2954 4396
all 4397
= 1533 490
imp 4399 89
all 4400
imp 4401 89
= 1 490
imp 1538 4403
imp 296 4404
all 4405
imp 4406 89
imp 4402 4407
imp 4408 89
= 1238 127
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
= 208 142
= 59 2699
imp 4416 89
all 4417
imp 4418 89
imp 4419 302
all 4420
imp 4421 322
imp 4421 89
imp 4423 336
imp 4424 89
imp 4422 4425
imp 4426 89
imp 291 4427
imp 2362 4428
all 4429
all 4430
= 2910 2384
imp 4432 89
all 4433
imp 4434 89
+ 2389 2908
= 17 4436
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
imp 4435 4441
imp 4442 89
imp 4443 89
imp 4431 4444
imp 4445 89
imp 4446 89
imp 272 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4415 4455
imp 2969 4456
imp 4414 4457
imp 4409 4458
all 4459
all 4460
spec 3061 5 3279
spec 4461 51 4462
spec 4398 51 4463
spec 4338 1 4464
mp 1741 4465 3279
spec 3153 5 3279
mp 1741 4467 3279
mp 4301 4466 4468
mp 3526 4469 3691
= 6 1
mp 1891 3279 3279
intro 4472
intro 4473
mp 1898 3279 4474
intro 4475
dne 4476
imp 1537 370
imp 1073 4478
imp 123 370
imp 366 4480
all 4481
spec 140 51 3279
spec 4482 1066 4483
spec 4479 5 4484
spec 117 51 3279
mp 1073 4485 4486
mp 1660 3279 3279
intro 4488
intro 4489
mp 1740 3279 4490
intro 4491
dne 4492
mp 1660 4487 4493
mp 366 4477 4494
spec 15 1 3279
spec 14 51 4496
+ 5 51
= 1 4498
= 4498 1
+ 1 0
s 4501
+ 5 0
s 4503
= 4504 208
add0 1
law 4506
refl 4502
law 4508
subst 4505 4501 1 4507 4509
addS 1 0
law 4511
subst 4500 4502 208 4510 4512
refl 3415
law 4514
subst 4499 3415 208 4513 4515
subst 4471 3415 257 4497 4516
subst 4471 257 5 4495 4517
mp 4296 4470 4518
subst 4294 52 1 4295 4519
subst 3483 4242 5 4243 4520
mp 2839 4241 4521
mp 4118 4522 3279
mp 300 4093 4523
mp 4036 4047 4524
mp 4032 3279 4525
intro 4526
gen 4527
mp 4026 4028 4528
intro 4529
dne 4530
intro 4531
mp 1526 3279 3279
intro 4533
intro 4534
mp 4015 3279 4535
intro 4536
dne 4537
mp 1526 4532 4538
intro 4539
mp 300 3279 3279
intro 4541
intro 4542
mp 4015 3279 4543
intro 4544
dne 4545
mp 300 4540 4546
intro 4547
mp 4016 3279 3279
intro 4549
intro 4550
mp 4018 3279 4551
intro 4552
dne 4553
mp 4016 4548 4554
intro 4555
mp 1544 3279 3279
intro 4557
intro 4558
mp 4018 3279 4559
intro 4560
dne 4561
mp 1544 4556 4562
intro 4563
mp 4019 4564 3279
mp 1831 3279 4565
intro 4566
gen 4567
mp 4021 4024 4568
intro 4569
dne 4570
mp 1099 3279 4571
intro 4572
mp 1105 3279 3279
intro 4574
intro 4575
mp 1107 4058 4576
intro 4577
dne 4578
= 184 1790
imp 4580 89
all 4581
imp 4582 89
= 59 1790
imp 4584 89
all 4585
imp 4586 89
imp 4587 302
all 4588
imp 4589 322
imp 4589 89
imp 4591 336
imp 4592 89
imp 4590 4593
imp 4594 89
imp 291 4595
imp 4583 4596
all 4597
all 4598
s 1790
* 4600 5
s 4601
= 1785 4602
imp 4603 89
all 4604
imp 4605 89
* 1 4602
+ 4607 1066
= 17 4608
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
imp 4606 4613
imp 4614 89
imp 4615 89
imp 4599 4616
imp 4617 89
imp 4618 89
imp 272 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 3138 1103
imp 4627 4628
= 676 4602
imp 4630 89
all 4631
imp 4632 89
+ 4607 142
= 17 4634
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
imp 4633 4639
imp 4640 89
imp 4641 89
imp 4599 4642
imp 4643 89
imp 4644 89
imp 272 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
= 779 2542
imp 4654 89
all 4655
imp 4656 89
+ 2547 127
= 17 4658
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
imp 4657 4663
imp 4664 89
imp 4665 89
imp 3116 4666
imp 4667 89
imp 4668 89
imp 272 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4677 1145
imp 4653 4678
all 4679
imp 4653 3139
all 4681
all 4682
imp 1795 4683
spec 3144 1790 3279
spec 4684 5 4685
mp 4013 4686 3279
spec 4680 1066 4687
spec 4629 1 4688
= 1785 3342
imp 4690 89
all 4691
imp 4692 89
+ 3347 1066
= 17 4694
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
imp 4693 4699
imp 4700 89
imp 4701 89
imp 3340 4702
imp 4703 89
imp 4704 89
imp 272 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
* 1066 1066
= 4714 1
+ 51 3418
+ 51 4716
= 1 1790
= 1790 1
+ 4716 51
= 4720 1
+ 3418 51
+ 51 4722
= 4723 257
+ 3418 1
+ 51 257
= 4725 4726
+ 51 5
+ 4728 1
+ 51 8
= 4729 4730
all 4731
spec 23 51 3279
spec 4732 51 4733
spec 4727 51 4734
refl 4723
law 4736
subst 4724 4722 4716 4735 4737
+ 4716 1
+ 51 4725
= 4739 4740
spec 4732 3418 4733
spec 4741 51 4742
subst 4721 4723 4717 4738 4743
s 4716
= 1 4720
+ 4716 0
s 4747
= 4748 208
add0 4716
law 4750
refl 4748
law 4752
subst 4749 4747 4716 4751 4753
addS 4716 0
law 4755
subst 4721 4748 4745 4754 4756
refl 4720
law 4758
subst 4746 4720 4745 4757 4759
= 1790 208
= 1784 1
s 3418
= 1 4722
= 4722 1
+ 3418 0
s 4766
= 4767 208
add0 3418
law 4769
refl 4767
law 4771
subst 4768 4766 3418 4770 4772
addS 3418 0
law 4774
subst 4765 4767 4763 4773 4775
refl 4722
law 4777
subst 4764 4722 4763 4776 4778
= 1784 208
refl 1784
law 4781
subst 4780 1066 3418 3439 4782
subst 4762 4763 4722 4779 4783
subst 4762 4722 4716 4735 4784
refl 1790
law 4786
subst 4761 1784 4716 4785 4787
subst 4719 4745 4720 4760 4788
subst 4719 4720 4717 4744 4789
subst 4718 1790 4717 4790 4787
* 3418 3418
= 4792 1
+ 3418 3418
spec 4727 3418 4734
* 51 3418
+ 4796 4796
= 4797 1
+ 3418 4796
= 4799 4725
= 4796 1
+ 1593 1593
= 4802 1
+ 51 1593
= 4804 257
spec 56 51 3279
refl 4804
law 4807
subst 4805 1593 51 4806 4808
+ 1 1593
= 4802 4810
refl 4802
law 4812
subst 4811 1593 51 4806 4813
subst 4803 4804 3418 4809 4814
* 51 257
+ 1593 55
= 4816 4817
* 51 8
+ 258 55
= 4819 4820
all 4821
spec 74 51 3279
spec 4822 51 4823
spec 4818 51 4824
subst 4801 4802 3418 4815 4825
refl 4799
law 4827
subst 4800 4796 3418 4826 4828
+ 1 4796
= 4797 4830
refl 4797
law 4832
subst 4831 4796 3418 4826 4833
subst 4798 4799 4794 4829 4834
* 3418 1
+ 55 55
= 4836 4837
* 4728 1
+ 55 59
= 4839 4840
all 4841
spec 80 51 3279
spec 4842 51 4843
spec 4838 3418 4844
subst 4793 4797 4794 4835 4845
subst 4793 4794 4717 4795 4846
* 3418 1066
= 4848 4836
refl 4848
law 4850
subst 4849 1066 3418 3439 4851
* 1 1066
= 4714 4853
refl 4714
law 4855
subst 4854 1066 3418 3439 4856
subst 4715 4848 4792 4852 4857
subst 4715 4792 4717 4847 4858
subst 4715 4717 1790 4791 4859
= 184 4714
imp 4861 89
all 4862
imp 4863 89
= 59 4714
imp 4865 89
all 4866
imp 4867 89
imp 4868 302
all 4869
imp 4870 322
imp 4870 89
imp 4872 336
imp 4873 89
imp 4871 4874
imp 4875 89
imp 291 4876
imp 4864 4877
all 4878
all 4879
s 4714
* 4881 5
s 4882
= 779 4883
imp 4884 89
all 4885
imp 4886 89
* 1 4883
+ 4888 127
= 17 4889
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
imp 4887 4894
imp 4895 89
imp 4896 89
imp 4880 4897
imp 4898 89
imp 4899 89
imp 272 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
* 1066 51
= 4909 1
subst 1755 1066 3418 3439 3939
* 3418 51
= 4912 1
spec 4838 51 4844
subst 4913 4802 3418 4815 4914
= 4909 52
refl 4909
law 4917
subst 4916 1066 3418 3439 4918
subst 4910 4912 3418 4915 4919
subst 4910 3418 1066 4911 4920
imp 4864 3193
all 4922
all 4923
s 4909
+ 4925 1
= 4926 4883
imp 4927 89
all 4928
imp 4929 89
+ 4888 4909
= 17 4931
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
imp 4930 4936
imp 4937 89
imp 4938 89
imp 4924 4939
imp 4940 89
imp 4941 89
imp 272 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4924 4897
imp 4951 89
imp 4952 89
imp 272 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4961 4908
imp 797 4877
all 4963
all 4964
imp 4965 888
imp 4966 89
imp 4967 89
imp 272 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 3861 4976
all 4977
* 1066 804
= 59 4979
imp 4980 89
all 4981
imp 4982 89
imp 4983 302
all 4984
imp 4985 322
imp 4985 89
imp 4987 336
imp 4988 89
imp 4986 4989
imp 4990 89
imp 291 4991
imp 797 4992
all 4993
all 4994
imp 4995 888
imp 4996 89
imp 4997 89
imp 272 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
imp 899 5006
all 5007
all 5008
imp 1103 5009
spec 3081 1066 3279
spec 5010 1066 5011
mp 3950 5012 3952
spec 4978 4714 5013
spec 4962 4909 5014
* 490 1066
= 184 5016
imp 5017 89
all 5018
imp 5019 89
imp 5020 3193
all 5021
all 5022
* 127 1066
s 5024
* 5025 5
s 5026
= 4310 5027
imp 5028 89
all 5029
imp 5030 89
* 1 5027
+ 5032 4308
= 17 5033
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
imp 5031 5038
imp 5039 89
imp 5040 89
imp 5023 5041
imp 5042 89
imp 5043 89
imp 272 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
= 2910 5027
imp 5053 89
all 5054
imp 5055 89
+ 5032 2908
= 17 5057
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
imp 5056 5062
imp 5063 89
imp 5064 89
imp 5023 5065
imp 5066 89
imp 5067 89
imp 272 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
all 5076
imp 3223 5077
spec 2942 1066 3279
spec 5078 51 5079
mp 3720 5080 3972
spec 5052 1066 5081
mp 4950 5015 5082
subst 4908 4909 1066 4921 5083
subst 4713 4714 1790 4860 5084
mp 4627 4689 5085
mp 2839 5086 3279
mp 1103 4579 5087
mp 1099 3279 5088
intro 5089
mp 4014 4573 5090
intro 5091
dne 5092
intro 5093
gen 5094
intro 5095
gen 5096
mp 3175 4009 5097
intro 5098
intro 3689
mp 3166 3279 5100
spec 3150 1 3279
mp 2293 5102 3279
intro 5103
intro 5104
gen 5105
intro 5106
mp 3167 5101 5107
intro 5108
gen 5109
mp 3171 5099 5110
intro 5111
mp 3158 3279 5100
mp 3159 5113 5107
intro 5114
gen 5115
mp 3163 5112 5116
intro 5117
spec 3933 1 3934
mp 1537 3279 3279
intro 5120
intro 5121
mp 1543 3279 5122
intro 5123
dne 5124
mp 1537 5119 5125
subst 1068 1 51 3279 3370
mp 3324 5126 5127
intro 5128
mp 301 5129 5103
intro 5130
intro 5131
gen 5132
mp 3154 5118 5133
intro 5134
spec 3148 1 3279
spec 3147 51 5136
mp 2293 5137 3279
spec 97 1 3279
mp 97 5138 5139
intro 5140
gen 5141
mp 3151 5135 5142
intro 5143
imp 405 1193
imp 136 5145
spec 229 5 3279
spec 5146 1 5147
imp 207 136
imp 1122 5149
spec 1232 5 3279
spec 5150 1 5151
mp 1145 5152 3279
mp 207 5153 3279
mp 123 5148 5154
spec 1232 1 3279
spec 1231 5 5156
mp 409 5157 3279
mp 1565 5158 3279
mp 219 5155 5159
mp 119 3279 5160
intro 5161
refl 5
law 5163
subst 1047 5 0 3279 5164
subst 119 0 5 5165 3279
intro 5166
= 48 17
imp 5168 89
all 5169
imp 5170 89
spec 1563 5 3279
subst 300 1 0 3279 3279
mp 5171 5172 5173
mp 995 5167 5174
subst 1068 1 5 5175 3370
mp 119 3279 5176
intro 5177
mp 207 5162 5178
intro 5179
dne 5180
mp 119 3279 5181
intro 5182
subst 1193 0 1 3371 3279
intro 5184
spec 1563 1 3279
subst 409 5 0 3279 3279
mp 1562 5186 5187
mp 206 5185 5188
mp 119 3279 5189
intro 5190
mp 1565 5183 5191
intro 5192
dne 5193
intro 5194
intro 5195
gen 5196
gen 5197
mp 3149 5144 5198
intro 5199
* 490 837
= 184 5201
imp 5202 89
all 5203
imp 5204 89
* 292 2363
= 59 5206
imp 5207 89
all 5208
imp 5209 89
imp 5210 302
all 5211
imp 5212 322
imp 5212 89
imp 5214 336
imp 5215 89
imp 5213 5216
imp 5217 89
imp 291 5218
imp 5205 5219
all 5220
all 5221
* 127 636
s 5223
* 5224 5
s 5225
= 676 5226
imp 5227 89
all 5228
imp 5229 89
* 1 5226
+ 5231 142
= 17 5232
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
imp 5230 5237
imp 5238 89
imp 5239 89
imp 5222 5240
imp 5241 89
imp 5242 89
imp 272 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
= 4094 4127
imp 5252 89
all 5253
imp 5254 89
+ 4132 490
= 17 5256
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 5255 5261
imp 5262 89
imp 5263 89
imp 4125 5264
imp 5265 89
imp 5266 89
imp 272 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
+ 903 1
= 5276 4176
imp 5277 89
all 5278
imp 5279 89
+ 4181 292
= 17 5281
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
imp 5280 5286
imp 5287 89
imp 5288 89
imp 4174 5289
imp 5290 89
imp 5291 89
imp 272 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
= 184 5206
imp 5301 89
all 5302
imp 5303 89
* 636 2523
= 59 5305
imp 5306 89
all 5307
imp 5308 89
imp 5309 302
all 5310
imp 5311 322
imp 5311 89
imp 5313 336
imp 5314 89
imp 5312 5315
imp 5316 89
imp 291 5317
imp 5304 5318
all 5319
all 5320
* 142 804
s 5322
* 5323 5
s 5324
= 779 5325
imp 5326 89
all 5327
imp 5328 89
* 1 5325
+ 5330 127
= 17 5331
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
imp 5329 5336
imp 5337 89
imp 5338 89
imp 5321 5339
imp 5340 89
imp 5341 89
imp 272 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 5350 1847
imp 5300 5351
= 184 2523
imp 5353 89
all 5354
imp 5355 89
v n12
= 59 5357
imp 5358 89
all 5359
imp 5360 89
imp 5361 302
all 5362
imp 5363 322
imp 5363 89
imp 5365 336
imp 5366 89
imp 5364 5367
imp 5368 89
imp 291 5369
imp 5356 5370
all 5371
all 5372
s 837
* 5374 5
s 5375
= 676 5376
imp 5377 89
all 5378
imp 5379 89
* 1 5376
+ 5381 142
= 17 5382
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
imp 5380 5387
imp 5388 89
imp 5389 89
imp 5373 5390
imp 5391 89
imp 5392 89
imp 272 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
= 184 5305
imp 5402 89
all 5403
imp 5404 89
* 804 5357
= 59 5406
imp 5407 89
all 5408
imp 5409 89
imp 5410 302
all 5411
imp 5412 322
imp 5412 89
imp 5414 336
imp 5415 89
imp 5413 5416
imp 5417 89
imp 291 5418
imp 5405 5419
all 5420
all 5421
s 5201
* 5423 5
s 5424
= 779 5425
imp 5426 89
all 5427
imp 5428 89
* 1 5425
+ 5430 127
= 17 5431
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
imp 5429 5436
imp 5437 89
imp 5438 89
imp 5422 5439
imp 5440 89
imp 5441 89
imp 272 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
imp 5450 1145
imp 5401 5451
all 5452
spec 3112 1 3279
spec 3111 142 5454
spec 5453 17 5455
spec 5352 5 5456
mp 5275 5457 3279
= 4094 3342
imp 5459 89
all 5460
imp 5461 89
+ 3347 490
= 17 5463
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
imp 5462 5468
imp 5469 89
imp 5470 89
imp 3340 5471
imp 5472 89
imp 5473 89
imp 272 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
* 1 142
= 142 1
* 1 490
= 1238 5485
spec 66 142 3279
spec 5486 1 5487
= 1 1235
refl 1151
law 5490
subst 5489 1151 127 3279 5491
subst 5484 1151 5483 5488 5492
subst 5482 127 5483 5493 3279
mp 5251 5458 5494
mp 383 3279 5495
intro 5496
gen 5497
mp 2155 3279 5498
intro 5499
dne 5500
intro 5501
intro 5502
gen 5503
gen 5504
intro 5505
gen 5506
gen 5507
mp 3145 5200 5508
intro 5509
imp 249 3112
all 5511
all 5512
= 7 6
imp 5514 89
all 5515
imp 5516 89
= 7 183
imp 5518 89
all 5519
imp 5520 89
imp 5521 3112
spec 5512 208 3279
spec 5522 1 5523
spec 107 208 3279
mp 5517 5524 5525
gen 5526
intro 5527
all 5522
imp 5512 5529
all 5530
= 7 0
imp 5532 89
all 5533
imp 5534 89
imp 5535 3112
all 5536
ind 5512
spec 196 1 3279
imp 112 201
imp 276 5540
= 779 17
imp 5542 89
all 5543
imp 5544 89
= 779 5
imp 5546 89
all 5547
imp 5548 89
imp 123 5549
imp 5545 5550
all 5551
spec 140 208 3279
spec 5552 0 5553
spec 5541 1 5554
mp 5535 5555 3279
mp 112 5556 3336
mp 195 5539 5557
intro 5558
dne 5559
intro 5560
gen 5561
mp 5537 5538 5562
spec 1767 1 3279
mp 1538 5564 3279
= 779 2384
imp 5566 89
all 5567
imp 5568 89
+ 2389 127
= 17 5570
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
imp 5569 5575
imp 5576 89
imp 5577 89
imp 4431 5578
imp 5579 89
imp 5580 89
imp 272 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5589 1145
imp 2969 5590
all 5591
all 5592
all 5593
* 2363 636
= 184 5595
imp 5596 89
all 5597
imp 5598 89
* 2523 804
= 59 5600
imp 5601 89
all 5602
imp 5603 89
imp 5604 302
all 5605
imp 5606 322
imp 5606 89
imp 5608 336
imp 5609 89
imp 5607 5610
imp 5611 89
imp 291 5612
imp 5599 5613
all 5614
all 5615
* 804 490
s 5617
* 5618 5
s 5619
= 779 5620
imp 5621 89
all 5622
imp 5623 89
* 1 5620
+ 5625 127
= 17 5626
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
imp 5624 5631
imp 5632 89
imp 5633 89
imp 5616 5634
imp 5635 89
imp 5636 89
imp 272 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5645 1145
imp 2969 5646
all 5647
all 5648
all 5649
= 184 2975
imp 5651 89
all 5652
imp 5653 89
imp 5654 2377
all 5655
all 5656
* 636 292
s 5658
* 5659 5
s 5660
= 779 5661
imp 5662 89
all 5663
imp 5664 89
* 1 5661
+ 5666 127
= 17 5667
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
imp 5665 5672
imp 5673 89
imp 5674 89
imp 5657 5675
imp 5676 89
imp 5677 89
imp 272 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
all 5687
imp 797 2537
all 5689
all 5690
imp 5691 888
imp 5692 89
imp 5693 89
imp 272 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
spec 978 474 3279
spec 5705 474 5706
* 490 142
= 1395 5708
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
= 292 208
imp 5714 89
all 5715
= 490 0
imp 5717 89
spec 213 490 3279
= 0 490
= 257 292
imp 5721 89
all 5722
imp 5723 89
imp 370 3331
spec 204 0 3279
spec 5725 490 5726
= 1533 292
imp 5728 89
all 5729
imp 5730 89
spec 4479 490 4484
mp 1073 5732 4486
= 1 292
imp 1538 5734
imp 1922 5735
all 5736
imp 5737 89
imp 5731 5738
mp 5731 3279 3279
intro 5740
intro 5741
mp 5739 3279 5742
intro 5743
dne 5744
mp 5731 5733 5745
mp 5724 5727 5746
refl 490
law 5748
subst 5734 490 0 3279 5749
mp 5720 5747 5750
intro 5751
mp 5718 5719 5752
= 1238 5
imp 5754 89
all 5755
imp 5756 89
* 2523 2364
= 184 5758
imp 5759 89
all 5760
imp 5761 89
* 5357 2524
= 59 5763
imp 5764 89
all 5765
imp 5766 89
imp 5767 302
all 5768
imp 5769 322
imp 5769 89
imp 5771 336
imp 5772 89
imp 5770 5773
imp 5774 89
imp 291 5775
imp 5762 5776
all 5777
all 5778
* 837 2970
s 5780
* 5781 5
s 5782
= 4094 5783
imp 5784 89
all 5785
imp 5786 89
* 1 5783
+ 5788 490
= 17 5789
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
imp 5787 5794
imp 5795 89
imp 5796 89
imp 5779 5797
imp 5798 89
imp 5799 89
imp 272 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
= 2910 5783
imp 5809 89
all 5810
imp 5811 89
+ 5788 2908
= 17 5813
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
imp 5812 5818
imp 5819 89
imp 5820 89
imp 5779 5821
imp 5822 89
imp 5823 89
imp 272 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
= 184 5763
imp 5833 89
all 5834
imp 5835 89
v n13
* 5357 2523
* 5837 5838
= 59 5839
imp 5840 89
all 5841
imp 5842 89
imp 5843 302
all 5844
imp 5845 322
imp 5845 89
imp 5847 336
imp 5848 89
imp 5846 5849
imp 5850 89
imp 291 5851
imp 5836 5852
all 5853
all 5854
* 142 490
s 5856
+ 5857 1
* 2363 2975
s 5859
* 5860 5
s 5861
= 5858 5862
imp 5863 89
all 5864
imp 5865 89
* 1 5862
+ 5867 5856
= 17 5868
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
imp 5866 5873
imp 5874 89
imp 5875 89
imp 5855 5876
imp 5877 89
imp 5878 89
imp 272 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
= 779 5862
imp 5888 89
all 5889
imp 5890 89
+ 5867 127
= 17 5892
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
imp 5891 5897
imp 5898 89
imp 5899 89
imp 5855 5900
imp 5901 89
imp 5902 89
imp 272 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
* 5 17
= 5912 1
imp 5911 5913
imp 5887 5914
= 184 5839
imp 5916 89
all 5917
imp 5918 89
v n14
* 5837 5357
* 5920 5921
= 59 5922
imp 5923 89
all 5924
imp 5925 89
imp 5926 302
all 5927
imp 5928 322
imp 5928 89
imp 5930 336
imp 5931 89
imp 5929 5932
imp 5933 89
imp 291 5934
imp 5919 5935
all 5936
all 5937
s 5758
* 5939 5
s 5940
= 676 5941
imp 5942 89
all 5943
imp 5944 89
* 1 5941
+ 5946 142
= 17 5947
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
imp 5945 5952
imp 5953 89
imp 5954 89
imp 5938 5955
imp 5956 89
imp 5957 89
imp 272 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
= 779 5941
imp 5967 89
all 5968
imp 5969 89
+ 5946 127
= 17 5971
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
imp 5970 5976
imp 5977 89
imp 5978 89
imp 5938 5979
imp 5980 89
imp 5981 89
imp 272 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 5990 119
imp 5966 5991
all 5992
v n15
* 5920 5837
* 5994 5995
= 59 5996
imp 5997 89
all 5998
imp 5999 89
imp 6000 302
all 6001
imp 6002 322
imp 6002 89
imp 6004 336
imp 6005 89
imp 6003 6006
imp 6007 89
imp 291 6008
imp 1965 6009
all 6010
all 6011
imp 6012 2040
imp 6013 89
imp 6014 89
imp 272 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 6012 1997
imp 6024 89
imp 6025 89
imp 272 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6034 119
imp 6023 6035
all 6036
all 6037
* 292 5708
spec 2056 6039 3279
spec 6038 6039 6040
spec 5993 64 6041
spec 5915 17 6042
= 208 292
= 184 2364
imp 6045 89
all 6046
imp 6047 89
imp 6048 2537
all 6049
all 6050
s 2970
* 6052 5
s 6053
= 676 6054
imp 6055 89
all 6056
imp 6057 89
* 1 6054
+ 6059 142
= 17 6060
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
imp 6058 6065
imp 6066 89
imp 6067 89
imp 6051 6068
imp 6069 89
imp 6070 89
imp 272 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
* 636 1
= 6080 2992
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
= 1533 636
imp 6086 89
all 6087
imp 6088 89
= 1 636
imp 1538 6090
imp 875 6091
all 6092
imp 6093 89
imp 6089 6094
imp 6095 89
= 1533 804
imp 6097 89
all 6098
imp 6099 89
= 1 804
imp 1538 6101
imp 1969 6102
all 6103
imp 6104 89
imp 6100 6105
imp 6106 89
* 804 1
= 6108 5658
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
= 184 2524
imp 6114 89
all 6115
imp 6116 89
= 59 5838
imp 6118 89
all 6119
imp 6120 89
imp 6121 302
all 6122
imp 6123 322
imp 6123 89
imp 6125 336
imp 6126 89
imp 6124 6127
imp 6128 89
imp 291 6129
imp 6117 6130
all 6131
all 6132
s 2975
* 6134 5
s 6135
= 4094 6136
imp 6137 89
all 6138
imp 6139 89
* 1 6136
+ 6141 490
= 17 6142
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
imp 6140 6147
imp 6148 89
imp 6149 89
imp 6133 6150
imp 6151 89
imp 6152 89
imp 272 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
= 208 636
+ 2912 1
= 6163 5862
imp 6164 89
all 6165
imp 6166 89
+ 5867 2911
= 17 6168
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 6167 6173
imp 6174 89
imp 6175 89
imp 5855 6176
imp 6177 89
imp 6178 89
imp 272 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
imp 6162 6187
imp 6161 6188
imp 6113 6189
imp 6107 6190
= 1533 837
imp 6192 89
all 6193
imp 6194 89
= 1 837
imp 1538 6196
imp 2571 6197
all 6198
imp 6199 89
imp 6195 6200
imp 6201 89
* 837 1
= 6203 2970
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
= 184 5838
imp 6209 89
all 6210
imp 6211 89
= 59 5921
imp 6213 89
all 6214
imp 6215 89
imp 6216 302
all 6217
imp 6218 322
imp 6218 89
imp 6220 336
imp 6221 89
imp 6219 6222
imp 6223 89
imp 291 6224
imp 6212 6225
all 6226
all 6227
s 2364
* 6229 5
s 6230
= 676 6231
imp 6232 89
all 6233
imp 6234 89
* 1 6231
+ 6236 142
= 17 6237
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
imp 6235 6242
imp 6243 89
imp 6244 89
imp 6228 6245
imp 6246 89
imp 6247 89
imp 272 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
= 208 804
= 2910 5941
imp 6258 89
all 6259
imp 6260 89
+ 5946 2908
= 17 6262
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
imp 6261 6267
imp 6268 89
imp 6269 89
imp 5938 6270
imp 6271 89
imp 6272 89
imp 272 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6257 6281
imp 6256 6282
imp 6208 6283
imp 6202 6284
all 6285
= 1533 2363
imp 6287 89
all 6288
imp 6289 89
= 1 2363
imp 1538 6291
imp 4162 6292
all 6293
imp 6294 89
imp 6290 6295
imp 6296 89
* 2363 1
= 6298 127
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
= 208 837
* 5920 636
= 184 6305
imp 6306 89
all 6307
imp 6308 89
* 5994 804
= 59 6310
imp 6311 89
all 6312
imp 6313 89
imp 6314 302
all 6315
imp 6316 322
imp 6316 89
imp 6318 336
imp 6319 89
imp 6317 6320
imp 6321 89
imp 291 6322
imp 6309 6323
all 6324
all 6325
* 5357 490
s 6327
* 6328 5
s 6329
= 2910 6330
imp 6331 89
all 6332
imp 6333 89
* 1 6330
+ 6335 2908
= 17 6336
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
imp 6334 6341
imp 6342 89
imp 6343 89
imp 6326 6344
imp 6345 89
imp 6346 89
imp 272 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 6304 6355
imp 2969 6356
imp 6303 6357
imp 6297 6358
all 6359
all 6360
spec 3061 292 3279
spec 6361 5708 6362
spec 6286 5 6363
spec 6191 1 6364
mp 6096 6365 3279
mp 6085 6366 3279
mp 6079 6367 3279
refl 292
law 6369
subst 6090 292 208 3279 6370
mp 6044 6368 6371
mp 5832 6043 6372
= 5276 3342
imp 6374 89
all 6375
imp 6376 89
+ 3347 292
= 17 6378
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
imp 6377 6383
imp 6384 89
imp 6385 89
imp 3340 6386
imp 6387 89
imp 6388 89
imp 272 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
* 2992 142
* 5658 490
= 6399 1
* 490 292
* 142 6401
* 636 2992
= 1 6403
= 6403 1
* 292 5856
* 636 6401
= 6407 1
* 142 2992
* 490 5658
= 6410 1238
* 1 636
= 6080 6412
spec 66 292 3279
spec 6413 490 6414
refl 6409
law 6416
subst 6411 2992 6401 6415 6417
* 142 292
* 6419 490
* 2900 1
* 490 6080
= 6421 6422
* 1393 1
* 292 59
= 6424 6425
all 6426
spec 86 142 3279
spec 6427 292 6428
spec 6423 490 6429
* 292 142
* 6431 490
* 2381 292
* 1 292
= 6433 6434
spec 6413 142 6414
refl 6432
law 6437
subst 6435 6431 6419 6436 6438
= 1 6433
* 2381 1
* 636 1238
= 6441 6442
* 804 5
* 6444 1
* 804 59
= 6445 6446
all 6447
spec 86 292 3279
spec 6448 142 6449
spec 6443 490 6450
subst 6440 6432 6406 6451 6438
subst 6408 6432 6420 6439 6452
subst 6408 6420 6409 6430 6453
subst 6408 6409 6402 6418 6454
= 6403 6080
= 1395 6434
spec 66 490 3279
spec 6457 142 6458
refl 6039
law 6460
subst 6456 5708 5856 6459 6461
subst 6405 6406 6402 6455 6462
subst 6404 6039 6402 6463 6461
* 6401 142
* 292 636
* 6466 490
= 6467 1
* 490 6419
* 292 2900
= 6470 1
* 5856 292
* 6401 1
* 490 1395
= 6473 6474
spec 6427 490 6428
spec 6475 292 6476
* 5708 292
* 2992 636
= 6479 6412
refl 6478
law 6481
subst 6480 5708 5856 6459 6482
= 1 6479
* 2992 1
* 292 1238
= 6485 6486
* 636 5
* 6488 1
* 636 59
= 6489 6490
all 6491
spec 86 490 3279
spec 6492 142 6493
spec 6487 292 6494
subst 6484 6478 6469 6495 6482
subst 6471 6478 6472 6483 6496
subst 6471 6472 6402 6477 6497
* 490 6431
* 292 2381
= 6500 1395
refl 6499
law 6502
subst 6501 6431 6419 6436 6503
* 6466 1
* 292 6080
= 6505 6506
spec 6492 292 6493
spec 6507 142 6508
subst 6468 6499 6469 6504 6509
subst 6468 6469 6402 6498 6510
= 6399 5485
refl 6398
law 6513
subst 6512 2992 6401 6415 6514
subst 6400 6465 6402 6511 6515
subst 6400 6402 6039 6464 6516
subst 6397 6398 6039 6517 3279
mp 5808 6373 6518
* 1 17
= 70 6520
spec 66 5 3279
spec 6521 1 6522
= 1151 17
imp 6524 89
all 6525
imp 6526 89
= 1238 163
imp 6528 89
all 6529
imp 6530 89
imp 4413 6531
= 1395 17
imp 6533 89
all 6534
imp 6535 89
= 1395 69
imp 6537 89
all 6538
imp 6539 89
imp 6536 6540
all 6541
spec 390 127 3279
spec 6542 5 6543
spec 6532 1 6544
= 5276 4127
imp 6546 89
all 6547
imp 6548 89
+ 4132 292
= 17 6550
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
imp 6549 6555
imp 6556 89
imp 6557 89
imp 4125 6558
imp 6559 89
imp 6560 89
imp 272 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
+ 2058 1
= 6570 4176
imp 6571 89
all 6572
imp 6573 89
+ 4181 636
= 17 6575
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
imp 6574 6580
imp 6581 89
imp 6582 89
imp 4174 6583
imp 6584 89
imp 6585 89
imp 272 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
= 779 6136
imp 6595 89
all 6596
imp 6597 89
+ 6141 127
= 17 6599
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
imp 6598 6604
imp 6605 89
imp 6606 89
imp 6133 6607
imp 6608 89
imp 6609 89
imp 272 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
imp 6618 5757
imp 6594 6619
= 779 6231
imp 6621 89
all 6622
imp 6623 89
+ 6236 127
= 17 6625
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
imp 6624 6630
imp 6631 89
imp 6632 89
imp 6228 6633
imp 6634 89
imp 6635 89
imp 272 6636
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
imp 6644 1145
imp 5401 6645
all 6646
* 5837 636
= 184 6648
imp 6649 89
all 6650
imp 6651 89
* 5920 804
= 59 6653
imp 6654 89
all 6655
imp 6656 89
imp 6657 302
all 6658
imp 6659 322
imp 6659 89
imp 6661 336
imp 6662 89
imp 6660 6663
imp 6664 89
imp 291 6665
imp 6652 6666
all 6667
all 6668
* 2523 490
s 6670
* 6671 5
s 6672
= 779 6673
imp 6674 89
all 6675
imp 6676 89
* 1 6673
+ 6678 127
= 17 6679
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
imp 6677 6684
imp 6685 89
imp 6686 89
imp 6669 6687
imp 6688 89
imp 6689 89
imp 272 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 6695 89
all 6696
imp 6697 89
imp 6698 1145
imp 2969 6699
all 6700
all 6701
spec 6702 142 3279
spec 6647 127 6703
spec 6620 5 6704
mp 6569 6705 3279
mp 6079 6706 3279
mp 6527 6545 6707
subst 5757 59 64 6523 6708
subst 5757 64 17 6519 6709
mp 2156 3279 6710
intro 6711
gen 6712
mp 5716 5753 6713
intro 6714
dne 6715
mp 383 3279 6716
intro 6717
= 184 5859
imp 6719 89
all 6720
imp 6721 89
= 59 5758
imp 6723 89
all 6724
imp 6725 89
imp 6726 302
all 6727
imp 6728 322
imp 6728 89
imp 6730 336
imp 6731 89
imp 6729 6732
imp 6733 89
imp 291 6734
imp 6722 6735
all 6736
all 6737
* 804 5658
s 6739
* 6740 5
s 6741
= 676 6742
imp 6743 89
all 6744
imp 6745 89
* 1 6742
+ 6747 142
= 17 6748
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
imp 6746 6753
imp 6754 89
imp 6755 89
imp 6738 6756
imp 6757 89
imp 6758 89
imp 272 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
* 804 127
s 6768
+ 6769 1
= 6770 6742
imp 6771 89
all 6772
imp 6773 89
+ 6747 6768
= 17 6775
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
imp 6774 6780
imp 6781 89
imp 6782 89
imp 6738 6783
imp 6784 89
imp 6785 89
imp 272 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
* 837 142
s 6795
+ 6796 1
= 6797 5783
imp 6798 89
all 6799
imp 6800 89
+ 5788 6795
= 17 6802
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
imp 6801 6807
imp 6808 89
imp 6809 89
imp 5779 6810
imp 6811 89
imp 6812 89
imp 272 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
= 779 5783
imp 6822 89
all 6823
imp 6824 89
+ 5788 127
= 17 6826
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
imp 6825 6831
imp 6832 89
imp 6833 89
imp 5779 6834
imp 6835 89
imp 6836 89
imp 272 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
= 1393 1
imp 6845 6846
imp 6821 6847
= 676 5862
imp 6849 89
all 6850
imp 6851 89
+ 5867 142
= 17 6853
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
imp 6852 6858
imp 6859 89
imp 6860 89
imp 5855 6861
imp 6862 89
imp 6863 89
imp 272 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 5911 119
imp 6872 6873
all 6874
imp 1965 5935
all 6876
all 6877
imp 6878 2040
imp 6879 89
imp 6880 89
imp 272 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 6878 1997
imp 6890 89
imp 6891 89
imp 272 6892
imp 6893 89
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 6900 119
imp 6889 6901
all 6902
all 6903
* 490 1177
spec 2056 6905 3279
spec 6904 6905 6906
spec 6875 1238 6907
spec 6848 5 6908
imp 6722 2377
all 6910
all 6911
imp 6912 6783
imp 6913 89
imp 6914 89
imp 272 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 5762 2537
all 6924
all 6925
imp 6926 6834
imp 6927 89
imp 6928 89
imp 272 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
imp 6937 6845
imp 797 6130
all 6939
all 6940
imp 6941 888
imp 6942 89
imp 6943 89
imp 272 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 797 5852
all 6953
all 6954
imp 6955 888
imp 6956 89
imp 6957 89
imp 272 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 6952 6966
all 6967
= 6080 5
imp 6969 89
all 6970
imp 6971 89
imp 797 6666
all 6973
all 6974
imp 6975 888
imp 6976 89
imp 6977 89
imp 272 6978
imp 6979 89
imp 6980 89
all 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
imp 899 6986
all 6987
all 6988
imp 6972 6989
spec 3081 490 3279
spec 6990 1177 6991
mp 5712 6992 3279
spec 6968 6905 6993
spec 6938 1238 6994
* 490 2364
= 184 6996
imp 6997 89
all 6998
imp 6999 89
imp 7000 2537
all 7001
all 7002
* 127 2970
s 7004
* 7005 5
s 7006
= 2910 7007
imp 7008 89
all 7009
imp 7010 89
* 1 7007
+ 7012 2908
= 17 7013
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
imp 7011 7018
imp 7019 89
imp 7020 89
imp 7003 7021
imp 7022 89
imp 7023 89
imp 272 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
= 779 6054
imp 7033 89
all 7034
imp 7035 89
+ 6059 127
= 17 7037
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
imp 7036 7042
imp 7043 89
imp 7044 89
imp 6051 7045
imp 7046 89
imp 7047 89
imp 272 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
* 490 2524
= 184 7057
imp 7058 89
all 7059
imp 7060 89
imp 7061 6130
all 7062
all 7063
* 127 2975
s 7065
* 7066 5
s 7067
= 2910 7068
imp 7069 89
all 7070
imp 7071 89
* 1 7068
+ 7073 2908
= 17 7074
imp 7075 89
all 7076
imp 7077 89
imp 7078 89
imp 7072 7079
imp 7080 89
imp 7081 89
imp 7064 7082
imp 7083 89
imp 7084 89
imp 272 7085
imp 7086 89
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
all 7093
imp 7056 7094
spec 2942 1177 3279
spec 7095 1 7096
mp 5686 7097 3279
spec 7032 490 7098
mp 6923 6995 7099
mp 6794 6909 7100
* 5708 127
= 6398 1
* 127 5856
= 1 6039
= 6039 1
* 490 2908
= 6406 1
* 127 5708
= 6409 1151
refl 7109
law 7111
subst 7110 5708 5856 6459 7112
* 2911 142
* 6419 1
* 142 1395
= 7115 7116
* 1235 1
* 490 59
= 7118 7119
all 7120
spec 86 127 3279
spec 7121 490 7122
spec 7117 142 7123
* 490 127
* 7125 142
= 6432 5485
spec 6457 127 6458
refl 7126
law 7129
subst 7127 7125 2911 7128 7130
= 1 6432
* 6431 1
* 292 1151
= 7133 7134
spec 6492 127 6493
spec 7135 142 7136
subst 7132 7126 7107 7137 7130
subst 7108 7126 7114 7131 7138
subst 7108 7114 7109 7124 7139
subst 7108 7109 7104 7113 7140
= 6039 1395
spec 5486 127 5487
refl 6905
law 7144
subst 7142 1177 2908 7143 7145
subst 7106 7107 7104 7141 7146
subst 7105 6905 7104 7147 7145
* 5856 127
= 6465 1
* 142 2911
= 6469 1
* 2908 490
* 5856 1
* 142 1238
= 7154 7155
spec 7121 142 7122
spec 7156 490 7157
* 1177 490
= 6478 6434
refl 7159
law 7161
subst 7160 1177 2908 7143 7162
= 1 6478
* 5708 1
* 490 1151
= 7165 7166
spec 6427 127 6428
spec 7167 490 7168
subst 7164 7159 7151 7169 7162
subst 7152 7159 7153 7163 7170
subst 7152 7153 7104 7158 7171
* 142 7125
= 6499 1238
refl 7173
law 7175
subst 7174 7125 2911 7128 7176
spec 6475 127 6476
subst 7150 7173 7151 7177 7178
subst 7150 7151 7104 7172 7179
= 6398 5483
refl 7102
law 7182
subst 7181 5708 5856 6459 7183
subst 7103 7149 7104 7180 7184
subst 7103 7104 6905 7148 7185
subst 5482 7102 6905 7186 3279
mp 6767 7101 7187
= 1 1393
spec 6457 1 6458
refl 1238
law 7191
subst 7189 1238 5485 7190 7192
= 1151 69
imp 7194 89
all 7195
imp 7196 89
imp 6527 7197
= 1238 17
imp 7199 89
all 7200
imp 7201 89
= 1238 69
imp 7203 89
all 7204
imp 7205 89
imp 7202 7206
all 7207
spec 390 17 3279
spec 7208 1 7209
spec 7198 490 7210
imp 7056 1847
imp 6569 7212
= 676 4176
imp 7214 89
all 7215
imp 7216 89
+ 4181 142
= 17 7218
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 7217 7223
imp 7224 89
imp 7225 89
imp 4174 7226
imp 7227 89
imp 7228 89
imp 272 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
imp 6618 1145
imp 7237 7238
all 7239
* 5357 636
= 184 7241
imp 7242 89
all 7243
imp 7244 89
* 5837 804
= 59 7246
imp 7247 89
all 7248
imp 7249 89
imp 7250 302
all 7251
imp 7252 322
imp 7252 89
imp 7254 336
imp 7255 89
imp 7253 7256
imp 7257 89
imp 291 7258
imp 7245 7259
all 7260
all 7261
* 2363 490
s 7263
* 7264 5
s 7265
= 779 7266
imp 7267 89
all 7268
imp 7269 89
* 1 7266
+ 7271 127
= 17 7272
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
imp 7270 7277
imp 7278 89
imp 7279 89
imp 7262 7280
imp 7281 89
imp 7282 89
imp 272 7283
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
imp 7291 1145
imp 2969 7292
all 7293
all 7294
spec 7295 127 3279
spec 7240 17 7296
spec 7213 1 7297
mp 4118 7298 3279
mp 5686 7299 3279
mp 1122 7211 7300
subst 1847 5485 1238 7193 7301
subst 1847 1238 5 7188 7302
mp 383 3279 7303
intro 7304
mp 5713 6718 7305
intro 7306
dne 7307
mp 383 3279 7308
intro 7309
gen 7310
mp 5688 5707 7311
intro 7312
dne 7313
intro 7314
intro 7315
gen 7316
gen 7317
gen 7318
subst 3112 59 17 3279 7319
intro 7320
imp 1000 3112
spec 7322 1 3279
= 7 163
imp 7324 89
all 7325
imp 7326 89
imp 207 7327
imp 2356 7328
spec 1917 5 3279
spec 7329 1 7330
mp 1741 7331 3279
mp 207 7332 3279
subst 201 59 17 3279 7333
mp 541 7323 7334
mp 3112 7321 7335
intro 7336
spec 1568 1 3279
spec 1567 17 7338
= 64 17
spec 298 5 3279
= 1 69
refl 59
law 7343
subst 7342 59 64 6523 7344
subst 5913 59 17 3279 7345
mp 7340 7341 7346
intro 7347
mp 300 7339 7348
mp 2237 7349 3279
mp 207 7337 7350
mp 5650 3279 7351
intro 7352
gen 7353
mp 408 3279 7354
intro 7355
dne 7356
intro 7357
mp 409 3279 3279
intro 7359
intro 7360
mp 1762 3279 7361
intro 7362
dne 7363
mp 409 7358 7364
intro 7365
mp 1762 3279 4559
intro 7367
dne 7368
mp 1544 7366 7369
intro 7370
mp 1763 7371 3279
mp 5594 3279 7372
intro 7373
gen 7374
mp 1765 5565 7375
intro 7376
dne 7377
mp 3112 3279 7378
intro 7379
imp 4677 1193
imp 4118 7381
imp 4152 119
imp 4232 7383
all 7384
imp 1965 4171
all 7386
all 7387
imp 7388 2040
imp 7389 89
imp 7390 89
imp 272 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 7388 1997
imp 7400 89
imp 7401 89
imp 272 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 7410 119
imp 7399 7411
all 7412
all 7413
spec 2056 17 3279
spec 7414 17 7415
spec 7385 5 7416
spec 7382 1 7417
mp 2969 7418 3279
* 51 17
spec 56 17 3279
subst 3483 7420 17 7421 3279
mp 3138 7419 7422
subst 1122 5 1 7423 4087
intro 7424
intro 7425
gen 7426
gen 7427
gen 7428
subst 3112 51 1 5127 7429
mp 3112 3279 7430
intro 7431
mp 1538 7380 7432
intro 7433
dne 7434
mp 3112 3279 7435
intro 7436
spec 3106 1 3279
* 0 17
spec 49 17 3279
subst 3483 7439 0 7440 3279
mp 3105 7438 7441
subst 1068 1 0 7442 3370
spec 102 5 3279
subst 1122 0 1 7443 7444
intro 7445
intro 7446
gen 7447
gen 7448
gen 7449
subst 3112 0 1 3371 7450
mp 3112 3279 7451
intro 7452
mp 207 7437 7453
intro 7454
dne 7455
intro 7456
imp 136 201
imp 854 7458
spec 5552 5 5553
spec 7459 17 7460
mp 249 7461 3279
= 779 6
imp 7463 89
all 7464
imp 7465 89
imp 7466 136
spec 393 5 3279
spec 7467 17 7468
mp 700 7469 3279
mp 501 7462 7470
mp 541 7323 7471
intro 7472
gen 7473
mp 5512 7457 7474
intro 7475
gen 7476
intro 7477
gen 7478
mp 5531 5563 7479
mp 5513 5528 7480
mp 3113 5510 7481
intro 7482
imp 3094 345
imp 7484 89
imp 7485 89
imp 272 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
= 676 259
imp 7495 89
all 7496
imp 7497 89
+ 264 142
= 17 7499
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
imp 7498 7504
imp 7505 89
imp 7506 89
imp 3094 7507
imp 7508 89
imp 7509 89
imp 272 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
all 7516
imp 7517 89
imp 3105 119
imp 7518 7519
all 7520
imp 1965 3091
all 7522
all 7523
imp 7524 2040
imp 7525 89
imp 7526 89
imp 272 7527
imp 7528 89
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
imp 7524 1997
imp 7536 89
imp 7537 89
imp 272 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
all 7544
imp 7545 89
imp 7546 119
imp 7535 7547
all 7548
all 7549
spec 2056 0 3279
spec 7550 0 7551
spec 7521 1 7552
spec 7520 0 7553
mp 3105 7554 3279
mp 7494 7555 3372
intro 7556
gen 7557
mp 3107 7483 7558
intro 7559
imp 907 2988
all 7561
all 7562
imp 7563 927
imp 7564 89
imp 7565 89
imp 272 7566
imp 7567 89
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
imp 938 7574
all 7575
imp 3078 7576
all 7577
= 59 2970
imp 7579 89
all 7580
imp 7581 89
imp 7582 302
all 7583
imp 7584 322
imp 7584 89
imp 7586 336
imp 7587 89
imp 7585 7588
imp 7589 89
imp 291 7590
imp 276 7591
all 7592
all 7593
imp 7594 1947
imp 7595 89
imp 7596 89
imp 272 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
imp 1958 7605
all 7606
ind 3078
imp 276 2988
all 7609
all 7610
imp 7611 1947
imp 7612 89
imp 7613 89
imp 272 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 1934 345
imp 7623 89
imp 7624 89
imp 272 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 276 884
all 7634
all 7635
imp 7636 345
imp 7637 89
imp 7638 89
imp 272 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
imp 7636 1947
imp 7648 89
imp 7649 89
imp 272 7650
imp 7651 89
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
all 7656
imp 7657 89
imp 7658 3330
imp 7647 7659
imp 276 1978
all 7661
all 7662
imp 7663 7507
imp 7664 89
imp 7665 89
imp 272 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7663 1947
imp 7675 89
imp 7676 89
imp 272 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
imp 7685 119
imp 7674 7686
all 7687
imp 2583 2040
imp 7689 89
imp 7690 89
imp 272 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 2594 119
imp 7699 7700
all 7701
all 7702
spec 2056 5 3279
spec 7703 0 7704
spec 7688 0 7705
spec 7660 1 7706
spec 356 5 3279
mp 7633 7707 7708
mp 1958 7709 3279
spec 356 69 3279
subst 7622 0 1 7710 7711
intro 7712
gen 7713
mp 7607 7608 7714
imp 2008 89
all 7716
imp 797 2580
all 7718
all 7719
imp 7720 888
imp 7721 89
imp 7722 89
imp 272 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
spec 978 17 3279
spec 7734 5 7735
imp 2062 2377
all 7737
all 7738
= 676 2068
imp 7740 89
all 7741
imp 7742 89
+ 2073 142
= 17 7744
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
imp 7743 7749
imp 7750 89
imp 7751 89
imp 7739 7752
imp 7753 89
imp 7754 89
imp 272 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
imp 1965 2377
all 7764
all 7765
imp 7766 1997
imp 7767 89
imp 7768 89
imp 272 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
imp 2633 2750
imp 7778 89
imp 7779 89
imp 272 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 2065 7752
imp 7789 89
imp 7790 89
imp 272 7791
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
imp 2597 2556
imp 7800 89
imp 7801 89
imp 272 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
all 7808
imp 7809 89
imp 494 301
imp 296 7811
all 7812
imp 7813 2094
imp 7813 89
imp 7815 1068
imp 7816 89
imp 7814 7817
imp 7818 89
imp 2761 7819
imp 7810 7820
imp 4122 4171
all 7822
all 7823
imp 7824 4221
imp 7825 89
imp 7826 89
imp 272 7827
imp 7828 89
imp 7829 89
all 7830
imp 7831 89
imp 7832 89
all 7833
imp 7834 89
= 184 5374
imp 7836 89
all 7837
imp 7838 89
imp 7839 4171
all 7840
all 7841
s 2058
* 7843 5
s 7844
= 779 7845
imp 7846 89
all 7847
imp 7848 89
* 1 7845
+ 7850 127
= 17 7851
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
imp 7849 7856
imp 7857 89
imp 7858 89
imp 7842 7859
imp 7860 89
imp 7861 89
imp 272 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
imp 296 301
imp 1922 7871
all 7872
imp 7873 2094
imp 7873 89
imp 7875 1068
imp 7876 89
imp 7874 7877
imp 7878 89
imp 7870 7879
imp 7835 7880
all 7881
imp 1965 5370
all 7883
all 7884
imp 7885 2040
imp 7886 89
imp 7887 89
imp 272 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
all 7894
imp 7895 89
imp 2062 5370
all 7897
all 7898
imp 7899 2082
imp 7900 89
imp 7901 89
imp 272 7902
imp 7903 89
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
imp 875 2009
all 7911
imp 7912 2094
imp 7912 89
imp 7914 1068
imp 7915 89
imp 7913 7916
imp 7917 89
imp 7910 7918
imp 7896 7919
all 7920
all 7921
spec 2104 127 3279
spec 7922 17 7923
spec 7882 1 7924
spec 7821 5 7925
mp 2008 7926 3279
mp 7799 7927 3279
mp 2014 3279 3279
intro 7929
intro 7930
mp 2016 7928 7931
intro 7932
dne 7933
mp 2013 7934 3279
subst 1047 5 1 7935 5164
= 59 2992
imp 7937 89
all 7938
imp 7939 89
imp 7940 2009
all 7941
imp 7942 89
imp 2540 4666
imp 7944 89
imp 7945 89
imp 272 7946
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
all 7952
imp 7953 89
= 59 5658
imp 7955 89
all 7956
imp 7957 89
imp 7958 7811
all 7959
imp 7960 89
imp 7961 7788
imp 7954 7962
imp 907 6130
all 7964
all 7965
imp 7966 927
imp 7967 89
imp 7968 89
imp 272 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
all 7975
imp 7976 89
imp 7586 7977
imp 6952 7978
all 7979
spec 942 1177 3279
spec 7980 17 7981
spec 7963 1 7982
mp 7777 7983 3279
= 1151 5708
imp 7985 89
all 7986
imp 7987 89
= 1238 2992
imp 7989 89
all 7990
imp 7991 89
imp 7958 2106
all 7993
imp 296 2106
all 7995
imp 7994 7996
imp 7992 7997
imp 1922 2106
all 7999
imp 2108 8000
imp 6536 8001
all 8002
spec 2114 127 3279
spec 8003 1177 8004
spec 7998 17 8005
= 2908 1177
spec 7986 142 3279
= 1 5708
refl 1177
law 8010
subst 8009 1177 2908 7143 8011
mp 8007 8008 8012
intro 8013
mp 7988 8006 8014
mp 7942 8015 3279
mp 2011 3279 8016
intro 8017
mp 7943 7984 8018
subst 7788 1 5 7936 8019
mp 7763 3279 8020
intro 8021
mp 2012 3279 3279
intro 8023
intro 8024
mp 2016 7928 8025
intro 8026
dne 8027
mp 2011 8028 3279
subst 1047 5 208 8029 5164
= 945 2636
imp 8031 89
all 8032
imp 8033 89
+ 2641 424
= 17 8035
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
imp 8034 8040
imp 8041 89
imp 8042 89
imp 2633 8043
imp 8044 89
imp 8045 89
imp 272 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 7960 8054
imp 7954 8055
imp 7966 958
imp 8057 89
imp 8058 89
imp 272 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
imp 7584 8067
imp 6952 8068
all 8069
spec 973 1177 3279
spec 8070 17 8071
spec 8056 1 8072
mp 7777 8073 3279
imp 296 2009
all 8075
imp 8076 2013
imp 8077 89
imp 7942 8078
imp 8078 7942
imp 8080 89
imp 8079 8081
imp 7996 89
imp 8000 8083
imp 8084 89
imp 7994 8085
imp 8085 7994
imp 8087 89
imp 8086 8088
imp 8089 89
= 59 6768
imp 8091 89
all 8092
imp 8093 89
imp 8094 2106
all 8095
imp 875 2106
all 8097
imp 8098 2336
imp 8099 89
imp 8096 8100
imp 8100 8096
imp 8102 89
imp 8101 8103
imp 8104 89
all 8105
spec 2345 142 3279
spec 8106 127 8107
spec 8090 17 8108
mp 8080 3279 3279
intro 8110
intro 8111
mp 8082 8109 8112
intro 8113
dne 8114
= 1238 142
imp 8116 89
all 8117
imp 8118 89
= 1395 490
imp 8120 89
all 8121
imp 8122 89
imp 7996 8000
imp 8123 8124
= 6080 17
imp 8126 89
all 8127
imp 8128 89
imp 2108 8098
imp 8129 8130
all 8131
spec 2114 142 3279
spec 8132 127 8133
spec 8125 17 8134
mp 8119 8135 3279
mp 2011 8136 3279
mp 8076 3279 8137
mp 2011 8138 3279
intro 8139
mp 8078 8115 8140
mp 7942 8074 8141
subst 7788 208 5 8030 8142
mp 7763 3279 8143
intro 8144
mp 2013 8022 8145
intro 8146
dne 8147
intro 8148
imp 2597 4666
imp 8150 89
imp 8151 89
imp 272 8152
imp 8153 89
imp 8154 89
all 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8160 7954
spec 8161 1 3279
mp 2008 8162 3279
mp 7777 8149 8163
mp 7763 3279 8164
intro 8165
gen 8166
mp 7717 7736 8167
intro 8168
dne 8169
intro 8170
gen 8171
intro 8172
gen 8173
mp 7578 7715 8174
intro 8175
gen 8176
gen 8177
mp 3082 7560 8178
intro 8179
= 5858 5661
imp 8181 89
all 8182
imp 8183 89
+ 5666 5856
= 17 8185
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
imp 8184 8190
imp 8191 89
imp 8192 89
imp 5657 8193
imp 8194 89
imp 8195 89
imp 272 8196
imp 8197 89
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
+ 5912 17
= 42 8205
+ 2270 1
= 8 8207
= 5 2270
imp 8208 8209
spec 40 1 3279
spec 39 5912 8211
spec 8210 17 8212
= 1296 1
* 1 127
+ 2270 127
= 8215 8216
= 1 183
refl 6
law 8219
subst 8218 6 142 3279 8220
refl 142
law 8222
subst 4403 142 6 8221 8223
= 277 1
* 4728 17
+ 51 17
* 8227 127
= 8228 1
+ 17 5912
+ 1 127
= 128 8231
spec 15 17 3279
spec 8232 5912 8233
+ 7420 5912
* 51 127
+ 8236 2270
+ 1 2270
= 8237 8238
refl 8235
law 8240
subst 8239 7420 17 7421 8241
* 8227 1
+ 55 70
= 8243 8244
spec 4842 5 4843
spec 8245 17 8246
subst 8229 8235 8230 8242 8247
subst 8229 8230 8205 8234 8248
= 277 8215
= 183 1
= 25 42
spec 15 5 3279
spec 8252 51 8253
+ 17 51
= 1 8255
= 8255 1
+ 17 0
s 8258
= 8259 208
add0 5
law 8261
refl 4504
law 8263
subst 8260 4503 5 8262 8264
addS 5 0
law 8266
subst 8257 4504 6 8265 8267
refl 4498
law 8269
subst 8256 4498 6 8268 8270
subst 8251 4498 4728 8254 8271
* 6 17
refl 8273
law 8274
subst 8250 6 4728 8272 8275
subst 8225 8226 8205 8249 8276
subst 8217 6 142 8224 8277
imp 8119 89
imp 5739 89
imp 8123 89
= 8231 7125
imp 7056 8282
imp 6569 8283
imp 8281 8284
imp 8280 8285
= 6080 292
imp 8287 89
all 8288
imp 8289 89
imp 8290 89
= 13 1393
imp 6618 8292
imp 7237 8293
imp 8291 8294
imp 6096 8295
all 8296
= 6108 127
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
= 13 6488
imp 7291 8303
imp 2969 8304
imp 8302 8305
imp 6107 8306
all 8307
all 8308
spec 3028 142 3279
spec 8309 127 8310
spec 8297 17 8311
spec 8286 1 8312
mp 4409 8313 3279
mp 8279 8314 3279
mp 4118 8315 3279
mp 5686 8316 3279
subst 8214 161 8205 8278 8317
mp 8206 8213 8318
subst 7056 1 5912 8319 3279
mp 8204 3279 8320
intro 8321
gen 8322
mp 5688 5707 8323
intro 8324
dne 8325
intro 8326
intro 8327
intro 8328
intro 8329
gen 8330
gen 8331
gen 8332
gen 8333
mp 3062 8180 8334
intro 8335
imp 2974 884
all 8337
all 8338
s 6431
+ 8340 1
= 8341 2995
imp 8342 89
all 8343
imp 8344 89
+ 3000 6431
= 17 8346
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
imp 8345 8351
imp 8352 89
imp 8353 89
imp 8339 8354
imp 8355 89
imp 8356 89
imp 272 8357
imp 8358 89
imp 8359 89
all 8360
imp 8361 89
imp 8362 89
all 8363
imp 8364 89
+ 127 142
s 8366
+ 8367 1
= 8368 2995
imp 8369 89
all 8370
imp 8371 89
+ 3000 8366
= 17 8373
imp 8374 89
all 8375
imp 8376 89
imp 8377 89
imp 8372 8378
imp 8379 89
imp 8380 89
imp 8339 8381
imp 8382 89
imp 8383 89
imp 272 8384
imp 8385 89
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
imp 5654 1978
all 8393
all 8394
+ 142 490
s 8396
+ 8397 1
= 8398 5661
imp 8399 89
all 8400
imp 8401 89
+ 5666 8396
= 17 8403
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
imp 8402 8408
imp 8409 89
imp 8410 89
imp 8395 8411
imp 8412 89
imp 8413 89
imp 272 8414
imp 8415 89
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
imp 8395 5675
imp 8423 89
imp 8424 89
imp 272 8425
imp 8426 89
imp 8427 89
all 8428
imp 8429 89
imp 8430 89
all 8431
imp 8432 89
+ 5 17
= 8434 1
imp 8433 8435
imp 8422 8436
imp 6048 2580
all 8438
all 8439
imp 8440 6068
imp 8441 89
imp 8442 89
imp 272 8443
imp 8444 89
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 8440 7045
imp 8452 89
imp 8453 89
imp 272 8454
imp 8455 89
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
all 8460
imp 8461 89
imp 8462 119
imp 8451 8463
all 8464
spec 7414 474 7415
spec 8465 13 8466
spec 8437 163 8467
= 676 5661
imp 8469 89
all 8470
imp 8471 89
+ 5666 142
= 17 8473
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
imp 8472 8478
imp 8479 89
imp 8480 89
imp 5657 8481
imp 8482 89
imp 8483 89
imp 272 8484
imp 8485 89
imp 8486 89
all 8487
imp 8488 89
imp 8489 89
all 8490
imp 8491 89
= 2415 5661
imp 8493 89
all 8494
imp 8495 89
+ 5666 2413
= 17 8497
imp 8498 89
all 8499
imp 8500 89
imp 8501 89
imp 8496 8502
imp 8503 89
imp 8504 89
imp 8395 8505
imp 8506 89
imp 8507 89
imp 272 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
imp 8513 89
all 8514
imp 8515 89
imp 4677 8516
imp 8492 8517
= 2415 6054
imp 8519 89
all 8520
imp 8521 89
+ 6059 2413
= 17 8523
imp 8524 89
all 8525
imp 8526 89
imp 8527 89
imp 8522 8528
imp 8529 89
imp 8530 89
imp 8440 8531
imp 8532 89
imp 8533 89
imp 272 8534
imp 8535 89
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
all 8540
imp 8541 89
imp 4152 8542
imp 6079 8543
all 8544
* 2523 636
= 184 8546
imp 8547 89
all 8548
imp 8549 89
imp 8550 6130
all 8551
all 8552
* 837 490
s 8554
* 8555 5
s 8556
= 676 8557
imp 8558 89
all 8559
imp 8560 89
* 1 8557
+ 8562 142
= 17 8563
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
imp 8561 8568
imp 8569 89
imp 8570 89
imp 8553 8571
imp 8572 89
imp 8573 89
imp 272 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
imp 8550 4171
all 8583
all 8584
= 2415 8557
imp 8586 89
all 8587
imp 8588 89
+ 8562 2413
= 17 8590
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
imp 8589 8595
imp 8596 89
imp 8597 89
imp 8585 8598
imp 8599 89
imp 8600 89
imp 272 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
all 8607
imp 8608 89
imp 7410 8609
imp 8582 8610
all 8611
all 8612
imp 5757 89
* 5837 837
= 59 8615
imp 8616 89
all 8617
imp 8618 89
imp 8619 302
all 8620
imp 8621 322
imp 8621 89
imp 8623 336
imp 8624 89
imp 8622 8625
imp 8626 89
imp 291 8627
imp 7245 8628
all 8629
all 8630
= 676 7266
imp 8632 89
all 8633
imp 8634 89
+ 7271 142
= 17 8636
imp 8637 89
all 8638
imp 8639 89
imp 8640 89
imp 8635 8641
imp 8642 89
imp 8643 89
imp 8631 8644
imp 8645 89
imp 8646 89
imp 272 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 7245 1978
all 8656
all 8657
= 2415 7266
imp 8659 89
all 8660
imp 8661 89
+ 7271 2413
= 17 8663
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
imp 8662 8668
imp 8669 89
imp 8670 89
imp 8658 8671
imp 8672 89
imp 8673 89
imp 272 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
imp 2008 8682
imp 8655 8683
all 8684
all 8685
all 8686
imp 8614 8687
imp 4409 8688
spec 2805 127 3279
spec 8689 17 8690
mp 2954 8691 3279
mp 2955 8692 3279
spec 8613 17 8693
spec 8545 1 8694
spec 8518 5 8695
mp 3020 8696 3279
mp 2969 8697 3279
mp 8392 8468 8698
* 490 804
= 184 8700
imp 8701 89
all 8702
imp 8703 89
imp 8704 1978
all 8705
all 8706
* 127 292
s 8708
* 8709 5
s 8710
= 6163 8711
imp 8712 89
all 8713
imp 8714 89
* 1 8711
+ 8716 2911
= 17 8717
imp 8718 89
all 8719
imp 8720 89
imp 8721 89
imp 8715 8722
imp 8723 89
imp 8724 89
imp 8707 8725
imp 8726 89
imp 8727 89
imp 272 8728
imp 8729 89
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
all 8734
imp 8735 89
imp 5205 2580
all 8737
all 8738
= 2910 5226
imp 8740 89
all 8741
imp 8742 89
+ 5231 2908
= 17 8744
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
imp 8743 8749
imp 8750 89
imp 8751 89
imp 8739 8752
imp 8753 89
imp 8754 89
imp 272 8755
imp 8756 89
imp 8757 89
all 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
all 8763
imp 4677 8764
spec 2942 17 3279
spec 8765 5 8766
mp 2969 8767 3279
spec 8736 127 8768
mp 8365 8699 8769
intro 8770
intro 8771
intro 8772
intro 8773
gen 8774
gen 8775
gen 8776
gen 8777
mp 3029 8336 8778
intro 8779
* 677 636
= 184 8781
imp 8782 89
all 8783
imp 8784 89
imp 8785 884
all 8786
all 8787
+ 546 1
* 506 5
s 8790
= 8789 8791
imp 8792 89
all 8793
imp 8794 89
* 1 8791
+ 8796 545
= 17 8797
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
imp 8795 8802
imp 8803 89
imp 8804 89
imp 8788 8805
imp 8806 89
imp 8807 89
imp 272 8808
imp 8809 89
imp 8810 89
all 8811
imp 8812 89
imp 8813 89
all 8814
imp 8815 89
imp 2939 8816
all 8817
* 0 292
= 184 8819
imp 8820 89
all 8821
imp 8822 89
imp 8823 1931
all 8824
all 8825
* 0 127
s 8827
+ 8828 1
* 0 142
s 8830
* 8831 5
s 8832
= 8829 8833
imp 8834 89
all 8835
imp 8836 89
* 1 8833
+ 8838 8827
= 17 8839
imp 8840 89
all 8841
imp 8842 89
imp 8843 89
imp 8837 8844
imp 8845 89
imp 8846 89
imp 8826 8847
imp 8848 89
imp 8849 89
imp 272 8850
imp 8851 89
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
ind 2939
imp 629 884
all 8860
all 8861
+ 8831 1
= 8863 3342
imp 8864 89
all 8865
imp 8866 89
+ 3347 8830
= 17 8868
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
imp 8867 8873
imp 8874 89
imp 8875 89
imp 8862 8876
imp 8877 89
imp 8878 89
imp 272 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
= 1 7439
spec 49 5 3279
refl 1344
law 8890
subst 8888 1344 0 8889 8891
= 1 1344
spec 49 1 3279
refl 48
law 8895
subst 8893 48 0 8894 8896
subst 7658 0 48 8897 7708
subst 8887 0 1344 8892 8898
mp 8858 8859 8899
imp 629 1978
all 8901
all 8902
* 675 490
s 8904
+ 8905 1
= 8906 3342
imp 8907 89
all 8908
imp 8909 89
+ 3347 8904
= 17 8911
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
imp 8910 8916
imp 8917 89
imp 8918 89
imp 8903 8919
imp 8920 89
imp 8921 89
imp 272 8922
imp 8923 89
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
all 8928
imp 8929 89
+ 17 6520
* 208 17
* 5 127
+ 127 8933
= 8934 1
+ 6520 17
* 6 127
= 1 8937
= 8937 1
* 257 17
* 4728 127
= 8941 1
spec 8232 6520 8233
+ 7420 6520
+ 8236 8933
+ 1 8933
= 8945 8946
refl 8944
law 8948
subst 8947 7420 17 7421 8949
spec 4842 1 4843
spec 4841 17 8951
subst 8942 8944 8931 8950 8952
subst 8942 8931 8936 8943 8953
= 8937 8215
refl 8932
law 8956
subst 8955 208 257 4517 8957
subst 8939 8940 8936 8954 8958
subst 8938 8932 8936 8959 8957
subst 8935 8936 8932 8960 8943
* 292 804
+ 804 8962
= 184 8963
imp 8964 89
all 8965
imp 8966 89
imp 8967 1978
all 8968
all 8969
+ 292 6419
s 8971
* 8972 5
s 8973
= 779 8974
imp 8975 89
all 8976
imp 8977 89
* 1 8974
+ 8979 127
= 17 8980
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
imp 8978 8985
imp 8986 89
imp 8987 89
imp 8970 8988
imp 8989 89
imp 8990 89
imp 272 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
all 8997
imp 8998 89
+ 5 64
* 208 5
= 8230 1
+ 64 5
= 1 8273
= 8273 1
* 257 5
= 8226 1
spec 8252 64 8253
+ 258 64
+ 1 5912
= 8235 9010
spec 56 5 3279
refl 9009
law 9013
subst 9011 258 5 9012 9014
spec 4841 5 8951
subst 9007 9009 9000 9015 9016
subst 9007 9000 9003 9008 9017
= 8273 6520
refl 9001
law 9020
subst 9019 208 257 4517 9021
subst 9005 9006 9003 9018 9022
subst 9004 9001 9003 9023 9021
subst 9002 9003 9001 9024 9008
= 184 8962
imp 9026 89
all 9027
imp 9028 89
imp 9029 1978
all 9030
all 9031
s 6419
* 9033 5
s 9034
= 779 9035
imp 9036 89
all 9037
imp 9038 89
* 1 9035
+ 9040 127
= 17 9041
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
imp 9039 9046
imp 9047 89
imp 9048 89
imp 9032 9049
imp 9050 89
imp 9051 89
imp 272 9052
imp 9053 89
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
all 9058
imp 9059 89
= 2864 8974
imp 9061 89
all 9062
imp 9063 89
+ 8979 2862
= 17 9065
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
imp 9064 9070
imp 9071 89
imp 9072 89
imp 8970 9073
imp 9074 89
imp 9075 89
imp 272 9076
imp 9077 89
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
all 9082
imp 9083 89
imp 9060 9084
+ 837 292
= 184 9086
imp 9087 89
all 9088
imp 9089 89
imp 9090 2580
all 9091
all 9092
+ 292 127
s 9094
+ 9095 1
+ 636 142
s 9097
* 9098 5
s 9099
= 9096 9100
imp 9101 89
all 9102
imp 9103 89
* 1 9100
+ 9105 9094
= 17 9106
imp 9107 89
all 9108
imp 9109 89
imp 9110 89
imp 9104 9111
imp 9112 89
imp 9113 89
imp 9093 9114
imp 9115 89
imp 9116 89
imp 272 9117
imp 9118 89
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
all 9123
imp 9124 89
imp 7731 9125
all 9126
imp 797 4171
all 9128
all 9129
imp 9130 888
imp 9131 89
imp 9132 89
imp 272 9133
imp 9134 89
imp 9135 89
all 9136
imp 9137 89
imp 9138 89
all 9139
imp 9140 89
+ 2363 292
= 184 9142
imp 9143 89
all 9144
imp 9145 89
imp 9146 4171
all 9147
all 9148
+ 804 142
s 9150
* 9151 5
s 9152
= 2864 9153
imp 9154 89
all 9155
imp 9156 89
* 1 9153
+ 9158 2862
= 17 9159
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
imp 9157 9164
imp 9165 89
imp 9166 89
imp 9149 9167
imp 9168 89
imp 9169 89
imp 272 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
imp 9141 9178
all 9179
all 9180
imp 4677 9181
spec 2898 17 3279
spec 9182 5 9183
mp 2969 9184 3279
spec 9127 6520 9185
spec 9085 64 9186
mp 2939 9187 3279
subst 8999 9000 9001 9025 9188
subst 8930 8931 8932 8961 9189
intro 9190
gen 9191
mp 8818 8900 9192
intro 9193
gen 9194
gen 9195
mp 2943 8780 9196
intro 9197
imp 907 1978
all 9199
all 9200
imp 9201 927
imp 9202 89
imp 9203 89
imp 272 9204
imp 9205 89
imp 9206 89
all 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
+ 804 903
= 184 9213
imp 9214 89
all 9215
imp 9216 89
imp 9217 1978
all 9218
all 9219
+ 292 675
s 9221
* 9222 5
s 9223
= 2864 9224
imp 9225 89
all 9226
imp 9227 89
* 1 9224
+ 9229 2862
= 17 9230
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
imp 9228 9235
imp 9236 89
imp 9237 89
imp 9220 9238
imp 9239 89
imp 9240 89
imp 272 9241
imp 9242 89
imp 9243 89
all 9244
imp 9245 89
imp 9246 89
all 9247
imp 9248 89
imp 9212 9249
all 9250
imp 2895 9251
all 9252
+ 636 0
= 184 9254
imp 9255 89
all 9256
imp 9257 89
imp 9258 884
all 9259
all 9260
+ 490 0
s 9262
* 9263 5
s 9264
= 2415 9265
imp 9266 89
all 9267
imp 9268 89
* 1 9265
+ 9270 2413
= 17 9271
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
imp 9269 9276
imp 9277 89
imp 9278 89
imp 9261 9279
imp 9280 89
imp 9281 89
imp 272 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
imp 7658 9290
all 9291
ind 2895
+ 804 0
= 184 9294
imp 9295 89
all 9296
imp 9297 89
imp 9298 1978
all 9299
all 9300
+ 292 0
s 9302
* 9303 5
s 9304
= 2864 9305
imp 9306 89
all 9307
imp 9308 89
* 1 9305
+ 9310 2862
= 17 9311
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
imp 9309 9316
imp 9317 89
imp 9318 89
imp 9301 9319
imp 9320 89
imp 9321 89
imp 272 9322
imp 9323 89
imp 9324 89
all 9325
imp 9326 89
imp 9327 89
all 9328
imp 9329 89
imp 7663 345
imp 9331 89
imp 9332 89
imp 272 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
all 9339
imp 9340 89
imp 7685 3330
imp 9341 9342
imp 276 2580
all 9344
all 9345
imp 9346 7507
imp 9347 89
imp 9348 89
imp 272 9349
imp 9350 89
imp 9351 89
all 9352
imp 9353 89
imp 9354 89
all 9355
imp 9356 89
imp 9346 1947
imp 9358 89
imp 9359 89
imp 272 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 9368 119
imp 9357 9369
all 9370
spec 7414 0 7415
spec 9371 0 9372
spec 9343 1 9373
spec 356 17 3279
mp 7647 9374 9375
mp 7658 9376 3279
+ 9263 1
= 9378 3342
imp 9379 89
all 9380
imp 9381 89
+ 3347 9262
= 17 9383
imp 9384 89
all 9385
imp 9386 89
imp 9387 89
imp 9382 9388
imp 9389 89
imp 9390 89
imp 8903 9391
imp 9392 89
imp 9393 89
imp 272 9394
imp 9395 89
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
all 9400
imp 9401 89
+ 127 0
= 1 9403
add0 17
law 9405
refl 8258
law 9407
subst 9404 8258 17 9406 9408
= 1 8258
refl 4503
law 9411
subst 9410 4503 5 8262 9412
subst 4677 5 4503 9413 3279
subst 9402 17 8258 9409 9414
subst 9330 0 1 9377 9415
intro 9416
gen 9417
mp 9292 9293 9418
imp 2594 89
all 9420
imp 9141 89
all 9422
imp 9423 89
spec 978 127 3279
spec 9424 5 9425
+ 837 2058
= 184 9427
imp 9428 89
all 9429
imp 9430 89
imp 9431 2580
all 9432
all 9433
+ 2866 1
+ 636 677
s 9436
* 9437 5
s 9438
= 9435 9439
imp 9440 89
all 9441
imp 9442 89
* 1 9439
+ 9444 2865
= 17 9445
imp 9446 89
all 9447
imp 9448 89
imp 9449 89
imp 9443 9450
imp 9451 89
imp 9452 89
imp 9434 9453
imp 9454 89
imp 9455 89
imp 272 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
+ 837 636
= 184 9465
imp 9466 89
all 9467
imp 9468 89
imp 9469 2580
all 9470
all 9471
+ 636 490
s 9473
* 9474 5
s 9475
= 9096 9476
imp 9477 89
all 9478
imp 9479 89
* 1 9476
+ 9481 9094
= 17 9482
imp 9483 89
all 9484
imp 9485 89
imp 9486 89
imp 9480 9487
imp 9488 89
imp 9489 89
imp 9472 9490
imp 9491 89
imp 9492 89
imp 272 9493
imp 9494 89
imp 9495 89
all 9496
imp 9497 89
imp 9498 89
all 9499
imp 9500 89
imp 8076 89
+ 2363 2626
= 184 9503
imp 9504 89
all 9505
imp 9506 89
imp 9507 4171
all 9508
all 9509
+ 636 127
s 9511
+ 9512 1
s 9213
* 9514 5
s 9515
= 9513 9516
imp 9517 89
all 9518
imp 9519 89
* 1 9516
+ 9521 9511
= 17 9522
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
imp 9520 9527
imp 9528 89
imp 9529 89
imp 9510 9530
imp 9531 89
imp 9532 89
imp 272 9533
imp 9534 89
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
all 9539
imp 9540 89
imp 8076 209
imp 9502 119
imp 9543 89
imp 9542 9544
imp 2062 2580
all 9546
all 9547
imp 9548 7752
imp 9549 89
imp 9550 89
imp 272 9551
imp 9552 89
imp 9553 89
all 9554
imp 9555 89
imp 9556 89
all 9557
imp 9558 89
imp 2522 4171
all 9560
all 9561
imp 9562 2556
imp 9563 89
imp 9564 89
imp 272 9565
imp 9566 89
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
imp 2630 4171
all 9574
all 9575
imp 9576 2750
imp 9577 89
imp 9578 89
imp 272 9579
imp 9580 89
imp 9581 89
all 9582
imp 9583 89
imp 9584 89
all 9585
imp 9586 89
imp 1922 7811
all 9588
imp 9589 2094
imp 9589 89
imp 9591 1068
imp 9592 89
imp 9590 9593
imp 9594 89
imp 9587 9595
imp 9573 9596
imp 4122 5370
all 9598
all 9599
imp 9600 4221
imp 9601 89
imp 9602 89
imp 272 9603
imp 9604 89
imp 9605 89
all 9606
imp 9607 89
imp 9608 89
all 9609
imp 9610 89
imp 7839 5370
all 9612
all 9613
imp 9614 7859
imp 9615 89
imp 9616 89
imp 272 9617
imp 9618 89
imp 9619 89
all 9620
imp 9621 89
imp 9622 89
all 9623
imp 9624 89
imp 875 7871
all 9626
imp 9627 2094
imp 9627 89
imp 9629 1068
imp 9630 89
imp 9628 9631
imp 9632 89
imp 9625 9633
imp 9611 9634
all 9635
= 59 5837
imp 9637 89
all 9638
imp 9639 89
imp 9640 302
all 9641
imp 9642 322
imp 9642 89
imp 9644 336
imp 9645 89
imp 9643 9646
imp 9647 89
imp 291 9648
imp 1965 9649
all 9650
all 9651
imp 9652 2040
imp 9653 89
imp 9654 89
imp 272 9655
imp 9656 89
imp 9657 89
all 9658
imp 9659 89
imp 9660 89
all 9661
imp 9662 89
imp 2062 9649
all 9664
all 9665
imp 9666 2082
imp 9667 89
imp 9668 89
imp 272 9669
imp 9670 89
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
all 9675
imp 9676 89
imp 1969 2009
all 9678
imp 9679 2094
imp 9679 89
imp 9681 1068
imp 9682 89
imp 9680 9683
imp 9684 89
imp 9677 9685
imp 9663 9686
all 9687
all 9688
spec 2104 142 3279
spec 9689 17 9690
spec 9636 1 9691
spec 9597 5 9692
mp 2594 9693 3279
mp 9559 9694 3279
mp 9543 3279 3279
intro 9696
intro 9697
mp 9545 9695 9698
intro 9699
dne 9700
mp 9502 9701 3279
subst 1047 5 1 9702 5164
imp 629 4171
all 9704
all 9705
+ 9098 1
= 9707 3342
imp 9708 89
all 9709
imp 9710 89
+ 3347 9097
= 17 9712
imp 9713 89
all 9714
imp 9715 89
imp 9716 89
imp 9711 9717
imp 9718 89
imp 9719 89
imp 9706 9720
imp 9721 89
imp 9722 89
imp 272 9723
imp 9724 89
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
all 9729
imp 9730 89
s 148
+ 142 183
= 2863 1
+ 51 1234
+ 490 424
= 1 9736
= 9736 1
+ 142 8227
+ 51 127
+ 490 9740
= 9741 1
+ 51 148
+ 51 2862
= 9744 257
+ 490 1
+ 1 490
= 9746 9747
spec 15 142 3279
spec 9748 17 9749
refl 9743
law 9751
subst 9745 148 1234 9750 9752
+ 490 257
+ 51 9746
= 9754 9755
+ 292 8
+ 292 1
+ 5 9758
= 9757 9759
all 9760
spec 34 142 3279
spec 9761 51 9762
spec 9756 17 9763
subst 9742 9743 9735 9753 9764
= 9736 9746
= 424 1
spec 8232 51 8233
+ 127 51
= 1 9769
= 9769 1
s 9403
= 9772 208
refl 8259
law 9774
subst 9773 8258 17 9406 9775
addS 17 0
law 9777
subst 9771 8259 183 9776 9778
refl 8255
law 9780
subst 9770 8255 183 9779 9781
subst 9767 8255 8227 9768 9782
refl 9733
law 9784
subst 9766 183 8227 9783 9785
subst 9738 9739 9735 9765 9786
subst 9737 9733 9735 9787 9785
+ 1234 51
+ 127 490
+ 9790 51
= 9791 1
+ 51 142
+ 17 9793
+ 127 257
+ 51 128
= 9795 9796
+ 142 8
+ 5 143
= 9798 9799
all 9800
spec 34 17 3279
spec 9801 51 9802
spec 9797 142 9803
+ 142 51
+ 17 9805
+ 490 51
+ 127 9807
= 9808 128
spec 9748 51 9749
refl 9806
law 9811
subst 9809 9805 9793 9810 9812
+ 9790 1
+ 127 9746
= 9814 9815
+ 142 5
+ 9817 1
= 9818 9798
all 9819
spec 23 17 3279
spec 9820 142 9821
spec 9816 51 9822
subst 9792 9806 9794 9813 9823
subst 9792 9794 9735 9804 9824
s 1234
= 1 9791
+ 1234 0
s 9828
+ 9790 0
s 9830
= 9831 208
add0 1234
law 9833
refl 9829
law 9835
subst 9832 9828 1234 9834 9836
addS 1234 0
law 9838
subst 9792 9829 9826 9837 9839
refl 9789
law 9841
subst 9827 9789 9826 9840 9842
= 2863 208
refl 9732
law 9845
subst 9844 148 1234 9750 9846
subst 9734 9826 9789 9843 9847
subst 9734 9789 9735 9825 9848
subst 9734 9735 9733 9788 9849
+ 2363 804
s 9851
= 184 9852
imp 9853 89
all 9854
imp 9855 89
imp 9856 4171
all 9857
all 9858
s 2854
s 9860
* 9861 5
s 9862
= 779 9863
imp 9864 89
all 9865
imp 9866 89
* 1 9863
+ 9868 127
= 17 9869
imp 9870 89
all 9871
imp 9872 89
imp 9873 89
imp 9867 9874
imp 9875 89
imp 9876 89
imp 9859 9877
imp 9878 89
imp 9879 89
imp 272 9880
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
imp 9885 89
all 9886
imp 9887 89
refl 128
law 9889
= 59 2865
imp 9891 89
all 9892
imp 9893 89
imp 9894 301
imp 296 9895
all 9896
imp 9897 89
= 184 9851
imp 9899 89
all 9900
imp 9901 89
imp 9902 4171
all 9903
all 9904
* 9860 5
s 9906
= 779 9907
imp 9908 89
all 9909
imp 9910 89
* 1 9907
+ 9912 127
= 17 9913
imp 9914 89
all 9915
imp 9916 89
imp 9917 89
imp 9911 9918
imp 9919 89
imp 9920 89
imp 9905 9921
imp 9922 89
imp 9923 89
imp 272 9924
imp 9925 89
imp 9926 89
all 9927
imp 9928 89
imp 9929 89
all 9930
imp 9931 89
= 59 9473
imp 9933 89
all 9934
imp 9935 89
imp 9936 301
imp 1922 9937
all 9938
imp 9939 89
imp 9940 9888
imp 9932 9941
imp 797 5370
all 9943
all 9944
imp 9945 888
imp 9946 89
imp 9947 89
imp 272 9948
imp 9949 89
imp 9950 89
all 9951
imp 9952 89
imp 9953 89
all 9954
imp 9955 89
imp 907 5370
all 9957
all 9958
imp 9959 927
imp 9960 89
imp 9961 89
imp 272 9962
imp 9963 89
imp 9964 89
all 9965
imp 9966 89
imp 9967 89
all 9968
imp 9969 89
imp 879 9970
imp 9956 9971
all 9972
spec 942 142 3279
spec 9973 148 9974
spec 9942 128 9975
mp 9501 9976 3279
imp 9897 8076
imp 8076 9897
imp 9979 89
imp 9978 9980
+ 636 17
= 59 9982
imp 9983 89
all 9984
imp 9985 89
imp 9986 301
imp 1922 9987
all 9988
imp 9989 8000
imp 8000 9989
imp 9991 89
imp 9990 9992
imp 9993 89
spec 2824 142 3279
spec 9994 17 9995
mp 9978 3279 3279
intro 9997
intro 9998
mp 9981 9996 9999
intro 10000
dne 10001
mp 9897 10002 3279
mp 8076 3279 10003
intro 10004
mp 9898 9977 10005
subst 9888 128 128 9890 10006
subst 9731 9732 9733 9850 10007
subst 9541 1 5 9703 10008
mp 9464 3279 10009
intro 10010
mp 9542 3279 3279
intro 10012
intro 10013
mp 9545 9695 10014
intro 10015
dne 10016
mp 8076 10017 3279
subst 1047 5 208 10018 5164
+ 636 675
s 10020
+ 10021 1
= 10022 3342
imp 10023 89
all 10024
imp 10025 89
+ 3347 10020
= 17 10027
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
imp 10026 10032
imp 10033 89
imp 10034 89
imp 9706 10035
imp 10036 89
imp 10037 89
imp 272 10038
imp 10039 89
imp 10040 89
all 10041
imp 10042 89
imp 10043 89
all 10044
imp 10045 89
s 128
+ 127 208
s 9817
= 10049 1
+ 51 8231
+ 142 6
= 1 10052
= 10052 1
+ 142 4728
= 10055 1
+ 51 9817
= 10057 257
+ 1 142
= 143 10059
spec 15 127 3279
spec 10060 1 10061
refl 9796
law 10063
subst 10058 128 8231 10062 10064
+ 142 257
+ 51 143
= 10066 10067
+ 490 8
+ 5 9746
= 10069 10070
all 10071
spec 34 127 3279
spec 10072 51 10073
spec 10068 1 10074
subst 10056 9796 10051 10065 10075
= 10052 143
refl 10048
law 10078
subst 10077 208 257 4517 10079
subst 10054 9795 10051 10076 10080
subst 10053 10048 10051 10081 10079
+ 8231 51
+ 5 142
+ 10084 51
= 10085 1
+ 1 9740
+ 5 257
= 10088 4730
spec 34 1 3279
spec 33 51 10090
spec 10089 127 10091
+ 1 9769
+ 5 9805
= 10094 8
spec 10060 51 10061
refl 10093
law 10097
subst 10095 9769 9740 10096 10098
+ 10084 1
= 10100 9799
spec 23 1 3279
spec 22 127 10102
spec 10101 51 10103
subst 10086 10093 10087 10099 10104
subst 10086 10087 10051 10092 10105
s 8231
= 1 10085
+ 8231 0
s 10109
+ 10084 0
s 10111
= 10112 208
add0 8231
law 10114
refl 10110
law 10116
subst 10113 10109 8231 10115 10117
addS 8231 0
law 10119
subst 10086 10110 10107 10118 10120
refl 10083
law 10122
subst 10108 10083 10107 10121 10123
= 10049 208
refl 10047
law 10126
subst 10125 128 8231 10062 10127
subst 10050 10107 10083 10124 10128
subst 10050 10083 10051 10106 10129
subst 10050 10051 10048 10082 10130
= 945 9863
imp 10132 89
all 10133
imp 10134 89
+ 9868 424
= 17 10136
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
imp 10135 10141
imp 10142 89
imp 10143 89
imp 9859 10144
imp 10145 89
imp 10146 89
imp 272 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
imp 9939 10155
imp 9932 10156
imp 9959 958
imp 10158 89
imp 10159 89
imp 272 10160
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
all 10166
imp 10167 89
imp 877 10168
imp 9956 10169
all 10170
spec 973 142 3279
spec 10171 148 10172
spec 10157 128 10173
mp 9501 10174 3279
mp 9979 3279 3279
intro 10176
intro 10177
mp 9981 9996 10178
intro 10179
dne 10180
mp 8076 10181 3279
mp 9897 10175 10182
subst 9888 10047 10048 10131 10183
subst 10046 9732 9733 9850 10184
subst 9541 208 5 10019 10185
mp 9464 3279 10186
intro 10187
mp 9502 10011 10188
intro 10189
dne 10190
intro 10191
imp 9562 4666
imp 10193 89
imp 10194 89
imp 272 10195
imp 10196 89
imp 10197 89
all 10198
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
= 9513 9907
imp 10204 89
all 10205
imp 10206 89
+ 9912 9511
= 17 10208
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
imp 10207 10213
imp 10214 89
imp 10215 89
imp 9905 10216
imp 10217 89
imp 10218 89
imp 272 10219
imp 10220 89
imp 10221 89
all 10222
imp 10223 89
imp 10224 89
all 10225
imp 10226 89
imp 10203 10227
spec 10228 1 3279
mp 2594 10229 3279
mp 9501 10192 10230
mp 9464 3279 10231
intro 10232
gen 10233
mp 9421 9426 10234
intro 10235
dne 10236
intro 10237
gen 10238
intro 10239
gen 10240
mp 9253 9419 10241
intro 10242
gen 10243
gen 10244
mp 2899 9198 10245
intro 10246
= 59 2413
imp 10248 89
all 10249
imp 10250 89
imp 10251 301
imp 615 10252
spec 10253 1 3279
mp 300 10254 3279
= 70 9817
imp 10256 89
all 10257
imp 10258 89
imp 1145 10259
imp 4208 10260
spec 2810 1 3279
spec 2809 17 10262
spec 10261 5 10263
mp 300 10264 3279
mp 409 10265 3279
mp 2815 10255 10266
intro 10267
intro 10268
gen 10269
intro 10270
mp 2819 3279 10271
spec 900 1 3279
mp 300 10273 3279
imp 10259 1145
imp 4208 10275
spec 1126 1 3279
spec 1125 17 10277
spec 10276 5 10278
mp 300 10279 3279
mp 2815 10280 3279
mp 409 10274 10281
intro 10282
intro 10283
gen 10284
intro 10285
mp 2820 10272 10286
intro 10287
gen 10288
gen 10289
mp 2825 10247 10290
intro 10291
= 1151 1269
imp 10293 89
all 10294
imp 10295 89
= 1238 2413
imp 10297 89
all 10298
imp 10299 89
* 142 8
= 10301 1269
spec 10298 8 3279
* 490 18
= 10304 1
+ 1149 1151
* 490 17
+ 10307 1235
= 10308 1
= 1247 143
refl 1161
law 10311
subst 10310 1151 17 3279 10312
+ 1 1235
= 10308 10314
refl 10306
law 10316
subst 10315 1149 127 3279 10317
subst 10309 1161 1269 10313 10318
* 490 25
+ 10307 1238
= 10320 10321
* 292 8
+ 1393 1395
= 10323 10324
all 10325
spec 74 142 3279
spec 10326 5 10327
spec 10322 1 10328
subst 10305 10306 1269 10319 10329
mp 10302 10303 10330
intro 10331
mp 10300 3279 10332
intro 10333
gen 10334
mp 6526 3279 10335
intro 10336
dne 10337
mp 10296 3279 10338
intro 10339
gen 10340
mp 382 3279 10341
intro 10342
dne 10343
intro 10344
intro 10345
gen 10346
gen 10347
gen 10348
mp 2811 10292 10349
intro 10350
* 837 2058
= 184 10352
imp 10353 89
all 10354
imp 10355 89
imp 10356 2377
all 10357
all 10358
* 636 677
s 10360
* 10361 5
s 10362
= 676 10363
imp 10364 89
all 10365
imp 10366 89
* 1 10363
+ 10368 142
= 17 10369
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
imp 10367 10374
imp 10375 89
imp 10376 89
imp 10359 10377
imp 10378 89
imp 10379 89
imp 272 10380
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
all 10386
imp 10387 89
imp 10356 1978
all 10389
all 10390
= 2415 10363
imp 10392 89
all 10393
imp 10394 89
+ 10368 2413
= 17 10396
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
imp 10395 10401
imp 10402 89
imp 10403 89
imp 10391 10404
imp 10405 89
imp 10406 89
imp 272 10407
imp 10408 89
imp 10409 89
all 10410
imp 10411 89
imp 10412 89
all 10413
imp 10414 89
imp 2093 10415
imp 10388 10416
all 10417
all 10418
imp 2443 10419
all 10420
* 804 0
= 184 10422
imp 10423 89
all 10424
imp 10425 89
imp 10426 2988
all 10427
all 10428
* 292 0
s 10430
* 10431 5
s 10432
= 676 10433
imp 10434 89
all 10435
imp 10436 89
* 1 10433
+ 10438 142
= 17 10439
imp 10440 89
all 10441
imp 10442 89
imp 10443 89
imp 10437 10444
imp 10445 89
imp 10446 89
imp 10429 10447
imp 10448 89
imp 10449 89
imp 272 10450
imp 10451 89
imp 10452 89
all 10453
imp 10454 89
imp 10455 89
all 10456
imp 10457 89
imp 10426 884
all 10459
all 10460
= 2415 10433
imp 10462 89
all 10463
imp 10464 89
+ 10438 2413
= 17 10466
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
imp 10465 10471
imp 10472 89
imp 10473 89
imp 10461 10474
imp 10475 89
imp 10476 89
imp 272 10477
imp 10478 89
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
imp 7658 10485
imp 10458 10486
all 10487
all 10488
ind 2443
imp 7766 2040
imp 10491 89
imp 10492 89
imp 272 10493
imp 10494 89
imp 10495 89
all 10496
imp 10497 89
imp 10498 89
all 10499
imp 10500 89
= 2415 1983
imp 10502 89
all 10503
imp 10504 89
+ 1988 2413
= 17 10506
imp 10507 89
all 10508
imp 10509 89
imp 10510 89
imp 10505 10511
imp 10512 89
imp 10513 89
imp 1981 10514
imp 10515 89
imp 10516 89
imp 272 10517
imp 10518 89
imp 10519 89
all 10520
imp 10521 89
imp 10522 89
all 10523
imp 10524 89
imp 7685 10525
imp 10501 10526
all 10527
all 10528
* 5 0
* 17 0
= 1 10531
mul0 5
law 10533
refl 10530
law 10535
subst 10532 10530 0 10534 10536
= 1 18
= 13 5
imp 7611 7507
imp 10540 89
imp 10541 89
imp 272 10542
imp 10543 89
imp 10544 89
all 10545
imp 10546 89
imp 10547 89
all 10548
imp 10549 89
imp 276 2377
all 10551
all 10552
imp 10553 1947
imp 10554 89
imp 10555 89
imp 272 10556
imp 10557 89
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
imp 10564 206
spec 1960 474 3279
spec 10565 5 10566
mp 10550 10567 3279
subst 1047 5 0 10568 5164
spec 3 1 3279
subst 10539 0 5 10569 10570
refl 8
law 10572
subst 10538 8 1 10571 10573
subst 7685 1 8 10574 3279
intro 10575
intro 10576
gen 10577
gen 10578
subst 10529 0 10530 10537 10579
mp 10489 10490 10580
= 127 208
imp 10582 89
all 10583
spec 213 17 3279
= 0 17
spec 5725 17 5726
spec 4479 17 4484
mp 1073 10588 4486
mp 2350 3279 3279
intro 10590
intro 10591
mp 2355 3279 10592
intro 10593
dne 10594
mp 2350 10589 10595
mp 611 10587 10596
refl 17
law 10598
subst 1028 17 0 3279 10599
mp 10586 10597 10600
intro 10601
mp 2237 10585 10602
* 2363 2626
= 184 10604
imp 10605 89
all 10606
imp 10607 89
imp 10608 2537
all 10609
all 10610
* 804 903
s 10612
* 10613 5
s 10614
= 676 10615
imp 10616 89
all 10617
imp 10618 89
* 1 10615
+ 10620 142
= 17 10621
imp 10622 89
all 10623
imp 10624 89
imp 10625 89
imp 10619 10626
imp 10627 89
imp 10628 89
imp 10611 10629
imp 10630 89
imp 10631 89
imp 272 10632
imp 10633 89
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
imp 10608 2580
all 10641
all 10642
= 2415 10615
imp 10644 89
all 10645
imp 10646 89
+ 10620 2413
= 17 10648
imp 10649 89
all 10650
imp 10651 89
imp 10652 89
imp 10647 10653
imp 10654 89
imp 10655 89
imp 10643 10656
imp 10657 89
imp 10658 89
imp 272 10659
imp 10660 89
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
all 10665
imp 10666 89
imp 2761 10667
imp 10640 10668
all 10669
all 10670
imp 1965 6130
all 10672
all 10673
imp 10674 2040
imp 10675 89
imp 10676 89
imp 272 10677
imp 10678 89
imp 10679 89
all 10680
imp 10681 89
imp 10682 89
all 10683
imp 10684 89
imp 7388 10514
imp 10686 89
imp 10687 89
imp 272 10688
imp 10689 89
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
imp 7870 10696
imp 10685 10697
all 10698
all 10699
+ 163 208
* 127 6
+ 6520 6
* 1 183
= 10703 10704
refl 127
law 10706
subst 2948 127 208 3279 10707
+ 8273 6
= 10709 1
+ 1 9003
+ 51 10711
* 208 6
* 6 183
= 1 10714
= 10714 1
* 257 4728
* 4728 8227
= 10718 1
+ 1 64
+ 4728 10720
+ 5 5912
+ 8227 10722
= 10723 1
+ 5 10720
+ 51 10725
+ 17 10722
+ 51 10727
= 10728 257
= 10727 1
+ 1 9000
+ 5 8230
= 10732 8
refl 10731
law 10734
subst 10733 9000 9003 9008 10735
+ 127 8
+ 5 128
= 10737 10738
all 10739
spec 34 5 3279
spec 10740 1 10741
spec 32 64 10742
subst 10730 10731 10711 10736 10743
refl 10726
law 10745
subst 10729 10725 10711 10744 10746
+ 8227 1
+ 51 25
= 10748 10749
spec 4732 5 4733
spec 10750 10720 10751
subst 10724 10726 10712 10747 10752
* 51 4728
* 1 4728
+ 10754 10755
* 51 8227
* 5 8227
+ 10757 10758
= 10759 1
+ 4728 10755
+ 8227 10758
= 10762 10748
= 10758 1
+ 52 64
+ 4242 5912
= 10766 9010
refl 10765
law 10768
subst 10767 52 1 4295 10769
* 5 257
+ 4242 59
= 10771 10772
spec 74 1 3279
spec 73 51 10774
spec 10773 5 10775
subst 10764 10765 10720 10770 10776
refl 10761
law 10778
subst 10763 10755 10720 10777 10779
+ 1 10758
= 10759 10781
= 10757 1
+ 1593 258
+ 1593 7420
= 10785 1
+ 51 258
+ 51 7420
= 10788 257
refl 10787
law 10790
subst 10789 258 5 9012 10791
+ 1 7420
= 10785 10793
refl 10784
law 10795
subst 10794 1593 51 4806 10796
subst 10786 10787 4728 10792 10797
spec 4818 5 4824
subst 10783 10784 4728 10798 10799
refl 10756
law 10801
subst 10782 10754 4728 10800 10802
subst 10760 10761 10721 10780 10803
spec 4841 4728 8951
subst 10719 10756 10721 10804 10805
subst 10719 10721 10712 10753 10806
* 257 6
* 4728 183
= 10809 4839
refl 10808
law 10811
subst 10810 6 4728 8272 10812
= 10714 10704
refl 10713
law 10815
subst 10814 208 257 4517 10816
subst 10716 10808 10717 10813 10817
subst 10716 10717 10712 10807 10818
subst 10715 10713 10712 10819 10816
+ 9003 257
+ 8205 4728
= 10822 1
+ 51 13
+ 64 10824
+ 51 8434
+ 5912 10826
= 10827 1
+ 64 13
+ 51 10829
+ 5912 8434
+ 51 10831
= 10832 257
+ 5912 8
+ 5912 1
+ 5 10835
= 10834 10836
+ 2270 8
+ 5 8207
= 10838 10839
all 10840
spec 34 64 3279
spec 10841 1 10842
spec 10837 5 10843
refl 10830
law 10845
subst 10833 10829 10711 10844 10846
+ 5912 257
+ 51 10835
= 10848 10849
spec 10841 51 10842
spec 10850 13 10851
subst 10828 10830 10712 10847 10852
+ 64 10088
+ 17 4728
+ 5912 10855
= 10856 10835
= 10855 1
+ 51 18
= 10859 257
spec 8252 1 8253
refl 4730
law 10862
subst 10860 8 13 10861 10863
+ 17 257
= 10865 10749
spec 10740 51 10741
spec 10866 1 10867
subst 10858 4730 10824 10864 10868
refl 10854
law 10870
subst 10857 10088 10824 10869 10871
+ 8205 1
+ 5912 25
= 10873 10874
+ 2270 5
+ 10876 1
= 10877 10838
all 10878
spec 23 64 3279
spec 10879 5 10880
spec 10875 257 10881
subst 10823 10854 10825 10872 10882
subst 10823 10825 10712 10853 10883
+ 9003 208
+ 8205 6
= 10886 10873
refl 10885
law 10888
subst 10887 208 257 4517 10889
+ 1 6
= 10709 10891
+ 9001 208
refl 10893
law 10894
subst 10892 9001 9003 9023 10895
subst 10710 10885 10821 10890 10896
subst 10710 10821 10712 10884 10897
subst 10710 10712 10713 10820 10898
subst 10705 208 127 10708 10899
* 2523 837
+ 10901 2058
= 184 10902
imp 10903 89
all 10904
imp 10905 89
imp 10906 6130
all 10907
all 10908
+ 2358 677
s 10910
* 10911 5
s 10912
= 676 10913
imp 10914 89
all 10915
imp 10916 89
* 1 10913
+ 10918 142
= 17 10919
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
imp 10917 10924
imp 10925 89
imp 10926 89
imp 10909 10927
imp 10928 89
imp 10929 89
imp 272 10930
imp 10931 89
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
all 10936
imp 10937 89
imp 10906 4171
all 10939
all 10940
= 2415 10913
imp 10942 89
all 10943
imp 10944 89
+ 10918 2413
= 17 10946
imp 10947 89
all 10948
imp 10949 89
imp 10950 89
imp 10945 10951
imp 10952 89
imp 10953 89
imp 10941 10954
imp 10955 89
imp 10956 89
imp 272 10957
imp 10958 89
imp 10959 89
all 10960
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
imp 7870 10965
imp 10938 10966
all 10967
all 10968
imp 1186 10969
= 184 2699
imp 10971 89
all 10972
imp 10973 89
imp 10974 2537
all 10975
all 10976
s 2708
* 10978 5
s 10979
= 676 10980
imp 10981 89
all 10982
imp 10983 89
* 1 10980
+ 10985 142
= 17 10986
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
imp 10984 10991
imp 10992 89
imp 10993 89
imp 10977 10994
imp 10995 89
imp 10996 89
imp 272 10997
imp 10998 89
imp 10999 89
all 11000
imp 11001 89
imp 11002 89
all 11003
imp 11004 89
imp 10974 2580
all 11006
all 11007
= 2415 10980
imp 11009 89
all 11010
imp 11011 89
+ 10985 2413
= 17 11013
imp 11014 89
all 11015
imp 11016 89
imp 11017 89
imp 11012 11018
imp 11019 89
imp 11020 89
imp 11008 11021
imp 11022 89
imp 11023 89
imp 272 11024
imp 11025 89
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
imp 8160 11032
imp 11005 11033
all 11034
all 11035
= 7 292
imp 11037 89
all 11038
imp 11039 89
* 5357 804
+ 11041 2058
= 184 11042
imp 11043 89
all 11044
imp 11045 89
imp 11046 6225
all 11047
all 11048
* 2363 292
+ 11050 677
s 11051
* 11052 5
s 11053
= 676 11054
imp 11055 89
all 11056
imp 11057 89
* 1 11054
+ 11059 142
= 17 11060
imp 11061 89
all 11062
imp 11063 89
imp 11064 89
imp 11058 11065
imp 11066 89
imp 11067 89
imp 11049 11068
imp 11069 89
imp 11070 89
imp 272 11071
imp 11072 89
imp 11073 89
all 11074
imp 11075 89
imp 11076 89
all 11077
imp 11078 89
imp 2630 5370
all 11080
all 11081
imp 11082 2750
imp 11083 89
imp 11084 89
imp 272 11085
imp 11086 89
imp 11087 89
all 11088
imp 11089 89
imp 11090 89
all 11091
imp 11092 89
imp 11046 5370
all 11094
all 11095
= 2415 11054
imp 11097 89
all 11098
imp 11099 89
+ 11059 2413
= 17 11101
imp 11102 89
all 11103
imp 11104 89
imp 11105 89
imp 11100 11106
imp 11107 89
imp 11108 89
imp 11096 11109
imp 11110 89
imp 11111 89
imp 272 11112
imp 11113 89
imp 11114 89
all 11115
imp 11116 89
imp 11117 89
all 11118
imp 11119 89
imp 11093 11120
imp 11079 11121
all 11122
all 11123
imp 11040 11124
all 11125
imp 8613 11126
imp 8279 11127
imp 4409 11128
imp 6536 89
= 7 636
imp 11131 89
all 11132
imp 11133 89
+ 7246 2058
= 184 11135
imp 11136 89
all 11137
imp 11138 89
* 5920 2363
= 59 11140
imp 11141 89
all 11142
imp 11143 89
imp 11144 302
all 11145
imp 11146 322
imp 11146 89
imp 11148 336
imp 11149 89
imp 11147 11150
imp 11151 89
imp 291 11152
imp 11139 11153
all 11154
all 11155
* 2523 292
+ 11157 677
s 11158
* 11159 5
s 11160
= 676 11161
imp 11162 89
all 11163
imp 11164 89
* 1 11161
+ 11166 142
= 17 11167
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
imp 11165 11172
imp 11173 89
imp 11174 89
imp 11156 11175
imp 11176 89
imp 11177 89
imp 272 11178
imp 11179 89
imp 11180 89
all 11181
imp 11182 89
imp 11183 89
all 11184
imp 11185 89
imp 11139 2580
all 11187
all 11188
= 2415 11161
imp 11190 89
all 11191
imp 11192 89
+ 11166 2413
= 17 11194
imp 11195 89
all 11196
imp 11197 89
imp 11198 89
imp 11193 11199
imp 11200 89
imp 11201 89
imp 11189 11202
imp 11203 89
imp 11204 89
imp 272 11205
imp 11206 89
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
all 11211
imp 11212 89
imp 2761 11213
imp 11186 11214
all 11215
all 11216
imp 11134 11217
all 11218
imp 8686 11219
imp 11130 11220
imp 8280 11221
all 11222
spec 2799 127 3279
spec 11223 17 11224
spec 11129 5 11225
mp 2954 11226 3279
mp 2955 11227 3279
mp 11036 11228 3279
spec 10970 1 11229
imp 4471 201
spec 125 208 3279
spec 11231 127 11232
mp 3030 11233 10708
mp 1000 11230 11234
subst 10700 10701 10702 10900 11235
mp 10671 3279 11236
intro 11237
gen 11238
mp 10584 10603 11239
intro 11240
dne 11241
intro 11242
gen 11243
mp 10421 10581 11244
intro 11245
intro 11246
gen 11247
gen 11248
mp 2806 10351 11249
intro 11250
= 306 142
imp 11252 89
all 11253
imp 11254 89
+ 2699 7843
= 184 11256
imp 11257 89
all 11258
imp 11259 89
imp 11260 2537
all 11261
all 11262
+ 2708 2066
s 11264
* 11265 5
s 11266
= 676 11267
imp 11268 89
all 11269
imp 11270 89
* 1 11267
+ 11272 142
= 17 11273
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
imp 11271 11278
imp 11279 89
imp 11280 89
imp 11263 11281
imp 11282 89
imp 11283 89
imp 272 11284
imp 11285 89
imp 11286 89
all 11287
imp 11288 89
imp 11289 89
all 11290
imp 11291 89
imp 11260 2580
all 11293
all 11294
= 2415 11267
imp 11296 89
all 11297
imp 11298 89
+ 11272 2413
= 17 11300
imp 11301 89
all 11302
imp 11303 89
imp 11304 89
imp 11299 11305
imp 11306 89
imp 11307 89
imp 11295 11308
imp 11309 89
imp 11310 89
imp 272 11311
imp 11312 89
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
imp 2761 11319
imp 11292 11320
all 11321
all 11322
imp 11255 11323
imp 2793 11324
all 11325
+ 2358 51
= 184 11327
imp 11328 89
all 11329
imp 11330 89
imp 11331 2377
all 11332
all 11333
+ 2381 51
s 11335
* 11336 5
s 11337
= 676 11338
imp 11339 89
all 11340
imp 11341 89
* 1 11338
+ 11343 142
= 17 11344
imp 11345 89
all 11346
imp 11347 89
imp 11348 89
imp 11342 11349
imp 11350 89
imp 11351 89
imp 11334 11352
imp 11353 89
imp 11354 89
imp 272 11355
imp 11356 89
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
imp 11331 1978
all 11364
all 11365
= 2415 11338
imp 11367 89
all 11368
imp 11369 89
+ 11343 2413
= 17 11371
imp 11372 89
all 11373
imp 11374 89
imp 11375 89
imp 11370 11376
imp 11377 89
imp 11378 89
imp 11366 11379
imp 11380 89
imp 11381 89
imp 272 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
imp 2093 11390
imp 11363 11391
all 11392
all 11393
imp 611 11394
ind 2793
imp 1965 2537
all 11397
all 11398
imp 11399 2040
imp 11400 89
imp 11401 89
imp 272 11402
imp 11403 89
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
imp 2583 10514
imp 11411 89
imp 11412 89
imp 272 11413
imp 11414 89
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
all 11419
imp 11420 89
imp 2761 11421
imp 11410 11422
all 11423
all 11424
+ 70 51
s 163
= 11427 1
+ 51 6520
+ 163 51
= 1 11430
= 11430 1
+ 6520 51
+ 8933 1
= 11434 8946
spec 15 6520 3279
spec 11435 51 11436
= 11430 3415
= 379 8215
spec 66 17 3279
spec 11439 1 11440
refl 11426
law 11442
subst 11438 70 6520 11441 11443
subst 11432 11433 11429 11437 11444
subst 11431 11426 11429 11445 11443
s 6520
+ 8933 51
= 1 11448
= 11448 1
+ 6520 0
s 11451
+ 8933 0
s 11453
= 11454 208
add0 6520
law 11456
refl 11452
law 11458
subst 11455 11451 6520 11457 11459
addS 6520 0
law 11461
subst 11450 11452 11447 11460 11462
refl 11433
law 11464
subst 11449 11433 11447 11463 11465
= 11427 208
refl 524
law 11468
subst 11467 70 6520 11441 11469
subst 11428 11447 11433 11466 11470
subst 11428 11433 11429 11437 11471
subst 11428 11429 11426 11446 11472
imp 5599 2537
all 11474
all 11475
= 676 5620
imp 11477 89
all 11478
imp 11479 89
+ 5625 142
= 17 11481
imp 11482 89
all 11483
imp 11484 89
imp 11485 89
imp 11480 11486
imp 11487 89
imp 11488 89
imp 11476 11489
imp 11490 89
imp 11491 89
imp 272 11492
imp 11493 89
imp 11494 89
all 11495
imp 11496 89
imp 11497 89
all 11498
imp 11499 89
imp 5599 2580
all 11501
all 11502
= 2415 5620
imp 11504 89
all 11505
imp 11506 89
+ 5625 2413
= 17 11508
imp 11509 89
all 11510
imp 11511 89
imp 11512 89
imp 11507 11513
imp 11514 89
imp 11515 89
imp 11503 11516
imp 11517 89
imp 11518 89
imp 272 11519
imp 11520 89
imp 11521 89
all 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
imp 2594 11527
imp 11500 11528
all 11529
all 11530
s 5595
= 184 11532
imp 11533 89
all 11534
imp 11535 89
imp 11536 2537
all 11537
all 11538
s 5618
* 11540 5
s 11541
= 676 11542
imp 11543 89
all 11544
imp 11545 89
* 1 11542
+ 11547 142
= 17 11548
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
imp 11546 11553
imp 11554 89
imp 11555 89
imp 11539 11556
imp 11557 89
imp 11558 89
imp 272 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
all 11565
imp 11566 89
imp 9548 2082
imp 11568 89
imp 11569 89
imp 272 11570
imp 11571 89
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
all 11576
imp 11577 89
imp 11536 2580
all 11579
all 11580
= 2415 11542
imp 11582 89
all 11583
imp 11584 89
+ 11547 2413
= 17 11586
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
imp 11585 11591
imp 11592 89
imp 11593 89
imp 11581 11594
imp 11595 89
imp 11596 89
imp 272 11597
imp 11598 89
imp 11599 89
all 11600
imp 11601 89
imp 11602 89
all 11603
imp 11604 89
imp 11578 11605
imp 11567 11606
all 11607
all 11608
imp 11531 11609
imp 2955 11610
imp 2954 11611
imp 7202 89
* 5357 837
= 59 11614
imp 11615 89
all 11616
imp 11617 89
imp 11618 302
all 11619
imp 11620 322
imp 11620 89
imp 11622 336
imp 11623 89
imp 11621 11624
imp 11625 89
imp 291 11626
imp 8550 11627
all 11628
all 11629
imp 11630 8571
imp 11631 89
imp 11632 89
imp 272 11633
imp 11634 89
imp 11635 89
all 11636
imp 11637 89
imp 11638 89
all 11639
imp 11640 89
imp 8550 1978
all 11642
all 11643
imp 11644 8598
imp 11645 89
imp 11646 89
imp 272 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
imp 2008 11655
imp 11641 11656
all 11657
all 11658
s 8546
= 184 11660
imp 11661 89
all 11662
imp 11663 89
imp 11664 11627
all 11665
all 11666
s 8555
* 11668 5
s 11669
= 676 11670
imp 11671 89
all 11672
imp 11673 89
* 1 11670
+ 11675 142
= 17 11676
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
imp 11674 11681
imp 11682 89
imp 11683 89
imp 11667 11684
imp 11685 89
imp 11686 89
imp 272 11687
imp 11688 89
imp 11689 89
all 11690
imp 11691 89
imp 11692 89
all 11693
imp 11694 89
imp 11664 1978
all 11696
all 11697
= 2415 11670
imp 11699 89
all 11700
imp 11701 89
+ 11675 2413
= 17 11703
imp 11704 89
all 11705
imp 11706 89
imp 11707 89
imp 11702 11708
imp 11709 89
imp 11710 89
imp 11698 11711
imp 11712 89
imp 11713 89
imp 272 11714
imp 11715 89
imp 11716 89
all 11717
imp 11718 89
imp 11719 89
all 11720
imp 11721 89
imp 2093 11722
imp 11695 11723
all 11724
all 11725
imp 11659 11726
imp 11613 11727
imp 4409 11728
all 11729
spec 2515 17 3279
spec 11730 5 11731
spec 11612 1 11732
mp 2356 11733 3279
mp 2357 11734 3279
mp 2443 11735 3279
subst 11425 524 11426 11473 11736
intro 11737
mp 11395 11396 11738
s 10701
s 208
+ 163 11741
+ 161 6
s 11743
= 11744 1
+ 51 8946
+ 51 11746
+ 161 305
= 1 11748
= 11748 1
+ 8933 4726
+ 51 4728
+ 2265 11752
= 11753 1
+ 8933 257
+ 51 11755
+ 2265 4728
+ 51 11757
= 11758 257
= 11757 1
+ 51 11434
+ 2265 5
+ 51 11762
= 11763 257
+ 2265 1
+ 1 2265
= 11765 11766
spec 15 8933 3279
spec 11767 1 11768
refl 11761
law 11770
subst 11764 11434 8946 11769 11771
+ 2265 257
+ 51 11765
= 11773 11774
+ 2911 8
+ 2911 1
+ 5 11777
= 11776 11778
all 11779
spec 34 8933 3279
spec 11780 51 11781
spec 11775 1 11782
subst 11760 11761 11746 11772 11783
refl 11756
law 11785
subst 11759 11755 11746 11784 11786
spec 11775 257 11782
subst 11754 11756 11747 11787 11788
+ 8933 11741
+ 2265 305
= 11791 11765
= 305 1
+ 257 51
+ 4728 51
= 11795 1
+ 51 3415
+ 51 4498
= 11798 257
refl 11797
law 11800
subst 11799 3415 257 4497 11801
spec 4732 1 4733
spec 4731 51 11803
subst 11796 11797 4726 11802 11804
s 257
= 1 11795
+ 257 0
s 11808
+ 4728 0
s 11810
= 11811 208
add0 257
law 11813
refl 11809
law 11815
subst 11812 11808 257 11814 11816
addS 257 0
law 11818
subst 11796 11809 11806 11817 11819
refl 11794
law 11821
subst 11807 11794 11806 11820 11822
= 305 208
refl 11741
law 11825
subst 11824 208 257 4517 11826
subst 11793 11806 11794 11823 11827
subst 11793 11794 4726 11805 11828
refl 11790
law 11830
subst 11792 11741 4726 11829 11831
+ 1 305
= 11748 11833
= 1151 5483
spec 66 127 3279
spec 11835 5 11836
refl 11742
law 11838
subst 11834 163 8933 11837 11839
subst 11750 11790 11751 11832 11840
subst 11750 11751 11747 11789 11841
subst 11749 11742 11747 11842 11839
+ 11746 51
+ 5 2265
+ 51 11845
+ 11846 51
= 11847 1
+ 8946 51
+ 51 11849
+ 11845 51
+ 51 11851
= 11852 257
= 11851 1
+ 51 8933
+ 1 11855
spec 10089 8933 10091
+ 1 11448
+ 2265 51
+ 5 11859
= 11860 8
spec 11767 51 11768
refl 11858
law 11863
subst 11861 11448 11855 11862 11864
+ 11845 1
+ 5 11765
= 11866 11867
spec 22 8933 10102
spec 11868 51 11869
subst 11854 11858 11856 11865 11870
subst 11854 11856 11746 11857 11871
refl 11850
law 11873
subst 11853 11849 11746 11872 11874
+ 11846 1
+ 51 11866
= 11876 11877
spec 4732 8946 4733
spec 11878 51 11879
subst 11848 11850 11747 11875 11880
s 11746
= 1 11847
+ 11746 0
s 11884
+ 11846 0
s 11886
= 11887 208
add0 11746
law 11889
refl 11885
law 11891
subst 11888 11884 11746 11890 11892
addS 11746 0
law 11894
subst 11848 11885 11882 11893 11895
refl 11844
law 11897
subst 11883 11844 11882 11896 11898
= 11744 208
= 11743 1
+ 8933 208
+ 2265 6
= 11903 11765
refl 11902
law 11905
subst 11904 208 257 4517 11906
= 11743 10891
refl 10701
law 11909
subst 11908 163 8933 11837 11910
subst 11901 11902 11755 11907 11911
subst 11901 11755 11746 11784 11912
refl 11740
law 11914
subst 11900 10701 11746 11913 11915
subst 11745 11882 11844 11899 11916
subst 11745 11844 11747 11881 11917
subst 11745 11747 11742 11843 11918
+ 7125 183
= 59 11920
imp 11921 89
all 11922
imp 11923 89
imp 11924 301
imp 494 11925
all 11926
+ 6431 424
= 59 11928
imp 11929 89
all 11930
imp 11931 89
imp 11932 301
imp 296 11933
all 11934
+ 10901 2626
= 184 11936
imp 11937 89
all 11938
imp 11939 89
imp 11940 6130
all 11941
all 11942
+ 2358 903
s 11944
* 11945 5
s 11946
= 676 11947
imp 11948 89
all 11949
imp 11950 89
* 1 11947
+ 11952 142
= 17 11953
imp 11954 89
all 11955
imp 11956 89
imp 11957 89
imp 11951 11958
imp 11959 89
imp 11960 89
imp 11943 11961
imp 11962 89
imp 11963 89
imp 272 11964
imp 11965 89
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
all 11970
imp 11971 89
imp 11940 4171
all 11973
all 11974
= 2415 11947
imp 11976 89
all 11977
imp 11978 89
+ 11952 2413
= 17 11980
imp 11981 89
all 11982
imp 11983 89
imp 11984 89
imp 11979 11985
imp 11986 89
imp 11987 89
imp 11975 11988
imp 11989 89
imp 11990 89
imp 272 11991
imp 11992 89
imp 11993 89
all 11994
imp 11995 89
imp 11996 89
all 11997
imp 11998 89
imp 7410 11999
imp 11972 12000
all 12001
all 12002
s 11936
= 184 12004
imp 12005 89
all 12006
imp 12007 89
imp 12008 6130
all 12009
all 12010
s 11945
* 12012 5
s 12013
= 676 12014
imp 12015 89
all 12016
imp 12017 89
* 1 12014
+ 12019 142
= 17 12020
imp 12021 89
all 12022
imp 12023 89
imp 12024 89
imp 12018 12025
imp 12026 89
imp 12027 89
imp 12011 12028
imp 12029 89
imp 12030 89
imp 272 12031
imp 12032 89
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
all 12037
imp 12038 89
imp 12008 4171
all 12040
all 12041
= 2415 12014
imp 12043 89
all 12044
imp 12045 89
+ 12019 2413
= 17 12047
imp 12048 89
all 12049
imp 12050 89
imp 12051 89
imp 12046 12052
imp 12053 89
imp 12054 89
imp 12042 12055
imp 12056 89
imp 12057 89
imp 272 12058
imp 12059 89
imp 12060 89
all 12061
imp 12062 89
imp 12063 89
all 12064
imp 12065 89
imp 7410 12066
imp 12039 12067
all 12068
all 12069
imp 12003 12070
imp 11935 12071
imp 2522 6225
all 12073
all 12074
imp 12075 2556
imp 12076 89
imp 12077 89
imp 272 12078
imp 12079 89
imp 12080 89
all 12081
imp 12082 89
imp 12083 89
all 12084
imp 12085 89
imp 7885 1997
imp 12087 89
imp 12088 89
imp 272 12089
imp 12090 89
imp 12091 89
all 12092
imp 12093 89
imp 12094 89
all 12095
imp 12096 89
imp 2522 5370
all 12098
all 12099
imp 12100 2610
imp 12101 89
imp 12102 89
imp 272 12103
imp 12104 89
imp 12105 89
all 12106
imp 12107 89
imp 12108 89
all 12109
imp 12110 89
imp 12097 12111
imp 12086 12112
all 12113
all 12114
imp 2630 6225
all 12116
all 12117
imp 12118 2650
imp 12119 89
imp 12120 89
imp 272 12121
imp 12122 89
imp 12123 89
all 12124
imp 12125 89
imp 12126 89
all 12127
imp 12128 89
imp 11082 2677
imp 12130 89
imp 12131 89
imp 272 12132
imp 12133 89
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
imp 12097 12140
imp 12129 12141
all 12142
all 12143
imp 12115 12144
imp 1924 12145
all 12146
imp 2522 11153
all 12148
all 12149
imp 12150 2556
imp 12151 89
imp 12152 89
imp 272 12153
imp 12154 89
imp 12155 89
all 12156
imp 12157 89
imp 12158 89
all 12159
imp 12160 89
imp 12161 2622
all 12162
all 12163
imp 2630 11153
all 12165
all 12166
imp 12167 2650
imp 12168 89
imp 12169 89
imp 272 12170
imp 12171 89
imp 12172 89
all 12173
imp 12174 89
imp 12175 89
all 12176
imp 12177 89
imp 12178 2689
all 12179
all 12180
imp 12164 12181
imp 877 12182
all 12183
all 12184
spec 2697 127 3279
spec 12185 17 12186
spec 12147 10701 12187
spec 12072 6 12188
= 1238 11920
imp 12190 89
all 12191
imp 12192 89
+ 307 1
= 12194 183
imp 12195 89
all 12196
imp 12197 89
spec 196 6 3279
= 9746 183
imp 12200 89
all 12201
imp 12202 89
= 12194 490
imp 12204 89
all 12205
imp 12206 89
= 945 292
imp 12208 89
all 12209
imp 12210 89
= 9758 5
imp 12212 89
all 12213
imp 12214 89
= 945 5
imp 12216 89
all 12217
imp 12218 89
imp 12215 12219
imp 12211 12220
+ 911 1
= 12222 17
imp 12223 89
all 12224
imp 12225 89
= 12222 5
imp 12227 89
all 12228
imp 12229 89
imp 123 12230
imp 12226 12231
all 12232
spec 140 305 3279
spec 12233 142 12234
spec 12221 6 12235
mp 12207 12236 3279
= 6 0
imp 12238 89
= 1238 183
imp 12240 89
all 12241
imp 12242 89
= 1395 5
imp 12244 89
all 12245
imp 12246 89
imp 207 12215
imp 12247 12248
spec 1232 142 3279
spec 12249 6 12250
= 1238 7125
imp 12252 89
all 12253
imp 12254 89
= 1395 6431
imp 12256 89
all 12257
imp 12258 89
+ 6431 5
= 1395 12260
imp 12261 89
all 12262
imp 12263 89
imp 12264 12247
imp 12259 12265
= 6080 18
imp 12267 89
all 12268
imp 12269 89
imp 12270 6972
imp 8129 12271
all 12272
spec 1126 142 3279
spec 12273 161 12274
spec 12266 6 12275
= 161 161
spec 12253 17 3279
refl 161
law 12279
mp 12277 12278 12280
intro 12281
mp 12255 12276 12282
mp 12193 12283 3279
mp 12243 12251 12284
nz 5
law 12286
mp 12239 12285 12287
mp 12203 12237 12288
mp 12198 12199 12289
intro 12290
mp 4406 3279 3279
intro 12292
intro 12293
mp 4408 3279 12294
intro 12295
dne 12296
spec 4405 1 12297
mp 494 12298 3279
mp 1538 12299 3279
subst 11932 1 142 12300 3279
mp 12193 12291 12301
intro 12302
dne 12303
intro 12304
intro 12305
gen 12306
mp 11927 12189 12307
= 7 305
imp 12309 89
all 12310
imp 12311 89
= 184 307
imp 12313 89
all 12314
imp 12315 89
= 12194 5
imp 12317 89
all 12318
imp 12319 89
imp 12320 201
imp 12316 12321
spec 5552 11741 5553
spec 12322 127 12323
spec 190 1 3279
spec 189 208 12325
spec 117 1 3279
mp 117 12326 12327
mp 12312 12324 12328
mp 11255 12329 3279
mp 1000 3279 12330
mp 2792 12308 12331
subst 10700 11740 11742 11919 12332
intro 12333
intro 12334
gen 12335
mp 11326 11739 12336
intro 12337
intro 12338
intro 12339
gen 12340
gen 12341
gen 12342
mp 2800 11251 12343
intro 12344
imp 4122 6130
all 12346
all 12347
imp 12348 4141
imp 12349 89
imp 12350 89
imp 272 12351
imp 12352 89
imp 12353 89
all 12354
imp 12355 89
imp 12356 89
all 12357
imp 12358 89
imp 12359 89
all 12360
imp 797 6225
all 12362
all 12363
imp 12364 888
imp 12365 89
imp 12366 89
imp 272 12367
imp 12368 89
imp 12369 89
all 12370
imp 12371 89
imp 12372 89
all 12373
imp 12374 89
imp 12375 89
all 12376
imp 12377 89
spec 978 5708 3279
spec 12378 127 12379
+ 490 142
s 12381
+ 12382 1
= 12383 7845
imp 12384 89
all 12385
imp 12386 89
+ 7850 12381
= 17 12388
imp 12389 89
all 12390
imp 12391 89
imp 12392 89
imp 12387 12393
imp 12394 89
imp 12395 89
imp 7842 12396
imp 12397 89
imp 12398 89
imp 272 12399
imp 12400 89
imp 12401 89
all 12402
imp 12403 89
imp 12404 89
all 12405
imp 12406 89
= 8368 4127
imp 12408 89
all 12409
imp 12410 89
+ 4132 8366
= 17 12412
imp 12413 89
all 12414
imp 12415 89
imp 12416 89
imp 12411 12417
imp 12418 89
imp 12419 89
imp 7824 12420
imp 12421 89
imp 12422 89
imp 272 12423
imp 12424 89
imp 12425 89
all 12426
imp 12427 89
imp 12428 89
all 12429
imp 12430 89
s 2363
= 184 12432
imp 12433 89
all 12434
imp 12435 89
imp 12436 5370
all 12437
all 12438
s 2626
* 12440 5
s 12441
= 779 12442
imp 12443 89
all 12444
imp 12445 89
* 1 12442
+ 12447 127
= 17 12448
imp 12449 89
all 12450
imp 12451 89
imp 12452 89
imp 12446 12453
imp 12454 89
imp 12455 89
imp 12439 12456
imp 12457 89
imp 12458 89
imp 272 12459
imp 12460 89
imp 12461 89
all 12462
imp 12463 89
imp 12464 89
all 12465
imp 12466 89
= 8434 42
imp 7582 7871
all 12469
imp 12470 89
= 17 208
imp 12470 12472
imp 12471 1193
imp 12474 89
imp 12473 12475
imp 7839 6130
all 12477
all 12478
= 4094 7845
imp 12480 89
all 12481
imp 12482 89
+ 7850 490
= 17 12484
imp 12485 89
all 12486
imp 12487 89
imp 12488 89
imp 12483 12489
imp 12490 89
imp 12491 89
imp 12479 12492
imp 12493 89
imp 12494 89
imp 272 12495
imp 12496 89
imp 12497 89
all 12498
imp 12499 89
imp 12500 89
all 12501
imp 12502 89
imp 4158 6225
all 12504
all 12505
imp 12506 7226
imp 12507 89
imp 12508 89
imp 272 12509
imp 12510 89
imp 12511 89
all 12512
imp 12513 89
imp 12514 89
all 12515
imp 12516 89
imp 12436 6225
all 12518
all 12519
imp 12520 12456
imp 12521 89
imp 12522 89
imp 272 12523
imp 12524 89
imp 12525 89
all 12526
imp 12527 89
imp 12528 89
all 12529
imp 12530 89
imp 1922 301
imp 2979 12532
all 12533
imp 12534 2094
imp 12534 89
imp 12536 1068
imp 12537 89
imp 12535 12538
imp 12539 89
imp 12531 12540
imp 12517 12541
= 59 5995
imp 12543 89
all 12544
imp 12545 89
imp 12546 302
all 12547
imp 12548 322
imp 12548 89
imp 12550 336
imp 12551 89
imp 12549 12552
imp 12553 89
imp 291 12554
imp 5356 12555
all 12556
all 12557
imp 12558 5390
imp 12559 89
imp 12560 89
imp 272 12561
imp 12562 89
imp 12563 89
all 12564
imp 12565 89
imp 12566 89
all 12567
imp 12568 89
s 2523
= 184 12570
imp 12571 89
all 12572
imp 12573 89
imp 12574 12555
all 12575
all 12576
s 5374
* 12578 5
s 12579
= 779 12580
imp 12581 89
all 12582
imp 12583 89
* 1 12580
+ 12585 127
= 17 12586
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
imp 12584 12591
imp 12592 89
imp 12593 89
imp 12577 12594
imp 12595 89
imp 12596 89
imp 272 12597
imp 12598 89
imp 12599 89
all 12600
imp 12601 89
imp 12602 89
all 12603
imp 12604 89
imp 875 301
imp 2368 12606
all 12607
imp 12608 2094
imp 12608 89
imp 12610 1068
imp 12611 89
imp 12609 12612
imp 12613 89
imp 12605 12614
imp 12569 12615
all 12616
* 5994 5920
= 59 12618
imp 12619 89
all 12620
imp 12621 89
imp 12622 302
all 12623
imp 12624 322
imp 12624 89
imp 12626 336
imp 12627 89
imp 12625 12628
imp 12629 89
imp 291 12630
imp 1965 12631
all 12632
all 12633
imp 12634 2040
imp 12635 89
imp 12636 89
imp 272 12637
imp 12638 89
imp 12639 89
all 12640
imp 12641 89
imp 12642 89
all 12643
imp 12644 89
imp 2062 12631
all 12646
all 12647
imp 12648 2082
imp 12649 89
imp 12650 89
imp 272 12651
imp 12652 89
imp 12653 89
all 12654
imp 12655 89
imp 12656 89
all 12657
imp 12658 89
imp 2528 2009
all 12660
imp 12661 2094
imp 12661 89
imp 12663 1068
imp 12664 89
imp 12662 12665
imp 12666 89
imp 12659 12667
imp 12645 12668
all 12669
all 12670
spec 2104 2992 3279
spec 12671 142 12672
spec 12617 1 12673
spec 12542 17 12674
mp 12359 12675 3279
mp 12503 12676 3279
mp 12474 3279 3279
intro 12678
intro 12679
mp 12476 12677 12680
intro 12681
dne 12682
= 1395 5658
imp 12684 89
all 12685
imp 12686 89
= 6080 2970
imp 12688 89
all 12689
imp 12690 89
imp 2979 2106
all 12692
imp 12693 8098
imp 12691 12694
= 6108 17
imp 12696 89
all 12697
imp 12698 89
imp 1969 2106
all 12700
imp 2108 12701
imp 12699 12702
all 12703
spec 2114 490 3279
spec 12704 2992 12705
spec 12695 142 12706
= 6401 2992
spec 12685 292 3279
= 1 5658
refl 2992
law 12711
subst 12710 2992 6401 6415 12712
mp 12708 12709 12713
intro 12714
mp 12687 12707 12715
mp 12470 12716 3279
mp 7873 3279 12717
intro 12718
mp 12471 12683 12719
subst 1028 17 1 12720 10599
refl 13
law 12722
subst 12468 1 17 12721 12723
imp 4158 5370
all 12725
all 12726
imp 12727 4190
imp 12728 89
imp 12729 89
imp 272 12730
imp 12731 89
imp 12732 89
all 12733
imp 12734 89
imp 12735 89
all 12736
imp 12737 89
imp 875 12532
all 12739
imp 12740 89
imp 12741 12467
imp 12738 12742
imp 797 9649
all 12744
all 12745
imp 12746 888
imp 12747 89
imp 12748 89
imp 272 12749
imp 12750 89
imp 12751 89
all 12752
imp 12753 89
imp 12754 89
all 12755
imp 12756 89
imp 907 9649
all 12758
all 12759
imp 12760 927
imp 12761 89
imp 12762 89
imp 272 12763
imp 12764 89
imp 12765 89
all 12766
imp 12767 89
imp 12768 89
all 12769
imp 12770 89
imp 1973 12771
imp 12757 12772
all 12773
spec 942 490 3279
spec 12774 142 12775
spec 12743 13 12776
mp 12431 12777 3279
mp 7875 12778 3279
subst 12467 13 18 12724 12779
mp 12407 3279 12780
intro 12781
s 13
s 8434
= 12784 42
mp 12473 3279 3279
intro 12786
intro 12787
mp 12476 12677 12788
intro 12789
dne 12790
imp 9627 7875
imp 12792 89
imp 12470 12793
imp 12793 12470
imp 12795 89
imp 12794 12796
imp 8098 89
imp 12701 12798
imp 12799 89
imp 12693 12800
imp 12800 12693
imp 12802 89
imp 12801 12803
imp 12804 89
* 2363 127
= 59 12806
imp 12807 89
all 12808
imp 12809 89
imp 12810 2106
all 12811
imp 2571 2106
all 12813
imp 12814 2336
imp 12815 89
imp 12812 12816
imp 12816 12812
imp 12818 89
imp 12817 12819
imp 12820 89
all 12821
spec 2345 292 3279
spec 12822 490 12823
spec 12805 142 12824
mp 12795 3279 3279
intro 12826
intro 12827
mp 12797 12825 12828
intro 12829
dne 12830
mp 9627 3279 3279
mp 7873 12832 3279
intro 12833
mp 12793 12831 12834
mp 12470 12791 12835
subst 1028 17 208 12836 10599
= 12784 1
+ 208 5
+ 6 17
= 1 12840
= 12840 1
+ 257 5
spec 4731 5 11803
= 12840 42
refl 12839
law 12846
subst 12845 208 257 4517 12847
subst 12842 12843 10824 12844 12848
subst 12841 12839 10824 12849 12847
+ 13 51
+ 8434 51
= 12852 1
+ 1 4728
spec 10089 5 10091
+ 1 4498
+ 5 8255
= 12857 8
refl 12856
law 12859
subst 12858 4498 4728 8254 12860
+ 8434 1
= 12862 31
spec 22 5 10102
spec 12863 51 12864
subst 12853 12856 12854 12861 12865
subst 12853 12854 10824 12855 12866
= 1 12852
+ 13 0
s 12869
+ 8434 0
s 12871
= 12872 208
add0 13
law 12874
refl 12870
law 12876
subst 12873 12869 13 12875 12877
addS 13 0
law 12879
subst 12853 12870 12783 12878 12880
refl 12851
law 12882
subst 12868 12851 12783 12881 12883
subst 12838 12851 10824 12867 12884
subst 12838 10824 12839 12850 12885
subst 12785 208 17 12837 12886
= 945 12442
imp 12888 89
all 12889
imp 12890 89
+ 12447 424
= 17 12892
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
imp 12891 12897
imp 12898 89
imp 12899 89
imp 12439 12900
imp 12901 89
imp 12902 89
imp 272 12903
imp 12904 89
imp 12905 89
all 12906
imp 12907 89
imp 12908 89
all 12909
imp 12910 89
imp 12740 12911
imp 12738 12912
imp 12760 958
imp 12914 89
imp 12915 89
imp 272 12916
imp 12917 89
imp 12918 89
all 12919
imp 12920 89
imp 12921 89
all 12922
imp 12923 89
imp 1971 12924
imp 12757 12925
all 12926
spec 973 490 3279
spec 12927 142 12928
spec 12913 13 12929
mp 12431 12930 3279
mp 7873 12931 3279
subst 12467 12783 18 12887 12932
mp 12407 3279 12933
intro 12934
mp 7875 12782 12935
intro 12936
dne 12937
intro 12938
imp 9600 4141
imp 12940 89
imp 12941 89
imp 272 12942
imp 12943 89
imp 12944 89
all 12945
imp 12946 89
imp 12947 89
all 12948
imp 12949 89
= 2415 4176
imp 12951 89
all 12952
imp 12953 89
+ 4181 2413
= 17 12955
imp 12956 89
all 12957
imp 12958 89
imp 12959 89
imp 12954 12960
imp 12961 89
imp 12962 89
imp 12727 12963
imp 12964 89
imp 12965 89
imp 272 12966
imp 12967 89
imp 12968 89
all 12969
imp 12970 89
imp 12971 89
all 12972
imp 12973 89
imp 12950 12974
imp 12517 12975
imp 4158 9649
all 12977
all 12978
imp 12979 4190
imp 12980 89
imp 12981 89
imp 272 12982
imp 12983 89
imp 12984 89
all 12985
imp 12986 89
imp 12987 89
all 12988
imp 12989 89
imp 5356 9649
all 12991
all 12992
= 2415 5376
imp 12994 89
all 12995
imp 12996 89
+ 5381 2413
= 17 12998
imp 12999 89
all 13000
imp 13001 89
imp 13002 89
imp 12997 13003
imp 13004 89
imp 13005 89
imp 12993 13006
imp 13007 89
imp 13008 89
imp 272 13009
imp 13010 89
imp 13011 89
all 13012
imp 13013 89
imp 13014 89
all 13015
imp 13016 89
imp 12990 13017
imp 12569 13018
all 13019
spec 13020 1 3279
spec 12976 5 13021
mp 12359 13022 3279
mp 9573 13023 3279
mp 12431 12939 13024
mp 12407 3279 13025
intro 13026
gen 13027
mp 12361 12380 13028
intro 13029
dne 13030
intro 13031
intro 13032
gen 13033
gen 13034
intro 13035
intro 13036
gen 13037
gen 13038
gen 13039
gen 13040
mp 2698 12345 13041
intro 13042
= 779 10980
imp 13044 89
all 13045
imp 13046 89
+ 10985 127
= 17 13048
imp 13049 89
all 13050
imp 13051 89
imp 13052 89
imp 13047 13053
imp 13054 89
imp 13055 89
imp 10977 13056
imp 13057 89
imp 13058 89
imp 272 13059
imp 13060 89
imp 13061 89
all 13062
imp 13063 89
imp 13064 89
all 13065
imp 13066 89
imp 13067 89
all 13068
imp 6952 89
all 13070
imp 13071 89
spec 978 1177 3279
spec 13072 161 13073
s 2699
= 184 13075
imp 13076 89
all 13077
imp 13078 89
imp 13079 2580
all 13080
all 13081
s 10978
* 13083 5
s 13084
= 12383 13085
imp 13086 89
all 13087
imp 13088 89
* 1 13085
+ 13090 12381
= 17 13091
imp 13092 89
all 13093
imp 13094 89
imp 13095 89
imp 13089 13096
imp 13097 89
imp 13098 89
imp 13082 13099
imp 13100 89
imp 13101 89
imp 272 13102
imp 13103 89
imp 13104 89
all 13105
imp 13106 89
imp 13107 89
all 13108
imp 13109 89
imp 7824 4141
imp 13111 89
imp 13112 89
imp 272 13113
imp 13114 89
imp 13115 89
all 13116
imp 13117 89
imp 13118 89
all 13119
imp 13120 89
imp 13121 89
all 13122
imp 9956 89
all 13124
imp 13125 89
spec 978 142 3279
spec 13126 127 13127
s 10901
= 184 13129
imp 13130 89
all 13131
imp 13132 89
imp 13133 4171
all 13134
all 13135
+ 292 490
s 13137
+ 13138 1
s 2444
* 13140 5
s 13141
= 13139 13142
imp 13143 89
all 13144
imp 13145 89
* 1 13142
+ 13147 13137
= 17 13148
imp 13149 89
all 13150
imp 13151 89
imp 13152 89
imp 13146 13153
imp 13154 89
imp 13155 89
imp 13136 13156
imp 13157 89
imp 13158 89
imp 272 13159
imp 13160 89
imp 13161 89
all 13162
imp 13163 89
imp 13164 89
all 13165
imp 13166 89
= 184 10901
imp 13168 89
all 13169
imp 13170 89
imp 13171 4171
all 13172
all 13173
* 2444 5
s 13175
= 2415 13176
imp 13177 89
all 13178
imp 13179 89
* 1 13176
+ 13181 2413
= 17 13182
imp 13183 89
all 13184
imp 13185 89
imp 13186 89
imp 13180 13187
imp 13188 89
imp 13189 89
imp 13174 13190
imp 13191 89
imp 13192 89
imp 272 13193
imp 13194 89
imp 13195 89
all 13196
imp 13197 89
imp 13198 89
all 13199
imp 13200 89
* 5357 2363
s 13202
= 184 13203
imp 13204 89
all 13205
imp 13206 89
imp 13207 5370
all 13208
all 13209
s 13075
* 13211 5
s 13212
= 779 13213
imp 13214 89
all 13215
imp 13216 89
* 1 13213
+ 13218 127
= 17 13219
imp 13220 89
all 13221
imp 13222 89
imp 13223 89
imp 13217 13224
imp 13225 89
imp 13226 89
imp 13210 13227
imp 13228 89
imp 13229 89
imp 272 13230
imp 13231 89
imp 13232 89
all 13233
imp 13234 89
imp 13235 89
all 13236
imp 13237 89
= 18 8231
= 59 2708
imp 13240 89
all 13241
imp 13242 89
imp 13243 301
imp 7582 13244
all 13245
imp 13246 89
= 127 6
imp 13246 13248
imp 13247 1192
imp 13250 89
imp 13249 13251
imp 13133 6130
all 13253
all 13254
= 5276 13142
imp 13256 89
all 13257
imp 13258 89
+ 13147 292
= 17 13260
imp 13261 89
all 13262
imp 13263 89
imp 13264 89
imp 13259 13265
imp 13266 89
imp 13267 89
imp 13255 13268
imp 13269 89
imp 13270 89
imp 272 13271
imp 13272 89
imp 13273 89
all 13274
imp 13275 89
imp 13276 89
all 13277
imp 13278 89
imp 13171 6130
all 13280
all 13281
= 676 13176
imp 13283 89
all 13284
imp 13285 89
+ 13181 142
= 17 13287
imp 13288 89
all 13289
imp 13290 89
imp 13291 89
imp 13286 13292
imp 13293 89
imp 13294 89
imp 13282 13295
imp 13296 89
imp 13297 89
imp 272 13298
imp 13299 89
imp 13300 89
all 13301
imp 13302 89
imp 13303 89
all 13304
imp 13305 89
= 184 13202
imp 13307 89
all 13308
imp 13309 89
imp 13310 6225
all 13311
all 13312
* 13075 5
s 13314
= 4094 13315
imp 13316 89
all 13317
imp 13318 89
* 1 13315
+ 13320 490
= 17 13321
imp 13322 89
all 13323
imp 13324 89
imp 13325 89
imp 13319 13326
imp 13327 89
imp 13328 89
imp 13313 13329
imp 13330 89
imp 13331 89
imp 272 13332
imp 13333 89
imp 13334 89
all 13335
imp 13336 89
imp 13337 89
all 13338
imp 13339 89
imp 13207 6225
all 13341
all 13342
imp 13343 13227
imp 13344 89
imp 13345 89
imp 272 13346
imp 13347 89
imp 13348 89
all 13349
imp 13350 89
imp 13351 89
all 13352
imp 13353 89
= 59 2358
imp 13355 89
all 13356
imp 13357 89
imp 13358 301
imp 2979 13359
all 13360
imp 13361 8218
imp 13361 89
imp 13363 1047
imp 13364 89
imp 13362 13365
imp 13366 89
imp 13354 13367
imp 13340 13368
* 5837 2523
= 184 13370
imp 13371 89
all 13372
imp 13373 89
imp 13374 12555
all 13375
all 13376
* 13129 5
s 13378
= 676 13379
imp 13380 89
all 13381
imp 13382 89
* 1 13379
+ 13384 142
= 17 13385
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
imp 13383 13390
imp 13391 89
imp 13392 89
imp 13377 13393
imp 13394 89
imp 13395 89
imp 272 13396
imp 13397 89
imp 13398 89
all 13399
imp 13400 89
imp 13401 89
all 13402
imp 13403 89
s 13370
= 184 13405
imp 13406 89
all 13407
imp 13408 89
imp 13409 12555
all 13410
all 13411
s 13129
* 13413 5
s 13414
= 779 13415
imp 13416 89
all 13417
imp 13418 89
* 1 13415
+ 13420 127
= 17 13421
imp 13422 89
all 13423
imp 13424 89
imp 13425 89
imp 13419 13426
imp 13427 89
imp 13428 89
imp 13412 13429
imp 13430 89
imp 13431 89
imp 272 13432
imp 13433 89
imp 13434 89
all 13435
imp 13436 89
imp 13437 89
all 13438
imp 13439 89
imp 4419 301
imp 2368 13441
all 13442
imp 13443 2094
imp 13443 89
imp 13445 1068
imp 13446 89
imp 13444 13447
imp 13448 89
imp 13440 13449
imp 13404 13450
all 13451
spec 12671 6431 12672
spec 13452 5 13453
spec 13369 127 13454
mp 13306 13455 3279
mp 13279 13456 3279
mp 13250 3279 3279
intro 13458
intro 13459
mp 13252 13457 13460
intro 13461
dne 13462
= 6080 2381
imp 13464 89
all 13465
imp 13466 89
= 292 51
= 51 292
spec 3933 292 3934
mp 6089 3279 3279
intro 13471
intro 13472
mp 6095 3279 13473
intro 13474
dne 13475
mp 6089 13470 13476
subst 6090 292 51 3279 6370
mp 13469 13477 13478
intro 13479
= 6080 636
imp 13481 89
all 13482
imp 13483 89
imp 875 13244
= 6080 5658
imp 13486 89
all 13487
imp 13488 89
= 6108 2970
imp 13490 89
all 13491
imp 13492 89
imp 12693 12701
imp 13493 13494
= 6203 17
imp 13496 89
all 13497
imp 13498 89
imp 2108 12814
imp 13499 13500
all 13501
spec 2114 292 3279
spec 13502 2992 13503
spec 13495 6431 13504
= 2992 2992
spec 13487 490 3279
mp 13506 13507 12712
intro 13508
mp 13489 13505 13509
mp 13246 13510 3279
spec 13485 292 13511
spec 92 292 3279
mp 13484 13512 13513
mp 13467 13514 3279
mp 13468 13480 13515
intro 13516
= 6431 6431
spec 13465 142 3279
refl 6431
law 13520
mp 13518 13519 13521
intro 13522
mp 13467 13517 13523
intro 13524
mp 13247 13463 13525
subst 2948 127 5 13526 10707
= 18 25
imp 7873 12472
imp 7875 1193
imp 13530 89
imp 13529 13531
imp 7842 12492
imp 13533 89
imp 13534 89
imp 272 13535
imp 13536 89
imp 13537 89
all 13538
imp 13539 89
imp 13540 89
all 13541
imp 13542 89
imp 12727 7226
imp 13544 89
imp 13545 89
imp 272 13546
imp 13547 89
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
all 13552
imp 13553 89
imp 12740 2094
imp 12741 1068
imp 13556 89
imp 13555 13557
imp 13558 89
imp 12467 13559
imp 13554 13560
imp 12993 5390
imp 13562 89
imp 13563 89
imp 272 13564
imp 13565 89
imp 13566 89
all 13567
imp 13568 89
imp 13569 89
all 13570
imp 13571 89
imp 12574 9649
all 13573
all 13574
imp 13575 12594
imp 13576 89
imp 13577 89
imp 272 13578
imp 13579 89
imp 13580 89
all 13581
imp 13582 89
imp 13583 89
all 13584
imp 13585 89
imp 1969 12606
all 13587
imp 13588 2094
imp 13588 89
imp 13590 1068
imp 13591 89
imp 13589 13592
imp 13593 89
imp 13586 13594
imp 13572 13595
all 13596
= 59 5920
imp 13598 89
all 13599
imp 13600 89
imp 13601 302
all 13602
imp 13603 322
imp 13603 89
imp 13605 336
imp 13606 89
imp 13604 13607
imp 13608 89
imp 291 13609
imp 1965 13610
all 13611
all 13612
imp 13613 2040
imp 13614 89
imp 13615 89
imp 272 13616
imp 13617 89
imp 13618 89
all 13619
imp 13620 89
imp 13621 89
all 13622
imp 13623 89
imp 2062 13610
all 13625
all 13626
imp 13627 2082
imp 13628 89
imp 13629 89
imp 272 13630
imp 13631 89
imp 13632 89
all 13633
imp 13634 89
imp 13635 89
all 13636
imp 13637 89
imp 2571 2009
all 13639
imp 13640 2094
imp 13640 89
imp 13642 1068
imp 13643 89
imp 13641 13644
imp 13645 89
imp 13638 13646
imp 13624 13647
all 13648
all 13649
spec 2104 490 3279
spec 13650 142 13651
spec 13597 1 13652
spec 13561 17 13653
mp 13121 13654 3279
mp 13543 13655 3279
mp 13530 3279 3279
intro 13657
intro 13658
mp 13532 13656 13659
intro 13660
dne 13661
mp 7875 13662 3279
subst 1028 17 1 13663 10599
subst 13528 1 17 13664 10573
subst 13239 5 127 13527 13665
imp 1922 13244
all 13667
imp 13668 89
imp 13310 5370
all 13670
all 13671
= 779 13315
imp 13673 89
all 13674
imp 13675 89
+ 13320 127
= 17 13677
imp 13678 89
all 13679
imp 13680 89
imp 13681 89
imp 13676 13682
imp 13683 89
imp 13684 89
imp 13672 13685
imp 13686 89
imp 13687 89
imp 272 13688
imp 13689 89
imp 13690 89
all 13691
imp 13692 89
imp 13693 89
all 13694
imp 13695 89
imp 875 13359
all 13697
imp 13698 89
imp 13699 13238
imp 13696 13700
spec 12774 6431 12775
spec 13701 8 13702
mp 13201 13703 3279
imp 296 12532
all 13705
imp 409 12532
all 13707
imp 8000 13708
spec 2119 142 3279
spec 13709 490 13710
imp 13243 12532
all 13712
= 1238 2381
imp 13714 89
all 13715
imp 13716 89
= 1395 2708
imp 13718 89
all 13719
imp 13720 89
imp 13358 2106
all 13722
imp 13723 8000
imp 13721 13724
spec 8132 6431 8133
spec 13725 490 13726
= 6419 6431
spec 13715 292 3279
= 1 2381
subst 13730 6431 6419 6436 13521
mp 13728 13729 13731
intro 13732
mp 13717 13727 13733
imp 409 12606
all 13735
imp 8098 13736
spec 2119 490 3279
spec 13737 6431 13738
mp 13668 13739 3279
mp 13713 13734 13740
mp 13706 13711 13741
mp 7873 3279 13742
intro 13743
mp 13669 13704 13744
subst 13238 8 1269 13666 13745
mp 13167 3279 13746
intro 13747
s 18
= 13749 8231
= 13749 25
mp 13529 3279 3279
intro 13752
intro 13753
mp 13532 13656 13754
intro 13755
dne 13756
mp 7873 13757 3279
subst 1028 17 208 13758 10599
= 13749 1
+ 5 208
+ 17 6
= 1 13762
= 13762 1
= 13762 25
refl 13761
law 13766
subst 13765 208 257 4517 13767
subst 13764 10088 10824 10869 13768
subst 13763 13761 10824 13769 13767
= 13749 208
refl 9
law 13772
subst 13771 8 13 10861 13773
subst 13760 12783 12851 12884 13774
subst 13760 12851 10824 12867 13775
subst 13760 10824 13761 13770 13776
subst 13751 208 17 13759 13777
subst 13750 5 127 13527 13778
= 945 13213
imp 13780 89
all 13781
imp 13782 89
+ 13218 424
= 17 13784
imp 13785 89
all 13786
imp 13787 89
imp 13788 89
imp 13783 13789
imp 13790 89
imp 13791 89
imp 13210 13792
imp 13793 89
imp 13794 89
imp 272 13795
imp 13796 89
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
all 13801
imp 13802 89
imp 13698 13803
imp 13696 13804
spec 12927 6431 12928
spec 13805 8 13806
mp 13201 13807 3279
imp 409 13359
all 13809
imp 13723 13810
spec 2119 6431 3279
spec 13811 490 13812
imp 13706 89
imp 12740 13814
imp 13815 89
imp 13713 13816
imp 13816 13713
imp 13818 89
imp 13817 13819
imp 8000 89
imp 12701 13821
imp 13822 89
imp 13723 13823
imp 13823 13723
imp 13825 89
imp 13824 13826
imp 13827 89
spec 12822 142 12823
spec 13828 490 13829
mp 13818 3279 3279
intro 13831
intro 13832
mp 13820 13830 13833
intro 13834
dne 13835
= 6108 636
imp 13837 89
all 13838
imp 13839 89
mp 6104 3279 3279
intro 13841
intro 13842
mp 6106 3279 13843
intro 13844
dne 13845
spec 6103 1 13846
mp 875 13847 3279
mp 1538 13848 3279
subst 875 1 636 13849 3279
mp 13840 3279 13850
intro 13851
dne 13852
intro 13853
intro 13854
gen 13855
mp 12740 3279 13856
spec 13737 142 13738
mp 7873 13858 3279
mp 13706 13857 13859
intro 13860
mp 13816 13836 13861
mp 13713 13813 13862
mp 13668 13808 13863
subst 13238 9 1269 13779 13864
mp 13167 3279 13865
intro 13866
mp 7875 13748 13867
intro 13868
dne 13869
intro 13870
= 2864 13315
imp 13872 89
all 13873
imp 13874 89
+ 13320 2862
= 17 13876
imp 13877 89
all 13878
imp 13879 89
imp 13880 89
imp 13875 13881
imp 13882 89
imp 13883 89
imp 13672 13884
imp 13885 89
imp 13886 89
imp 272 13887
imp 13888 89
imp 13889 89
all 13890
imp 13891 89
imp 13892 89
all 13893
imp 13894 89
imp 12738 13895
imp 13340 13896
= 779 5376
imp 13898 89
all 13899
imp 13900 89
+ 5381 127
= 17 13902
imp 13903 89
all 13904
imp 13905 89
imp 13906 89
imp 13901 13907
imp 13908 89
imp 13909 89
imp 12993 13910
imp 13911 89
imp 13912 89
imp 272 13913
imp 13914 89
imp 13915 89
all 13916
imp 13917 89
imp 13918 89
all 13919
imp 13920 89
imp 13374 9649
all 13922
all 13923
= 2415 13379
imp 13925 89
all 13926
imp 13927 89
+ 13384 2413
= 17 13929
imp 13930 89
all 13931
imp 13932 89
imp 13933 89
imp 13928 13934
imp 13935 89
imp 13936 89
imp 13924 13937
imp 13938 89
imp 13939 89
imp 272 13940
imp 13941 89
imp 13942 89
all 13943
imp 13944 89
imp 13945 89
all 13946
imp 13947 89
imp 13921 13948
imp 13404 13949
all 13950
spec 13951 5 3279
spec 13897 1 13952
mp 13306 13953 3279
mp 13121 13954 3279
mp 13201 13871 13955
mp 13167 3279 13956
intro 13957
gen 13958
mp 13123 13128 13959
intro 13960
dne 13961
mp 13110 3279 13962
intro 13963
gen 13964
mp 13069 13074 13965
intro 13966
dne 13967
intro 13968
intro 13969
gen 13970
gen 13971
intro 13972
intro 13973
intro 13974
gen 13975
gen 13976
gen 13977
mp 2516 13043 13978
intro 13979
= 379 474
imp 13981 89
all 13982
imp 13983 89
= 1151 1177
imp 13985 89
all 13986
imp 13987 89
= 59 5708
imp 13989 89
all 13990
imp 13991 89
imp 13992 2106
all 13993
imp 494 2106
all 13995
imp 13994 13996
imp 13988 13997
imp 2108 7996
imp 7202 13999
all 14000
spec 2114 17 3279
spec 14001 69 14002
spec 13998 1 14003
= 69 69
spec 13982 5 3279
refl 69
law 14007
mp 14005 14006 14008
intro 14009
mp 13984 14004 14010
mp 2335 14011 3279
mp 2110 3279 14012
= 70 474
imp 14014 89
all 14015
imp 14016 89
= 379 1177
imp 14018 89
all 14019
imp 14020 89
imp 13994 2110
imp 14021 14022
imp 2108 13996
imp 6527 14024
all 14025
spec 2114 5 3279
spec 14026 69 14027
spec 14023 1 14028
= 5912 69
spec 14015 17 3279
= 1 474
spec 11439 5 11440
subst 14032 69 5912 14033 14008
mp 14030 14031 14034
intro 14035
mp 14017 14029 14036
mp 2335 14037 3279
mp 2108 14013 14038
intro 14039
intro 14040
mp 2339 3279 14041
imp 2333 300
imp 300 2333
imp 14044 89
imp 14043 14045
imp 409 7811
all 14047
imp 409 7871
all 14049
imp 13992 615
imp 615 13992
imp 14052 89
imp 14051 14053
imp 14054 89
imp 14050 14055
* 292 17
= 59 14057
imp 14058 89
all 14059
imp 14060 89
imp 14061 409
imp 409 14061
imp 14063 89
imp 14062 14064
imp 14065 89
imp 13708 14066
all 14067
spec 2328 127 3279
spec 14068 17 14069
spec 14056 1 14070
imp 300 7811
all 14072
imp 2110 2108
imp 1452 14074
spec 2114 1 3279
spec 2113 5 14076
spec 14075 127 14077
mp 409 14078 3279
imp 7996 14050
spec 2119 127 3279
spec 14080 5 14081
mp 2518 14082 3279
mp 14073 14079 14083
mp 14048 14071 14084
mp 14043 3279 3279
intro 14086
intro 14087
mp 14046 14085 14088
intro 14089
dne 14090
mp 2333 14091 3279
mp 300 10273 14092
mp 409 14093 3279
intro 14094
intro 14095
gen 14096
intro 14097
mp 2108 3279 3279
intro 14099
intro 14100
mp 2337 3279 14101
intro 14102
dne 14103
mp 2108 14098 14104
intro 14105
mp 2110 3279 3279
intro 14107
intro 14108
mp 2337 3279 14109
intro 14110
dne 14111
mp 2110 14106 14112
intro 14113
mp 2338 14114 3279
intro 14115
mp 2340 14042 14116
intro 14117
gen 14118
gen 14119
gen 14120
mp 2346 13980 14121
intro 14122
imp 2274 409
imp 409 2274
imp 14125 89
imp 14124 14126
= 59 2908
imp 14128 89
all 14129
imp 14130 89
imp 14131 300
imp 300 14131
imp 14133 89
imp 14132 14134
imp 14135 89
imp 14048 14136
= 59 161
imp 14138 89
all 14139
imp 14140 89
imp 14141 615
imp 615 14141
imp 14143 89
imp 14142 14144
imp 14145 89
imp 2117 14146
all 14147
spec 2317 5 3279
spec 14148 17 14149
spec 14137 1 14150
mp 2320 14151 3279
mp 14124 3279 3279
intro 14153
intro 14154
mp 14127 14152 14155
intro 14156
dne 14157
subst 1145 69 5912 14033 3279
mp 2274 14158 14159
intro 14160
mp 2321 3279 14161
= 70 163
imp 14163 89
all 14164
imp 14165 89
imp 1452 14166
spec 390 1 3279
spec 389 5 14168
spec 14167 17 14169
mp 409 14170 3279
subst 1145 5912 69 14034 14171
intro 14172
mp 2322 14162 14173
intro 14174
intro 14175
gen 14176
gen 14177
gen 14178
mp 2329 14123 14179
intro 14180
* 17 51
spec 53 17 3279
= 59 163
imp 14184 89
all 14185
imp 14186 89
imp 300 2293
imp 409 14188
all 14189
imp 14190 89
imp 2289 14191
imp 14192 89
imp 14193 89
imp 97 14194
imp 14195 89
= 55 127
imp 14197 89
all 14198
imp 14199 89
imp 615 2293
imp 300 14201
all 14202
imp 14203 89
imp 14200 14204
imp 14205 89
imp 14206 89
imp 2289 14207
imp 14208 89
* 142 51
= 59 14210
imp 14211 89
all 14212
imp 14213 89
imp 2333 14214
imp 14141 14215
imp 14209 14216
= 55 142
imp 14218 89
all 14219
imp 14220 89
imp 494 2293
imp 615 14222
all 14223
imp 14224 89
imp 14221 14225
imp 14226 89
imp 14227 89
imp 14200 14228
imp 14229 89
= 59 14182
imp 14231 89
all 14232
imp 14233 89
imp 2269 14234
imp 2274 14235
imp 14230 14236
all 14237
imp 296 615
imp 494 14239
all 14240
imp 14241 89
imp 2246 14242
imp 14243 89
imp 14244 89
imp 2250 14245
imp 14246 89
imp 2264 2274
imp 2269 14248
imp 14247 14249
all 14250
all 14251
spec 2281 1 3279
spec 2280 5 14253
spec 14252 51 14254
spec 14238 17 14255
spec 14217 1 14256
spec 2304 1 3279
spec 2303 5 14258
mp 2117 14259 3279
mp 14196 14257 14260
= 6520 70
spec 14185 17 3279
= 1 163
refl 70
law 14265
subst 14264 70 6520 11441 14266
mp 14262 14263 14267
intro 14268
mp 14187 14261 14269
mp 2309 14270 3279
subst 1145 14182 17 14183 14271
intro 14272
mp 2310 3279 14273
= 70 1149
imp 14275 89
all 14276
imp 14277 89
imp 4208 14278
spec 389 17 14168
spec 14279 5 14280
mp 300 14281 3279
intro 14282
mp 2311 14274 14283
intro 14284
intro 14285
gen 14286
gen 14287
gen 14288
mp 2318 14181 14289
intro 14290
spec 97 5 3279
mp 2289 3279 14292
mp 97 3279 5139
spec 2284 1 3279
spec 2283 51 14295
mp 409 10274 3279
mp 301 14296 14297
intro 14298
intro 14299
gen 14300
mp 2296 14294 14301
intro 14302
mp 2299 14293 14303
intro 14304
intro 14305
gen 14306
gen 14307
mp 2305 14291 14308
intro 14309
subst 1122 5 1 3279 4087
intro 14311
gen 14312
gen 14313
mp 2285 14310 14314
intro 14315
= 59 8708
imp 14317 89
all 14318
imp 14319 89
= 59 2911
imp 14321 89
all 14322
imp 14323 89
* 142 636
= 59 14325
imp 14326 89
all 14327
imp 14328 89
= 59 6419
imp 14330 89
all 14331
imp 14332 89
imp 14333 409
imp 14329 14334
all 14335
imp 14336 89
imp 14324 14337
imp 14338 89
imp 14339 89
imp 14320 14340
imp 14341 89
imp 14342 89
all 14343
= 59 8700
imp 14345 89
all 14346
imp 14347 89
imp 14348 2131
all 14349
imp 14350 89
imp 409 14351
imp 14352 89
imp 14353 89
imp 14329 14354
imp 14355 89
imp 14356 89
all 14357
imp 14358 89
* 5 142
spec 2226 14360 3279
spec 14359 8933 14361
= 70 2908
imp 14363 89
all 14364
imp 14365 89
= 379 2911
imp 14367 89
all 14368
imp 14369 89
= 379 8708
imp 14371 89
all 14372
imp 14373 89
mp 14339 3279 3279
intro 14375
intro 14376
mp 14341 3279 14377
intro 14378
dne 14379
mp 14336 3279 3279
intro 14381
intro 14382
mp 14338 14380 14383
intro 14384
dne 14385
spec 14335 17 14386
= 2260 2260
spec 14372 490 3279
refl 2260
law 14390
mp 14388 14389 14391
intro 14392
mp 14374 14387 14393
= 2265 2265
spec 14368 142 3279
refl 2265
law 14397
mp 14395 14396 14398
intro 14399
mp 14370 14394 14400
= 379 5856
imp 14402 89
all 14403
imp 14404 89
= 70 5856
imp 14406 89
all 14407
imp 14408 89
imp 1122 1847
imp 2156 14410
imp 1145 5757
imp 7202 14412
all 14413
spec 1585 17 3279
spec 14414 5 14415
spec 14411 2908 14416
= 379 6419
imp 14418 89
all 14419
imp 14420 89
= 379 14325
imp 14422 89
all 14423
imp 14424 89
= 59 2900
imp 14426 89
all 14427
imp 14428 89
imp 14429 300
imp 14348 14430
= 70 6419
imp 14432 89
all 14433
imp 14434 89
all 14431
imp 14436 89
imp 14435 14437
= 70 14325
imp 14439 89
all 14440
imp 14441 89
imp 14438 89
imp 14443 89
imp 14442 14444
mp 14443 3279 3279
intro 14446
intro 14447
mp 14445 3279 14448
intro 14449
dne 14450
mp 14436 3279 3279
intro 14452
intro 14453
mp 14438 14451 14454
intro 14455
dne 14456
spec 14431 17 14457
mp 14425 14458 3279
mp 14421 14459 3279
mp 383 14417 14460
= 59 6401
imp 14462 89
all 14463
imp 14464 89
* 10307 1
= 14466 1235
imp 14467 89
all 14468
imp 14469 89
imp 1145 14470
* 14057 1
= 14472 1393
imp 14473 89
all 14474
imp 14475 89
imp 1145 14476
all 14477
spec 2235 127 3279
spec 14478 1 14479
spec 14471 142 14480
imp 1922 296
imp 875 14482
= 1238 292
imp 14484 89
all 14485
imp 14486 89
all 14483
imp 14488 89
imp 14487 14489
= 1238 636
imp 14491 89
all 14492
imp 14493 89
imp 14490 89
imp 14495 89
imp 14494 14496
mp 14495 3279 3279
intro 14498
intro 14499
mp 14497 3279 14500
intro 14501
dne 14502
mp 14488 3279 3279
intro 14504
intro 14505
mp 14490 14503 14506
intro 14507
dne 14508
spec 14483 1 14509
* 1149 1
= 14511 14325
imp 14512 89
all 14513
imp 14514 89
imp 2186 89
imp 1361 89
imp 14470 1145
imp 14517 14518
imp 14476 1145
imp 5718 14520
all 14521
spec 2241 127 3279
spec 14522 1 14523
spec 14519 292 14524
mp 14516 14525 3279
= 1 1149
refl 379
law 14528
subst 14527 379 5 3279 14529
mp 14442 3279 3279
intro 14531
intro 14532
mp 14445 3279 14533
intro 14534
dne 14535
subst 14348 5 379 14530 14536
mp 14515 14526 14537
mp 1922 14510 14538
= 14511 6419
imp 14540 89
all 14541
imp 14542 89
spec 14519 490 14524
mp 14516 14544 3279
mp 14435 3279 3279
intro 14546
intro 14547
mp 14438 14451 14548
intro 14549
dne 14550
subst 14429 5 379 14530 14551
mp 14543 14545 14552
mp 296 14539 14553
mp 494 14481 14554
subst 14465 379 5 3279 14555
mp 14409 14461 14556
mp 14405 3279 14557
intro 14558
gen 14559
mp 1121 14401 14560
intro 14561
dne 14562
mp 14366 3279 14563
intro 14564
gen 14565
mp 14344 14362 14566
intro 14567
dne 14568
mp 2274 3279 14569
intro 14570
= 1 2270
= 8215 0
subst 14573 0 5 5165 7440
refl 5912
law 14575
subst 14572 5912 0 14574 14576
spec 102 1 3279
subst 1145 0 5912 14577 14578
mp 2274 3279 14579
intro 14580
mp 1565 14571 14581
intro 14582
dne 14583
intro 14584
intro 14585
intro 14586
gen 14587
gen 14588
gen 14589
gen 14590
gen 14591
mp 2282 14316 14592
intro 14593
spec 381 1 3279
= 142 208
imp 14596 89
all 14597
spec 213 127 3279
mp 14516 14599 3279
= 163 17
* 163 208
= 14602 235
* 161 208
* 127 208
= 14604 14605
= 161 127
imp 14606 14607
* 7125 208
= 14609 236
= 7125 5
imp 14610 14611
all 14612
spec 244 163 3279
spec 14613 17 14614
spec 14608 1 14615
* 161 1
= 14617 379
* 161 490
= 14619 1
* 1177 5
* 5708 17
= 14622 1
spec 5486 17 5487
subst 14623 161 2265 14624 3279
* 5 2908
= 1 14622
* 2908 5
* 5856 17
= 14629 1
* 127 14360
* 142 2260
= 14632 1
* 8933 142
* 2265 1
* 17 1151
= 14635 14636
* 163 1
* 127 59
= 14638 14639
all 14640
spec 86 5 3279
spec 14641 127 14642
spec 14637 142 14643
* 163 142
= 14619 5485
refl 14645
law 14647
subst 14646 163 8933 11837 14648
= 1 14619
* 142 70
= 14617 14651
spec 7121 5 7122
spec 14652 142 14653
subst 14650 14645 14631 14654 14648
subst 14633 14645 14634 14649 14655
subst 14633 14634 14626 14644 14656
* 127 1149
* 142 10307
= 14659 1151
spec 5486 5 5487
refl 14658
law 14662
subst 14660 1149 14360 14661 14663
spec 7156 5 7157
subst 14630 14658 14631 14664 14665
subst 14630 14631 14626 14657 14666
= 14622 6520
refl 14621
law 14669
subst 14668 1177 2908 7143 14670
subst 14623 14628 14626 14667 14671
subst 14627 14621 14626 14672 14670
subst 14620 14634 14626 14644 14649
subst 14620 14626 14621 14673 14674
subst 14620 14621 2265 14625 14675
subst 14618 142 208 3279 14676
mp 14603 14616 14677
mp 14601 3279 14678
intro 14679
gen 14680
mp 14598 14600 14681
intro 14682
dne 14683
mp 1142 14595 14684
intro 14685
mp 383 3279 14686
intro 14687
gen 14688
mp 2231 3279 14689
intro 14690
dne 14691
intro 14692
intro 14693
gen 14694
gen 14695
gen 14696
mp 2242 14594 14697
intro 14698
* 1177 1
= 14700 161
imp 14701 89
all 14702
imp 14703 89
spec 14702 1 3279
= 14621 1
* 127 70
* 142 163
= 14708 1151
refl 14707
law 14710
subst 14709 70 5 3279 14711
* 1 2270
= 1 14708
= 14708 1
* 127 6520
* 142 8933
= 14717 1
* 1 474
* 5 1177
= 14720 59
spec 11835 17 11836
refl 14719
law 14723
subst 14721 474 2270 14722 14724
* 8215 17
* 14360 1
* 5 1151
= 14727 14728
spec 86 1 3279
spec 85 127 14730
spec 14729 17 14731
* 379 17
* 1149 127
= 14734 8215
spec 11835 1 11836
refl 14733
law 14737
subst 14735 379 8215 14736 14738
= 1 14734
* 142 59
= 14511 14741
spec 7121 1 7122
spec 14742 17 14743
subst 14740 14733 14716 14744 14738
subst 14718 14733 14726 14739 14745
subst 14718 14726 14719 14732 14746
subst 14718 14719 14713 14725 14747
subst 14709 70 6520 11441 14711
subst 14715 14716 14713 14748 14749
subst 14714 14707 14713 14750 14711
* 2270 1
= 14628 1
* 17 8215
= 14631 1
* 6520 127
* 8933 1
* 5 379
= 14757 14758
spec 85 17 14730
spec 14759 127 14760
* 70 127
= 14645 5483
refl 14762
law 14764
subst 14763 70 6520 11441 14765
= 1 14645
all 14742
spec 86 17 3279
spec 14768 1 14769
spec 14640 127 14770
subst 14767 14762 14754 14771 14765
subst 14755 14762 14756 14766 14772
subst 14755 14756 14713 14761 14773
* 17 379
= 14658 379
refl 14775
law 14777
subst 14776 379 8215 14736 14778
* 2908 1
* 127 1151
= 14780 14781
spec 14768 127 14769
spec 14782 1 14783
subst 14753 14775 14754 14779 14784
subst 14753 14754 14713 14774 14785
= 14621 64
refl 2228
law 14788
subst 14787 474 2270 14722 14789
subst 14706 14752 14713 14786 14790
subst 14706 14713 14707 14751 14791
subst 14706 14707 163 14712 14792
mp 2229 14705 14793
intro 14794
mp 14704 3279 14795
intro 14796
gen 14797
mp 1144 3279 14798
intro 14799
dne 14800
intro 14801
gen 14802
gen 14803
gen 14804
mp 2236 14699 14805
intro 14806
= 25 17
imp 14808 89
all 14809
imp 14810 89
= 128 127
imp 14812 89
all 14813
imp 14814 89
imp 494 2131
all 14816
imp 14817 89
imp 409 14818
imp 14819 89
imp 14820 89
imp 615 14821
imp 14822 89
imp 14823 89
all 14824
imp 14825 89
imp 14815 14826
= 25 142
imp 14828 89
all 14829
imp 14830 89
imp 14831 2221
all 14832
spec 2224 5 3279
spec 14833 5 14834
spec 14827 1 14835
spec 107 5 3279
mp 14811 14836 14837
gen 14838
gen 14839
mp 2227 14807 14840
intro 14841
= 25 424
imp 14843 89
all 14844
imp 14845 89
imp 14846 2221
all 14847
all 14848
imp 2224 14849
all 14850
= 25 0
imp 14852 89
all 14853
imp 14854 89
imp 14855 2221
all 14856
all 14857
ind 2224
imp 300 2121
all 14860
imp 14861 89
imp 92 14862
imp 14863 89
imp 14864 89
imp 409 14865
imp 14866 89
spec 2219 1 3279
imp 300 300
imp 409 14869
all 14870
imp 14871 89
imp 4080 14872
imp 14873 89
imp 14874 89
imp 1145 14875
imp 14876 89
spec 1113 5 3279
mp 14855 14878 3279
subst 1047 5 0 14879 5164
spec 2129 1 3279
subst 14877 0 5 14880 14881
mp 14867 14868 14882
intro 14883
intro 14884
gen 14885
gen 14886
mp 14858 14859 14887
imp 994 1068
= 1030 17
imp 14890 89
all 14891
imp 14892 89
imp 14893 89
imp 541 14894
imp 14895 89
imp 611 14896
imp 14897 89
imp 14889 14898
imp 14899 89
imp 14900 89
all 14901
spec 1064 1 3279
spec 1063 5 14903
imp 2212 89
all 14905
imp 14906 89
imp 2179 89
all 14908
= 25 490
imp 14910 89
all 14911
imp 14912 89
imp 14913 2221
= 25 292
imp 14915 89
all 14916
imp 14917 89
imp 14918 2221
all 14919
spec 14920 1 3279
spec 14914 17 14921
= 7 675
imp 14923 89
all 14924
imp 14925 89
spec 393 1 3279
spec 392 127 14927
= 128 675
imp 14929 89
all 14930
imp 14931 89
imp 749 201
imp 2192 14933
spec 5552 17 5553
spec 14934 424 14935
mp 14897 3279 3279
intro 14937
intro 14938
mp 14899 3279 14939
intro 14940
dne 14941
imp 10586 89
= 2 127
imp 14944 89
all 14945
imp 14946 89
spec 3333 17 3334
spec 112 17 3279
mp 14947 14948 14949
subst 206 0 17 3279 3378
mp 994 3279 14951
intro 14952
mp 14943 14950 14953
mp 611 14942 14954
mp 541 3279 3279
intro 14956
intro 14957
mp 14895 14955 14958
intro 14959
dne 14960
mp 541 14936 14961
mp 14932 14962 3279
mp 14926 14928 14963
mp 489 14922 14964
imp 296 2163
all 14966
imp 14967 89
imp 615 14968
imp 14969 89
imp 14970 89
imp 494 14971
imp 14972 89
imp 14973 89
all 14974
imp 14975 89
spec 14974 1 3279
= 17 127
imp 1361 14978
+ 1238 127
= 14980 142
imp 14981 89
all 14982
imp 14983 89
imp 14984 89
imp 1176 14985
imp 14986 89
imp 1367 14987
imp 14988 89
imp 14979 14989
imp 14990 89
imp 296 409
imp 615 14992
all 14993
imp 14994 89
imp 494 14995
imp 14996 89
imp 14997 89
imp 300 14998
imp 14999 89
imp 15000 14973
imp 14991 15001
= 5 142
imp 5717 15003
+ 1395 17
= 15005 490
imp 15006 89
all 15007
imp 15008 89
imp 15009 89
imp 797 15010
imp 15011 89
imp 5724 15012
imp 15013 89
imp 15004 15014
imp 15015 89
imp 1922 409
imp 300 15017
all 15018
imp 15019 89
imp 296 15020
imp 15021 89
imp 15022 89
imp 409 15023
imp 15024 89
imp 1922 14992
all 15026
imp 15027 89
imp 494 15028
imp 15029 89
imp 15030 89
imp 296 15031
imp 15032 89
imp 15025 15033
imp 15016 15034
all 15035
= 292 0
imp 15037 2187
= 257 636
imp 15039 89
all 15040
imp 15041 89
+ 6080 17
= 15043 127
imp 15044 89
all 15045
imp 15046 89
imp 15047 89
imp 1965 15048
imp 15049 89
imp 15042 15050
imp 15051 89
imp 15038 15052
imp 15053 89
imp 875 409
imp 300 15055
all 15056
imp 15057 89
imp 1922 15058
imp 15059 89
imp 15060 89
imp 409 15061
imp 15062 89
imp 875 2140
all 15064
imp 15065 89
imp 300 15066
imp 15067 89
imp 15068 89
imp 1922 15069
imp 15070 89
imp 15063 15071
imp 15054 15072
all 15073
all 15074
spec 2217 127 3279
spec 15075 17 15076
spec 15036 5 15077
spec 15002 1 15078
mp 2204 15079 3279
mp 2179 15080 3279
mp 2212 14977 15081
intro 15082
mp 14976 3279 15083
intro 15084
gen 15085
mp 14909 14965 15086
intro 15087
dne 15088
mp 14907 3279 15089
intro 15090
gen 15091
mp 14902 14904 15092
intro 15093
dne 15094
mp 2221 3279 15095
intro 15096
subst 14877 0 5 5165 14881
mp 14867 14868 15098
intro 15099
mp 2221 3279 15100
intro 15101
mp 1565 15097 15102
intro 15103
dne 15104
intro 15105
gen 15106
gen 15107
intro 15108
gen 15109
mp 14851 14888 15110
mp 2225 14842 15111
intro 15112
imp 494 14992
all 15114
imp 15115 89
imp 494 15116
imp 15117 89
imp 15118 89
imp 615 15119
imp 15120 89
imp 15121 14973
imp 296 2131
all 15123
imp 15124 89
imp 409 15125
imp 15126 89
imp 15127 89
imp 494 15128
imp 15129 89
imp 300 14992
all 15131
imp 15132 89
imp 494 15133
imp 15134 89
imp 15135 89
imp 409 15136
imp 15137 89
imp 15130 15138
all 15139
spec 2151 17 3279
spec 15140 127 15141
spec 15122 1 15142
+ 142 1238
= 1312 15144
imp 15145 89
all 15146
imp 15147 89
imp 15148 89
all 15149
imp 15150 89
+ 142 1393
+ 490 1395
= 15152 15153
imp 15154 89
all 15155
imp 15156 89
imp 15157 89
all 15158
imp 15159 89
imp 15000 15121
imp 15160 15161
+ 490 6488
+ 127 6080
= 15163 15164
imp 15165 89
all 15166
imp 15167 89
imp 15168 89
all 15169
imp 15170 89
imp 494 15017
all 15172
imp 15173 89
imp 296 15174
imp 15175 89
imp 15176 89
imp 615 15177
imp 15178 89
imp 15179 15025
imp 15171 15180
all 15181
+ 142 6444
+ 127 6108
= 15183 15184
imp 15185 89
all 15186
imp 15187 89
imp 15188 89
all 15189
imp 15190 89
imp 615 15055
all 15192
imp 15193 89
imp 1922 15194
imp 15195 89
imp 15196 89
imp 300 15197
imp 15198 89
imp 15199 15063
imp 15191 15200
all 15201
all 15202
spec 2184 127 3279
spec 15203 5 15204
spec 15182 17 15205
spec 15162 1 15206
imp 1361 1028
= 1381 142
imp 15209 89
all 15210
imp 15211 89
imp 15212 89
imp 1186 15213
imp 15214 89
imp 1367 15215
imp 15216 89
imp 15208 15217
imp 15218 89
+ 17 1393
= 15220 15153
imp 15221 89
all 15222
imp 15223 89
imp 15224 89
all 15225
imp 15226 89
imp 15219 15227
imp 995 2948
= 1049 490
imp 15230 89
all 15231
imp 15232 89
imp 15233 89
imp 249 15234
imp 15235 89
imp 366 15236
imp 15237 89
imp 15229 15238
imp 15239 89
+ 292 379
= 1133 15241
imp 15242 89
all 15243
imp 15244 89
imp 15245 89
all 15246
imp 15247 89
imp 15240 15248
all 15249
spec 1228 17 3279
spec 15250 127 15251
spec 15228 5 15252
mp 2204 15253 3279
mp 15151 15207 15254
mp 2179 15255 3279
mp 2171 15143 15256
intro 15257
intro 15258
gen 15259
gen 15260
gen 15261
gen 15262
mp 2218 15113 15263
intro 15264
+ 127 69
+ 0 70
= 15266 15267
imp 15268 89
all 15269
imp 15270 89
imp 15271 89
all 15272
imp 15273 89
spec 1147 1 3279
spec 1146 5 15275
= 1462 15267
imp 15277 89
all 15278
imp 15279 89
imp 15280 89
all 15281
imp 15282 89
+ 142 70
= 15266 15284
imp 15285 89
all 15286
imp 15287 89
imp 15288 89
all 15289
imp 15290 89
+ 142 163
+ 490 379
= 15292 15293
imp 15294 89
all 15295
imp 15296 89
imp 15297 89
all 15298
imp 15299 89
+ 490 163
= 15301 1334
imp 15302 89
all 15303
imp 15304 89
imp 15305 89
all 15306
imp 15307 89
= 15292 1334
imp 15309 89
all 15310
imp 15311 89
imp 15312 89
all 15313
imp 15314 89
imp 15308 15315
imp 15300 15316
+ 490 1149
= 15318 1161
imp 15319 89
all 15320
imp 15321 89
imp 15322 89
all 15323
imp 15324 89
= 15318 1152
imp 15326 89
all 15327
imp 15328 89
imp 15329 89
all 15330
imp 15331 89
imp 1159 15332
imp 15325 15333
all 15334
spec 1332 1 3279
spec 1331 5 15336
spec 15335 17 15337
spec 15317 0 15338
= 1133 15293
imp 15340 89
all 15341
imp 15342 89
imp 15343 89
all 15344
imp 15345 89
imp 15308 15346
spec 1171 1 3279
spec 1170 17 15348
spec 15347 5 15349
= 70 490
imp 15351 89
all 15352
imp 15353 89
+ 17 1395
= 1394 15355
imp 15356 89
all 15357
imp 15358 89
imp 15359 89
all 15360
imp 15361 89
imp 15362 15308
imp 15354 15363
= 379 292
imp 15365 89
all 15366
imp 15367 89
+ 127 6488
+ 17 6080
= 15369 15370
imp 15371 89
all 15372
imp 15373 89
imp 15374 89
all 15375
imp 15376 89
imp 15377 1159
imp 15368 15378
all 15379
spec 2161 1 3279
spec 2160 127 15381
spec 15380 17 15382
spec 15364 5 15383
mp 2168 3279 3279
intro 15385
intro 15386
mp 2170 3279 15387
intro 15388
dne 15389
mp 615 3279 3279
intro 15391
intro 15392
mp 2167 15390 15393
intro 15394
dne 15395
mp 615 15384 15396
mp 1255 15397 3279
mp 1470 15350 15398
mp 15291 15339 15399
spec 1267 1 3279
spec 1266 17 15401
mp 2170 3279 4543
intro 15403
dne 15404
mp 300 15402 15405
mp 15283 15400 15406
mp 15274 15276 15407
mp 409 3279 15408
mp 615 3279 15396
imp 296 300
imp 494 15411
all 15412
imp 15413 89
imp 15354 15414
imp 15415 89
imp 15416 89
imp 4208 15417
mp 15416 3279 3279
intro 15419
intro 15420
mp 15418 3279 15421
intro 15422
dne 15423
mp 15413 3279 3279
intro 15425
intro 15426
mp 15415 15424 15427
intro 15428
dne 15429
spec 15412 1 15430
+ 490 69
= 15432 15267
imp 15433 89
all 15434
imp 15435 89
imp 15436 89
all 15437
imp 15438 89
spec 1146 127 15275
= 15432 15284
imp 15441 89
all 15442
imp 15443 89
imp 15444 89
all 15445
imp 15446 89
+ 292 163
= 15448 15293
imp 15449 89
all 15450
imp 15451 89
imp 15452 89
all 15453
imp 15454 89
= 15448 1334
imp 15456 89
all 15457
imp 15458 89
imp 15459 89
all 15460
imp 15461 89
imp 15308 15462
imp 15455 15463
+ 636 1149
= 15465 1161
imp 15466 89
all 15467
imp 15468 89
imp 15469 89
all 15470
imp 15471 89
= 15465 1152
imp 15473 89
all 15474
imp 15475 89
imp 15476 89
all 15477
imp 15478 89
imp 1159 15479
imp 15472 15480
all 15481
spec 1331 127 15336
spec 15482 17 15483
spec 15464 0 15484
+ 490 70
= 1462 15486
imp 15487 89
all 15488
imp 15489 89
imp 15490 89
all 15491
imp 15492 89
spec 15347 127 15349
= 70 292
imp 15495 89
all 15496
imp 15497 89
= 15163 15370
imp 15499 89
all 15500
imp 15501 89
imp 15502 89
all 15503
imp 15504 89
imp 15505 15308
imp 15498 15506
= 379 636
imp 15508 89
all 15509
imp 15510 89
+ 127 6444
+ 17 6108
= 15512 15513
imp 15514 89
all 15515
imp 15516 89
imp 15517 89
all 15518
imp 15519 89
imp 15520 1159
imp 15511 15521
all 15522
spec 2160 142 15381
spec 15523 17 15524
spec 15507 127 15525
mp 494 15526 3279
+ 292 6488
= 15528 15370
imp 15529 89
all 15530
imp 15531 89
imp 15532 89
all 15533
imp 15534 89
+ 17 6488
+ 292 6080
= 15536 15537
imp 15538 89
all 15539
imp 15540 89
imp 15541 89
all 15542
imp 15543 89
imp 15535 15544
+ 17 6444
= 15546 15184
imp 15547 89
all 15548
imp 15549 89
imp 15550 89
all 15551
imp 15552 89
imp 15520 15553
all 15554
spec 1171 142 3279
spec 15555 127 15556
spec 15545 17 15557
mp 1403 15558 3279
mp 15160 15527 15559
mp 15493 15494 15560
mp 15447 15485 15561
mp 300 15402 3279
mp 15283 15562 15563
mp 15439 15440 15564
mp 615 15431 15565
mp 494 15566 3279
intro 15567
intro 15568
gen 15569
mp 2173 15410 15570
intro 15571
mp 2176 15409 15572
intro 15573
intro 15574
intro 15575
gen 15576
gen 15577
gen 15578
gen 15579
mp 2185 15265 15580
intro 15581
+ 127 1395
= 15152 15583
imp 15584 89
all 15585
imp 15586 89
imp 15587 89
all 15588
imp 15589 89
+ 142 6080
= 15163 15591
imp 15592 89
all 15593
imp 15594 89
imp 15595 89
all 15596
imp 15597 89
+ 292 6444
+ 490 6108
= 15599 15600
imp 15601 89
all 15602
imp 15603 89
imp 15604 89
all 15605
imp 15606 89
* 636 474
+ 490 15608
= 15609 15591
imp 15610 89
all 15611
imp 15612 89
spec 15605 69 3279
* 292 69
+ 142 15615
* 292 70
+ 127 15617
= 15616 15618
spec 15611 70 3279
= 15609 1
* 14057 5
+ 142 15622
* 636 127
* 15624 17
+ 490 15625
= 15626 1
+ 490 14057
= 15628 1
= 15152 1
+ 127 14472
* 15624 5
+ 142 15632
= 15633 1
* 17 292
* 1 15635
+ 15636 127
* 636 163
+ 142 15638
= 1 15639
= 15639 1
+ 127 15636
spec 10060 15636 10061
= 15639 143
= 15638 1
* 292 6520
* 636 8933
= 15647 1
* 1 14057
* 5 15624
= 15650 59
spec 6413 17 6414
refl 15649
law 15653
subst 15651 14057 15635 15652 15654
* 6434 17
* 5 636
* 15657 1
* 5 6080
= 15658 15659
spec 85 292 14730
spec 15660 17 15661
* 1395 17
* 6488 127
= 15664 8215
spec 6413 1 6414
refl 15663
law 15667
subst 15665 1395 6434 15666 15668
= 1 15664
spec 6448 1 6449
spec 6491 17 15671
subst 15670 15663 15646 15672 15668
subst 15648 15663 15656 15669 15673
subst 15648 15656 15649 15662 15674
subst 15648 15649 15636 15655 15675
= 15638 6080
refl 15617
law 15678
subst 15677 70 6520 11441 15679
subst 15645 15646 15636 15676 15680
refl 15618
law 15682
subst 15644 15617 15636 15681 15683
subst 15641 15642 15637 15643 15684
subst 15640 15618 15637 15685 15683
= 15633 143
= 15632 1
* 15635 1
* 5223 5
= 15690 1
* 17 6434
* 127 15657
= 15693 1
* 6520 292
spec 14759 292 14760
* 70 292
* 163 636
= 15698 6412
refl 15697
law 15700
subst 15699 70 6520 11441 15701
= 1 15698
spec 14640 292 14770
subst 15703 15697 15692 15704 15701
subst 15694 15697 15695 15702 15705
subst 15694 15695 15636 15696 15706
* 17 1395
* 127 6488
= 15709 379
refl 15708
law 15711
subst 15710 1395 6434 15666 15712
* 5223 1
* 127 6080
= 15714 15715
spec 14768 292 14769
spec 15716 1 15717
subst 15691 15708 15692 15713 15718
subst 15691 15692 15636 15707 15719
= 15632 64
refl 14472
law 15722
subst 15721 14057 15635 15652 15723
subst 15688 15689 15636 15720 15724
refl 15631
law 15726
subst 15687 14472 15636 15725 15727
subst 15634 15642 15637 15643 15728
subst 15634 15637 15618 15686 15729
+ 142 64
= 15152 15731
= 1 15624
refl 14057
law 15734
subst 15733 14057 490 3279 15735
refl 1248
law 15737
subst 15732 490 14057 15736 15738
subst 15630 15631 15618 15730 15739
subst 15629 1248 15618 15740 3279
+ 490 6520
= 15626 15742
refl 15623
law 15744
subst 15743 14057 490 3279 15745
subst 15627 1247 15618 15741 15746
* 5 15635
+ 15748 142
= 1 15626
+ 142 15748
spec 9748 15748 9749
= 15626 9746
= 15625 1
* 15635 5
* 5223 17
= 15756 1
* 5 292
* 17 15758
* 17 636
* 127 15760
= 15761 1
* 5912 292
= 14752 14775
spec 14641 17 14642
spec 15764 292 15765
* 69 292
* 474 636
= 15768 6412
refl 15767
law 15770
subst 15769 69 5912 14033 15771
= 1 15768
= 2228 14707
spec 14768 5 14769
spec 15774 292 15775
subst 15773 15767 15759 15776 15771
subst 15762 15767 15763 15772 15777
subst 15762 15763 15748 15766 15778
* 17 1393
* 636 17
* 127 15781
= 15782 379
spec 6413 5 6414
refl 15780
law 15785
subst 15783 1393 15758 15784 15786
spec 15716 5 15717
subst 15757 15780 15759 15787 15788
subst 15757 15759 15748 15779 15789
= 15625 6520
refl 15622
law 15792
subst 15791 14057 15635 15652 15793
subst 15754 15755 15748 15790 15794
subst 15753 15622 15748 15795 15745
subst 15627 15751 15749 15752 15796
subst 15750 15623 15749 15797 15745
= 15609 9746
= 15608 1
* 292 5912
* 636 2270
= 15802 1
* 5 14057
* 17 15624
= 15805 70
refl 15804
law 15807
subst 15806 14057 15635 15652 15808
* 15758 17
* 15760 1
* 17 6080
= 15811 15812
spec 14641 292 14642
spec 15813 17 15814
* 1393 17
* 15781 127
= 15817 8215
refl 15816
law 15819
subst 15818 1393 15758 15784 15820
= 1 15817
* 15781 1
* 636 70
= 15823 15824
spec 6448 5 6449
spec 15825 17 15826
subst 15822 15816 15801 15827 15820
subst 15803 15816 15810 15821 15828
subst 15803 15810 15804 15815 15829
subst 15803 15804 15748 15809 15830
= 15608 6080
refl 15615
law 15833
subst 15832 69 5912 14033 15834
subst 15800 15801 15748 15831 15835
refl 15616
law 15837
subst 15799 15615 15748 15836 15838
subst 15621 15751 15749 15752 15839
subst 15621 15749 15623 15798 15840
subst 15621 15623 15618 15747 15841
mp 15619 15620 15842
intro 15843
mp 15613 15614 15844
intro 15845
mp 15607 3279 15846
intro 15847
gen 15848
mp 1251 3279 15849
intro 15850
dne 15851
mp 15598 3279 15852
intro 15853
gen 15854
mp 1254 3279 15855
intro 15856
dne 15857
mp 15590 3279 15858
intro 15859
gen 15860
mp 2155 3279 15861
intro 15862
dne 15863
intro 15864
intro 15865
gen 15866
gen 15867
gen 15868
gen 15869
mp 2162 15582 15870
intro 15871
mp 2136 3279 3279
intro 15873
intro 15874
mp 2138 3279 15875
intro 15876
dne 15877
mp 2135 15878 7361
intro 15879
dne 15880
mp 409 3279 15881
mp 2138 3279 4543
intro 15883
dne 15884
mp 300 3279 15885
imp 615 300
imp 494 15887
all 15888
imp 15889 89
imp 1452 15890
imp 15891 89
imp 15892 89
imp 4208 15893
mp 15892 3279 3279
intro 15895
intro 15896
mp 15894 3279 15897
intro 15898
dne 15899
mp 15889 3279 3279
intro 15901
intro 15902
mp 15891 15900 15903
intro 15904
dne 15905
spec 15888 1 15906
mp 615 15907 3279
mp 300 15908 3279
intro 15909
intro 15910
gen 15911
mp 2142 15886 15912
intro 15913
mp 2145 15882 15914
intro 15915
intro 15916
gen 15917
gen 15918
gen 15919
mp 2152 15872 15920
intro 15921
mp 102 3279 14578
spec 92 1 3279
mp 92 3279 15924
gen 5100
mp 2123 15925 15926
intro 15927
mp 2126 15923 15928
intro 15929
gen 15930
mp 2130 15922 15931
intro 15932
intro 14297
intro 15934
gen 15935
intro 15936
gen 15937
gen 15938
mp 2120 15933 15939
intro 15940
imp 5757 1145
imp 15354 15942
spec 1585 1 3279
spec 1584 127 15944
spec 15943 17 15945
mp 615 15946 3279
mp 2156 15947 3279
mp 300 10273 15948
mp 409 15949 3279
intro 15950
intro 15951
gen 15952
intro 15953
intro 15954
gen 15955
gen 15956
gen 15957
mp 2115 15941 15958
intro 15959
= 12222 2068
imp 15961 89
all 15962
imp 15963 89
+ 2073 675
= 17 15965
imp 15966 89
all 15967
imp 15968 89
imp 15969 89
imp 15964 15970
imp 15971 89
imp 15972 89
imp 2065 15973
imp 15974 89
imp 15975 89
imp 272 15976
imp 15977 89
imp 15978 89
all 15979
imp 15980 89
imp 15981 89
all 15982
imp 15983 89
imp 2664 2650
imp 15985 89
imp 15986 89
imp 272 15987
imp 15988 89
imp 15989 89
all 15990
imp 15991 89
imp 15992 89
all 15993
imp 15994 89
imp 2761 119
imp 15995 15996
= 676 7845
imp 15998 89
all 15999
imp 16000 89
+ 7850 142
= 17 16002
imp 16003 89
all 16004
imp 16005 89
imp 16006 89
imp 16001 16007
imp 16008 89
imp 16009 89
imp 7842 16010
imp 16011 89
imp 16012 89
imp 272 16013
imp 16014 89
imp 16015 89
all 16016
imp 16017 89
imp 16018 89
all 16019
imp 16020 89
imp 7870 119
imp 16021 16022
all 16023
imp 12097 119
imp 7896 16025
all 16026
all 16027
spec 2056 127 3279
spec 16028 183 16029
spec 16024 1 16030
spec 15997 6 16031
mp 2093 16032 3279
imp 2664 8043
imp 16034 89
imp 16035 89
imp 272 16036
imp 16037 89
imp 16038 89
all 16039
imp 16040 89
imp 16041 89
all 16042
imp 16043 89
imp 7813 16044
imp 8160 16045
imp 907 4171
all 16047
all 16048
imp 16049 958
imp 16050 89
imp 16051 89
imp 272 16052
imp 16053 89
imp 16054 89
all 16055
imp 16056 89
imp 16057 89
all 16058
imp 16059 89
imp 1924 16060
imp 9141 16061
all 16062
spec 973 127 3279
spec 16063 17 16064
spec 16046 5 16065
mp 2051 16066 3279
mp 2011 16067 3279
mp 15984 16033 16068
intro 16069
mp 2095 3279 16070
spec 15997 5 16031
mp 2093 16072 3279
imp 7815 2761
imp 8160 16074
imp 16049 927
imp 16076 89
imp 16077 89
imp 272 16078
imp 16079 89
imp 16080 89
all 16081
imp 16082 89
imp 16083 89
all 16084
imp 16085 89
imp 1926 16086
imp 9141 16087
all 16088
spec 942 127 3279
spec 16089 17 16090
spec 16075 5 16091
mp 2051 16092 3279
mp 2013 16093 3279
mp 7799 16073 16094
intro 16095
mp 2096 16071 16096
intro 16097
intro 16098
intro 16099
gen 16100
gen 16101
gen 16102
gen 16103
mp 2105 15960 16104
intro 16105
imp 2093 119
imp 7799 16107
all 16108
all 16109
imp 2055 16110
all 16111
imp 7636 7507
imp 16113 89
imp 16114 89
imp 272 16115
imp 16116 89
imp 16117 89
all 16118
imp 16119 89
imp 16120 89
all 16121
imp 16122 89
imp 7658 119
imp 16123 16124
all 16125
all 16126
ind 2055
imp 7685 206
spec 1960 17 3279
spec 16129 1 16130
mp 7658 16131 3279
subst 1068 1 0 16132 3370
spec 16129 5 16130
mp 16123 16134 3279
subst 1193 0 1 16133 16135
intro 16136
intro 16137
gen 16138
gen 16139
mp 16127 16128 16140
imp 7813 12472
imp 7815 1193
imp 16143 89
imp 16142 16144
imp 16145 89
imp 16146 89
imp 8160 16147
imp 16148 89
imp 16149 89
all 16150
imp 7873 209
imp 7875 119
imp 16153 89
imp 16152 16154
imp 16155 89
imp 16156 89
imp 13121 16157
imp 16158 89
imp 16159 89
all 16160
imp 16161 89
imp 2761 16162
imp 7912 209
imp 7914 119
imp 16165 89
imp 16164 16166
imp 16167 89
imp 16168 89
imp 12097 16169
imp 16170 89
imp 16171 89
all 16172
imp 16173 89
imp 16086 16174
all 16175
spec 2026 127 3279
spec 16176 17 16177
spec 16163 5 16178
mp 7799 16179 3279
imp 13532 89
imp 16181 89
imp 13121 16182
imp 16183 89
imp 16184 89
all 16185
imp 12740 209
imp 12741 119
imp 16188 89
imp 16187 16189
imp 16190 89
imp 16191 89
imp 12738 16192
imp 16193 89
imp 16194 89
all 16195
imp 16196 89
imp 7870 16197
imp 9652 1997
imp 16199 89
imp 16200 89
imp 272 16201
imp 16202 89
imp 16203 89
all 16204
imp 16205 89
imp 16206 89
all 16207
imp 16208 89
imp 9679 209
imp 9681 119
imp 16211 89
imp 16210 16212
imp 16213 89
imp 16214 89
imp 16209 16215
imp 16216 89
imp 16217 89
all 16218
imp 16219 89
imp 9970 16220
all 16221
spec 2026 142 3279
spec 16222 127 16223
spec 16198 5 16224
mp 15995 16225 3279
= 127 17
mp 13532 3279 13659
intro 16228
dne 16229
mp 7875 16230 3279
subst 1028 17 1 16231 10599
= 4094 4176
imp 16233 89
all 16234
imp 16235 89
+ 4181 490
= 17 16237
imp 16238 89
all 16239
imp 16240 89
imp 16241 89
imp 16236 16242
imp 16243 89
imp 16244 89
imp 12727 16245
imp 16246 89
imp 16247 89
imp 272 16248
imp 16249 89
imp 16250 89
all 16251
imp 16252 89
imp 16253 89
all 16254
imp 16255 89
imp 12738 1193
imp 16256 16257
imp 13921 119
imp 13572 16259
all 16260
spec 16261 5 3279
spec 16258 1 16262
mp 7835 16263 3279
mp 13121 16264 3279
subst 1193 1 17 16232 16265
imp 7873 13248
imp 7875 1192
imp 16268 89
imp 16267 16269
mp 16268 3279 3279
intro 16271
intro 16272
mp 16270 3279 16273
intro 16274
dne 16275
mp 7875 16276 3279
subst 5484 5 17 16266 16277
mp 16227 3279 16278
intro 16279
mp 13532 3279 13754
intro 16281
dne 16282
mp 7873 16283 3279
subst 1028 17 208 16284 10599
= 183 208
subst 16286 5 1 16265 8220
subst 8251 208 17 16285 16287
mp 16267 3279 3279
intro 16289
intro 16290
mp 16270 3279 16291
intro 16292
dne 16293
mp 7873 16294 3279
subst 5484 6 17 16288 16295
mp 16227 3279 16296
intro 16297
mp 7875 16280 16298
intro 16299
dne 16300
intro 16301
mp 16181 3279 3279
intro 16303
intro 16304
mp 16183 3279 16305
intro 16306
dne 16307
mp 16181 16302 16308
intro 16309
mp 13121 3279 3279
intro 16311
intro 16312
mp 16183 3279 16313
intro 16314
dne 16315
mp 13121 16310 16316
intro 16317
mp 16184 16318 3279
mp 16227 3279 16319
intro 16320
gen 16321
mp 16186 16226 16322
intro 16323
dne 16324
intro 16325
mp 16146 3279 3279
intro 16327
intro 16328
mp 16148 3279 16329
intro 16330
dne 16331
mp 16146 16326 16332
intro 16333
mp 8160 3279 3279
intro 16335
intro 16336
mp 16148 3279 16337
intro 16338
dne 16339
mp 8160 16334 16340
intro 16341
mp 16149 16342 3279
mp 37 3279 16343
intro 16344
gen 16345
mp 16151 16180 16346
intro 16347
dne 16348
intro 16349
intro 16350
gen 16351
gen 16352
intro 16353
gen 16354
mp 16112 16141 16355
gen 16356
mp 2057 16106 16357
intro 16358
imp 16151 89
imp 7873 10582
= 127 1
imp 7875 16362
imp 16363 89
imp 16361 16364
imp 16365 89
imp 16366 89
imp 13121 16367
imp 16368 89
imp 16369 89
all 16370
imp 16371 89
* 677 17
s 16373
= 7 16374
imp 16375 89
all 16376
imp 16377 89
* 1 16374
+ 16379 5
= 127 16380
imp 16381 89
all 16382
imp 16383 89
imp 16384 89
imp 16378 16385
imp 16386 89
imp 16387 89
all 16388
= 490 284
imp 16390 89
all 16391
imp 16392 89
imp 16393 89
imp 282 16394
imp 16395 89
imp 16396 89
all 16397
imp 16398 89
all 16399
spec 461 5 3279
spec 16400 1 16401
spec 459 127 16402
imp 12740 14596
imp 12741 5484
imp 16405 89
imp 16404 16406
imp 16407 89
imp 16408 89
imp 12738 16409
imp 16410 89
imp 16411 89
all 16412
imp 16413 89
spec 16412 1 3279
= 142 265
imp 16416 89
all 16417
imp 16418 89
imp 16419 89
imp 263 16420
imp 16421 89
= 292 284
imp 16423 89
all 16424
imp 16425 89
imp 16426 89
imp 282 16427
imp 16428 89
= 292 315
imp 16430 89
all 16431
imp 16432 89
imp 16433 89
imp 313 16434
imp 16435 89
imp 2573 16436
= 292 329
imp 16438 89
all 16439
imp 16440 89
imp 16441 89
imp 328 16442
imp 16443 89
imp 2575 16444
imp 16445 89
imp 16437 16446
imp 16447 89
imp 16429 16448
imp 2522 16449
all 16450
all 16451
= 184 2542
imp 16453 89
all 16454
imp 16455 89
+ 2547 17
= 142 16457
imp 16458 89
all 16459
imp 16460 89
imp 16461 89
imp 16456 16462
imp 16463 89
imp 16464 89
imp 16452 16465
imp 16466 89
imp 16467 89
imp 16422 16468
imp 16469 89
imp 16470 89
all 16471
imp 16472 89
spec 13119 17 3279
s 7420
= 257 16475
imp 16476 89
all 16477
imp 16478 89
* 1 16475
+ 16480 0
= 127 16481
imp 16482 89
all 16483
imp 16484 89
imp 16485 89
imp 16479 16486
imp 16487 89
* 307 142
s 16489
= 306 16490
imp 16491 89
all 16492
imp 16493 89
* 1 16490
+ 16495 6
= 490 16496
imp 16497 89
all 16498
imp 16499 89
imp 16500 89
imp 16494 16501
imp 16502 89
imp 1971 16503
= 7 16490
imp 16505 89
all 16506
imp 16507 89
+ 16495 5
= 490 16509
imp 16510 89
all 16511
imp 16512 89
imp 16513 89
imp 16508 16514
imp 16515 89
imp 1973 16516
imp 16517 89
imp 16504 16518
imp 16519 89
imp 861 16520
imp 1965 16521
all 16522
all 16523
imp 16524 16388
imp 16525 89
imp 16526 89
imp 16488 16527
imp 16528 89
spec 16471 5 3279
mp 16488 3279 3279
= 779 2626
imp 16532 89
all 16533
imp 16534 89
= 7 506
imp 16536 89
all 16537
imp 16538 89
* 1 506
+ 16540 5
= 292 16541
imp 16542 89
all 16543
imp 16544 89
imp 16545 89
imp 16539 16546
imp 16547 89
* 944 490
s 16549
= 306 16550
imp 16551 89
all 16552
imp 16553 89
* 1 16550
+ 16555 6
= 292 16556
imp 16557 89
all 16558
imp 16559 89
imp 16560 89
imp 16554 16561
imp 16562 89
imp 13640 16563
= 7 16550
imp 16565 89
all 16566
imp 16567 89
+ 16555 5
= 292 16569
imp 16570 89
all 16571
imp 16572 89
imp 16573 89
imp 16568 16574
imp 16575 89
imp 13642 16576
imp 16577 89
imp 16564 16578
imp 16579 89
imp 16548 16580
imp 16535 16581
* 307 292
s 16583
= 306 16584
imp 16585 89
all 16586
imp 16587 89
* 1 16584
+ 16589 6
= 636 16590
imp 16591 89
all 16592
imp 16593 89
imp 16594 89
imp 16588 16595
imp 16596 89
imp 4164 16597
= 7 16584
imp 16599 89
all 16600
imp 16601 89
+ 16589 5
= 636 16603
imp 16604 89
all 16605
imp 16606 89
imp 16607 89
imp 16602 16608
imp 16609 89
imp 4166 16610
imp 16611 89
imp 16598 16612
imp 16613 89
imp 645 16614
imp 7839 16615
all 16616
spec 16617 5 3279
spec 16582 1 16618
+ 636 1
= 16620 2058
imp 16621 89
all 16622
imp 16623 89
= 779 804
imp 16625 89
all 16626
imp 16627 89
+ 804 1
= 16629 5
imp 16630 89
all 16631
imp 16632 89
imp 16633 5549
imp 16628 16634
= 676 17
imp 16636 89
all 16637
imp 16638 89
= 676 5
imp 16640 89
all 16641
imp 16642 89
imp 123 16643
imp 16639 16644
all 16645
spec 140 6 3279
spec 16646 292 16647
spec 16635 903 16648
mp 1965 16649 3279
spec 117 292 3279
mp 16624 16650 16651
mp 2062 16619 16652
mp 861 16653 3279
intro 16654
intro 16655
gen 16656
gen 16657
mp 16524 3279 16658
mp 16387 16659 3279
intro 16660
mp 16526 16531 16661
intro 16662
mp 16529 16530 16663
intro 16664
mp 16473 16474 16665
intro 16666
mp 13121 3279 16667
* 2066 17
s 16669
= 306 16670
imp 16671 89
all 16672
imp 16673 89
* 1 16670
+ 16675 6
= 127 16676
imp 16677 89
all 16678
imp 16679 89
imp 16680 89
imp 16674 16681
imp 16682 89
= 676 16670
imp 16684 89
all 16685
imp 16686 89
+ 16675 142
= 127 16688
imp 16689 89
all 16690
imp 16691 89
imp 16692 89
imp 16687 16693
imp 16694 89
* 2634 127
s 16696
= 4094 16697
imp 16698 89
all 16699
imp 16700 89
* 1 16697
+ 16702 490
= 142 16703
imp 16704 89
all 16705
imp 16706 89
imp 16707 89
imp 16701 16708
imp 16709 89
= 7 16697
imp 16711 89
all 16712
imp 16713 89
+ 16702 5
= 142 16715
imp 16716 89
all 16717
imp 16718 89
imp 16719 89
imp 16714 16720
imp 16721 89
imp 16722 5484
imp 16710 16723
* 7843 142
s 16725
= 184 16726
imp 16727 89
all 16728
imp 16729 89
* 1 16726
+ 16731 17
= 490 16732
imp 16733 89
all 16734
imp 16735 89
imp 16736 89
imp 16730 16737
imp 16738 89
= 7 16726
imp 16740 89
all 16741
imp 16742 89
+ 16731 5
= 490 16744
imp 16745 89
all 16746
imp 16747 89
imp 16748 89
imp 16743 16749
imp 16750 89
imp 16751 119
imp 16739 16752
all 16753
= 184 506
imp 16755 89
all 16756
imp 16757 89
+ 16540 17
= 292 16759
imp 16760 89
all 16761
imp 16762 89
imp 16763 89
imp 16758 16764
imp 16765 89
imp 16548 119
imp 16766 16767
all 16768
all 16769
= 636 580
imp 16771 89
all 16772
imp 16773 89
imp 16774 89
imp 578 16775
imp 16776 89
= 636 731
imp 16778 89
all 16779
imp 16780 89
imp 16781 89
imp 730 16782
imp 16783 89
imp 16784 119
imp 16777 16785
all 16786
all 16787
all 16788
spec 744 17 3279
spec 16789 5 16790
spec 16770 675 16791
spec 16754 127 16792
spec 16724 208 16793
mp 16695 16794 3279
imp 7873 16683
= 7 16670
imp 16797 89
all 16798
imp 16799 89
+ 16675 5
= 127 16801
imp 16802 89
all 16803
imp 16804 89
imp 16805 89
imp 16800 16806
imp 16807 89
imp 7875 16808
imp 16809 89
imp 16796 16810
= 4094 677
imp 16812 89
all 16813
imp 16814 89
= 5276 903
imp 16816 89
all 16817
imp 16818 89
* 903 127
s 16820
= 7 16821
imp 16822 89
all 16823
imp 16824 89
* 1 16821
+ 16826 5
= 142 16827
imp 16828 89
all 16829
imp 16830 89
imp 16831 89
imp 16825 16832
imp 16833 89
= 306 16697
imp 16835 89
all 16836
imp 16837 89
+ 16702 6
= 142 16839
imp 16840 89
all 16841
imp 16842 89
imp 16843 89
imp 16838 16844
imp 16845 89
imp 12740 16846
imp 12741 16722
imp 16848 89
imp 16847 16849
imp 16850 89
imp 16834 16851
imp 16819 16852
imp 2062 16521
all 16854
spec 16855 142 3279
spec 16853 1 16856
spec 107 675 3279
mp 16815 16857 16858
mp 16387 16859 3279
mp 16796 3279 3279
intro 16861
intro 16862
mp 16811 16860 16863
intro 16864
dne 16865
mp 7873 16866 3279
mp 16683 16795 16867
intro 16868
mp 16361 3279 16869
spec 16724 1 16793
mp 16695 16871 3279
mp 16809 3279 3279
intro 16873
intro 16874
mp 16811 16860 16875
intro 16876
dne 16877
mp 7875 16878 3279
mp 16808 16872 16879
intro 16880
mp 16363 16870 16881
intro 16882
mp 16366 16668 16883
intro 16884
mp 16369 16415 16885
intro 16886
mp 16414 3279 16887
intro 16888
gen 16889
mp 16389 16403 16890
intro 16891
dne 16892
intro 16893
mp 926 3279 3279
intro 16895
intro 16896
mp 928 3279 16897
intro 16898
dne 16899
mp 926 16894 16900
intro 16901
mp 910 3279 3279
intro 16903
intro 16904
mp 928 3279 16905
intro 16906
dne 16907
mp 910 16902 16908
intro 16909
mp 929 3279 3279
intro 16911
intro 16912
mp 931 3279 16913
intro 16914
dne 16915
mp 929 16910 16916
intro 16917
mp 272 3279 3279
intro 16919
intro 16920
mp 931 3279 16921
intro 16922
dne 16923
mp 272 16918 16924
intro 16925
mp 932 16926 3279
mp 16372 3279 16927
intro 16928
gen 16929
mp 934 3279 16930
intro 16931
dne 16932
mp 16360 3279 16933
intro 16934
gen 16935
mp 937 3279 16936
intro 16937
dne 16938
intro 16939
gen 16940
gen 16941
gen 16942
mp 2027 16359 16943
intro 16944
= 676 16475
imp 16946 89
all 16947
imp 16948 89
+ 16480 142
= 127 16950
imp 16951 89
all 16952
imp 16953 89
imp 16954 89
imp 16949 16955
imp 16956 89
= 7 16475
imp 16958 89
all 16959
imp 16960 89
+ 16480 5
= 127 16962
imp 16963 89
all 16964
imp 16965 89
imp 16966 89
imp 16961 16967
imp 16968 89
imp 16969 16362
imp 16957 16970
s 8236
= 184 16972
imp 16973 89
all 16974
imp 16975 89
* 1 16972
+ 16977 17
= 142 16978
imp 16979 89
all 16980
imp 16981 89
imp 16982 89
imp 16976 16983
imp 16984 89
= 7 16972
imp 16986 89
all 16987
imp 16988 89
+ 16977 5
= 142 16990
imp 16991 89
all 16992
imp 16993 89
imp 16994 89
imp 16989 16995
imp 16996 89
imp 16997 119
imp 16985 16998
all 16999
= 292 580
imp 17001 89
all 17002
imp 17003 89
imp 17004 89
imp 578 17005
imp 17006 89
= 292 731
imp 17008 89
all 17009
imp 17010 89
imp 17011 89
imp 730 17012
imp 17013 89
imp 17014 119
imp 17007 17015
all 17016
all 17017
all 17018
spec 744 5 3279
spec 17019 1 17020
spec 742 0 17021
spec 17000 17 17022
spec 16971 0 17023
mp 1946 17024 3279
mp 272 17025 3279
intro 17026
mp 1946 3279 3279
intro 17028
intro 17029
mp 1948 3279 17030
intro 17031
dne 17032
mp 1946 17027 17033
intro 17034
mp 1934 3279 3279
intro 17036
intro 17037
mp 1948 3279 17038
intro 17039
dne 17040
mp 1934 17035 17041
intro 17042
mp 1949 3279 3279
intro 17044
intro 17045
mp 1951 3279 17046
intro 17047
dne 17048
mp 1949 17043 17049
intro 17050
mp 1951 3279 16921
intro 17052
dne 17053
mp 272 17051 17054
intro 17055
mp 1952 17056 3279
mp 994 3279 17057
intro 17058
gen 17059
mp 1954 3279 17060
intro 17061
dne 17062
mp 995 3279 17063
intro 17064
gen 17065
mp 1957 3279 17066
intro 17067
dne 17068
intro 17069
gen 17070
gen 17071
mp 1961 16945 17072
intro 17073
+ 259 1
= 17075 69
imp 17076 89
all 17077
imp 17078 89
= 7 259
imp 17080 89
all 17081
imp 17082 89
= 184 16475
imp 17084 89
all 17085
imp 17086 89
+ 16475 1
= 17088 5
imp 17089 89
all 17090
imp 17091 89
imp 17092 201
imp 17087 17093
s 55
spec 5552 17095 5553
spec 17094 59 17096
= 208 17095
spec 11231 17095 11232
= 1 259
= 259 1
= 259 208
spec 56 1 3279
refl 17095
law 17104
subst 17102 55 1 17103 17105
subst 17101 208 3415 4516 17106
subst 17101 3415 257 4497 17107
subst 17100 17095 257 17108 17105
subst 4471 257 17095 17109 4517
mp 17098 17099 17110
mp 17083 17097 17111
= 980 69
imp 17113 89
all 17114
imp 17115 89
= 17088 474
imp 17117 89
all 17118
imp 17119 89
= 1001 5
imp 17121 89
all 17122
imp 17123 89
imp 17124 17092
imp 17120 17125
+ 16972 1
= 17127 17
imp 17128 89
all 17129
imp 17130 89
= 17127 5
imp 17132 89
all 17133
imp 17134 89
imp 123 17135
imp 17131 17136
all 17137
spec 140 17095 3279
spec 17138 59 17139
spec 17126 59 17140
= 17088 163
imp 17142 89
all 17143
imp 17144 89
imp 123 17145
imp 366 17146
imp 2350 17147
= 17088 1149
imp 17149 89
all 17150
imp 17151 89
imp 123 17152
imp 366 17153
imp 2947 17154
all 17155
all 17148
all 17157
spec 1681 51 3279
spec 17158 5 17159
spec 17156 1 17160
spec 17148 1 17161
mp 1660 17162 4493
mp 206 3279 3379
intro 17164
mp 3331 3337 17165
mp 370 17163 17166
spec 107 1 3279
mp 107 17167 17168
mp 17079 17141 17169
= 59 59
= 69 1
imp 17172 17124
spec 125 59 3279
spec 17173 59 17174
mp 17171 17175 7344
mp 17116 17170 17176
mp 17079 17112 17177
intro 17178
intro 17179
gen 17180
gen 17181
mp 1918 17074 17182
intro 17183
spec 1770 1 3279
mp 1526 17185 3279
subst 409 5 1066 3279 3279
mp 1103 17186 17187
intro 17188
intro 17189
intro 17190
gen 17191
gen 17192
mp 1910 17184 17193
intro 17194
all 3409
imp 17196 89
spec 1889 1 3279
spec 1888 51 17198
mp 1527 3279 3279
intro 17200
intro 17201
mp 1530 3294 17202
intro 17203
dne 17204
imp 3931 89
mp 1541 3279 3279
intro 17207
intro 17208
mp 1543 3279 17209
intro 17210
dne 17211
spec 1540 1066 17212
mp 1099 4064 3279
mp 1103 17213 17214
mp 1750 3279 3279
intro 17216
intro 17217
mp 1760 3279 17218
intro 17219
dne 17220
mp 1750 3935 17221
mp 3932 17222 3940
intro 17223
mp 17206 17215 17224
subst 1755 1066 1 17225 3939
mp 1755 3279 17226
intro 17227
mp 1498 17205 17228
mp 1526 17199 17229
mp 17197 17230 3450
intro 17231
intro 17232
gen 17233
mp 1904 17195 17234
intro 17235
imp 501 89
mp 1810 3279 3279
intro 17238
intro 17239
mp 1812 3279 17240
intro 17241
dne 17242
imp 413 405
spec 221 5 3279
spec 17244 17 17245
mp 17237 17246 3279
mp 132 17243 17247
subst 1068 1 0 17248 3370
subst 1099 0 1 17249 4005
mp 1099 3279 17250
intro 17251
= 128 142
imp 17253 89
all 17254
imp 17255 89
imp 17256 498
imp 147 206
imp 17258 89
imp 17257 17259
imp 17260 89
imp 17261 1099
= 127 1522
imp 17263 89
all 17264
imp 17265 89
imp 17266 1775
imp 1775 17266
imp 17268 89
imp 17267 17269
imp 17270 89
all 17262
imp 17272 17271
imp 17271 17272
imp 17274 89
imp 17273 17275
imp 14913 486
= 9746 17
imp 17278 89
all 17279
imp 17280 89
imp 17281 206
imp 17282 89
imp 17277 17283
imp 17284 89
imp 17285 1099
all 17286
= 142 1522
imp 17288 89
all 17289
imp 17290 89
imp 17291 1526
imp 1526 17291
imp 17293 89
imp 17292 17294
imp 17295 89
imp 17287 17296
imp 17296 17287
imp 17298 89
imp 17297 17299
imp 17300 89
imp 489 17301
spec 1885 17 3279
spec 17302 5 17303
mp 501 17304 3279
mp 17274 3279 3279
intro 17306
intro 17307
mp 17276 17305 17308
intro 17309
dne 17310
mp 17267 3279 3689
mp 17268 17312 3689
intro 17313
mp 17271 17311 17314
spec 17262 1 17315
mp 1813 17316 3279
mp 1099 3279 17317
intro 17318
mp 17237 17252 17319
intro 17320
dne 17321
intro 17322
gen 17323
intro 17324
intro 17325
gen 17326
gen 17327
mp 1890 17236 17328
intro 17329
imp 1831 89
imp 17331 1775
imp 1775 17331
imp 17333 89
imp 17332 17334
spec 1531 5 3279
mp 17333 3279 3279
intro 17337
intro 17338
mp 17335 17336 17339
intro 17340
dne 17341
mp 1775 17342 3279
imp 14831 402
= 143 17
imp 17345 89
all 17346
imp 17347 89
imp 17348 206
imp 17349 89
imp 17344 17350
imp 17351 89
imp 17352 1099
all 17353
imp 4032 1099
imp 1099 4032
imp 17356 89
imp 17355 17357
imp 17358 89
imp 17354 17359
imp 17359 17354
imp 17361 89
imp 17360 17362
imp 17363 89
imp 405 17364
spec 1866 5 3279
spec 17365 1 17366
mp 219 17367 3279
mp 1860 3279 3279
intro 17369
intro 17370
mp 1863 17368 17371
intro 17372
dne 17373
mp 1859 17374 3279
mp 1833 3279 3279
intro 17376
intro 17377
mp 1835 17375 17378
intro 17379
dne 17380
mp 1099 17381 3279
mp 1831 17343 17382
intro 17383
mp 1498 17205 17384
intro 17385
mp 1874 3279 17386
mp 17332 3279 3279
intro 17388
intro 17389
mp 17335 17336 17390
intro 17391
dne 17392
mp 1526 3300 3279
mp 1832 3279 3279
intro 17395
intro 17396
mp 1835 17375 17397
intro 17398
dne 17399
mp 1831 17400 3279
mp 1099 17394 17401
intro 17402
mp 17331 17393 17403
intro 17404
mp 1875 17387 17405
intro 17406
intro 17407
mp 1879 3279 17408
mp 1861 3279 3279
intro 17410
intro 17411
mp 1863 17368 17412
intro 17413
dne 17414
spec 1872 1 3279
mp 1868 3279 3279
intro 17417
intro 17418
mp 1871 17416 17419
intro 17420
dne 17421
mp 1831 17343 3279
intro 17423
mp 1875 3279 3279
intro 17425
intro 17426
mp 1877 3279 17427
intro 17428
dne 17429
mp 1526 17430 3279
mp 1775 17424 17431
intro 17432
mp 1797 17422 17433
intro 17434
mp 1832 3279 17435
imp 1775 89
imp 17437 1831
imp 1831 17437
imp 17439 89
imp 17438 17440
spec 1872 5 3279
mp 17438 3279 3279
intro 17443
intro 17444
mp 17441 17442 17445
intro 17446
dne 17447
mp 1099 17394 3279
intro 17449
mp 1874 3279 3279
intro 17451
intro 17452
mp 1877 3279 17453
intro 17454
dne 17455
mp 1775 17456 3279
mp 1526 17450 17457
intro 17458
mp 17437 17448 17459
intro 17460
mp 1833 17436 17461
intro 17462
mp 1836 17415 17463
intro 17464
mp 1880 17409 17465
intro 17466
intro 17467
gen 17468
gen 17469
mp 1886 17330 17470
intro 17471
mp 1498 17205 3279
mp 1526 3279 17473
intro 17474
dne 17475
intro 17476
mp 1868 3279 17477
intro 17450
mp 1869 17478 17479
intro 17480
gen 17481
mp 1873 17472 17482
intro 17483
imp 17352 89
all 17485
imp 17486 89
spec 1817 5 3279
spec 17487 1 17488
imp 4032 1831
imp 1831 4032
imp 17491 89
imp 17490 17492
imp 17493 89
+ 142 1507
+ 127 1078
= 17495 17496
imp 17497 89
all 17498
imp 17499 89
imp 17500 89
all 17501
imp 17502 89
imp 17503 17494
imp 17494 17503
imp 17505 89
imp 17504 17506
+ 490 1507
= 17508 1820
imp 17509 89
all 17510
imp 17511 89
imp 17512 89
all 17513
imp 17514 89
= 142 1095
imp 17516 89
all 17517
imp 17518 89
imp 17519 1099
imp 1099 17519
imp 17521 89
imp 17520 17522
imp 17523 89
imp 17515 17524
imp 17524 17515
imp 17526 89
imp 17525 17527
imp 17528 89
spec 1842 17 3279
spec 17529 5 17530
mp 17504 3279 3279
intro 17532
intro 17533
mp 17507 17531 17534
intro 17535
dne 17536
+ 142 1078
= 1819 17538
imp 17539 89
all 17540
imp 17541 89
imp 17542 89
all 17543
imp 17544 89
= 17495 1820
imp 17546 89
all 17547
imp 17548 89
imp 17549 89
all 17550
imp 17551 89
+ 17 1507
= 17553 17538
imp 17554 89
all 17555
imp 17556 89
imp 17557 89
all 17558
imp 17559 89
imp 17552 17560
= 17553 17496
imp 17562 89
all 17563
imp 17564 89
imp 17565 89
all 17566
imp 17567 89
imp 1827 17568
all 17569
spec 1171 1066 3279
spec 17570 5 17571
spec 17561 17 17572
imp 17545 1103
imp 1103 17545
imp 17575 89
imp 17574 17576
+ 490 1078
= 17495 17578
imp 17579 89
all 17580
imp 17581 89
imp 17582 89
all 17583
imp 17584 89
imp 17585 1103
imp 1103 17585
imp 17587 89
imp 17586 17588
imp 17589 89
imp 498 17590
= 17508 17496
imp 17592 89
all 17593
imp 17594 89
imp 17595 89
all 17596
imp 17597 89
imp 17598 1103
imp 1103 17598
imp 17600 89
imp 17599 17601
imp 17602 89
imp 133 17603
all 17604
imp 17503 1103
imp 1103 17503
imp 17607 89
imp 17606 17608
imp 17609 89
imp 120 17610
all 17611
all 17612
spec 1856 1066 3279
spec 17613 5 17614
spec 17605 17 17615
spec 17591 1 17616
mp 1809 3279 3279
intro 17618
intro 17619
mp 1812 3279 17620
intro 17621
dne 17622
mp 501 17623 3279
mp 216 17617 17624
mp 17575 3279 3279
intro 17626
intro 17627
mp 17577 17625 17628
intro 17629
dne 17630
spec 17262 1 3279
mp 1813 17632 3279
mp 1099 4064 17633
mp 1103 17631 17634
mp 17545 17573 17635
mp 17503 17537 17636
mp 17494 3279 17637
intro 17638
gen 17639
mp 1815 17489 17640
intro 17641
dne 17642
intro 17643
mp 1860 3279 17644
mp 17574 3279 3279
intro 17646
intro 17647
mp 17577 17625 17648
intro 17649
dne 17650
= 17553 17578
imp 17652 89
all 17653
imp 17654 89
imp 17655 89
all 17656
imp 17657 89
imp 17515 17658
spec 17570 17 17571
spec 17659 5 17660
mp 17505 3279 3279
intro 17662
intro 17663
mp 17507 17531 17664
intro 17665
dne 17666
mp 17494 17667 3279
mp 17503 17661 17668
mp 17545 17651 17669
mp 1103 4579 17670
intro 17671
gen 17672
intro 17673
mp 1861 17645 17674
intro 17675
intro 17676
gen 17677
gen 17678
mp 1867 17484 17679
intro 17680
+ 148 1238
= 1247 17682
imp 17683 89
all 17684
imp 17685 89
imp 17686 89
all 17687
imp 17688 89
imp 17689 1847
imp 1847 17689
imp 17691 89
imp 17690 17692
+ 490 17
+ 17694 1395
= 1394 17695
imp 17696 89
all 17697
imp 17698 89
imp 17699 89
all 17700
imp 17701 89
imp 17702 5757
imp 5757 17702
imp 17704 89
imp 17703 17705
imp 17706 89
+ 1269 6080
= 15369 17708
imp 17709 89
all 17710
imp 17711 89
imp 17712 89
all 17713
imp 17714 89
imp 17715 12247
imp 12247 17715
imp 17717 89
imp 17716 17718
imp 17719 89
all 17720
spec 1284 127 3279
spec 17721 17 17722
spec 17707 1 17723
mp 17690 3279 3279
intro 17725
intro 17726
mp 17693 17724 17727
intro 17728
dne 17729
= 1 150
refl 25
law 17732
subst 17731 25 5 3279 17733
subst 15362 5 25 17734 3279
mp 17689 17730 17735
intro 17736
mp 1848 3279 17737
mp 17691 3279 3279
intro 17739
intro 17740
mp 17693 17724 17741
intro 17742
dne 17743
mp 1847 17744 3279
subst 15362 25 5 3279 17745
intro 17746
mp 1849 17738 17747
intro 17748
intro 17749
gen 17750
gen 17751
gen 17752
gen 17753
mp 1857 17681 17754
intro 17755
+ 0 1078
= 17553 17757
imp 17758 89
all 17759
imp 17760 89
imp 17761 89
all 17762
imp 17763 89
imp 17764 1103
spec 1147 1066 3279
spec 17765 1 17766
= 1819 17757
imp 17768 89
all 17769
imp 17770 89
imp 17771 89
all 17772
imp 17773 89
imp 17552 1827
imp 17545 17775
imp 1827 17552
imp 17503 17777
all 17778
all 17779
spec 1332 1066 3279
spec 17780 1 17781
spec 17779 5 17782
spec 17776 0 17783
spec 17561 1 17572
mp 1827 17785 3279
mp 17568 17784 17786
imp 1103 17764
spec 1267 1066 3279
spec 17788 5 17789
imp 1831 4051
imp 4051 1831
imp 17792 89
imp 17791 17793
spec 1108 5 3279
mp 17791 3279 3279
intro 17796
intro 17797
mp 17794 17795 17798
intro 17799
dne 17800
mp 1831 17801 3279
mp 4051 17790 17802
mp 17774 17787 17803
mp 17764 17767 17804
mp 1103 4579 17805
intro 17806
mp 1832 3279 17807
mp 17792 3279 3279
intro 17809
intro 17810
mp 17794 17795 17811
intro 17812
dne 17813
spec 17765 5 17766
imp 1827 17515
imp 17598 17816
all 17817
spec 17780 5 17781
spec 17818 1 17819
spec 17778 0 17820
spec 17570 1 17571
spec 17569 5 17822
mp 17568 17823 17786
mp 1827 17821 17824
spec 17788 1 17789
mp 1103 17826 17214
mp 17764 17825 17827
mp 17774 17815 17828
mp 4051 17814 17829
intro 17830
mp 1833 17808 17831
intro 17832
intro 17833
mp 1837 3279 17834
+ 51 1507
= 17836 1820
imp 17837 89
all 17838
imp 17839 89
imp 17840 89
all 17841
imp 17842 89
+ 51 1078
= 1819 17844
imp 17845 89
all 17846
imp 17847 89
imp 17848 89
all 17849
imp 17850 89
= 17495 17844
imp 17852 89
all 17853
imp 17854 89
imp 17855 89
all 17856
imp 17857 89
imp 17843 17552
imp 17858 17859
spec 17818 51 17819
spec 17860 1 17861
imp 1067 1047
= 1079 127
imp 17864 89
all 17865
imp 17866 89
imp 17867 89
imp 1077 17868
imp 17869 89
imp 1073 17870
imp 17871 89
imp 17863 17872
imp 17873 89
imp 17874 89
all 17875
imp 1482 89
all 17877
imp 17878 89
spec 1064 5 3279
spec 17879 1066 17880
imp 1067 1028
= 1079 142
imp 17883 89
all 17884
imp 17885 89
imp 17886 89
imp 1077 17887
imp 17888 89
imp 1073 17889
imp 17890 89
imp 17882 17891
imp 17892 89
imp 17893 301
imp 4032 89
all 17894
imp 17895 17896
imp 17896 17895
imp 17898 89
imp 17897 17899
spec 1505 17 3279
mp 17897 3279 3279
intro 17902
intro 17903
mp 17900 17901 17904
intro 17905
dne 17906
mp 17895 17907 3279
spec 17894 1 17908
mp 17874 17909 3279
spec 17569 17 17822
imp 17893 17658
spec 15250 1066 15251
spec 17912 1 17913
mp 17874 17914 3279
mp 17560 17911 17915
subst 17515 1 51 17910 17916
mp 17858 3279 17917
intro 17918
gen 17919
mp 17876 17881 17920
intro 17921
dne 17922
mp 17851 17862 17923
= 17553 17844
imp 17925 89
all 17926
imp 17927 89
imp 17928 89
all 17929
imp 17930 89
spec 17569 51 17822
imp 1090 89
all 17933
spec 1063 1066 14903
imp 17874 301
all 17936
imp 17331 17937
imp 17937 17331
imp 17939 89
imp 17938 17940
spec 1505 5 3279
mp 17938 3279 3279
intro 17943
intro 17944
mp 17941 17942 17945
intro 17946
dne 17947
mp 17491 3279 3279
intro 17949
intro 17950
mp 17493 3279 17951
intro 17952
dne 17953
mp 1831 17954 3279
mp 4032 3279 17955
intro 17956
mp 17331 17948 17957
spec 17936 1 17958
mp 1090 17959 3279
imp 17874 17560
imp 1482 15346
all 17962
spec 1228 5 3279
spec 17963 1066 17964
spec 17961 1 17965
mp 1090 17966 3279
mp 17568 17823 17967
subst 17552 1 51 17960 17968
mp 17851 3279 17969
intro 17970
gen 17971
mp 17934 17935 17972
intro 17973
dne 17974
mp 17931 17932 17975
mp 17843 17924 17976
mp 1827 3279 17977
intro 17978
+ 0 1507
= 17980 1820
imp 17981 89
all 17982
imp 17983 89
imp 17984 89
all 17985
imp 17986 89
= 17495 17757
imp 17988 89
all 17989
imp 17990 89
imp 17991 89
all 17992
imp 17993 89
imp 17987 17552
imp 17994 17995
spec 17818 0 17819
spec 17996 1 17997
mp 17774 17998 17803
spec 17569 0 17822
mp 1835 3279 17397
intro 18001
dne 18002
mp 1831 18003 3279
mp 1099 4064 18004
mp 1103 17826 18005
mp 17764 18000 18006
mp 17987 17999 18007
mp 1827 3279 18008
intro 18009
mp 17331 17979 18010
intro 18011
dne 18012
intro 18013
mp 1838 17835 18014
intro 18015
gen 18016
gen 18017
mp 1843 17756 18018
intro 18019
spec 17244 1 17245
mp 215 18021 3279
imp 17261 89
all 18023
imp 18024 89
spec 18023 1 3279
mp 1809 3279 3689
mp 132 3279 3279
intro 18028
dne 18029
intro 18030
mp 1810 18027 18031
intro 18032
mp 1813 18026 18033
intro 18034
mp 18025 3279 18035
intro 18036
gen 18037
mp 218 18022 18038
intro 18039
dne 18040
mp 1816 3279 18041
intro 18042
= 4501 5
imp 219 18044
= 0 0
imp 123 18046
imp 18047 89
imp 18045 18048
imp 18049 89
spec 1814 0 3279
= 4503 1
spec 228 5 3284
mp 219 18053 3279
mp 123 18054 3279
subst 18052 1 5 18055 4507
intro 18056
mp 18045 3279 18057
intro 3378
mp 18047 18058 18059
intro 18060
mp 18050 18051 18061
intro 18062
mp 1816 3279 18063
intro 18064
mp 215 18043 18065
intro 18066
dne 18067
gen 18068
gen 18069
mp 1818 18020 18070
intro 18071
= 1533 1784
imp 18073 89
all 18074
imp 18075 89
imp 1789 1537
imp 18076 18077
imp 123 1537
imp 1660 18079
all 18080
spec 140 1066 3279
spec 18081 1784 18082
spec 18078 1 18083
= 1533 6
imp 18085 89
all 18086
imp 18087 89
imp 370 18088
spec 190 51 3279
spec 18089 1066 18090
mp 1073 18091 4486
mp 18076 18084 18092
mp 1789 18093 3279
mp 1537 5119 18094
mp 3324 18095 5127
intro 18096
mp 1538 5564 18097
imp 4021 89
spec 4020 1 3279
spec 1778 1 3279
spec 1777 5 18101
mp 4051 3279 17802
intro 18103
mp 17331 17393 18104
mp 1775 18102 18105
mp 409 18106 3279
mp 1526 7359 18107
intro 18108
mp 1799 4557 18109
intro 18110
mp 1802 18100 18111
intro 18112
intro 18113
mp 409 18114 7364
intro 18115
mp 1544 18116 7369
intro 18117
mp 1763 18118 3279
mp 18099 3279 18119
intro 18120
gen 18121
mp 1765 18098 18122
intro 18123
dne 18124
mp 1805 3279 18125
intro 18126
= 1066 5
= 1066 1
imp 18129 89
imp 1789 18130
spec 204 1066 3279
spec 18131 5 18132
mp 3309 18133 3279
= 1 1507
subst 3947 51 1 5127 4921
refl 1078
law 18137
subst 18135 1078 1066 18136 18138
subst 18129 1078 5 3279 18139
mp 18128 18134 18140
intro 18141
mp 1538 5564 18142
imp 615 1797
imp 18144 89
imp 18145 89
imp 1544 18146
imp 18147 89
imp 18148 89
all 18149
imp 18150 89
spec 18149 1 3279
imp 1122 1145
imp 1452 18153
spec 1584 5 15944
spec 18154 17 18155
mp 409 18156 3279
* 5 1066
= 18158 17
spec 1450 1066 3279
* 17 1066
= 18161 1
+ 5 5
* 1066 17
= 1 18164
= 18164 1
* 3418 5
* 3418 17
= 18168 1
+ 258 258
+ 7420 7420
= 18171 1
+ 5 258
+ 17 7420
= 18174 25
refl 18173
law 18176
subst 18175 258 5 9012 18177
= 18171 10793
refl 18170
law 18180
subst 18179 258 5 9012 18181
subst 18172 18173 18163 18178 18182
spec 4838 5 4844
subst 18169 18170 18163 18183 18184
= 18164 6520
refl 1507
law 18187
subst 18186 1066 3418 3439 18188
subst 18166 18167 18163 18185 18189
subst 18165 1507 18163 18190 18188
* 5 3418
* 17 3418
= 18193 1
+ 4242 4242
+ 14182 14182
= 18196 1
+ 5 4242
+ 17 14182
= 18199 25
refl 18198
law 18201
subst 18200 4242 5 4243 18202
+ 1 14182
= 18196 18204
refl 18195
law 18206
subst 18205 4242 5 4243 18207
subst 18197 18198 18163 18203 18208
* 17 257
+ 14182 70
= 18210 18211
* 127 8
+ 163 379
= 18213 18214
all 18215
spec 74 5 3279
spec 18216 51 18217
spec 18212 51 18218
subst 18194 18195 18163 18209 18219
= 18161 70
refl 18158
law 18222
subst 18221 1066 3418 3439 18223
subst 18162 18192 18163 18220 18224
subst 18162 18163 1507 18191 18225
subst 18162 1507 17 3279 18226
mp 18159 18160 18227
intro 18228
mp 1452 18157 18229
mp 300 3279 18230
spec 1782 1 3279
mp 1544 18232 3279
= 1791 127
imp 18234 89
all 18235
imp 18236 89
= 1791 142
imp 18238 89
all 18239
imp 18240 89
spec 18239 1 3279
* 1790 5
= 18243 1
* 1066 59
* 1066 69
= 18246 1
= 18246 1078
refl 18245
law 18249
subst 18248 59 17 3279 18250
subst 18247 18164 127 3279 18251
= 1 18246
* 1066 64
= 18254 18243
subst 1047 5 1066 3279 5164
* 1066 1507
= 18257 1
+ 1 1095
+ 1 18259
= 1 18243
* 4717 1
* 4717 5
= 18263 1
* 4716 1
+ 55 18265
* 4716 5
+ 258 18267
= 18268 1
+ 1 18265
+ 5 18267
= 18271 8
= 18267 1
+ 55 4836
+ 258 18167
= 18275 1
+ 1 4836
+ 5 18167
= 18278 8
= 18167 1
= 18170 1
+ 1 55
= 18173 8
refl 18282
law 18284
subst 18283 55 1 17103 18285
+ 1 258
= 18170 18287
refl 4837
law 18289
subst 18288 55 1 17103 18290
subst 18281 18282 1095 18286 18291
spec 4838 1 4844
subst 18280 4837 1095 18292 18293
refl 18277
law 18295
subst 18279 4836 1095 18294 18296
+ 1 18167
= 18275 18298
refl 18274
law 18300
subst 18299 55 1 17103 18301
subst 18276 18277 18259 18297 18302
= 18265 18274
spec 4842 3418 4843
spec 18304 1 18305
subst 18273 18274 18259 18303 18306
refl 18270
law 18308
subst 18272 18265 18259 18307 18309
+ 1 18267
= 18268 18311
refl 18266
law 18313
subst 18312 55 1 17103 18314
subst 18269 18270 18260 18310 18315
= 18262 18266
spec 4842 4716 4843
spec 18317 1 18318
subst 18264 18266 18260 18316 18319
= 18243 64
refl 1791
law 18322
subst 18321 1790 4717 4790 18323
subst 18244 18262 18260 18320 18324
subst 18261 1791 18260 18325 18323
* 3418 1095
* 3418 18163
= 18328 1
+ 1095 1095
+ 18163 1
+ 5 8
= 18331 18332
spec 22 1 10102
spec 18333 1095 18334
* 51 1095
+ 18336 18336
* 51 18163
+ 18338 18338
= 18339 1
+ 1095 18336
+ 18163 18338
= 18342 18331
= 18338 1
spec 4822 1 4823
spec 4821 1 18345
subst 18344 4837 1095 18292 18346
refl 18341
law 18348
subst 18343 18336 1095 18347 18349
+ 1 18338
= 18339 18351
refl 18337
law 18353
subst 18352 18336 1095 18347 18354
subst 18340 18341 18330 18350 18355
spec 4838 1095 4844
subst 18329 18337 18330 18356 18357
subst 18329 18330 18260 18335 18358
* 3418 1078
* 3418 1507
= 18361 4836
= 1507 1
= 1507 64
subst 18364 1066 3418 3439 18138
subst 18363 4836 1095 18294 18365
refl 18360
law 18367
subst 18362 1078 1095 18366 18368
* 1 1507
= 18257 18370
* 1066 1078
refl 18372
law 18373
subst 18371 1066 3418 3439 18374
subst 18258 18360 18327 18369 18375
subst 18258 18327 18260 18359 18376
subst 18258 18260 1791 18326 18377
subst 18255 1066 5 18256 18378
subst 18253 18245 1791 18379 18250
subst 18244 18245 127 18252 18380
mp 18234 18242 18381
intro 18382
mp 18241 3279 18383
intro 18384
gen 18385
mp 408 3279 18386
intro 18387
dne 18388
mp 18237 3279 18389
intro 18390
mp 1780 18233 18391
mp 1526 18231 18392
intro 18393
mp 4016 4557 18394
intro 18395
mp 4019 18152 18396
intro 18397
intro 18398
mp 409 18399 7364
intro 18400
mp 1544 18401 7369
intro 18402
mp 1763 18403 3279
mp 18151 3279 18404
intro 18405
gen 18406
mp 1765 18143 18407
intro 18408
dne 18409
mp 18099 3279 18410
intro 18411
gen 18412
mp 1102 3279 18413
intro 18414
dne 18415
mp 1805 3279 18416
intro 18417
mp 1769 18127 18418
intro 18419
dne 18420
intro 18421
intro 18422
gen 18423
mp 1808 18072 18424
intro 18425
intro 17229
intro 18427
gen 18428
mp 1783 18426 18429
intro 18430
imp 1122 1103
imp 4036 18432
spec 4054 5 4055
spec 18433 1 18434
mp 4051 18435 17802
mp 1145 18436 3279
mp 1103 17186 18437
intro 18438
mp 17331 17393 18439
intro 18440
intro 18441
gen 18442
gen 18443
mp 1779 18431 18444
intro 18445
mp 1103 4579 3279
mp 1099 17394 18447
intro 18448
intro 18449
gen 18450
mp 1771 18446 18451
intro 18452
imp 249 1767
all 18454
all 18455
imp 5521 1767
spec 18455 208 3279
spec 18457 1 18458
mp 5517 18459 5525
gen 18460
intro 18461
all 18457
imp 18455 18463
all 18464
imp 5535 1767
all 18466
ind 18455
mp 18467 18468 5562
spec 1580 1 3279
mp 370 3329 17166
mp 3325 18471 3388
mp 1537 18470 18472
mp 1545 18473 3279
imp 1544 1732
imp 18475 89
imp 18476 89
all 18477
imp 18478 89
imp 541 1767
spec 18480 1 3279
mp 249 18481 3279
mp 1537 5119 3279
mp 3324 18483 5127
intro 18484
mp 1538 18482 18485
imp 615 89
imp 1544 18487
imp 18488 89
imp 18489 89
all 18490
imp 18491 89
spec 18490 1 3279
mp 1452 18157 3279
mp 300 4557 18494
intro 18495
mp 18476 18493 18496
intro 18497
intro 18498
mp 409 18499 7364
intro 18500
mp 1544 18501 7369
intro 18502
mp 1763 18503 3279
mp 18492 3279 18504
intro 18505
gen 18506
mp 1765 18486 18507
intro 18508
dne 18509
intro 18510
mp 249 3279 3279
intro 18512
intro 18513
mp 1571 3279 18514
intro 18515
dne 18516
mp 249 18511 18517
intro 18518
mp 1571 3279 5122
intro 18520
dne 18521
mp 1537 18519 18522
intro 18523
mp 1572 3279 3279
intro 18525
intro 18526
mp 1574 3279 18527
intro 18528
dne 18529
mp 1572 18524 18530
intro 18531
mp 1574 3279 7361
intro 18533
dne 18534
mp 409 18532 18535
intro 18536
mp 1575 18537 3279
mp 18479 3279 18538
intro 18539
gen 18540
mp 1577 18474 18541
intro 18542
dne 18543
mp 1766 3279 18544
intro 18545
imp 92 89
imp 1544 18547
imp 18548 89
spec 1764 1 3279
mp 92 4557 15924
intro 18551
mp 18549 18550 18552
intro 18553
mp 1766 3279 18554
intro 18555
mp 1545 18546 18556
intro 18557
dne 18558
mp 1766 3279 18559
intro 18560
imp 1761 1769
imp 18562 89
spec 1764 1066 3279
mp 1761 3279 3279
subst 1103 0 1 3371 3954
mp 1103 18565 18566
intro 18567
mp 18563 18564 18568
intro 18569
mp 1766 3279 18570
intro 18571
mp 207 18561 18572
intro 18573
dne 18574
intro 18575
intro 18576
imp 1000 1767
spec 18578 1 3279
mp 541 18579 7471
intro 18580
gen 18581
mp 18455 18577 18582
intro 18583
gen 18584
intro 18585
gen 18586
mp 18465 18469 18587
mp 18456 18462 18588
mp 1768 18453 18589
intro 18590
= 8 51
imp 18592 89
all 18593
imp 18594 89
imp 1754 89
imp 18595 18596
imp 1537 18597
all 18598
= 1785 4714
imp 18600 89
all 18601
imp 18602 89
= 1785 1603
imp 18604 89
all 18605
imp 18606 89
imp 219 18596
imp 1537 18608
all 18609
imp 18610 1761
imp 18607 18611
imp 1750 18612
spec 1745 1066 3279
spec 18613 51 18614
+ 1066 0
= 18616 1066
spec 1748 0 3279
= 18616 1
= 18616 4501
refl 18616
law 18621
subst 18620 1066 3418 3439 18622
subst 18619 4766 3418 4770 18623
subst 18619 3418 1066 4911 18624
mp 18617 18618 18625
intro 18626
mp 1750 18615 18627
+ 1784 51
= 18629 4714
spec 18601 51 3279
= 18629 1
= 1 4714
subst 18633 4714 4717 4859 4856
= 18629 3415
refl 18629
law 18636
subst 18635 1784 4716 4785 18637
subst 18632 4720 4717 4744 18638
subst 18632 4717 4714 18634 18639
mp 18630 18631 18640
intro 18641
mp 18603 18628 18642
= 1533 51
imp 18644 89
all 18645
imp 18646 89
spec 196 51 3279
spec 18081 1 18082
spec 18080 51 18649
mp 1537 18650 3279
mp 18595 18651 3279
mp 18647 18648 18652
intro 18653
intro 18654
intro 18655
gen 18656
mp 18599 18643 18657
mp 1761 18591 18658
intro 18659
= 1609 142
imp 18661 89
all 18662
imp 18663 89
= 676 1603
imp 18665 89
all 18666
imp 18667 89
imp 18668 89
imp 18664 18669
imp 18670 89
imp 18671 123
all 18672
imp 18673 1732
imp 1537 18674
all 18675
imp 18676 89
imp 1660 18677
imp 18678 89
imp 1741 18679
imp 18679 1741
imp 18681 89
imp 18680 18682
spec 1730 5 3279
mp 18681 3279 3279
intro 18685
intro 18686
mp 18683 18684 18687
intro 18688
dne 18689
imp 405 18487
imp 1537 18691
spec 18692 1 3279
mp 1537 18693 3279
imp 5549 89
imp 18695 405
spec 255 5 3279
spec 18696 1 18697
imp 18671 89
all 18699
spec 1648 17 3279
= 676 142
imp 18702 89
all 18703
imp 18704 89
spec 196 127 3279
* 424 424
+ 18707 1
= 18708 142
imp 18709 89
all 18710
imp 18711 89
= 676 18707
imp 18713 89
all 18714
imp 18715 89
* 675 675
= 4094 18717
imp 18718 89
all 18719
imp 18720 89
+ 18717 1
= 18722 5
imp 18723 89
all 18724
imp 18725 89
= 4094 5
imp 18727 89
all 18728
imp 18729 89
imp 18726 18730
imp 18721 18731
= 5276 17
imp 18733 89
all 18734
imp 18735 89
= 5276 5
imp 18737 89
all 18738
imp 18739 89
imp 123 18740
imp 18736 18741
all 18742
* 183 183
spec 140 424 3279
spec 18743 18744 18745
spec 18732 127 18746
mp 18716 18747 3279
= 18708 465
imp 18749 89
all 18750
imp 18751 89
= 18722 1696
imp 18753 89
all 18754
imp 18755 89
= 1697 5
imp 18757 89
all 18758
imp 18759 89
imp 18760 18726
imp 18756 18761
* 677 677
+ 18763 1
= 18764 17
imp 18765 89
all 18766
imp 18767 89
= 18764 5
imp 18769 89
all 18770
imp 18771 89
imp 123 18772
imp 18768 18773
all 18774
* 1 1
spec 140 18744 3279
spec 18775 18776 18777
spec 18762 127 18778
= 18722 69
imp 18780 89
all 18781
imp 18782 89
imp 16643 18783
imp 16639 18784
= 4094 127
imp 18786 89
all 18787
imp 18788 89
+ 16373 1
= 18790 163
imp 18791 89
all 18792
imp 18793 89
imp 123 18794
imp 18789 18795
all 18796
= 5276 127
imp 18798 89
all 18799
imp 18800 89
* 903 17
+ 18802 1
= 18803 163
imp 18804 89
all 18805
imp 18806 89
imp 123 18807
imp 18801 18808
all 18809
all 18810
spec 172 183 3279
spec 18811 1 18812
spec 18797 183 18813
spec 18785 1 18814
imp 136 16643
imp 1669 18816
= 4094 17
imp 18818 89
all 18819
imp 18820 89
imp 123 18730
imp 18821 18822
all 18823
spec 140 183 3279
spec 18824 5 18825
spec 18817 1 18826
mp 5545 18827 3279
= 1609 490
imp 18829 89
all 18830
imp 18831 89
= 4094 1603
imp 18833 89
all 18834
imp 18835 89
imp 18836 89
imp 18832 18837
imp 18838 89
imp 18839 136
spec 18840 1 3279
mp 18671 18841 3279
mp 123 18828 18842
mp 5549 18815 18843
mp 5549 18844 18843
mp 18752 18779 18845
mp 18664 3279 3279
intro 18847
intro 18848
mp 18670 3279 18849
intro 18850
dne 18851
mp 18664 18846 18852
mp 18712 18748 18853
mp 18705 18706 18854
mp 89 3279 18855
intro 18856
gen 18857
mp 18700 18701 18858
intro 18859
dne 18860
intro 18861
mp 253 18698 18862
mp 219 18694 18863
mp 300 18864 3279
intro 18865
intro 18866
intro 18867
gen 18868
mp 18676 4488 18869
intro 18870
mp 18679 18690 18871
intro 18872
intro 18873
intro 18874
gen 18875
gen 18876
mp 1746 18660 18877
intro 18878
mp 1537 3279 5125
imp 1712 89
all 18881
spec 1648 5 3279
imp 5549 1545
imp 2350 18884
imp 1122 18885
spec 1664 5 3279
spec 18886 17 18887
mp 1452 18888 3279
mp 1660 18889 3279
= 779 183
imp 18891 89
all 18892
imp 18893 89
imp 201 5549
imp 18894 18895
spec 16646 208 16647
spec 18896 17 18897
imp 136 7466
spec 190 5 3279
spec 18899 1 18900
imp 18671 136
spec 18902 1 3279
mp 1712 18903 3279
mp 123 18901 18904
mp 188 18898 18905
imp 18671 1000
spec 1694 17 3279
mp 2350 18908 10595
spec 18907 1 18909
mp 1712 18910 3279
mp 541 18906 18911
mp 854 18890 18912
mp 2356 18913 3279
mp 89 3279 18914
intro 18915
gen 18916
mp 18882 18883 18917
intro 18918
dne 18919
intro 18920
intro 18921
intro 18922
gen 18923
mp 1722 18880 18924
intro 18925
intro 18926
mp 1726 3279 18927
mp 1537 18470 3279
mp 1545 18929 3279
imp 18839 123
all 18931
imp 18932 18487
imp 1537 18933
spec 18934 1 3279
mp 2350 10589 3279
mp 611 10587 18936
mp 10586 18937 10600
intro 18938
mp 2237 7349 18939
mp 206 18940 3379
intro 18941
mp 3331 3337 18942
mp 370 3329 18943
imp 5549 1194
spec 204 5 3279
spec 18945 17 18946
mp 854 18947 3279
subst 4077 51 1 5127 4243
subst 7342 59 5 18949 7344
subst 1193 59 17 3279 18950
mp 2187 18948 18951
intro 18952
mp 301 18953 3386
intro 18954
mp 3325 18944 18955
mp 1537 18935 18956
= 1697 142
imp 18958 89
all 18959
imp 18960 89
* 127 127
+ 18962 1
= 18963 490
imp 18964 89
all 18965
imp 18966 89
imp 18967 18840
= 1697 292
imp 18969 89
all 18970
imp 18971 89
= 1609 292
imp 18973 89
all 18974
imp 18975 89
= 5276 1603
imp 18977 89
all 18978
imp 18979 89
imp 18980 89
imp 18976 18981
imp 18982 89
imp 18983 123
imp 18972 18984
all 18985
spec 1716 127 3279
spec 18986 5 18987
spec 18968 1 18988
all 1003
imp 18990 89
= 1697 474
imp 18992 89
all 18993
imp 18994 89
= 18963 1177
imp 18996 89
all 18997
imp 18998 89
+ 1177 1
= 19000 5
imp 19001 89
all 19002
imp 19003 89
= 18963 5
imp 19005 89
all 19006
imp 19007 89
imp 19004 19008
imp 18999 19009
* 142 142
+ 19011 1
= 19012 17
imp 19013 89
all 19014
imp 19015 89
= 19012 5
imp 19017 89
all 19018
imp 19019 89
imp 123 19020
imp 19016 19021
all 19022
spec 140 465 3279
spec 19023 69 19024
spec 19010 127 19025
= 18963 1149
imp 19027 89
all 19028
imp 19029 89
imp 136 19030
imp 17256 19031
= 143 490
imp 19033 89
all 19034
imp 19035 89
= 162 1235
imp 19037 89
all 19038
imp 19039 89
imp 123 19040
imp 19036 19041
all 19042
= 9746 127
imp 19044 89
all 19045
imp 19046 89
+ 10307 1
= 19048 163
imp 19049 89
all 19050
imp 19051 89
imp 123 19052
imp 19047 19053
all 19054
all 19055
spec 172 5 3279
spec 19056 17 19057
spec 19043 5 19058
spec 19032 5 19059
imp 132 89
imp 749 89
imp 19062 489
spec 221 17 3279
spec 19063 5 19064
mp 19061 19065 3279
mp 501 19060 19066
mp 14811 19067 14837
mp 18995 19026 19068
= 69 127
= 474 1
imp 19071 19004
spec 125 69 3279
spec 19072 127 19073
mp 19070 19074 3279
mp 18991 19069 19075
mp 18961 18989 19076
mp 18671 19077 3279
intro 19078
gen 19079
mp 18673 18957 19080
mp 300 19081 7348
mp 89 3279 19082
intro 19083
all 18902
spec 18934 5 3279
mp 1660 19086 3279
= 18963 142
imp 19088 89
all 19089
imp 19090 89
= 19012 490
imp 19092 89
all 19093
imp 19094 89
imp 18839 749
imp 19095 19096
spec 18986 17 18987
spec 19097 1 19098
= 18963 474
imp 19100 89
all 19101
imp 19102 89
= 19012 1177
imp 19104 89
all 19105
imp 19106 89
imp 19004 19020
imp 19107 19108
* 490 490
+ 19110 1
= 19111 17
imp 19112 89
all 19113
imp 19114 89
= 19111 5
imp 19116 89
all 19117
imp 19118 89
imp 123 19119
imp 19115 19120
all 19121
spec 140 1696 3279
spec 19122 69 19123
spec 19109 127 19124
= 143 142
imp 19126 89
all 19127
imp 19128 89
= 19012 1149
imp 19130 89
all 19131
imp 19132 89
imp 749 19133
imp 19129 19134
= 9746 490
imp 19136 89
all 19137
imp 19138 89
= 19048 1235
imp 19140 89
all 19141
imp 19142 89
imp 123 19143
imp 19139 19144
all 19145
= 9758 127
imp 19147 89
all 19148
imp 19149 89
+ 14057 1
= 19151 163
imp 19152 89
all 19153
imp 19154 89
imp 123 19155
imp 19150 19156
all 19157
all 19158
spec 172 17 3279
spec 19159 17 19160
spec 19146 17 19161
spec 19135 5 19162
spec 107 17 3279
mp 14815 19163 19164
mp 132 19165 3279
mp 19103 19125 19166
mp 18991 19167 19075
mp 19091 19099 19168
mp 18671 19169 3279
intro 19170
gen 19171
mp 19085 19087 19172
mp 1452 19173 3279
mp 89 3279 19174
intro 19175
mp 215 19084 19176
intro 19177
dne 19178
mp 89 3279 19179
intro 19180
gen 19181
mp 408 3279 19182
intro 19183
dne 19184
intro 19185
mp 249 19186 18517
intro 19187
mp 1537 19188 18522
intro 19189
mp 1572 19190 18530
intro 19191
mp 409 19192 18535
intro 19193
mp 1575 19194 3279
mp 89 3279 19195
intro 19196
gen 19197
mp 1577 18930 19198
intro 19199
dne 19200
intro 19201
dne 19202
intro 19203
mp 1722 3279 3279
intro 19205
intro 19206
mp 1724 3279 19207
intro 19208
dne 19209
mp 1722 19204 19210
intro 19211
mp 1724 3279 5122
intro 19213
dne 19214
mp 1537 19212 19215
intro 19216
mp 1725 19217 3279
intro 19218
mp 1727 18928 19219
intro 19220
gen 19221
mp 1731 18879 19222
intro 19223
spec 255 1 3279
spec 254 5 19225
= 779 127
imp 19227 89
all 19228
imp 19229 89
spec 196 17 3279
+ 1603 1
= 19232 127
imp 19233 89
all 19234
imp 19235 89
= 676 18744
imp 19237 89
all 19238
imp 19239 89
+ 18744 1
= 19241 5
imp 19242 89
all 19243
imp 19244 89
imp 19245 16643
imp 19240 19246
* 208 208
spec 18824 19248 18825
spec 19247 17 19249
mp 1709 3279 3279
intro 19251
intro 19252
mp 1711 3279 19253
intro 19254
dne 19255
mp 1709 19250 19256
= 19232 1696
imp 19258 89
all 19259
imp 19260 89
= 19241 18962
imp 19262 89
all 19263
imp 19264 89
imp 19008 19245
imp 19265 19266
= 18708 17
imp 19268 89
all 19269
imp 19270 89
= 18708 5
imp 19272 89
all 19273
imp 19274 89
imp 123 19275
imp 19271 19276
all 19277
spec 140 19248 3279
spec 19278 465 19279
spec 19267 17 19280
= 19241 163
imp 19282 89
all 19283
imp 19284 89
imp 201 19285
imp 854 19286
= 779 142
imp 19288 89
all 19289
imp 19290 89
* 424 17
+ 19292 1
= 19293 1149
imp 19294 89
all 19295
imp 19296 89
imp 123 19297
imp 19291 19298
all 19299
* 675 17
+ 19301 1
= 19302 163
imp 19303 89
all 19304
imp 19305 89
imp 123 19306
imp 1669 19307
all 19308
all 19309
spec 172 208 3279
spec 19310 5 19311
spec 19300 208 19312
spec 19287 5 19313
mp 249 19314 3279
mp 249 19315 3279
mp 19261 19281 19316
mp 1701 19317 3279
mp 19236 19257 19318
mp 19230 19231 19319
intro 19320
mp 1570 19226 19321
intro 19322
intro 19323
gen 19324
gen 19325
gen 19326
mp 1717 19224 19327
intro 19328
imp 1712 541
imp 2350 19330
spec 1691 5 3279
spec 19331 1 19332
mp 1660 19333 3279
mp 1628 19334 3279
intro 19335
gen 19336
intro 19337
gen 19338
mp 1695 19329 19339
intro 19340
imp 413 541
spec 251 5 3279
spec 19342 1 19343
= 184 17
imp 19345 89
all 19346
imp 19347 89
spec 196 5 3279
= 1697 17
imp 19350 89
all 19351
imp 19352 89
= 184 1696
imp 19354 89
all 19355
imp 19356 89
= 779 18962
imp 19358 89
all 19359
imp 19360 89
imp 19008 5549
imp 19361 19362
spec 16646 465 16647
spec 19363 5 19364
spec 1687 5 3279
mp 1660 19366 3279
mp 19357 19365 19367
= 1697 465
imp 19369 89
all 19370
imp 19371 89
= 18963 1696
imp 19373 89
all 19374
imp 19375 89
imp 18760 19008
imp 19376 19377
spec 19023 18776 19024
spec 19378 5 19379
= 18963 69
imp 19381 89
all 19382
imp 19383 89
imp 136 19384
imp 132 19385
spec 19056 1 19057
spec 170 5 19387
spec 19386 1 19388
mp 123 19389 3279
mp 123 19390 3279
mp 19372 19380 19391
mp 1621 3279 3279
intro 19393
intro 19394
mp 1627 3279 19395
intro 19396
dne 19397
mp 1621 19392 19398
mp 19353 19368 19399
mp 19348 19349 19400
intro 19401
mp 215 19344 19402
intro 19403
intro 19404
gen 19405
gen 19406
mp 1692 19341 19407
intro 19408
= 17075 465
imp 19410 89
all 19411
imp 19412 89
spec 17094 18776 17096
mp 17083 19414 17111
= 17088 1696
imp 19416 89
all 19417
imp 19418 89
imp 18760 17092
imp 19419 19420
spec 17138 18776 17139
spec 19421 18776 19422
= 17088 69
imp 19424 89
all 19425
imp 19426 89
imp 123 19427
imp 366 19428
imp 1660 19429
spec 17158 1 17159
spec 17157 1 19431
spec 19430 1 19432
mp 1537 19433 3279
spec 4479 1 4484
mp 1073 19435 4486
mp 1537 19436 3279
mp 370 19434 19437
mp 107 19438 17168
mp 19413 19423 19439
= 18776 18776
= 465 1
imp 19442 18760
spec 125 18776 3279
spec 19443 18776 19444
refl 18776
law 19446
mp 19441 19445 19447
mp 1613 19440 19448
mp 19413 19415 19449
intro 19450
gen 19451
mp 1688 19409 19452
intro 19453
= 1671 19301
imp 19455 89
all 19456
imp 19457 89
s 7125
+ 19459 1
* 677 127
= 19460 19461
imp 19462 89
all 19463
imp 19464 89
+ 19461 1
= 19466 5
imp 19467 89
all 19468
imp 19469 89
= 19460 5
imp 19471 89
all 19472
imp 19473 89
imp 19470 19474
imp 19465 19475
= 8341 17
imp 19477 89
all 19478
imp 19479 89
= 8341 5
imp 19481 89
all 19482
imp 19483 89
imp 123 19484
imp 19480 19485
all 19486
spec 140 11427 3279
spec 19487 3341 19488
spec 19476 70 19489
+ 161 51
+ 19491 1
= 19492 19301
imp 19493 89
all 19494
imp 19495 89
= 1671 19491
imp 19497 89
all 19498
imp 19499 89
+ 7125 51
= 19460 19501
imp 19502 89
all 19503
imp 19504 89
+ 19501 1
= 19506 5
imp 19507 89
all 19508
imp 19509 89
imp 19510 19474
imp 19505 19511
spec 19487 11430 19488
spec 19512 3341 19513
= 11427 11430
= 1670 1
imp 19516 19474
spec 125 11427 3279
spec 19517 11430 19518
= 1 19491
= 19491 1
= 19491 3415
refl 11430
law 19523
subst 19522 163 8933 11837 19524
subst 19521 11448 11855 11862 19525
subst 19520 11430 11855 19526 19524
s 8933
= 1 11859
= 11859 1
+ 2265 0
s 19531
= 19532 208
add0 8933
law 19534
refl 11454
law 19536
subst 19533 11453 8933 19535 19537
addS 8933 0
law 19539
subst 19530 11454 19528 19538 19540
refl 11448
law 19542
subst 19529 11448 19528 19541 19543
= 1670 208
refl 11427
law 19546
subst 19545 163 8933 11837 19547
subst 19516 19528 11448 19544 19548
subst 19516 11448 11855 11862 19549
subst 19516 11855 11430 19527 19550
mp 19515 19519 19551
mp 19500 19514 19552
+ 161 17
+ 19554 1
= 19555 19301
imp 19556 89
all 19557
imp 19558 89
= 19492 19554
imp 19560 89
all 19561
imp 19562 89
+ 7125 127
= 19506 19564
imp 19565 89
all 19566
imp 19567 89
+ 19564 1
= 19569 5
imp 19570 89
all 19571
imp 19572 89
imp 19573 19510
imp 19568 19574
+ 6431 51
+ 19576 1
= 19577 17
imp 19578 89
all 19579
imp 19580 89
= 19577 5
imp 19582 89
all 19583
imp 19584 89
imp 123 19585
imp 19581 19586
all 19587
+ 163 5
spec 140 11430 3279
spec 19588 19589 19590
spec 19575 3341 19591
= 162 161
imp 19593 89
all 19594
imp 19595 89
+ 7125 1
= 19597 7125
imp 19598 89
all 19599
imp 19600 89
+ 7125 5
= 19506 19602
imp 19603 89
all 19604
imp 19605 89
imp 370 19606
imp 19601 19607
+ 6431 1
= 19609 6431
imp 19610 89
all 19611
imp 19612 89
+ 6431 17
+ 19614 1
= 19615 12260
imp 19616 89
all 19617
imp 19618 89
imp 123 19619
imp 19613 19620
all 19621
+ 2381 1
= 19623 127
imp 19624 89
all 19625
imp 19626 89
+ 2381 17
+ 19628 1
= 19629 150
imp 19630 89
all 19631
imp 19632 89
imp 123 19633
imp 19627 19634
all 19635
all 19636
spec 159 163 3279
spec 19637 163 19638
spec 19622 51 19639
spec 19608 5 19640
spec 107 163 3279
mp 19596 19641 19642
mp 366 19643 3279
mp 19563 19592 19644
= 19589 3341
= 19554 1
imp 19647 19573
spec 125 19589 3279
spec 19648 3341 19649
+ 5 8933
= 1 19301
= 19301 1
* 9740 5
* 9793 17
= 19655 1
+ 258 163
+ 7420 161
= 19658 1
+ 5 163
+ 17 161
= 19661 25
refl 19660
law 19663
subst 19662 163 8933 11837 19664
+ 1 161
= 19658 19666
refl 19657
law 19668
subst 19667 258 5 9012 19669
subst 19659 19660 19651 19665 19670
* 9793 1
+ 55 1151
= 19672 19673
spec 4842 127 4843
spec 19674 5 19675
subst 19656 19657 19651 19671 19676
= 19301 6520
= 675 1
= 1 9805
= 9805 1
+ 142 0
s 19682
= 19683 208
add0 127
law 19685
refl 9772
law 19687
subst 19684 9403 127 19686 19688
addS 127 0
law 19690
subst 19681 9772 424 19689 19691
refl 9769
law 19693
subst 19680 9769 424 19692 19694
subst 19679 9769 9740 10096 19695
refl 3341
law 19697
subst 19678 424 9740 19696 19698
subst 19653 19654 19651 19677 19699
subst 19652 3341 19651 19700 19698
+ 8933 5
spec 11767 5 11768
= 19554 42
refl 19589
law 19705
subst 19704 163 8933 11837 19706
subst 19647 19702 19651 19703 19707
subst 19647 19651 3341 19701 19708
mp 19646 19650 19709
mp 19559 19645 19710
mp 19496 19553 19711
mp 19458 19490 19712
= 4094 142
imp 19714 89
all 19715
imp 19716 89
= 19466 1149
imp 19718 89
all 19719
imp 19720 89
imp 136 19721
imp 19717 19722
= 5276 490
imp 19724 89
all 19725
imp 19726 89
= 18803 1235
imp 19728 89
all 19729
imp 19730 89
imp 123 19731
imp 19727 19732
all 19733
= 6570 127
imp 19735 89
all 19736
imp 19737 89
* 2058 17
+ 19739 1
= 19740 163
imp 19741 89
all 19742
imp 19743 89
imp 123 19744
imp 19738 19745
all 19746
all 19747
spec 172 424 3279
spec 19748 17 19749
spec 19734 5 19750
spec 19723 1 19751
mp 1669 19752 3279
mp 123 19753 3279
mp 19306 19713 19754
intro 19755
intro 19756
intro 19757
gen 19758
gen 19759
gen 19760
gen 19761
mp 1682 19454 19762
intro 19763
imp 1194 1545
imp 3395 19765
imp 1122 19766
spec 1655 5 3279
spec 19767 1 19768
mp 1145 19769 3279
= 51 5
spec 3933 5 3934
mp 1660 19772 3279
subst 1047 5 51 3279 5164
mp 19771 19773 19774
intro 19775
mp 1651 19770 19776
spec 18945 1 18946
mp 201 19778 3279
mp 202 19777 19779
intro 19780
intro 19781
intro 19782
gen 19783
gen 19784
mp 1665 19764 19785
intro 19786
spec 1540 5 17212
mp 1145 19788 3279
mp 1651 19789 3279
mp 119 3279 19790
intro 19791
intro 19792
intro 19793
intro 19794
gen 19795
gen 19796
mp 1656 19787 19797
intro 19798
= 1609 183
imp 19800 89
all 19801
imp 19802 89
= 12194 1603
imp 19804 89
all 19805
imp 19806 89
imp 19807 89
imp 19803 19808
imp 19809 89
imp 19810 89
all 19811
imp 19812 89
imp 1648 19813
all 19814
= 1609 0
imp 19816 89
all 19817
imp 19818 89
= 257 1603
imp 19820 89
all 19821
imp 19822 89
imp 19823 89
imp 19819 19824
imp 19825 89
imp 19826 89
all 19827
imp 19828 89
ind 1648
spec 19827 0 3279
mp 1600 19831 3279
intro 19832
mp 19829 19830 19833
= 1609 675
imp 19835 89
all 19836
imp 19837 89
= 12222 1603
imp 19839 89
all 19840
imp 19841 89
imp 19842 89
imp 19838 19843
imp 19844 89
imp 19845 89
all 19846
imp 19847 89
imp 1712 19848
spec 1644 5 3279
spec 19849 1 19850
mp 1628 19851 3279
mp 1642 3279 19852
intro 19853
gen 19854
mp 1647 3279 19855
intro 19856
dne 19857
intro 19858
gen 19859
mp 19815 19834 19860
mp 1649 19799 19861
intro 19862
= 19232 183
imp 19864 89
all 19865
imp 19866 89
* 305 305
= 12194 19868
imp 19869 89
all 19870
imp 19871 89
imp 19872 89
imp 19867 19873
imp 19874 89
spec 1640 208 3279
* 307 307
= 7 19877
imp 19878 89
all 19879
imp 19880 89
imp 19881 89
imp 19245 19882
imp 19883 89
= 8 18744
imp 19885 89
all 19886
imp 19887 89
= 1603 1
imp 19888 19889
imp 19245 19890
spec 229 19248 3279
spec 19891 6 19892
imp 12219 89
= 8 424
imp 19895 89
all 19896
imp 19897 89
imp 19894 19898
spec 255 6 3279
spec 19899 19248 19900
mp 19808 19901 3279
mp 19867 19893 19902
mp 1625 3279 3279
intro 19904
intro 19905
mp 1627 3279 19906
intro 19907
dne 19908
mp 1625 19903 19909
spec 1616 208 3279
subst 19884 19248 6 19910 19911
mp 19875 19876 19912
intro 19913
mp 1642 3279 19914
intro 19915
spec 1640 1 3279
= 25 183
imp 19918 89
all 19919
imp 19920 89
imp 136 18760
imp 1701 19922
= 18963 17
imp 19924 89
all 19925
imp 19926 89
imp 123 19008
imp 19927 19928
all 19929
spec 140 18776 3279
spec 19930 5 19931
spec 19923 6 19932
mp 1621 19933 19398
spec 117 5 3279
mp 19921 19934 19935
mp 19803 3279 19936
mp 19807 19937 3279
intro 19938
mp 19810 19917 19939
intro 19940
mp 1642 3279 19941
intro 19942
mp 19808 19916 19943
intro 19944
dne 19945
intro 19946
gen 19947
gen 19948
mp 1645 19863 19949
intro 19950
spec 107 18776 3279
mp 1613 3279 19952
spec 1607 1 3279
mp 1607 19953 19954
intro 19955
gen 19956
mp 1617 19951 19957
intro 19958
s 18776
+ 19960 1095
= 19961 19248
spec 1605 1095 3279
+ 1601 18163
= 19964 1
+ 1 18776
+ 1 19966
+ 51 19967
= 1 1603
* 257 257
* 4728 4728
= 19971 1
+ 257 19966
spec 4731 19966 11803
* 1 257
+ 4816 19975
* 5 4728
+ 10754 19977
= 19978 1
+ 257 19975
+ 4728 19977
= 19981 4729
= 19977 1
+ 52 18776
+ 4242 465
+ 1 465
= 19985 19986
refl 19984
law 19988
subst 19987 52 1 4295 19989
spec 10773 1 10775
subst 19983 19984 19966 19990 19991
refl 19980
law 19993
subst 19982 19975 19966 19992 19994
+ 1 19977
= 19978 19996
= 10754 1
= 10784 1
+ 51 55
= 10787 257
refl 20000
law 20002
subst 20001 55 1 17103 20003
= 10784 18287
refl 4817
law 20006
subst 20005 1593 51 4806 20007
subst 19999 20000 257 20004 20008
spec 4818 1 4824
subst 19998 4817 257 20009 20010
refl 19976
law 20012
subst 19997 4816 257 20011 20013
subst 19979 19980 19973 19995 20014
spec 4841 257 8951
subst 19972 19976 19973 20015 20016
subst 19972 19973 19968 19974 20017
* 257 208
* 4728 6
= 20020 4839
refl 20019
law 20022
subst 20021 208 257 4517 20023
* 1 6
= 1603 20025
refl 19248
law 20027
subst 20026 208 257 4517 20028
subst 19889 20019 19970 20024 20029
subst 19889 19970 19968 20018 20030
subst 19969 19248 19968 20031 20028
+ 51 18776
+ 20033 1095
+ 51 465
+ 20035 18163
= 20036 1
+ 18776 1095
+ 51 20038
+ 465 18163
+ 51 20040
= 20041 257
= 20040 1
+ 18776 1
+ 1 20044
+ 465 5
+ 5 20046
= 20047 8
= 1609 19986
spec 15 18776 3279
spec 20049 1 20050
refl 20045
law 20052
subst 20048 20044 19966 20051 20053
+ 465 8
+ 5 1609
= 20055 20056
+ 1696 8
+ 5 1697
= 20058 20059
all 20060
spec 34 18776 3279
spec 20061 1 20062
spec 20057 1 20063
subst 20043 20045 19967 20054 20064
refl 20039
law 20066
subst 20042 20038 19967 20065 20067
+ 20035 1
+ 51 1609
= 20069 20070
spec 4732 18776 4733
spec 20071 1095 20072
subst 20037 20039 19968 20068 20073
+ 1 18163
= 19964 20075
= 1601 1
+ 18776 51
spec 20049 51 20050
+ 465 51
= 1 20080
= 20080 1
+ 18776 0
s 20083
+ 465 0
s 20085
= 20086 208
add0 18776
law 20088
refl 20084
law 20090
subst 20087 20083 18776 20089 20091
addS 18776 0
law 20093
subst 20082 20084 19960 20092 20094
refl 20078
law 20096
subst 20081 20078 19960 20095 20097
subst 20077 20078 20033 20079 20098
refl 19961
law 20100
subst 20076 19960 20033 20099 20101
subst 19965 20034 19968 20074 20102
subst 19965 19968 19248 20032 20103
mp 19962 19963 20104
intro 20105
gen 20106
mp 1608 19959 20107
intro 20108
+ 1587 0
= 20110 0
spec 1590 0 3279
= 20110 1
= 20110 4501
mul0 0
law 20115
refl 20110
law 20117
subst 20114 1587 0 20116 20118
subst 20113 3995 0 4000 20119
mp 20111 20112 20120
intro 20121
mp 1592 3279 20122
= 3426 1593
spec 1595 0 3279
= 3426 1
= 1 1593
refl 1593
law 20128
subst 20127 1593 51 4806 20129
subst 20126 51 1593 20130 3430
mp 20124 20125 20131
intro 20132
mp 1597 20123 20133
intro 20134
mp 1600 20109 20135
intro 20136
= 14741 17
spec 4411 59 3279
* 490 69
= 20140 1
* 10307 5
= 20142 1
= 20142 64
refl 14511
law 20145
subst 20144 1149 127 3279 20146
subst 20143 379 17 3279 20147
= 1 20142
* 490 70
= 14466 20150
spec 6427 5 6428
spec 20151 1 20152
subst 20149 14511 14741 20153 20146
subst 20141 14511 17 20148 20154
mp 20138 20139 20155
intro 20156
mp 4413 3279 20157
intro 20158
gen 20159
mp 382 3279 20160
intro 20161
dne 20162
mp 6527 3279 20163
intro 20164
gen 20165
mp 382 3279 20166
intro 20167
dne 20168
intro 20169
intro 20170
gen 20171
gen 20172
gen 20173
mp 1586 20137 20174
intro 20175
spec 1557 1 3279
mp 1537 20177 3279
mp 1545 20178 3279
imp 541 89
imp 1537 20180
imp 20181 89
imp 20182 89
imp 300 20183
imp 20184 89
imp 20185 89
all 20186
imp 20187 89
spec 20186 1 3279
spec 1567 5 7338
mp 409 20190 3279
= 0 5
spec 5725 5 5726
mp 1660 4487 3279
mp 366 20193 20194
mp 20192 20195 5165
intro 20196
mp 1565 20191 20197
mp 206 20198 3379
intro 20199
mp 3331 3337 20200
mp 370 3329 20201
mp 3325 20202 3388
mp 1537 3279 20203
spec 225 1 3279
spec 224 5 20205
mp 1565 5158 20197
mp 219 20206 20207
mp 1546 20208 3279
mp 249 20204 20209
intro 20210
mp 1572 7359 20211
intro 20212
mp 1575 20189 20213
intro 20214
intro 20215
mp 1546 3279 3279
intro 20217
intro 20218
mp 1548 3279 20219
intro 20220
dne 20221
mp 1546 20216 20222
intro 20223
mp 1538 3279 3279
intro 20225
intro 20226
mp 1548 3279 20227
intro 20228
dne 20229
mp 1538 20224 20230
intro 20231
mp 1549 3279 3279
intro 20233
intro 20234
mp 1551 3279 20235
intro 20236
dne 20237
mp 1549 20232 20238
intro 20239
mp 1551 3279 7361
intro 20241
dne 20242
mp 409 20240 20243
intro 20244
mp 1552 20245 3279
mp 20188 3279 20246
intro 20247
gen 20248
mp 1554 20179 20249
intro 20250
dne 20251
intro 20252
intro 20253
gen 20254
mp 1581 20176 20255
intro 20256
mp 206 3279 5188
intro 20258
intro 20259
intro 20260
gen 20261
gen 20262
mp 1569 20257 20263
intro 20264
subst 8893 48 5 3279 8896
subst 1193 48 0 8894 20266
mp 995 3279 20267
intro 20268
gen 20269
mp 1561 3279 20270
intro 20271
dne 20272
intro 20273
gen 20274
mp 1564 20265 20275
intro 20276
imp 1047 89
imp 20278 89
imp 1538 20279
imp 20280 89
imp 20281 89
imp 300 20282
imp 20283 89
imp 20284 89
all 20285
imp 20286 89
spec 20285 1 3279
mp 1546 20225 3279
intro 20289
mp 1549 7359 20290
intro 20291
mp 1552 20288 20292
intro 20293
mp 20287 3279 20294
intro 20295
dne 20296
intro 20297
intro 20298
gen 20299
mp 1541 5120 20300
intro 20301
mp 1544 3279 20302
intro 20303
dne 20304
intro 20305
intro 20306
gen 20307
mp 1558 20277 20308
intro 20309
imp 1067 206
+ 1507 1
= 20312 17
imp 20313 89
imp 1077 20314
imp 20315 89
imp 20316 89
all 20317
imp 20318 89
imp 1073 20319
imp 20320 89
imp 20311 20321
imp 20322 89
imp 20323 89
all 20324
spec 1026 1 3279
spec 1025 1066 20326
= 17 1508
spec 17264 5 3279
+ 18164 51
= 1 20330
= 20330 1
imp 1067 995
+ 18164 1
= 20334 127
imp 20335 89
imp 1077 20336
imp 20337 89
imp 20338 89
all 20339
imp 20340 89
imp 1073 20341
imp 20342 89
imp 20333 20343
imp 20344 89
imp 1067 994
* 1066 127
+ 20347 1
= 20348 142
imp 20349 89
imp 1077 20350
imp 20351 89
imp 20352 89
all 20353
imp 20354 89
imp 1073 20355
imp 20356 89
imp 20346 20357
imp 20358 89
imp 17893 20335
imp 20359 20360
= 20334 490
imp 20362 89
imp 1077 20363
imp 20364 89
imp 20365 89
all 20366
imp 20367 89
imp 1073 20368
imp 20369 89
imp 20333 20370
imp 20371 89
imp 1067 2948
= 1079 490
imp 20374 89
all 20375
imp 20376 89
imp 20377 89
imp 1077 20378
imp 20379 89
imp 1073 20380
imp 20381 89
imp 20373 20382
imp 20383 89
= 20312 142
imp 20384 20385
imp 20372 20386
all 20387
= 1001 292
imp 20389 89
imp 1000 20390
imp 20391 89
imp 20392 89
all 20393
imp 20394 89
imp 611 20395
imp 20396 89
imp 996 20397
imp 20398 89
imp 994 4403
= 1030 292
imp 20401 89
all 20402
imp 20403 89
imp 20404 89
imp 541 20405
imp 20406 89
imp 611 20407
imp 20408 89
imp 20400 20409
imp 20410 89
= 980 490
imp 20411 20412
imp 20399 20413
all 20414
all 20415
spec 1216 17 3279
spec 20416 1066 20417
spec 20388 5 20418
spec 20361 1 20419
mp 20345 20420 3279
mp 17874 20421 3279
= 20330 20334
subst 1068 1 51 17910 3370
refl 1508
law 20425
subst 20423 51 1 20424 20426
subst 20332 20312 17 20422 20427
subst 20331 1508 17 20428 20426
mp 20328 20329 20429
intro 20430
mp 17266 3279 20431
intro 20432
gen 20433
mp 17876 17881 20434
intro 20435
dne 20436
mp 1775 3279 20437
intro 20438
gen 20439
mp 20325 20327 20440
intro 20441
dne 20442
intro 20443
mp 1527 3279 20444
subst 1047 5 1522 3279 5164
spec 1520 1 3279
subst 1498 1522 5 20446 20447
mp 17331 3279 20448
intro 20449
gen 20450
mp 1525 3279 20451
intro 20452
dne 20453
intro 20454
mp 1528 20445 20455
intro 20456
gen 20457
mp 1532 20310 20458
intro 20459
spec 1514 1 3279
imp 1519 1513
imp 1513 1519
imp 20463 89
imp 20462 20464
spec 1108 1522 3279
mp 20462 3279 3279
intro 20467
intro 20468
mp 20465 20466 20469
intro 20470
dne 20471
mp 1519 20472 3279
mp 1513 20461 20473
intro 20474
gen 20475
mp 1521 20460 20476
intro 20477
= 1078 20330
imp 20479 89
spec 1511 5 3279
spec 20480 1 20481
mp 1509 20482 3279
mp 89 3279 20483
intro 20484
gen 20485
mp 1511 3279 20486
intro 20487
dne 20488
intro 20489
gen 20490
mp 1515 20478 20491
intro 20492
imp 219 89
s 20330
+ 20495 1
= 20496 20330
imp 20497 89
all 20498
imp 20499 89
spec 196 1508 3279
+ 20330 1
= 20502 20330
imp 20503 89
all 20504
imp 20505 89
+ 20347 51
s 20507
+ 20508 1
= 20509 20507
imp 20510 89
all 20511
imp 20512 89
+ 20507 1
= 20514 5
imp 20515 89
all 20516
imp 20517 89
= 20509 5
imp 20519 89
all 20520
imp 20521 89
imp 20518 20522
imp 20513 20523
* 1066 142
+ 20525 51
s 20526
+ 20527 1
= 20528 17
imp 20529 89
all 20530
imp 20531 89
= 20528 5
imp 20533 89
all 20534
imp 20535 89
imp 123 20536
imp 20532 20537
all 20538
s 1508
spec 140 20540 3279
spec 20539 1508 20541
spec 20524 1508 20542
* 1066 183
+ 20544 1
= 20545 20330
imp 20546 89
all 20547
imp 20548 89
= 20496 20544
imp 20550 89
all 20551
imp 20552 89
* 1066 424
= 20509 20554
imp 20555 89
all 20556
imp 20557 89
+ 20554 1
= 20559 5
imp 20560 89
all 20561
imp 20562 89
imp 20563 20522
imp 20558 20564
* 1066 6
spec 20539 20566 20541
spec 20565 1508 20567
= 20540 20566
= 20495 1
imp 20570 20522
spec 125 20540 3279
spec 20571 20566 20572
+ 51 18163
+ 51 20574
= 1 20544
= 20544 1
* 3418 4728
* 3418 8227
= 20579 1
+ 4728 4728
+ 8227 8227
= 20582 1
+ 5 4728
+ 51 20584
+ 17 8227
+ 51 20586
= 20587 257
spec 10866 5 10867
refl 20585
law 20590
subst 20588 20584 20574 20589 20591
spec 10750 4728 10751
subst 20583 20585 20575 20592 20593
+ 10754 10754
+ 10757 10757
= 20596 1
+ 4728 10754
+ 8227 10757
= 20599 10748
refl 20598
law 20601
subst 20600 10754 4728 10800 20602
+ 1 10757
= 20596 20604
refl 20595
law 20606
subst 20605 10754 4728 10800 20607
subst 20597 20598 20581 20603 20608
spec 4838 4728 4844
subst 20580 20595 20581 20609 20610
subst 20580 20581 20575 20594 20611
* 3418 6
* 3418 183
= 20614 4836
refl 20613
law 20616
subst 20615 6 4728 8272 20617
= 20544 10704
refl 20566
law 20620
subst 20619 1066 3418 3439 20621
subst 20577 20613 20578 20618 20622
subst 20577 20578 20575 20612 20623
subst 20576 20566 20575 20624 20621
+ 20574 51
+ 17 17
+ 51 20627
+ 20628 51
= 20629 1
+ 18163 51
+ 51 20631
+ 20627 51
+ 51 20633
= 20634 257
= 20633 1
+ 5 4498
+ 17 8255
= 20638 25
refl 20637
law 20640
subst 20639 4498 4728 8254 20641
+ 20627 1
+ 17 25
= 20643 20644
= 174 10737
all 20646
spec 23 5 3279
spec 20647 5 20648
spec 20645 51 20649
subst 20636 20637 20584 20642 20650
subst 20636 20584 20574 20589 20651
refl 20632
law 20653
subst 20635 20631 20574 20652 20654
+ 20628 1
+ 51 20643
= 20656 20657
spec 4732 18163 4733
spec 20658 51 20659
subst 20630 20632 20575 20655 20660
s 20574
= 1 20629
+ 20574 0
s 20664
+ 20628 0
s 20666
= 20667 208
add0 20574
law 20669
refl 20665
law 20671
subst 20668 20664 20574 20670 20672
addS 20574 0
law 20674
subst 20630 20665 20662 20673 20675
refl 20626
law 20677
subst 20663 20626 20662 20676 20678
= 20495 208
= 20330 3415
subst 20681 1507 18163 18190 20426
subst 20332 20631 20574 20652 20682
refl 20540
law 20684
subst 20680 1508 20574 20683 20685
subst 20570 20662 20626 20679 20686
subst 20570 20626 20575 20661 20687
subst 20570 20575 20566 20625 20688
mp 20569 20573 20689
mp 20553 20568 20690
= 20312 20330
imp 20692 89
all 20693
imp 20694 89
= 20545 1507
imp 20696 89
all 20697
imp 20698 89
= 20559 18164
imp 20700 89
all 20701
imp 20702 89
= 20334 5
imp 20704 89
all 20705
imp 20706 89
imp 20707 20563
imp 20703 20708
* 1066 675
+ 20710 1
= 20711 17
imp 20712 89
all 20713
imp 20714 89
= 20711 5
imp 20716 89
all 20717
imp 20718 89
imp 123 20719
imp 20715 20720
all 20721
spec 140 20566 3279
spec 20722 1078 20723
spec 20709 1508 20724
= 20559 1507
imp 20726 89
all 20727
imp 20728 89
imp 5549 20729
imp 1750 20730
= 20334 1507
imp 20732 89
all 20733
imp 20734 89
imp 123 20735
imp 1750 20736
all 20737
= 20334 163
imp 20739 89
all 20740
imp 20741 89
imp 123 20742
imp 2350 20743
all 20744
all 20745
spec 172 1066 3279
spec 20746 1066 20747
spec 20738 6 20748
spec 20731 1 20749
mp 1750 20750 3936
spec 251 1 3279
spec 250 5 20752
mp 20494 20753 3279
mp 201 20751 20754
mp 20699 20725 20755
imp 18363 20707
spec 125 1078 3279
spec 20757 1508 20758
mp 1509 20759 3279
mp 20695 20756 20760
mp 20549 20691 20761
mp 20500 20543 20762
spec 107 1508 3279
mp 20506 20763 20764
mp 20500 20501 20765
mp 89 3279 20766
intro 20767
s 18164
+ 20769 1
= 20770 18164
imp 20771 89
all 20772
imp 20773 89
spec 196 1507 3279
= 20334 18164
imp 20776 89
all 20777
imp 20778 89
s 20347
+ 20780 1
= 20781 20347
imp 20782 89
all 20783
imp 20784 89
= 20348 5
imp 20786 89
all 20787
imp 20788 89
= 20781 5
imp 20790 89
all 20791
imp 20792 89
imp 20789 20793
imp 20785 20794
s 20525
+ 20796 1
= 20797 17
imp 20798 89
all 20799
imp 20800 89
= 20797 5
imp 20802 89
all 20803
imp 20804 89
imp 123 20805
imp 20801 20806
all 20807
spec 140 3242 3279
spec 20808 1507 20809
spec 20795 1507 20810
= 20312 18164
imp 20812 89
all 20813
imp 20814 89
= 20770 1507
imp 20816 89
all 20817
imp 20818 89
= 20781 18164
imp 20820 89
all 20821
imp 20822 89
imp 20707 20793
imp 20823 20824
spec 20808 1078 20809
spec 20825 1507 20826
= 3242 1078
= 20769 1
imp 20829 20793
spec 125 3242 3279
spec 20830 1078 20831
subst 18135 1078 1508 3279 18138
subst 20331 1508 20574 20683 20426
s 18163
= 1 20633
+ 18163 0
s 20837
+ 20627 0
s 20839
= 20840 208
add0 18163
law 20842
refl 20838
law 20844
subst 20841 20837 18163 20843 20845
addS 18163 0
law 20847
subst 20636 20838 20835 20846 20848
refl 20631
law 20850
subst 20836 20631 20835 20849 20851
= 20769 208
refl 3242
law 20854
subst 20853 1507 18163 18190 20855
subst 20829 20835 20631 20852 20856
subst 20829 20631 20574 20652 20857
subst 20829 20574 1508 20834 20858
subst 20829 1508 1078 20833 20859
mp 20828 20832 20860
mp 20819 20827 20861
spec 20738 1 20748
spec 20737 5 20863
mp 1750 20864 3936
mp 219 20865 3279
mp 20815 20862 20866
mp 20774 20811 20867
spec 107 1507 3279
mp 20779 20868 20869
mp 20774 20775 20870
mp 89 3279 20871
intro 20872
mp 20494 20768 20873
intro 20874
dne 20875
intro 20876
gen 20877
gen 20878
mp 1512 20493 20879
intro 20880
imp 17874 1091
spec 1093 5 3279
spec 20882 1 20883
mp 1090 20884 3279
imp 206 4051
imp 4051 206
imp 20887 89
imp 20886 20888
imp 206 4036
imp 4036 206
imp 20891 89
imp 20890 20892
imp 20893 89
imp 17874 20894
imp 206 4208
imp 4208 206
imp 20897 89
imp 20896 20898
imp 20899 89
imp 1482 20900
all 20901
spec 1460 5 3279
spec 20902 1066 20903
spec 20895 1 20904
mp 1090 20905 3279
mp 20886 3279 3279
intro 20907
intro 20908
mp 20889 20906 20909
intro 20910
dne 20911
mp 206 20912 3279
mp 4051 17814 20913
mp 1831 3279 20914
intro 20915
mp 207 20885 20916
intro 20917
gen 20918
intro 20919
mp 1501 3279 20920
= 0 51
= 257 51
imp 20923 89
all 20924
imp 20925 89
spec 5725 51 5726
spec 361 0 3279
mp 20926 20927 20928
spec 17936 1 3279
mp 1090 20930 3279
imp 17874 206
all 20932
imp 1831 20933
imp 20933 1831
imp 20935 89
imp 20934 20936
spec 1496 5 3279
mp 20934 3279 3279
intro 20939
intro 20940
mp 20937 20938 20941
intro 20942
dne 20943
mp 1831 20944 3279
spec 20932 1 20945
mp 1090 20946 3279
subst 1068 1 0 20947 3370
subst 3330 1 51 20931 20948
mp 20922 20929 20949
mp 89 3279 20950
intro 20951
gen 20952
mp 17934 17935 20953
intro 20954
dne 20955
intro 20956
intro 20957
mp 1502 20921 20958
intro 20959
gen 20960
mp 1506 20881 20961
intro 20962
imp 1060 206
all 20964
imp 370 20965
imp 15274 20966
spec 1488 1 3279
spec 1487 0 20968
spec 20967 1066 20969
mp 17764 20970 17827
= 3418 1066
spec 1071 51 3279
mp 20972 20973 4911
intro 20974
mp 1073 20971 20975
intro 20976
mp 1492 3279 20977
spec 20932 1 3279
mp 1090 20979 3279
subst 17552 1 0 20980 17968
mp 17774 3279 20981
intro 20982
gen 20983
mp 17934 17935 20984
intro 20985
dne 20986
mp 17764 17767 20987
mp 1103 4579 20988
intro 20989
mp 1493 20978 20990
intro 20991
gen 20992
mp 1497 20963 20993
intro 20994
imp 1000 119
imp 2192 20996
imp 1320 20997
all 20998
spec 1310 5 3279
spec 20999 1 21000
spec 1308 17 21001
= 15301 1218
imp 21003 89
all 21004
imp 21005 89
imp 21006 89
all 21007
imp 21008 89
+ 292 1151
= 1150 21010
imp 21011 89
all 21012
imp 21013 89
imp 21014 89
all 21015
imp 21016 89
+ 292 1149
= 21018 1152
imp 21019 89
all 21020
imp 21021 89
imp 21022 89
all 21023
imp 21024 89
imp 21025 1159
imp 21017 21026
+ 127 1393
= 21028 15355
imp 21029 89
all 21030
imp 21031 89
imp 21032 89
all 21033
imp 21034 89
= 15152 15355
imp 21036 89
all 21037
imp 21038 89
imp 21039 89
all 21040
imp 21041 89
imp 21035 21042
imp 15590 21043
all 21044
all 21045
spec 1332 5 3279
spec 21046 1 21047
spec 1330 127 21048
spec 21027 17 21049
imp 994 2948
= 1030 490
imp 21052 89
all 21053
imp 21054 89
imp 21055 89
imp 541 21056
imp 21057 89
imp 611 21058
imp 21059 89
imp 21051 21060
imp 21061 89
= 1160 21010
imp 21063 89
all 21064
imp 21065 89
imp 21066 89
all 21067
imp 21068 89
imp 21062 21069
imp 995 4403
= 1049 292
imp 21072 89
all 21073
imp 21074 89
imp 21075 89
imp 249 21076
imp 21077 89
imp 366 21078
imp 21079 89
imp 21071 21080
imp 21081 89
+ 636 379
= 1133 21083
imp 21084 89
all 21085
imp 21086 89
imp 21087 89
all 21088
imp 21089 89
imp 21082 21090
all 21091
spec 1228 127 3279
spec 21092 5 21093
spec 21070 1 21094
mp 1482 21095 3279
mp 15346 21050 21096
mp 21009 21097 3279
mp 1225 21002 21098
mp 1479 3279 3279
intro 21100
intro 21101
mp 1481 3279 21102
intro 21103
dne 21104
= 257 424
imp 21106 89
all 21107
imp 21108 89
= 257 675
imp 21110 89
all 21111
imp 21112 89
imp 16643 370
imp 21113 21114
spec 4482 183 4483
spec 21115 5 21116
imp 112 361
spec 190 0 3279
spec 21118 17 21119
mp 14947 21120 14949
mp 21109 21117 21121
mp 5545 21122 3279
mp 366 21105 21123
mp 1477 21124 18514
intro 21125
dne 21126
mp 249 21099 21127
mp 5545 21128 3279
intro 21129
gen 21130
intro 21131
intro 21132
gen 21133
gen 21134
gen 21135
mp 1489 20995 21136
intro 21137
= 15292 1134
imp 21139 89
all 21140
imp 21141 89
imp 21142 89
all 21143
imp 21144 89
+ 0 1151
= 1160 21146
imp 21147 89
all 21148
imp 21149 89
imp 21150 89
all 21151
imp 21152 89
imp 21153 1122
spec 1147 5 3279
spec 21154 17 21155
+ 17 1235
= 21157 1248
imp 21158 89
all 21159
imp 21160 89
imp 21161 89
all 21162
imp 21163 89
imp 1320 21164
all 21165
spec 1171 5 3279
spec 21166 1 21167
spec 1169 17 21168
+ 490 1151
= 1160 21170
imp 21171 89
all 21172
imp 21173 89
imp 21174 89
all 21175
imp 21176 89
imp 1041 21177
spec 15250 5 15251
spec 21178 1 21179
mp 1060 21180 3279
mp 1225 21169 21181
subst 15332 1 0 3279 21182
mp 21145 21156 21183
intro 21184
mp 1453 3279 21185
imp 994 206
= 1030 0
imp 21188 89
all 21189
imp 21190 89
imp 21191 89
imp 541 21192
imp 21193 89
imp 611 21194
imp 21195 89
imp 21187 21196
imp 21197 89
imp 21198 89
all 21199
imp 1445 89
all 21201
imp 21202 89
spec 1064 0 3279
spec 21203 5 21204
imp 2186 206
+ 1151 5
= 21207 0
imp 21208 89
all 21209
imp 21210 89
imp 21211 89
imp 1000 21212
imp 21213 89
imp 485 21214
imp 21215 89
imp 21206 21216
imp 21217 89
imp 21218 206
spec 1447 17 3279
spec 21219 1 21220
mp 21198 21221 3279
= 15318 21146
imp 21223 89
all 21224
imp 21225 89
imp 21226 89
all 21227
imp 21228 89
imp 21229 119
imp 119 21229
imp 21231 89
imp 21230 21232
= 17 142
imp 2186 21234
+ 1151 127
= 21236 490
imp 21237 89
all 21238
imp 21239 89
imp 21240 89
imp 19291 21241
imp 21242 89
imp 485 21243
imp 21244 89
imp 21235 21245
imp 21246 89
+ 292 1235
+ 0 1238
= 21248 21249
imp 21250 89
all 21251
imp 21252 89
imp 21253 89
all 21254
imp 21255 89
imp 21256 1193
imp 1193 21256
imp 21258 89
imp 21257 21259
imp 21260 89
imp 21218 21261
imp 21247 21262
= 5 490
imp 1361 21264
= 1368 292
imp 21266 89
all 21267
imp 21268 89
imp 21269 89
imp 629 21270
imp 21271 89
imp 1367 21272
imp 21273 89
imp 21265 21274
imp 21275 89
imp 1361 206
= 1381 0
imp 21278 89
all 21279
imp 21280 89
imp 21281 89
imp 1186 21282
imp 21283 89
imp 1367 21284
imp 21285 89
imp 21277 21286
imp 21287 89
+ 636 1393
+ 0 1395
= 21289 21290
imp 21291 89
all 21292
imp 21293 89
imp 21294 89
all 21295
imp 21296 89
imp 21297 119
imp 119 21297
imp 21299 89
imp 21298 21300
imp 21301 89
imp 21288 21302
imp 21276 21303
all 21304
= 5 292
imp 5717 21306
= 15005 636
imp 21308 89
all 21309
imp 21310 89
imp 21311 89
imp 797 21312
imp 21313 89
imp 5724 21314
imp 21315 89
imp 21307 21316
imp 21317 89
imp 5717 1047
+ 1395 5
= 21320 127
imp 21321 89
all 21322
imp 21323 89
imp 21324 89
imp 11040 21325
imp 21326 89
imp 5724 21327
imp 21328 89
imp 21319 21329
imp 21330 89
+ 804 6488
= 21332 15591
imp 21333 89
all 21334
imp 21335 89
imp 21336 89
all 21337
imp 21338 89
imp 21339 119
imp 119 21339
imp 21341 89
imp 21340 21342
imp 21343 89
imp 21331 21344
imp 21318 21345
all 21346
all 21347
imp 15037 1362
= 15043 142
imp 21350 89
all 21351
imp 21352 89
imp 21353 89
imp 1965 21354
imp 21355 89
imp 15042 21356
imp 21357 89
imp 21349 21358
imp 21359 89
imp 15037 1047
+ 6080 5
= 21362 127
imp 21363 89
all 21364
imp 21365 89
imp 21366 89
imp 11134 21367
imp 21368 89
imp 15042 21369
imp 21370 89
imp 21361 21371
imp 21372 89
+ 490 6444
+ 142 6108
= 21374 21375
imp 21376 89
all 21377
imp 21378 89
imp 21379 89
all 21380
imp 21381 89
imp 21382 119
imp 119 21382
imp 21384 89
imp 21383 21385
imp 21386 89
imp 21373 21387
imp 21360 21388
all 21389
all 21390
all 21391
spec 1414 17 3279
spec 21392 127 21393
spec 21348 0 21394
spec 21305 5 21395
spec 21263 1 21396
mp 1428 21397 3279
mp 21198 21398 3279
mp 21230 3279 3279
intro 21400
intro 21401
mp 21233 21399 21402
intro 21403
dne 21404
= 21157 21249
imp 21406 89
all 21407
imp 21408 89
imp 21409 89
all 21410
imp 21411 89
imp 1847 21412
spec 1267 17 3279
spec 21413 127 21414
mp 2250 21415 3279
mp 21229 21405 21416
subst 1193 1 0 21222 21417
mp 995 3279 21418
intro 21419
gen 21420
mp 21200 21205 21421
intro 21422
dne 21423
intro 21424
mp 1454 21186 21425
intro 21426
intro 21427
gen 21428
gen 21429
gen 21430
mp 1461 21138 21431
intro 21432
imp 995 18046
+ 70 0
= 21435 0
imp 21436 89
all 21437
imp 21438 89
imp 21439 89
imp 366 21440
imp 21441 89
imp 366 21442
imp 21443 89
imp 21434 21444
imp 21445 89
= 1417 0
imp 21447 89
all 21448
imp 21449 89
imp 21450 89
imp 854 21451
imp 21452 89
imp 611 21453
imp 21454 89
imp 996 21455
imp 21456 89
imp 21198 119
imp 21457 21458
imp 2186 995
= 2193 0
imp 21461 89
all 21462
imp 21463 89
imp 21464 89
imp 2192 21465
imp 21466 89
imp 485 21467
imp 21468 89
imp 21460 21469
imp 21470 89
imp 21218 119
imp 21471 21472
all 21473
all 21459
all 21475
spec 1433 0 3279
spec 21476 5 21477
spec 21474 1 21478
spec 21459 0 21479
mp 1445 21480 3279
mp 21434 3279 18059
mp 366 3279 3279
+ 10530 0
= 21484 0
spec 21437 0 3279
+ 10531 0
= 21487 1
= 21487 4501
refl 21484
law 21490
subst 21489 10530 0 10534 21491
subst 21488 3995 0 4000 21492
mp 21485 21486 21493
intro 21494
mp 21439 21483 21495
intro 21496
intro 21497
mp 21443 21482 21498
intro 21499
mp 21446 21481 21500
intro 21501
gen 21502
gen 21503
mp 1448 21433 21504
intro 21505
imp 19291 1419
imp 21507 89
= 2193 490
imp 21509 89
all 21510
imp 21511 89
imp 21512 89
imp 2192 21513
imp 21514 89
imp 1176 21510
imp 21516 89
imp 16227 89
imp 119 21518
= 676 490
imp 21520 89
all 21521
imp 21522 89
+ 1149 127
= 21524 490
imp 21525 89
imp 21523 21526
imp 21527 89
= 4094 292
imp 21529 89
all 21530
imp 21531 89
+ 10307 142
= 21533 292
imp 21534 89
imp 21532 21535
imp 21536 89
+ 1235 1
= 21538 292
imp 21539 89
imp 11040 21540
imp 21541 89
imp 5484 89
imp 37 21543
imp 21544 89
imp 21542 21545
imp 21537 21546
= 5276 636
imp 21548 89
all 21549
imp 21550 89
* 292 127
+ 21552 490
= 21553 636
imp 21554 89
imp 21551 21555
imp 21556 89
+ 1393 1
= 21558 636
imp 21559 89
imp 11134 21560
imp 21561 89
= 490 1
imp 21563 89
imp 1192 21564
imp 21565 89
imp 21562 21566
imp 21557 21567
all 21568
* 636 142
+ 21570 17
= 21571 804
imp 21572 89
imp 16628 21573
imp 21574 89
= 7 804
imp 21576 89
all 21577
imp 21578 89
+ 6488 1
= 21580 804
imp 21581 89
imp 21579 21582
imp 21583 89
= 142 5
imp 21585 1194
imp 21586 89
imp 21584 21587
imp 21575 21588
all 21589
all 21590
= 779 837
imp 21592 89
all 21593
imp 21594 89
+ 6768 17
= 21596 837
imp 21597 89
imp 21595 21598
imp 21599 89
= 7 837
imp 21601 89
all 21602
imp 21603 89
+ 6444 1
= 21605 837
imp 21606 89
imp 21604 21607
imp 21608 89
imp 21609 1196
imp 21600 21610
all 21611
all 21612
all 21613
= 1178 2363
imp 21615 89
imp 1176 21616
imp 21617 89
= 1187 2363
imp 21619 89
imp 1186 21620
imp 21621 89
imp 21622 1196
imp 21618 21623
all 21624
all 21625
all 21626
all 21627
spec 1203 490 3279
spec 21628 142 21629
spec 21614 5 21630
spec 21591 127 21631
spec 21569 1 21632
spec 21547 17 21633
mp 21528 21634 3279
mp 21517 21635 3279
mp 16227 3279 3279
intro 21637
intro 21638
mp 21519 21636 21639
intro 21640
dne 21641
intro 21642
mp 1176 3279 3279
mp 21509 21644 3279
intro 21645
mp 21517 21643 21646
mp 16227 3279 21647
intro 21648
gen 21649
mp 21511 3279 21650
intro 21651
dne 21652
intro 21653
mp 21512 3279 3279
intro 21655
intro 21656
mp 21514 3279 21657
intro 21658
dne 21659
mp 21512 21654 21660
intro 21661
mp 2192 3279 3279
intro 21663
intro 21664
mp 21514 3279 21665
intro 21666
dne 21667
mp 2192 21662 21668
intro 21669
imp 2186 15003
imp 485 21515
imp 21672 89
imp 21671 21673
mp 21672 3279 3279
intro 21675
intro 21676
mp 21674 3279 21677
intro 21678
dne 21679
= 0 127
imp 21681 89
= 2 142
imp 21683 89
all 21684
imp 21685 89
spec 3333 127 3334
spec 112 127 3279
mp 21686 21687 21688
subst 206 0 127 3279 3378
mp 2186 3279 21690
intro 21691
mp 21682 21689 21692
mp 485 21680 21693
mp 21515 21670 21694
intro 21695
mp 19291 3279 3279
mp 1418 21697 3279
intro 21698
mp 21508 21696 21699
mp 37 3279 21700
intro 21701
gen 21702
mp 1420 3279 21703
intro 21704
dne 21705
intro 21706
mp 1421 3279 3279
intro 21708
intro 21709
mp 1423 3279 21710
intro 21711
dne 21712
mp 1421 21707 21713
intro 21714
mp 854 3279 3279
intro 21716
intro 21717
mp 1423 3279 21718
intro 21719
dne 21720
mp 854 21715 21721
intro 21722
mp 1425 3279 3279
intro 21724
intro 21725
mp 1427 3279 21726
intro 21727
dne 21728
mp 611 21729 14954
mp 1424 21723 21730
mp 119 3279 21731
intro 21732
mp 1029 3279 3279
intro 21734
intro 21735
mp 1040 3279 21736
intro 21737
dne 21738
mp 994 21739 3279
subst 1068 1 127 21740 3370
mp 1416 3279 3279
intro 21742
intro 21743
mp 1427 3279 21744
intro 21745
dne 21746
mp 994 21747 3279
subst 1193 127 1 21741 21748
mp 119 3279 21749
intro 21750
mp 2237 21733 21751
intro 21752
dne 21753
intro 21754
intro 21755
gen 21756
gen 21757
gen 21758
gen 21759
mp 1434 21506 21760
intro 21761
+ 142 6488
= 21763 15370
imp 21764 89
all 21765
imp 21766 89
imp 21767 89
all 21768
imp 21769 89
= 779 292
imp 21771 89
all 21772
imp 21773 89
imp 11040 1193
imp 21774 21775
imp 21770 21776
imp 11134 119
imp 1965 21778
imp 15520 21779
all 21780
spec 1310 142 3279
spec 21781 5 21782
spec 21777 1 21783
= 21028 15153
imp 21785 89
all 21786
imp 21787 89
imp 21788 89
all 21789
imp 21790 89
= 21763 15537
imp 21792 89
all 21793
imp 21794 89
imp 21795 89
all 21796
imp 21797 89
imp 15535 21770
imp 21798 21799
= 21374 15184
imp 21801 89
all 21802
imp 21803 89
imp 21804 89
all 21805
imp 21806 89
= 21374 15513
imp 21808 89
all 21809
imp 21810 89
imp 21811 89
all 21812
imp 21813 89
imp 15520 21814
imp 21807 21815
all 21816
* 837 5
+ 142 21818
+ 127 6203
= 21819 21820
imp 21821 89
all 21822
imp 21823 89
imp 21824 89
all 21825
imp 21826 89
+ 127 21818
+ 17 6203
= 21828 21829
imp 21830 89
all 21831
imp 21832 89
imp 21833 89
all 21834
imp 21835 89
= 21819 21829
imp 21837 89
all 21838
imp 21839 89
imp 21840 89
all 21841
imp 21842 89
imp 21836 21843
imp 21827 21844
all 21845
all 21846
spec 1332 142 3279
spec 21847 5 21848
spec 21817 127 21849
spec 21800 1 21850
imp 5717 2948
= 21320 490
imp 21853 89
all 21854
imp 21855 89
imp 21856 89
imp 11040 21857
imp 21858 89
imp 5724 21859
imp 21860 89
imp 21852 21861
imp 21862 89
imp 21863 15544
spec 21092 142 21093
spec 21864 5 21865
mp 1379 21866 3279
mp 21791 21851 21867
+ 490 6080
= 15528 21869
imp 21870 89
all 21871
imp 21872 89
imp 21873 89
all 21874
imp 21875 89
imp 15505 15535
imp 21876 21877
+ 636 6444
= 21879 15184
imp 21880 89
all 21881
imp 21882 89
imp 21883 89
all 21884
imp 21885 89
= 21879 15513
imp 21887 89
all 21888
imp 21889 89
imp 21890 89
all 21891
imp 21892 89
imp 15520 21893
imp 21886 21894
all 21895
spec 21847 127 21848
spec 21896 17 21897
spec 21878 1 21898
mp 1403 21899 3279
= 15220 1396
imp 21901 89
all 21902
imp 21903 89
imp 21904 89
all 21905
imp 21906 89
= 15536 15164
imp 21908 89
all 21909
imp 21910 89
imp 21911 89
all 21912
imp 21913 89
imp 15377 21914
spec 15555 1 15556
spec 21915 17 21916
imp 5717 1028
= 21320 142
imp 21919 89
all 21920
imp 21921 89
imp 21922 89
imp 11040 21923
imp 21924 89
imp 5724 21925
imp 21926 89
imp 21918 21927
imp 21928 89
= 15536 21869
imp 21930 89
all 21931
imp 21932 89
imp 21933 89
all 21934
imp 21935 89
imp 21929 21936
spec 15250 142 15251
spec 21937 1 21938
mp 1392 21939 3279
mp 21907 21917 21940
mp 21042 21900 21941
mp 15362 21868 21942
mp 21035 21784 21943
mp 1376 3279 3279
intro 21945
intro 21946
mp 1378 3279 21947
intro 21948
dne 21949
= 0 142
imp 21951 89
= 2 490
imp 21953 89
all 21954
imp 21955 89
spec 3333 142 3334
spec 112 142 3279
mp 21956 21957 21958
subst 206 0 142 3279 3378
mp 1361 3279 21960
intro 21961
mp 21952 21959 21962
mp 1367 21950 21963
mp 629 3279 3279
intro 21965
intro 21966
mp 1374 21964 21967
intro 21968
dne 21969
mp 629 21944 21970
mp 1389 3279 3279
intro 21972
intro 21973
mp 1391 3279 21974
intro 21975
dne 21976
mp 1367 21977 21963
mp 1186 3279 3279
intro 21979
intro 21980
mp 1387 21978 21981
intro 21982
dne 21983
mp 1186 21971 21984
mp 119 3279 21985
intro 21986
mp 1380 3279 3279
intro 21988
intro 21989
mp 1391 3279 21990
intro 21991
dne 21992
mp 1361 21993 3279
subst 1068 1 17 21994 3370
+ 490 1344
+ 142 48
= 21996 21997
imp 21998 89
all 21999
imp 22000 89
imp 22001 89
all 22002
imp 22003 89
imp 22004 16227
imp 16227 22004
imp 22006 89
imp 22005 22007
+ 292 1344
= 22009 1346
imp 22010 89
all 22011
imp 22012 89
imp 22013 89
all 22014
imp 22015 89
imp 22016 5484
imp 5484 22016
imp 22018 89
imp 22017 22019
imp 22020 89
spec 1359 127 3279
spec 22021 17 22022
mp 22005 3279 3279
intro 22024
intro 22025
mp 22008 22023 22026
intro 22027
dne 22028
+ 292 69
= 22030 15486
imp 22031 89
all 22032
imp 22033 89
imp 22034 89
all 22035
imp 22036 89
subst 22037 142 0 3279 3279
mp 22004 22029 22038
subst 5484 17 1 21995 22039
mp 1363 3279 3279
intro 22041
intro 22042
mp 1378 3279 22043
intro 22044
dne 22045
mp 1361 22046 3279
subst 1193 127 1 22040 22047
mp 119 3279 22048
intro 22049
mp 14517 21987 22050
intro 22051
dne 22052
intro 22053
mp 1404 3279 22054
= 21028 1396
imp 22056 89
all 22057
imp 22058 89
imp 22059 89
all 22060
imp 22061 89
= 1394 15583
imp 22063 89
all 22064
imp 22065 89
imp 22066 89
all 22067
imp 22068 89
= 15528 15591
imp 22070 89
all 22071
imp 22072 89
imp 22073 89
all 22074
imp 22075 89
imp 21770 15535
imp 22076 22077
spec 21896 5 21897
spec 22078 17 22079
= 15536 15591
imp 22081 89
all 22082
imp 22083 89
imp 22084 89
all 22085
imp 22086 89
imp 21770 22087
spec 15555 5 15556
spec 22088 127 22089
mp 21791 22090 21867
mp 22069 22080 22091
subst 1047 5 1 3279 5164
subst 21936 1 5 22093 21940
mp 22062 22092 22094
intro 22095
mp 1405 22055 22096
intro 22097
intro 22098
intro 22099
gen 22100
gen 22101
gen 22102
gen 22103
gen 22104
mp 1415 21762 22105
intro 22106
+ 142 7439
= 22108 1
= 1345 1
= 1345 128
refl 1346
law 22112
subst 22111 48 0 8894 22113
subst 22110 8258 17 9406 22114
subst 22109 1346 17 22115 3279
= 1 22108
= 22108 143
refl 1345
law 22119
subst 22118 1344 0 8889 22120
subst 22109 9403 127 19686 22121
subst 22117 1345 127 22122 22120
subst 5484 1345 17 22116 22123
mp 16227 3279 22124
intro 22125
gen 22126
mp 1349 3279 22127
intro 22128
dne 22129
mp 37 3279 22130
intro 22131
gen 22132
mp 1352 3279 22133
intro 22134
dne 22135
intro 22136
mp 1354 3279 22137
+ 142 1344
= 22139 1346
imp 22140 89
all 22141
imp 22142 89
imp 22143 89
all 22144
imp 22145 89
+ 17 1344
= 22147 1346
imp 22148 89
all 22149
imp 22150 89
imp 22151 89
all 22152
imp 22153 89
spec 1342 0 3279
spec 22154 5 22155
subst 22146 5 1 3279 22156
intro 22157
mp 1355 22138 22158
intro 22159
gen 22160
gen 22161
mp 1360 22107 22162
intro 22163
+ 5 10531
+ 5 70
= 22165 22166
imp 22167 89
all 22168
imp 22169 89
spec 1339 0 3279
+ 1 10530
= 22172 22172
spec 22168 0 3279
refl 22172
law 22175
mp 22173 22174 22176
intro 22177
mp 22170 22171 22178
intro 22179
gen 22180
gen 22181
mp 1343 22164 22182
intro 22183
= 21879 15600
imp 22185 89
all 22186
imp 22187 89
imp 22188 89
all 22189
imp 22190 89
+ 804 21818
+ 292 6203
= 22192 22193
imp 22194 89
all 22195
imp 22196 89
imp 22197 89
all 22198
imp 22199 89
* 804 148
+ 636 22201
= 22202 15600
imp 22203 89
all 22204
imp 22205 89
spec 22198 150 3279
* 636 150
+ 292 22208
* 636 25
+ 142 22210
= 22209 22211
spec 22204 25 3279
= 22202 1
+ 292 15624
+ 22215 6488
* 804 142
+ 636 22217
* 804 17
+ 22218 22219
= 22220 1
+ 490 15781
+ 22222 6488
+ 292 6768
+ 22224 22219
= 22225 1
+ 15163 15781
+ 292 22219
+ 22228 6768
= 22229 1
+ 15591 15781
+ 21374 6768
= 22232 1
+ 15760 142
+ 6412 22234
* 804 150
+ 490 22236
= 1 22237
= 22237 1
+ 6412 15760
+ 142 22240
* 5 804
* 127 804
+ 22242 22243
+ 490 22244
= 22245 1
+ 142 15760
+ 6412 22247
+ 490 22243
+ 22242 22249
+ 22242 1
= 22250 22251
spec 9748 15760 9749
refl 22248
law 22254
subst 22252 22247 22234 22253 22255
+ 490 22251
+ 22242 9746
= 22257 22258
spec 9761 6412 9762
spec 22259 15760 22260
subst 22246 22248 22235 22256 22261
= 22237 9746
= 22236 1
* 636 42
* 804 1296
= 22266 1
+ 6080 15781
+ 6444 6768
= 22269 1
+ 6412 15781
+ 22242 6768
= 22272 22251
* 1 804
= 6108 22274
spec 66 636 3279
spec 22275 17 22276
refl 22271
law 22278
subst 22273 15781 15760 22277 22279
+ 1 6768
= 22269 22281
spec 22275 1 22276
refl 22268
law 22284
subst 22282 6080 6412 22283 22285
subst 22270 22271 22240 22280 22286
* 804 8
+ 6444 6108
= 22288 22289
* 837 8
+ 21818 6203
= 22291 22292
all 22293
spec 74 636 3279
spec 22294 1 22295
spec 22290 17 22296
subst 22267 22268 22240 22287 22297
= 22236 6108
spec 8232 1 8233
refl 22210
law 22301
subst 22299 25 42 22300 22302
subst 22264 22265 22240 22298 22303
refl 22211
law 22305
subst 22263 22210 22240 22304 22306
subst 22239 22241 22235 22262 22307
subst 22238 22211 22235 22308 22306
+ 6412 142
+ 22310 15760
+ 22242 490
+ 22312 22243
= 22313 1
+ 22312 1
= 22315 22258
* 17 837
+ 22317 5
+ 22318 1
+ 22317 8
= 22319 22320
all 22321
spec 23 6412 3279
spec 22322 142 22323
spec 22316 15760 22324
subst 22314 22248 22235 22256 22325
+ 22310 15781
+ 22312 6768
= 22328 22315
refl 22327
law 22330
subst 22329 15781 15760 22277 22331
= 22232 22281
= 21374 1
+ 142 6412
spec 9748 6412 9749
= 21374 9746
refl 15591
law 22338
subst 22337 6080 6412 22283 22339
subst 22334 22335 22310 22336 22340
refl 22231
law 22342
subst 22333 15591 22310 22341 22343
subst 22233 22327 22311 22332 22344
subst 22233 22311 22235 22326 22345
subst 22233 22235 22211 22309 22346
= 22229 22281
refl 22227
law 22349
subst 22348 15163 15591 3279 22350
subst 22230 22231 22211 22347 22351
+ 15760 490
+ 15657 22353
= 1 22229
+ 15657 490
+ 22356 15760
* 17 804
+ 22358 292
+ 22359 22243
= 22360 1
+ 490 15760
+ 15657 22362
+ 292 22243
+ 22358 22364
+ 22358 1
= 22365 22366
+ 1 292
= 9758 22368
spec 15 490 3279
spec 22369 15760 22370
refl 22363
law 22372
subst 22367 22362 22353 22371 22373
+ 22359 1
+ 22358 9758
= 22375 22376
* 127 837
+ 22378 5
+ 22379 1
+ 22378 8
= 22380 22381
all 22382
spec 23 15657 3279
spec 22383 490 22384
spec 22377 15760 22385
subst 22361 22363 22354 22374 22386
+ 22356 15781
+ 22359 6768
= 22389 22375
refl 22388
law 22391
subst 22390 15781 15760 22277 22392
= 22228 1
+ 490 15657
spec 22369 15657 22370
= 22228 9758
spec 22275 5 22276
refl 15163
law 22399
subst 22397 6488 15657 22398 22400
subst 22394 22395 22356 22396 22401
subst 22348 15163 22356 22402 22350
subst 22230 22388 22357 22393 22403
subst 22230 22357 22354 22387 22404
subst 22355 22227 22354 22405 22350
+ 22353 15657
+ 22243 292
+ 22408 22358
= 22409 1
+ 15760 22356
+ 22243 22366
+ 22243 1
+ 22358 22413
= 22412 22414
* 142 837
+ 22416 8
+ 22416 1
+ 5 22418
= 22417 22419
all 22420
spec 34 15760 3279
spec 22421 15657 22422
spec 22415 490 22423
+ 15760 22395
+ 292 22358
+ 22243 22426
= 22427 22413
refl 22425
law 22429
subst 22428 22395 22356 22396 22430
+ 22408 1
+ 22243 9758
= 22432 22433
+ 22416 5
+ 22435 1
= 22436 22417
all 22437
spec 23 15760 3279
spec 22438 490 22439
spec 22434 15657 22440
subst 22410 22425 22411 22431 22441
subst 22410 22411 22354 22424 22442
+ 22353 6488
+ 22408 22219
= 22445 22432
refl 22444
law 22447
subst 22446 6488 15657 22398 22448
+ 1 22219
= 22225 22450
= 22224 1
= 22224 9758
refl 22222
law 22454
subst 22453 15781 15760 22277 22455
subst 22452 22362 22353 22371 22456
refl 22223
law 22458
subst 22451 22222 22353 22457 22459
subst 22226 22444 22407 22449 22460
subst 22226 22407 22354 22443 22461
subst 22226 22354 22227 22406 22462
subst 22226 22227 22211 22352 22463
= 22220 22450
refl 22216
law 22466
subst 22465 22215 22222 3279 22467
subst 22221 22223 22211 22464 22468
+ 5223 292
+ 15657 22470
= 1 22220
+ 22470 15657
+ 5322 636
+ 22474 22358
= 22475 1
+ 15657 292
+ 5223 22477
+ 5322 22366
+ 5322 1
+ 22358 22480
= 22479 22481
+ 5201 8
+ 5201 1
+ 5 22484
= 22483 22485
all 22486
spec 34 5223 3279
spec 22487 15657 22488
spec 22482 292 22489
+ 292 15657
+ 5223 22491
+ 636 22358
+ 5322 22493
= 22494 22480
+ 1 636
= 16620 22496
spec 15 292 3279
spec 22497 15657 22498
refl 22492
law 22500
subst 22495 22491 22477 22499 22501
+ 22474 1
+ 5322 16620
= 22503 22504
+ 5201 5
+ 22506 1
= 22507 22483
all 22508
spec 23 5223 3279
spec 22509 292 22510
spec 22505 15657 22511
subst 22476 22492 22478 22502 22512
subst 22476 22478 22471 22490 22513
+ 22470 6488
+ 22474 22219
= 22516 22503
refl 22515
law 22518
subst 22517 6488 15657 22398 22519
= 22218 1
+ 292 5223
spec 22497 5223 22498
= 22218 16620
spec 22275 127 22276
refl 22215
law 22526
subst 22524 15624 5223 22525 22527
subst 22521 22522 22470 22523 22528
subst 22465 22215 22470 22529 22467
subst 22221 22515 22473 22520 22530
subst 22221 22473 22471 22514 22531
subst 22472 22216 22471 22532 22467
+ 15657 5223
+ 292 22534
+ 22358 5322
+ 636 22536
= 22537 1
+ 15657 22522
+ 636 5322
+ 22358 22540
= 22541 22366
refl 22539
law 22543
subst 22542 22522 22470 22523 22544
+ 636 22366
+ 22358 16620
= 22546 22547
+ 804 8
+ 5 16629
= 22549 22550
all 22551
spec 34 292 3279
spec 22552 15657 22553
spec 22548 5223 22554
subst 22538 22539 22471 22545 22555
= 22202 16620
= 22201 1
* 636 1296
* 804 1234
= 22560 1
+ 6488 15624
+ 22219 22217
= 22563 1
+ 15657 15624
+ 22358 22217
= 22566 22366
refl 22565
law 22568
subst 22567 15624 5223 22525 22569
+ 1 22217
= 22563 22571
refl 22562
law 22573
subst 22572 6488 15657 22398 22574
subst 22564 22565 22534 22570 22575
* 804 25
+ 22219 6108
= 22577 22578
spec 22294 5 22295
spec 22579 127 22580
subst 22561 22562 22534 22576 22581
= 22201 6108
spec 10060 5 10061
refl 22208
law 22585
subst 22583 150 1296 22584 22586
subst 22558 22559 22534 22582 22587
refl 22209
law 22589
subst 22557 22208 22534 22588 22590
subst 22214 22535 22471 22556 22591
subst 22214 22471 22216 22533 22592
subst 22214 22216 22211 22469 22593
mp 22212 22213 22594
intro 22595
mp 22206 22207 22596
intro 22597
mp 22200 3279 22598
intro 22599
gen 22600
mp 15594 3279 22601
intro 22602
dne 22603
mp 22191 3279 22604
intro 22605
gen 22606
mp 15597 3279 22607
intro 22608
dne 22609
mp 22076 3279 22610
intro 22611
gen 22612
mp 1251 3279 22613
intro 22614
dne 22615
mp 22069 3279 22616
intro 22617
gen 22618
mp 1254 3279 22619
intro 22620
dne 22621
intro 22622
intro 22623
gen 22624
gen 22625
gen 22626
gen 22627
mp 1333 22184 22628
intro 22629
= 779 10084
imp 22631 89
all 22632
imp 22633 89
imp 22634 136
imp 1327 22635
+ 5 490
= 184 22637
imp 22638 89
all 22639
imp 22640 89
imp 22641 123
imp 21035 22642
all 22643
spec 1304 17 3279
spec 22644 5 22645
spec 22636 1 22646
mp 1159 22647 3279
= 128 1296
imp 22649 89
all 22650
imp 22651 89
imp 749 5549
imp 19291 22653
spec 16646 17 16647
spec 22654 42 22655
mp 854 22656 3279
spec 22650 1 3279
mp 8252 22658 22300
intro 22659
mp 22652 22657 22660
mp 1300 22648 22661
mp 123 5148 22662
= 7 1237
imp 22664 89
all 22665
imp 22666 89
= 184 10084
imp 22668 89
all 22669
imp 22670 89
imp 22671 123
imp 1320 22672
spec 22644 1 22645
spec 22673 5 22674
= 21157 15144
imp 22676 89
all 22677
imp 22678 89
imp 22679 89
all 22680
imp 22681 89
imp 1327 22682
= 15220 15583
imp 22684 89
all 22685
imp 22686 89
imp 22687 89
all 22688
imp 22689 89
imp 21035 22690
all 22691
spec 1171 17 3279
spec 22692 5 22693
spec 22683 1 22694
mp 1159 22695 3279
mp 1168 22675 22696
= 128 1237
imp 22698 89
all 22699
imp 22700 89
spec 14934 8434 14935
mp 541 22702 3279
= 18 8434
spec 22699 5 3279
spec 8232 5 8233
mp 22704 22705 22706
intro 22707
mp 22701 22703 22708
mp 22667 22697 22709
mp 219 22663 22710
intro 22711
intro 22712
intro 22713
gen 22714
gen 22715
gen 22716
mp 1311 22630 22717
intro 22718
+ 1296 1
= 22720 17
imp 22721 89
all 22722
imp 22723 89
= 779 1234
imp 22725 89
all 22726
imp 22727 89
+ 1234 1
= 22729 5
imp 22730 89
all 22731
imp 22732 89
imp 22733 5549
imp 22728 22734
spec 16646 42 16647
spec 22735 5 22736
mp 1300 22737 3279
imp 201 22733
imp 1320 22739
+ 17 490
+ 22741 1
= 22742 5
imp 22743 89
all 22744
imp 22745 89
imp 201 22746
imp 21035 22747
all 22748
spec 1294 17 3279
spec 22749 1 22750
spec 22740 5 22751
mp 1168 22752 22696
mp 215 19344 3279
mp 249 22753 22754
mp 22724 22738 22755
mp 19348 19349 22756
intro 22757
dne 22758
intro 22759
intro 22760
gen 22761
gen 22762
gen 22763
mp 1305 22719 22764
intro 22765
= 128 424
imp 22767 89
all 22768
imp 22769 89
imp 5549 136
imp 22770 22771
imp 123 749
imp 17348 22773
all 22774
spec 140 5 3279
spec 22775 6 22776
spec 22772 1 22777
mp 19921 22778 19935
mp 201 22779 3279
+ 8366 1
= 22781 17
imp 22782 89
all 22783
imp 22784 89
= 174 17
imp 22786 89
all 22787
imp 22788 89
= 22781 150
imp 22790 89
all 22791
imp 22792 89
+ 8396 1
= 22794 148
imp 22795 89
all 22796
imp 22797 89
= 149 5
imp 22799 89
all 22800
imp 22801 89
= 22794 5
imp 22803 89
all 22804
imp 22805 89
imp 22802 22806
imp 22798 22807
+ 490 292
+ 22809 1
= 22810 17
imp 22811 89
all 22812
imp 22813 89
= 22810 5
imp 22815 89
all 22816
imp 22817 89
imp 123 22818
imp 22814 22819
all 22820
spec 140 1237 3279
spec 22821 25 22822
spec 22808 5 22823
= 9746 5
imp 22825 89
all 22826
imp 22827 89
= 22794 9817
imp 22829 89
all 22830
imp 22831 89
imp 22828 22832
imp 19129 22833
+ 17694 1
= 22835 593
imp 22836 89
all 22837
imp 22838 89
imp 123 22839
imp 19139 22840
all 22841
+ 292 17
+ 22843 1
= 22844 150
imp 22845 89
all 22846
imp 22847 89
imp 123 22848
imp 19150 22849
all 22850
all 22851
spec 159 17 3279
spec 22852 17 22853
spec 22842 127 22854
spec 22834 1 22855
mp 14815 22856 19164
imp 207 22828
imp 5757 22858
spec 1232 127 3279
spec 22859 1 22860
mp 1847 22861 17736
mp 207 22862 3279
mp 749 22857 22863
mp 22793 22824 22864
= 150 1
imp 22866 22802
spec 125 25 3279
spec 22867 5 22868
mp 120 22869 3279
mp 22789 22865 22870
intro 22871
imp 16362 89
imp 16643 22873
spec 204 17 3279
spec 22874 5 22875
mp 5545 22876 3279
= 9403 1
= 9403 128
subst 22879 0 1 3371 9408
subst 22878 25 5 3279 22880
subst 16362 8258 5 22881 9409
mp 37 22877 22882
intro 22883
mp 207 22872 22884
mp 22785 3279 22885
intro 22886
gen 22887
mp 122 22780 22888
intro 22889
dne 22890
intro 22891
intro 22892
gen 22893
gen 22894
gen 22895
mp 1295 22766 22896
intro 22897
imp 21412 1847
spec 1147 17 3279
spec 22899 1 22900
+ 1269 1149
+ 9403 1151
= 22902 22903
imp 22904 89
all 22905
imp 22906 89
imp 22907 89
all 22908
imp 22909 89
+ 1237 1235
+ 8258 1238
= 22911 22912
imp 22913 89
all 22914
imp 22915 89
imp 22916 89
all 22917
imp 22918 89
= 1312 21249
imp 22920 89
all 22921
imp 22922 89
imp 22923 89
all 22924
imp 22925 89
imp 22919 22926
+ 1234 1393
+ 1237 1395
= 22928 22929
imp 22930 89
all 22931
imp 22932 89
imp 22933 89
all 22934
imp 22935 89
imp 22936 15590
all 22937
+ 1234 6488
+ 1237 6080
= 22939 22940
imp 22941 89
all 22942
imp 22943 89
imp 22944 89
all 22945
imp 22946 89
= 21763 15164
imp 22948 89
all 22949
imp 22950 89
imp 22951 89
all 22952
imp 22953 89
imp 22947 22954
all 22955
all 22956
spec 1259 17 3279
spec 22957 1 22958
spec 22938 0 22959
spec 22927 5 22960
+ 2413 1235
= 22962 1313
imp 22963 89
all 22964
imp 22965 89
imp 22966 89
all 22967
imp 22968 89
spec 22683 8 22694
mp 1277 22970 3279
subst 22682 8 8 10573 22971
subst 22969 5 4503 9413 22972
mp 22910 22961 22973
mp 21153 22901 22974
intro 22975
mp 1278 3279 22976
= 22902 1161
imp 22978 89
all 22979
imp 22980 89
imp 22981 89
all 22982
imp 22983 89
+ 2413 1238
= 21157 22985
imp 22986 89
all 22987
imp 22988 89
imp 22989 89
all 22990
imp 22991 89
imp 22969 22992
spec 22692 8 22693
spec 22993 5 22994
+ 19682 1238
= 21157 22996
imp 22997 89
all 22998
imp 22999 89
imp 23000 89
all 23001
imp 23002 89
imp 22926 22919
imp 15590 22936
all 23005
imp 22954 22947
all 23007
all 23008
spec 1264 17 3279
spec 23009 1 23010
spec 23006 0 23011
spec 23004 5 23012
spec 21413 1 21414
mp 1122 23014 3279
mp 21153 23013 23015
subst 23003 8 8 10573 23016
subst 22969 4503 5 8262 23017
mp 22984 22995 23018
intro 23019
mp 1279 22977 23020
intro 23021
gen 23022
gen 23023
gen 23024
mp 1285 22898 23025
intro 23026
= 1150 21146
imp 23028 89
all 23029
imp 23030 89
imp 23031 89
all 23032
imp 23033 89
* 127 0
+ 17 23035
= 23036 1134
imp 23037 89
all 23038
imp 23039 89
spec 23032 0 3279
= 22165 15267
spec 23038 1 3279
= 23036 1
= 163 1
+ 0 163
= 1 23046
= 23046 1
+ 0 6520
spec 3 6520 3279
= 23046 2
refl 15267
law 23052
subst 23051 70 6520 11441 23053
subst 23048 23049 6520 23050 23054
subst 23047 15267 6520 23055 23053
subst 23045 6520 15267 23056 11441
subst 14264 70 5 3279 14266
subst 1193 70 15267 23057 23058
= 23036 25
mul0 17
law 23061
refl 22165
law 23063
subst 23060 10531 0 23062 23064
subst 23044 4503 5 8262 23065
subst 23044 5 15267 23059 23066
mp 23042 23043 23067
intro 23068
mp 23040 23041 23069
intro 23070
mp 23034 3279 23071
intro 23072
gen 23073
mp 1144 3279 23074
intro 23075
dne 23076
intro 23077
gen 23078
gen 23079
mp 1268 23027 23080
intro 23081
+ 9790 1393
+ 8366 1395
= 23083 23084
imp 23085 89
all 23086
imp 23087 89
imp 23088 89
all 23089
imp 23090 89
+ 142 292
+ 23092 6488
+ 8396 6080
= 23093 23094
imp 23095 89
all 23096
imp 23097 89
imp 23098 89
all 23099
imp 23100 89
+ 9790 14057
= 23102 23084
imp 23103 89
all 23104
imp 23105 89
spec 23099 5 3279
spec 23104 1 3279
= 23102 1
+ 17 1247
+ 127 15628
= 23111 1
+ 17 1248
+ 127 15152
= 23114 1
+ 5485 1237
+ 8366 1393
= 1 23117
= 23117 1
+ 1237 5485
+ 8366 15758
= 23121 1
+ 5485 127
+ 17 23123
+ 15758 1
+ 127 23125
+ 15758 128
= 23126 23127
spec 9801 5485 9802
spec 23128 127 23129
+ 127 5485
+ 17 23131
+ 142 15758
+ 127 23133
= 23134 128
spec 10060 5485 10061
refl 23132
law 23137
subst 23135 23131 23123 23136 23138
+ 127 143
= 22781 23140
spec 9820 127 9821
spec 23141 5485 23142
subst 23122 23132 23124 23139 23143
subst 23122 23124 23116 23130 23144
= 23117 22781
refl 1239
law 23147
subst 23146 1238 5485 7190 23148
subst 23119 23120 23116 23145 23149
subst 23118 1239 23116 23150 23148
= 23114 128
= 15152 143
subst 23153 1238 5485 7190 15738
subst 15630 23131 23123 23136 23154
refl 23113
law 23156
subst 23152 1248 23123 23155 23157
subst 23115 23124 23116 23130 23158
subst 23115 23116 1239 23151 23159
= 23111 128
refl 23110
law 23162
subst 23161 1247 1248 3279 23163
subst 23112 23113 1239 23160 23164
* 5 490
+ 23166 1234
= 1 23111
+ 23166 142
+ 17 23169
+ 15635 1
+ 127 23171
+ 15635 128
= 23172 23173
spec 9801 23166 9802
spec 23174 142 23175
+ 142 23166
spec 9748 23166 9749
= 15628 9746
spec 6457 5 6458
refl 1247
law 23181
subst 23179 1235 23166 23180 23182
subst 15629 23177 23169 23178 23183
subst 23161 1247 23169 23184 23163
subst 23112 23170 23167 23176 23185
subst 23168 23110 23167 23186 23163
+ 1234 23166
+ 9790 15635
= 23189 1
+ 17 23177
+ 490 15635
+ 127 23192
= 23193 128
refl 23191
law 23195
subst 23194 23177 23169 23178 23196
spec 9816 23166 9822
subst 23190 23191 23170 23197 23198
subst 23190 23170 23167 23176 23199
= 23102 9814
refl 1236
law 23202
subst 23201 1235 23166 23180 23203
subst 23109 23188 23167 23200 23204
subst 23109 23167 23110 23187 23205
subst 23109 23110 1239 23165 23206
mp 1240 23108 23207
intro 23208
mp 23106 23107 23209
intro 23210
mp 23101 3279 23211
intro 23212
gen 23213
mp 1251 3279 23214
intro 23215
dne 23216
mp 23091 3279 23217
intro 23218
gen 23219
mp 1254 3279 23220
intro 23221
dne 23222
intro 23223
gen 23224
gen 23225
gen 23226
gen 23227
mp 1265 23082 23228
intro 23229
= 15628 1396
imp 23231 89
all 23232
imp 23233 89
spec 21874 5 3279
spec 23232 1 3279
= 23110 23113
+ 1 15628
+ 1 15152
= 23238 23239
= 15628 15152
imp 23240 23241
+ 1 22215
= 23243 13
= 22215 5
imp 23244 23245
all 23246
spec 46 1247 3279
spec 23247 1248 23248
spec 23242 17 23249
= 1 23114
subst 23251 23113 23116 23159 23157
subst 23119 23116 23113 23252 23150
subst 23109 1239 23113 23253 3279
= 1 23102
subst 23255 1236 23167 23205 23203
subst 23112 23167 1236 23256 23186
subst 23112 1236 23113 23254 23257
mp 23237 23250 23258
mp 1249 23236 23259
intro 23260
mp 23234 23235 23261
intro 23262
mp 21876 3279 23263
intro 23264
gen 23265
mp 1242 3279 23266
intro 23267
dne 23268
mp 1403 3279 23269
intro 23270
gen 23271
mp 1245 3279 23272
intro 23273
dne 23274
intro 23275
gen 23276
gen 23277
gen 23278
gen 23279
mp 1260 23230 23280
intro 23281
+ 163 1
= 23283 17
imp 23284 89
all 23285
imp 23286 89
= 128 163
imp 23288 89
all 23289
imp 23290 89
= 143 161
imp 23292 89
all 23293
imp 23294 89
= 162 5
imp 23296 89
all 23297
imp 23298 89
imp 23299 749
imp 23295 23300
imp 123 22828
imp 17281 23302
all 23303
spec 140 17 3279
spec 23304 70 23305
spec 23301 5 23306
= 143 1149
imp 23308 89
all 23309
imp 23310 89
imp 370 23311
spec 400 17 3279
spec 23312 1 23313
mp 370 23314 17166
mp 23291 23307 23315
imp 23045 23299
spec 125 70 3279
spec 23317 5 23318
mp 1142 23319 3279
mp 23287 23316 23320
intro 23321
= 163 379
subst 23323 1 0 3279 14266
subst 23045 10531 0 23062 23324
subst 1193 70 0 23325 23058
mp 995 3279 23326
intro 23327
mp 207 23322 23328
mp 132 3279 23329
intro 23330
gen 23331
mp 1144 3279 23332
intro 23333
dne 23334
intro 23335
intro 23336
gen 23337
gen 23338
mp 1233 23282 23339
intro 23340
= 23283 142
imp 23342 89
imp 1000 23343
imp 23344 89
imp 23345 89
all 23346
imp 23347 89
imp 611 23348
imp 23349 89
imp 21187 23350
imp 23351 89
imp 23352 89
all 23353
imp 20412 89
imp 541 23355
imp 23356 89
imp 23357 89
all 23358
imp 23359 89
imp 366 23360
imp 23361 89
imp 1018 23362
imp 23363 89
imp 23364 89
all 23365
imp 23366 89
spec 1026 17 3279
spec 23367 5 23368
= 1150 21170
imp 23370 89
all 23371
imp 23372 89
imp 23373 89
all 23374
imp 23375 89
spec 23374 1 3279
+ 127 10531
= 22166 23378
spec 1220 0 3279
= 1133 1
+ 163 17
= 23382 1
+ 142 23035
= 1 23384
= 23384 1
= 23384 143
refl 23378
law 23388
subst 23387 10531 0 23062 23389
subst 23386 9403 127 19686 23390
subst 23385 23378 127 23391 23389
= 162 490
imp 23393 89
imp 1186 23394
imp 23395 89
imp 23396 89
all 23397
imp 23398 89
imp 485 23399
imp 23400 89
imp 21460 23401
imp 23402 89
imp 2186 2948
= 21207 490
imp 23405 89
all 23406
imp 23407 89
imp 23408 89
imp 1000 23409
imp 23410 89
imp 485 23411
imp 23412 89
imp 23404 23413
imp 23414 89
imp 23415 23342
imp 23403 23416
imp 1361 995
= 19048 292
imp 23419 89
imp 11040 23420
imp 23421 89
imp 23422 89
all 23423
imp 23424 89
imp 1367 23425
imp 23426 89
imp 23418 23427
imp 23428 89
imp 1361 4403
= 1381 292
imp 23431 89
all 23432
imp 23433 89
imp 23434 89
imp 1186 23435
imp 23436 89
imp 1367 23437
imp 23438 89
imp 23430 23439
imp 23440 89
imp 23441 1188
imp 23429 23442
all 23443
= 1001 636
imp 23445 89
imp 1000 23446
imp 23447 89
imp 23448 89
all 23449
imp 23450 89
imp 611 23451
imp 23452 89
imp 996 23453
imp 23454 89
imp 994 5734
= 1030 636
imp 23457 89
all 23458
imp 23459 89
imp 23460 89
imp 541 23461
imp 23462 89
imp 611 23463
imp 23464 89
imp 23456 23465
imp 23466 89
= 980 292
imp 23467 23468
imp 23455 23469
all 23470
all 23471
spec 1216 127 3279
spec 23472 17 23473
spec 23444 1 23474
spec 23417 5 23475
mp 23352 23476 3279
mp 1428 23477 3279
subst 23383 127 23378 23392 23478
+ 6520 5
= 1 23382
= 23382 42
refl 1049
law 23483
subst 23482 70 6520 11441 23484
subst 23481 1049 23480 23485 23484
+ 5 6520
spec 8252 6520 8253
= 1133 25
refl 22166
law 23490
subst 23489 70 6520 11441 23491
subst 23381 23487 23480 23488 23492
subst 23381 23480 1049 23486 23493
subst 23381 1049 23378 23479 23494
mp 23379 23380 23495
intro 23496
mp 1222 23377 23497
intro 23498
mp 23376 3279 23499
intro 23500
gen 23501
mp 23354 23369 23502
intro 23503
dne 23504
intro 23505
gen 23506
gen 23507
gen 23508
mp 1229 23341 23509
intro 23510
imp 2186 994
= 19000 490
imp 23513 89
imp 1186 23514
imp 23515 89
imp 23516 89
all 23517
imp 23518 89
imp 485 23519
imp 23520 89
imp 23512 23521
imp 23522 89
imp 23415 1005
imp 23523 23524
imp 485 23525
imp 23441 1191
imp 23429 23527
imp 1367 23528
all 23529
imp 23468 89
imp 541 23531
imp 23532 89
imp 23467 23533
imp 23455 23534
imp 611 23535
all 23536
all 23537
spec 1210 127 3279
spec 23538 17 23539
spec 23530 5 23540
spec 23526 1 23541
mp 611 23542 14954
mp 1012 23543 3279
mp 1041 23544 3279
mp 981 3279 3279
intro 23546
intro 23547
mp 983 23545 23548
intro 23549
dne 23550
mp 981 3279 23551
intro 23552
= 563 1
= 563 13
= 474 6520
subst 23556 17 0 3279 14008
subst 19071 1344 0 8889 23557
refl 980
law 23559
subst 23555 69 0 23558 23560
subst 23554 2 1 10570 23561
subst 23554 1 127 21740 23562
mp 981 3279 23563
intro 23564
mp 2237 23553 23565
intro 23566
dne 23567
intro 23568
intro 23569
gen 23570
gen 23571
gen 23572
gen 23573
mp 1217 23511 23574
intro 23575
mp 1009 3279 3279
intro 23577
intro 23578
mp 1011 3279 23579
intro 23580
dne 23581
mp 611 23582 3279
= 563 142
imp 23584 89
imp 2192 23585
imp 23586 89
+ 5708 1
= 23588 292
imp 23589 89
imp 11040 23590
imp 23591 89
imp 2187 89
imp 16362 23593
+ 1177 5
= 23595 490
imp 23596 89
imp 629 23597
imp 23598 89
+ 5708 17
= 23600 292
imp 23601 89
imp 21774 23602
imp 23603 89
imp 21542 21587
imp 23604 23605
= 676 636
imp 23607 89
all 23608
imp 23609 89
+ 2992 127
= 23611 636
imp 23612 89
imp 23610 23613
imp 23614 89
= 490 5
imp 23616 22873
imp 23617 89
imp 21562 23618
imp 23615 23619
all 23620
+ 5658 17
= 23622 804
imp 23623 89
imp 16628 23624
imp 23625 89
= 292 5
imp 23627 1194
imp 23628 89
imp 21584 23629
imp 23626 23630
all 23631
all 23632
spec 21614 127 21630
spec 23633 5 23634
spec 23621 1 23635
spec 23606 17 23636
mp 23599 23637 3279
mp 21517 23638 3279
mp 2187 3279 3279
intro 23640
intro 23641
mp 23594 23639 23642
intro 23643
dne 23644
subst 23592 5 17 23645 3279
intro 23646
mp 21517 23647 21646
mp 1182 3279 23648
intro 23649
gen 23650
mp 21511 3279 23651
intro 23652
dne 23653
intro 23654
mp 21512 23655 21660
intro 23656
mp 2192 23657 21668
intro 23658
mp 485 21680 3279
mp 21515 23659 23660
intro 23661
mp 1002 3279 3279
intro 23663
intro 23664
mp 1004 3279 23665
intro 23666
dne 23667
mp 1002 23662 23668
intro 23669
mp 1000 3279 3279
intro 23671
intro 23672
mp 1004 3279 23673
intro 23674
dne 23675
mp 1000 23670 23676
intro 23677
mp 1005 23678 3279
mp 23587 3279 23679
intro 23680
gen 23681
mp 1007 23583 23682
intro 23683
dne 23684
intro 23685
intro 23686
intro 23687
gen 23688
gen 23689
gen 23690
gen 23691
mp 1211 23576 23692
intro 23693
= 490 208
imp 23695 89
all 23696
spec 463 142 3279
spec 21115 142 21116
mp 21109 23699 21121
intro 21644
intro 23701
mp 1181 3279 23702
intro 23703
dne 23704
mp 1176 23700 23705
mp 1367 23698 23706
= 142 17
imp 1192 89
imp 23708 23709
imp 23710 89
= 676 6
imp 23712 89
all 23713
imp 23714 89
* 208 142
+ 23716 127
= 23717 292
imp 23718 89
imp 23715 23719
imp 23720 89
+ 8932 5
= 23722 292
imp 23723 89
imp 188 23724
imp 23725 89
= 128 490
imp 23727 89
all 23728
imp 23729 89
= 8 292
imp 23731 89
all 23732
imp 23733 89
imp 23734 21563
imp 12215 23735
spec 229 142 3279
spec 23736 17 23737
+ 8937 17
= 23739 636
+ 58 142
= 23741 636
imp 23742 489
imp 23740 23743
imp 18894 23744
= 676 424
imp 23746 89
all 23747
imp 23748 89
* 183 5
+ 23750 127
= 23751 804
* 183 1
+ 23753 490
= 23754 804
imp 23755 219
imp 23752 23756
imp 23749 23757
all 23758
= 4094 675
imp 23760 89
all 23761
imp 23762 89
+ 3341 142
= 23764 837
= 701 837
imp 23766 219
imp 23765 23767
imp 23763 23768
all 23769
all 23770
= 683 2363
= 686 2363
imp 23773 219
imp 23772 23774
imp 681 23775
all 23776
all 23777
all 23778
= 683 2523
= 686 2523
imp 23781 219
imp 23780 23782
imp 681 23783
all 23784
all 23785
all 23786
all 23787
spec 695 292 3279
spec 23788 1 23789
spec 23779 5 23790
spec 23771 127 23791
spec 23759 17 23792
spec 23745 142 23793
mp 188 23794 3279
mp 23723 23795 3279
mp 23718 23796 3279
mp 19047 23738 23797
= 4094 183
imp 23799 89
all 23800
imp 23801 89
* 6 490
+ 23803 142
= 23804 636
+ 58 17
= 23806 636
imp 23807 23734
imp 23805 23808
imp 23802 23809
= 5276 424
imp 23811 89
all 23812
imp 23813 89
+ 23750 490
= 23815 804
+ 23753 127
= 23817 804
imp 23818 219
imp 23816 23819
imp 23814 23820
all 23821
= 6570 675
imp 23823 89
all 23824
imp 23825 89
+ 3341 292
= 23827 837
imp 23828 23767
imp 23826 23829
all 23830
all 23831
spec 23779 127 23790
spec 23832 5 23833
spec 23822 142 23834
spec 23810 17 23835
mp 23715 23836 3279
mp 23718 23837 3279
mp 23723 23838 3279
mp 23730 23798 23839
mp 23708 3279 23840
+ 23716 5
= 23717 23842
= 10059 42
imp 23844 23708
= 9747 13
imp 23846 23616
all 23847
spec 46 127 3279
spec 23848 5 23849
spec 23845 23716 23850
= 23804 1
= 636 1
= 23739 23806
subst 4403 142 17 23840 8223
refl 23722
law 23856
subst 23854 17 142 23855 23857
= 1 23739
subst 23859 23722 292 3279 23857
subst 23853 23722 23842 23858 23860
subst 23852 292 23842 23861 3279
mp 23843 23851 23862
mp 1192 23841 23863
intro 23864
intro 23865
mp 23723 3279 3279
intro 23867
intro 23868
mp 23725 3279 23869
intro 23870
dne 23871
mp 23723 23866 23872
intro 23873
mp 188 3279 3279
intro 23875
intro 23876
mp 23725 3279 23877
intro 23878
dne 23879
mp 188 23874 23880
intro 23881
+ 8215 17
= 23883 636
imp 23884 89
imp 5549 23885
imp 23886 89
subst 23887 490 208 3279 3279
mp 23726 23882 23888
intro 23889
mp 23718 3279 3279
intro 23891
intro 23892
mp 23720 3279 23893
intro 23894
dne 23895
mp 23718 23890 23896
intro 23897
mp 23715 3279 3279
intro 23899
intro 23900
mp 23720 3279 23901
intro 23902
dne 23903
mp 23715 23898 23904
intro 23905
+ 5485 142
= 23907 636
imp 23908 89
imp 18730 23909
imp 23910 89
subst 23911 490 208 3279 3279
mp 23721 23906 23912
mp 23711 3279 23913
intro 23914
gen 23915
mp 23697 23707 23916
intro 23917
dne 23918
intro 23919
intro 23920
gen 23921
gen 23922
gen 23923
gen 23924
gen 23925
gen 23926
mp 1204 23694 23927
intro 23928
spec 15158 1 3279
= 1152 1150
spec 15146 5 3279
+ 142 10307
= 1 23933
refl 1150
law 23935
subst 23934 1150 1152 3279 23936
mp 23931 23932 23937
intro 23938
mp 15148 23930 23939
intro 23940
mp 15160 3279 23941
intro 23942
gen 23943
mp 1155 3279 23944
intro 23945
dne 23946
mp 15151 3279 23947
intro 23948
gen 23949
mp 1158 3279 23950
intro 23951
dne 23952
intro 23953
gen 23954
gen 23955
gen 23956
mp 1172 23929 23957
intro 23958
+ 127 161
= 1151 23960
imp 23961 89
all 23962
imp 23963 89
= 1151 161
imp 23965 89
all 23966
imp 23967 89
= 1238 9817
imp 23969 89
all 23970
imp 23971 89
imp 23972 8119
imp 5757 23973
= 1395 18
imp 23975 89
all 23976
imp 23977 89
imp 23978 6536
imp 12247 23979
all 23980
spec 1131 127 3279
spec 23981 17 23982
spec 23974 163 23983
= 163 163
spec 23966 5 3279
refl 163
law 23987
mp 23985 23986 23988
intro 23989
mp 23968 23984 23990
= 379 1133
spec 23962 1 3279
= 1149 1
= 1 23960
refl 1133
law 23996
subst 23995 1133 1134 3279 23997
+ 0 1149
= 1 23999
= 23999 1
+ 0 8215
spec 3 8215 3279
= 23999 2
refl 1134
law 24005
subst 24004 379 8215 14736 24006
subst 24001 24002 8215 24003 24007
subst 24000 1134 8215 24008 24006
subst 23994 8215 1134 24009 14736
subst 23994 1134 1133 23998 24010
mp 23992 23993 24011
intro 24012
mp 23964 23991 24013
mp 2156 3279 24014
intro 24015
gen 24016
mp 1137 3279 24017
intro 24018
dne 24019
mp 383 3279 24020
intro 24021
gen 24022
mp 1140 3279 24023
intro 24024
dne 24025
intro 24026
gen 24027
gen 24028
mp 1148 23959 24029
intro 24030
= 379 8434
imp 24032 89
all 24033
imp 24034 89
= 1151 18
imp 24036 89
all 24037
imp 24038 89
imp 24039 1847
imp 6527 24040
= 1238 18
imp 24042 89
all 24043
imp 24044 89
imp 24045 5757
imp 7202 24046
all 24047
spec 1126 17 3279
spec 24048 1 24049
spec 24041 5 24050
mp 1122 24051 3279
subst 1847 8 13 10861 3279
mp 24035 24052 24053
intro 24054
intro 24055
gen 24056
gen 24057
gen 24058
mp 1132 24031 24059
intro 24060
+ 2413 1
= 24062 142
imp 24063 89
all 24064
imp 24065 89
spec 102 142 3279
subst 12247 0 17 10600 24067
intro 24068
= 128 0
imp 24070 89
all 24071
imp 24072 89
spec 1113 17 3279
+ 0 142
= 22781 24075
imp 24076 89
all 24077
imp 24078 89
+ 0 5
= 9818 24080
imp 24081 89
all 24082
imp 24083 89
= 143 0
imp 24085 89
all 24086
imp 24087 89
imp 24084 24088
+ 593 1
= 24090 18
imp 24091 89
all 24092
imp 24093 89
imp 24094 17281
all 24095
spec 181 17 3279
spec 24096 0 24097
spec 24089 127 24098
= 24062 24075
imp 24100 89
all 24101
imp 24102 89
= 22781 2413
imp 24104 89
all 24105
imp 24106 89
= 22794 12381
imp 24108 89
all 24109
imp 24110 89
+ 12381 1
= 24112 5
imp 24113 89
all 24114
imp 24115 89
imp 24116 22806
imp 24111 24117
+ 0 127
spec 22821 1269 22822
spec 24118 24119 24120
= 1237 1269
= 8366 1
imp 24123 22806
spec 125 1237 3279
spec 24124 1269 24125
= 1 2413
spec 10060 17 10061
refl 1269
law 24129
subst 24127 1269 1237 24128 24130
mp 24122 24126 24131
mp 24107 24121 24132
= 143 24075
imp 24134 89
all 24135
imp 24136 89
= 24112 490
imp 24138 89
all 24139
imp 24140 89
imp 22828 24116
imp 24141 24142
+ 13137 1
= 24144 17
imp 24145 89
all 24146
imp 24147 89
= 24144 5
imp 24149 89
all 24150
imp 24151 89
imp 123 24152
imp 24148 24153
all 24154
spec 140 1269 3279
spec 24155 127 24156
spec 24143 24119 24157
mp 24066 24158 3279
= 127 24119
imp 5484 22828
spec 125 127 3279
spec 24161 24119 24162
= 1 24075
spec 3 127 3279
refl 24119
law 24166
subst 24164 24119 127 24165 24167
mp 24160 24163 24168
mp 24137 24159 24169
mp 24103 24133 24170
mp 24079 24099 24171
mp 24073 24074 24172
mp 994 24069 24173
intro 24174
= 21538 142
imp 24176 89
all 24177
imp 24178 89
= 24062 1235
imp 24180 89
all 24181
imp 24182 89
= 24112 14057
imp 24184 89
all 24185
imp 24186 89
= 19151 5
imp 24188 89
all 24189
imp 24190 89
imp 24191 24116
imp 24187 24192
spec 24155 1151 24156
spec 24193 127 24194
= 1269 1151
= 2413 1
imp 24197 24116
spec 125 1269 3279
spec 24198 1151 24199
subst 5489 1151 1269 3279 5491
mp 24196 24200 24201
mp 24183 24195 24202
= 19048 142
imp 24204 89
all 24205
imp 24206 89
= 21538 10307
imp 24208 89
all 24209
imp 24210 89
= 19151 21552
imp 24212 89
all 24213
imp 24214 89
+ 21552 1
= 24216 5
imp 24217 89
all 24218
imp 24219 89
imp 24220 24191
imp 24215 24221
+ 15624 1
= 24223 17
imp 24224 89
all 24225
imp 24226 89
= 24223 5
imp 24228 89
all 24229
imp 24230 89
imp 123 24231
imp 24227 24232
all 24233
spec 140 1151 3279
spec 24234 1149 24235
spec 24222 127 24236
= 9758 292
imp 24238 89
all 24239
imp 24240 89
= 19151 1393
imp 24242 89
all 24243
imp 24244 89
imp 123 24245
imp 24241 24246
= 16620 636
imp 24248 89
all 24249
imp 24250 89
+ 15781 1
= 24252 6488
imp 24253 89
all 24254
imp 24255 89
imp 123 24256
imp 24251 24257
all 24258
= 16629 127
imp 24260 89
all 24261
imp 24262 89
+ 22219 1
= 24264 163
imp 24265 89
all 24266
imp 24267 89
imp 123 24268
imp 24263 24269
all 24270
all 24271
spec 172 142 3279
spec 24272 142 24273
spec 24259 1 24274
spec 24247 5 24275
spec 107 142 3279
mp 19139 24276 24277
mp 219 24278 18022
mp 24211 24237 24279
= 1149 127
= 10307 1
imp 24282 24220
spec 125 1149 3279
spec 24283 127 24284
mp 24281 24285 3279
mp 24207 24280 24286
mp 24179 24203 24287
mp 24066 24175 24288
mp 4413 3279 24289
intro 24290
= 1395 142
imp 24292 89
all 24293
imp 24294 89
spec 24293 1 3279
= 15144 2413
+ 1 1393
= 24298 10059
= 1393 142
imp 24299 24300
+ 1 15781
= 24302 13
= 15781 5
imp 24303 24304
all 24305
spec 46 1238 3279
spec 24306 127 24307
spec 24301 142 24308
= 1394 1
+ 21552 1393
= 24311 1
* 292 150
= 24313 1
= 24313 1395
refl 10320
law 24316
subst 24315 25 5 3279 24317
subst 24314 1235 2413 3279 24318
= 1 24313
* 292 128
+ 21552 1395
= 24321 24322
* 636 8
+ 6488 6080
= 24324 24325
all 24326
spec 74 490 3279
spec 24327 17 24328
spec 24323 1 24329
subst 24320 10320 10321 24330 24317
subst 24312 10320 2413 24319 24331
= 1394 24298
= 1 21552
refl 10307
law 24335
subst 24334 10307 142 3279 24336
refl 15144
law 24338
subst 24333 142 10307 24337 24339
subst 24310 10321 2413 24332 24340
mp 24297 24309 24341
mp 4410 24296 24342
intro 24343
mp 24295 3279 24344
intro 24345
gen 24346
mp 122 3279 24347
intro 24348
dne 24349
mp 4413 3279 24350
intro 24351
mp 215 24291 24352
intro 24353
dne 24354
mp 4413 3279 24355
intro 24356
gen 24357
mp 10295 3279 24358
intro 24359
dne 24360
mp 6527 3279 24361
intro 24362
gen 24363
mp 382 3279 24364
intro 24365
dne 24366
intro 24367
intro 24368
gen 24369
gen 24370
gen 24371
mp 1127 24061 24372
intro 24373
spec 228 0 3284
mp 1112 24375 3279
mp 112 24376 3336
intro 24377
gen 24378
mp 1114 24374 24379
intro 24380
spec 4049 1 3279
subst 1047 5 1095 3279 5164
subst 18363 1095 5 24383 18366
mp 1100 24382 24384
intro 24385
mp 4051 3279 24386
intro 24387
gen 24388
mp 1098 3279 24389
intro 24390
dne 24391
intro 24392
mp 1104 3279 24393
spec 1829 1 3279
subst 18135 1078 5 3279 18138
subst 1193 1078 1095 18366 24396
mp 1096 24395 24397
intro 24398
mp 1831 3279 24399
intro 24400
gen 24401
mp 1102 3279 24402
intro 24403
dne 24404
intro 24405
mp 1105 24394 24406
intro 24407
gen 24408
mp 1109 24381 24409
intro 24410
spec 228 51 3284
spec 392 51 14927
mp 1087 3279 3279
intro 24414
intro 24415
mp 1089 3279 24416
intro 24417
dne 24418
spec 361 51 3279
mp 1073 24419 24420
mp 1077 3279 3279
intro 24422
intro 24423
mp 1085 24421 24424
intro 24425
dne 24426
mp 1077 24413 24427
mp 18595 24412 24428
mp 370 24429 17166
intro 24430
intro 24431
gen 24432
gen 24433
mp 1094 24411 24434
intro 24435
= 980 142
imp 24437 89
imp 541 24438
imp 24439 89
imp 24440 89
all 24441
imp 24442 89
imp 24443 89
all 24444
imp 24445 89
imp 370 24446
spec 992 5 3279
spec 24447 1 24448
mp 370 24449 17166
imp 1041 89
all 24451
imp 24452 89
imp 23415 89
all 24454
imp 24455 89
spec 24454 1 3279
imp 1005 23415
imp 1191 23441
all 24459
imp 23533 23467
all 24461
all 24462
spec 1045 127 3279
spec 24463 17 24464
spec 24460 5 24465
spec 24458 1 24466
mp 984 24467 3279
mp 1041 24457 24468
intro 24469
mp 24456 3279 24470
intro 24471
gen 24472
mp 986 3279 24473
intro 24474
dne 24475
mp 24453 3279 24476
intro 24477
gen 24478
mp 989 24450 24479
intro 24480
dne 24481
mp 1063 3279 24482
intro 24483
= 5 5
imp 206 24485
+ 59 17
= 24487 17
imp 24488 89
all 24489
imp 24490 89
imp 24491 89
imp 201 24492
imp 24493 89
imp 370 24494
imp 24495 89
imp 24486 24496
imp 24497 89
spec 1061 5 3279
intro 5164
mp 24486 3279 24500
spec 5725 1 5726
mp 370 24502 3279
mp 3330 24503 3371
intro 24504
dne 24505
intro 24506
mp 24495 24501 24507
intro 24508
mp 24498 24499 24509
intro 24510
mp 1063 3279 24511
intro 24512
mp 207 24484 24513
intro 24514
dne 24515
gen 24516
gen 24517
mp 1065 24436 24518
intro 24519
= 257 183
imp 24521 89
all 24522
imp 24523 89
imp 201 370
imp 24524 24525
spec 4482 208 4483
spec 24526 17 24527
spec 21118 1 21119
mp 112 24529 3336
mp 361 24528 24530
mp 983 3279 14958
intro 24532
dne 24533
mp 541 24531 24534
mp 611 10587 24535
mp 10586 24536 10600
intro 24537
dne 24538
intro 24539
mp 1029 3279 24540
mp 541 3279 24534
spec 1032 5 3279
mp 983 3279 23548
intro 24544
dne 24545
mp 981 24543 24546
intro 24547
mp 1034 24542 24548
intro 24549
intro 24550
mp 1038 24541 24551
intro 24552
intro 24553
gen 24554
gen 24555
gen 24556
gen 24557
mp 1046 24520 24558
intro 24559
imp 23354 89
imp 1191 89
all 24562
imp 24563 89
imp 485 24564
imp 24565 89
imp 21206 24566
imp 24567 89
imp 24568 89
all 24569
imp 24570 89
spec 24569 5 3279
imp 1005 23523
imp 1191 23429
all 24574
imp 23533 23455
all 24576
all 24577
spec 1016 127 3279
spec 24578 17 24579
spec 24575 5 24580
spec 24573 1 24581
mp 984 24582 3279
mp 1012 24572 24583
intro 24584
mp 24571 3279 24585
intro 24586
gen 24587
mp 986 3279 24588
intro 24589
dne 24590
mp 24561 3279 24591
intro 24592
gen 24593
mp 989 24450 24594
intro 24595
dne 24596
mp 1025 3279 24597
intro 24598
imp 206 18046
+ 10530 1
= 24601 17
imp 24602 89
imp 249 24603
imp 24604 89
imp 24605 89
all 24606
imp 24607 89
imp 370 24608
imp 24609 89
imp 24600 24610
imp 24611 89
spec 1023 0 3279
mp 24600 3279 18059
mp 24609 24614 24507
intro 24615
mp 24612 24613 24616
intro 24617
mp 1025 3279 24618
intro 24619
mp 207 24599 24620
intro 24621
dne 24622
gen 24623
gen 24624
mp 1027 24560 24625
intro 24626
mp 996 3279 24540
spec 1006 1 3279
mp 984 24629 3279
intro 24630
intro 24631
mp 1009 24628 24632
intro 24633
intro 24634
gen 24635
gen 24636
gen 24637
gen 24638
mp 1017 24627 24639
intro 24640
spec 463 1 3279
mp 370 24642 3279
imp 23348 89
all 24644
imp 24645 89
imp 23360 89
all 24647
imp 24648 89
subst 1047 5 208 3279 5164
+ 23753 5
= 24651 142
imp 24652 89
all 24653
imp 24654 89
imp 24655 89
imp 5521 24656
imp 24657 89
imp 24658 89
all 24659
spec 441 1 3279
spec 440 17 24661
+ 3341 1
= 24663 490
imp 24664 89
imp 14926 24665
imp 24666 89
imp 24667 89
all 24668
imp 24669 89
imp 24670 89
all 24671
imp 24672 89
= 7 677
imp 24674 89
all 24675
imp 24676 89
+ 682 1
= 24678 292
imp 24679 89
imp 24677 24680
imp 24681 89
imp 24682 89
all 24683
imp 24684 89
imp 24685 89
all 24686
imp 24687 89
spec 24686 1 3279
imp 700 24653
imp 24690 89
spec 24668 5 3279
mp 700 3279 3279
mp 24652 24693 3279
intro 24694
mp 24691 24692 24695
intro 24696
mp 24670 24689 24697
intro 24698
mp 24688 3279 24699
intro 24700
gen 24701
mp 24654 3279 24702
intro 24703
dne 24704
intro 24705
mp 24655 3279 3279
intro 24707
intro 24708
mp 24657 3279 24709
intro 24710
dne 24711
mp 24655 24706 24712
intro 24713
mp 5521 3279 3279
intro 24715
intro 24716
mp 24657 3279 24717
intro 24718
dne 24719
mp 5521 24714 24720
intro 24721
mp 24658 24722 3279
mp 24673 3279 24723
intro 24724
gen 24725
mp 24660 24662 24726
intro 24727
dne 24728
subst 24649 208 5 24650 24729
mp 24646 3279 24730
intro 24731
gen 24732
mp 211 24643 24733
intro 24734
dne 24735
intro 24736
gen 24737
gen 24738
mp 993 24641 24739
intro 24740
imp 938 89
all 24742
imp 24743 89
imp 977 24744
all 24745
imp 1958 89
all 24747
imp 24748 89
ind 977
spec 24747 0 3279
spec 356 1 3279
mp 356 24751 24752
intro 24753
mp 24749 24750 24754
imp 2093 89
all 24756
imp 24757 89
spec 24756 1 3279
imp 2013 2093
imp 2008 24760
imp 907 2580
all 24762
all 24763
imp 24764 927
imp 24765 89
imp 24766 89
imp 272 24767
imp 24768 89
imp 24769 89
all 24770
imp 24771 89
imp 24772 89
all 24773
imp 24774 89
imp 324 24775
imp 7731 24776
all 24777
spec 942 17 3279
spec 24778 5 24779
spec 24761 1 24780
mp 899 24781 3279
mp 902 24782 3279
mp 938 24759 24783
intro 24784
mp 24758 3279 24785
intro 24786
spec 24756 208 3279
= 945 2068
imp 24789 89
all 24790
imp 24791 89
+ 2073 424
= 17 24793
imp 24794 89
all 24795
imp 24796 89
imp 24797 89
imp 24792 24798
imp 24799 89
imp 24800 89
imp 2065 24801
imp 24802 89
imp 24803 89
imp 272 24804
imp 24805 89
imp 24806 89
all 24807
imp 24808 89
imp 24809 89
all 24810
imp 24811 89
imp 2011 24812
imp 2008 24813
imp 24764 958
imp 24815 89
imp 24816 89
imp 272 24817
imp 24818 89
imp 24819 89
all 24820
imp 24821 89
imp 24822 89
all 24823
imp 24824 89
imp 304 24825
imp 7731 24826
all 24827
spec 973 17 3279
spec 24828 5 24829
spec 24814 1 24830
mp 899 24831 3279
mp 901 24832 3279
mp 969 24788 24833
intro 24834
mp 24758 3279 24835
intro 24836
mp 902 24787 24837
intro 24838
dne 24839
mp 24758 3279 24840
intro 24841
gen 24842
mp 976 3279 24843
intro 24844
dne 24845
intro 24846
gen 24847
mp 24746 24755 24848
gen 24849
mp 979 24741 24850
intro 24851
+ 2066 1
= 24853 2636
imp 24854 89
all 24855
imp 24856 89
+ 2641 677
= 17 24858
imp 24859 89
all 24860
imp 24861 89
imp 24862 89
imp 24857 24863
imp 24864 89
imp 24865 89
imp 2664 24866
imp 24867 89
imp 24868 89
imp 272 24869
imp 24870 89
imp 24871 89
all 24872
imp 24873 89
imp 24874 89
all 24875
imp 24876 89
= 7 503
imp 24878 89
all 24879
imp 24880 89
* 1 503
+ 24882 5
= 292 24883
imp 24884 89
all 24885
imp 24886 89
imp 24887 89
imp 24881 24888
imp 24889 89
imp 24890 291
imp 2630 24891
all 24892
all 24893
imp 24894 89
imp 24865 24895
imp 24896 89
imp 24897 89
all 24898
imp 24899 89
imp 24900 89
all 24901
imp 645 291
imp 7839 24903
all 24904
all 24905
imp 24906 89
imp 7858 24907
imp 24908 89
imp 24909 89
all 24910
imp 24911 89
imp 24912 89
all 24913
imp 24914 89
= 837 806
imp 24916 89
all 24917
imp 24918 89
imp 24919 89
imp 803 24920
imp 24921 89
imp 24922 291
imp 797 24923
all 24924
all 24925
imp 24926 89
imp 793 24927
imp 24928 89
imp 24929 89
all 24930
imp 24931 89
imp 24932 89
all 24933
imp 24934 89
all 24935
all 24936
spec 829 5 3279
spec 24937 1 24938
spec 827 424 24939
spec 24915 183 24940
+ 2634 1
= 24942 7845
imp 24943 89
all 24944
imp 24945 89
+ 7850 903
= 17 24947
imp 24948 89
all 24949
imp 24950 89
imp 24951 89
imp 24946 24952
imp 24953 89
imp 24954 89
imp 7842 24955
imp 24956 89
imp 24957 89
imp 272 24958
imp 24959 89
imp 24960 89
all 24961
imp 24962 89
imp 24963 89
all 24964
imp 24965 89
+ 7843 1
= 24967 12442
imp 24968 89
all 24969
imp 24970 89
+ 12447 2058
= 17 24972
imp 24973 89
all 24974
imp 24975 89
imp 24976 89
imp 24971 24977
imp 24978 89
imp 24979 89
imp 12439 24980
imp 24981 89
imp 24982 89
imp 272 24983
imp 24984 89
imp 24985 89
all 24986
imp 24987 89
imp 24988 89
all 24989
imp 24990 89
imp 12740 24865
= 4094 2636
imp 24993 89
all 24994
imp 24995 89
+ 2641 490
= 17 24997
imp 24998 89
all 24999
imp 25000 89
imp 25001 89
imp 24996 25002
imp 25003 89
imp 12741 25004
imp 25005 89
imp 24992 25006
imp 25007 89
= 127 265
imp 25009 89
all 25010
imp 25011 89
imp 25012 89
imp 263 25013
imp 25014 89
= 490 315
imp 25016 89
all 25017
imp 25018 89
imp 25019 89
imp 313 25020
imp 25021 89
imp 4164 25022
= 490 329
imp 25024 89
all 25025
imp 25026 89
imp 25027 89
imp 328 25028
imp 25029 89
imp 4166 25030
imp 25031 89
imp 25023 25032
imp 25033 89
imp 16396 25034
imp 7839 25035
all 25036
all 25037
= 127 24947
imp 25039 89
all 25040
imp 25041 89
imp 25042 89
imp 24946 25043
imp 25044 89
imp 25045 89
imp 25038 25046
imp 25047 89
imp 25048 89
imp 25015 25049
imp 25050 89
imp 25051 89
all 25052
imp 25053 89
spec 24989 5 3279
spec 25052 1 3279
= 257 16972
imp 25057 89
all 25058
imp 25059 89
+ 16977 0
= 142 25061
imp 25062 89
all 25063
imp 25064 89
imp 25065 89
imp 25060 25066
imp 25067 89
= 257 903
imp 25069 89
all 25070
imp 25071 89
= 257 2058
imp 25073 89
all 25074
imp 25075 89
* 51 142
s 25077
= 7 25078
imp 25079 89
all 25080
imp 25081 89
* 1 25078
+ 25083 5
= 490 25084
imp 25085 89
all 25086
imp 25087 89
imp 25088 89
imp 25082 25089
imp 25090 89
imp 25091 16969
imp 25076 25092
spec 24893 0 3279
spec 25093 0 25094
spec 361 490 3279
mp 25072 25095 25096
mp 25068 25097 3279
mp 272 3279 25098
= 5 636
imp 25100 89
* 307 490
s 25102
= 306 25103
imp 25104 89
all 25105
imp 25106 89
* 1 25103
+ 25108 6
= 292 25109
imp 25110 89
all 25111
imp 25112 89
imp 25113 89
imp 25107 25114
imp 25115 89
= 12194 2626
imp 25117 89
all 25118
imp 25119 89
= 945 5374
imp 25121 89
all 25122
imp 25123 89
* 944 292
s 25125
= 7 25126
imp 25127 89
all 25128
imp 25129 89
* 1 25126
+ 25131 5
= 636 25132
imp 25133 89
all 25134
imp 25135 89
imp 25136 89
imp 25130 25137
imp 25138 89
* 944 142
s 25140
= 7 25141
imp 25142 89
all 25143
imp 25144 89
* 1 25141
+ 25146 5
= 490 25147
imp 25148 89
all 25149
imp 25150 89
imp 25151 89
imp 25145 25152
imp 25153 89
imp 25139 25154
imp 25124 25155
imp 813 24890
imp 12436 25157
all 25158
spec 25159 6 3279
spec 25156 208 25160
= 945 6
imp 25162 89
all 25163
imp 25164 89
imp 5549 25165
spec 190 6 3279
spec 25166 636 25167
mp 2522 25168 3279
mp 25120 25161 25169
imp 2573 25116
= 7 25103
imp 25172 89
all 25173
imp 25174 89
+ 25108 5
= 292 25176
imp 25177 89
all 25178
imp 25179 89
imp 25180 89
imp 25175 25181
imp 25182 89
imp 2575 25183
imp 25184 89
imp 25171 25185
* 424 292
s 25187
= 7 25188
imp 25189 89
all 25190
imp 25191 89
* 1 25188
+ 25193 5
= 636 25194
imp 25195 89
all 25196
imp 25197 89
imp 25198 89
imp 25192 25199
imp 25200 89
imp 4162 2009
all 25202
= 306 25126
imp 25204 89
all 25205
imp 25206 89
+ 25131 6
= 636 25208
imp 25209 89
all 25210
imp 25211 89
imp 25212 89
imp 25207 25213
imp 25214 89
imp 25203 25215
imp 25203 89
imp 25217 25139
imp 25218 89
imp 25216 25219
imp 25220 89
imp 25201 25221
imp 21595 25222
* 307 636
s 25224
= 306 25225
imp 25226 89
all 25227
imp 25228 89
* 1 25225
+ 25230 6
= 804 25231
imp 25232 89
all 25233
imp 25234 89
imp 25235 89
imp 25229 25236
imp 25237 89
imp 5363 25238
= 7 25225
imp 25240 89
all 25241
imp 25242 89
+ 25230 5
= 804 25244
imp 25245 89
all 25246
imp 25247 89
imp 25248 89
imp 25243 25249
imp 25250 89
imp 5365 25251
imp 25252 89
imp 25239 25253
imp 25254 89
imp 813 25255
imp 4158 25256
all 25257
spec 25258 5 3279
spec 25223 1 25259
mp 2522 25260 3279
all 25159
imp 12574 847
all 25263
all 25264
= 779 5374
imp 25266 89
all 25267
imp 25268 89
imp 738 25201
imp 25269 25270
imp 25265 25271
s 5357
= 184 25273
imp 25274 89
all 25275
imp 25276 89
* 183 837
s 25278
= 7 25279
imp 25280 89
all 25281
imp 25282 89
* 1 25279
+ 25284 5
= 2363 25285
imp 25286 89
all 25287
imp 25288 89
imp 25289 89
imp 25283 25290
imp 25291 89
imp 25292 813
imp 25277 25293
all 25294
all 25295
imp 24890 813
imp 12436 25297
imp 25296 25298
all 25299
* 183 2363
s 25301
= 7 25302
imp 25303 89
all 25304
imp 25305 89
* 1 25302
+ 25307 5
= 2523 25308
imp 25309 89
all 25310
imp 25311 89
imp 25312 89
imp 25306 25313
imp 25314 89
imp 25315 846
imp 629 25316
all 25317
all 25318
imp 645 846
imp 854 25320
imp 25319 25321
all 25322
all 25323
* 183 2523
s 25325
= 7 25326
imp 25327 89
all 25328
imp 25329 89
* 1 25326
+ 25331 5
= 5357 25332
imp 25333 89
all 25334
imp 25335 89
imp 25336 89
imp 25330 25337
imp 25338 89
= 2363 638
imp 25340 89
all 25341
imp 25342 89
imp 25343 89
imp 635 25344
imp 25345 89
imp 25339 25346
imp 629 25347
all 25348
all 25349
= 804 757
imp 25351 89
all 25352
imp 25353 89
imp 25354 89
imp 755 25355
imp 25356 89
imp 25357 25292
imp 854 25358
imp 25350 25359
all 25360
all 25361
all 25362
* 183 5357
s 25364
= 7 25365
imp 25366 89
all 25367
imp 25368 89
* 1 25365
+ 25370 5
= 5837 25371
imp 25372 89
all 25373
imp 25374 89
imp 25375 89
imp 25369 25376
imp 25377 89
imp 25378 645
imp 629 25379
all 25380
all 25381
imp 861 25315
imp 854 25383
imp 25382 25384
all 25385
all 25386
all 25387
all 25388
= 5920 839
imp 25390 89
all 25391
imp 25392 89
imp 25393 89
imp 836 25394
imp 25395 89
imp 25396 645
imp 629 25397
all 25398
all 25399
= 5357 638
imp 25401 89
all 25402
imp 25403 89
imp 25404 89
imp 635 25405
imp 25406 89
imp 861 25407
imp 854 25408
imp 25400 25409
all 25410
all 25411
all 25412
all 25413
all 25414
spec 870 490 3279
spec 25415 142 25416
spec 25389 127 25417
spec 25363 17 25418
spec 25324 2058 25419
spec 25300 5 25420
spec 25272 1 25421
mp 25262 25422 3279
mp 2630 25423 3279
mp 291 25424 3279
mp 24890 25261 25425
mp 25171 3279 3279
intro 25427
intro 25428
mp 25186 25426 25429
intro 25430
dne 25431
mp 2573 25432 3279
mp 25116 25170 25433
intro 25434
mp 2574 3279 25435
spec 25156 1 25160
mp 25120 25437 25169
mp 25184 3279 3279
intro 25439
intro 25440
mp 25186 25426 25441
intro 25442
dne 25443
mp 2575 25444 3279
mp 25183 25438 25445
intro 25446
mp 2576 25436 25447
intro 25448
intro 25449
= 25 804
imp 25451 89
all 25452
imp 25453 89
imp 1194 5549
imp 136 25455
spec 225 5 3279
spec 25456 636 25457
spec 7467 636 7468
mp 2630 25459 3279
mp 25454 25458 25460
mp 25101 25461 3279
mp 2522 25450 25462
mp 2579 3279 25463
intro 25464
imp 4162 2106
all 25466
* 305 142
s 25468
= 12194 25469
imp 25470 89
all 25471
imp 25472 89
* 1 25469
+ 25474 183
= 490 25475
imp 25476 89
all 25477
imp 25478 89
imp 25479 89
imp 25473 25480
imp 25481 89
imp 25467 25482
imp 25467 89
= 184 25469
imp 25485 89
all 25486
imp 25487 89
+ 25474 17
= 490 25489
imp 25490 89
all 25491
imp 25492 89
imp 25493 89
imp 25488 25494
imp 25495 89
imp 25484 25496
imp 25497 89
imp 25483 25498
imp 25499 89
subst 1047 5 636 3279 5164
imp 2571 301
imp 4162 25502
all 25503
* 12578 142
s 25505
= 306 25506
imp 25507 89
all 25508
imp 25509 89
* 1 25506
+ 25511 6
= 490 25512
imp 25513 89
all 25514
imp 25515 89
imp 25516 89
imp 25510 25517
imp 25518 89
imp 25504 25519
imp 25504 89
= 7 25506
imp 25522 89
all 25523
imp 25524 89
+ 25511 5
= 490 25526
imp 25527 89
all 25528
imp 25529 89
imp 25530 89
imp 25525 25531
imp 25532 89
imp 25521 25533
imp 25534 89
imp 25520 25535
imp 25536 89
* 2626 127
s 25538
= 7 25539
imp 25540 89
all 25541
imp 25542 89
* 1 25539
+ 25544 5
= 142 25545
imp 25546 89
all 25547
imp 25548 89
imp 25549 89
imp 25543 25550
imp 25551 89
= 6570 25539
imp 25553 89
all 25554
imp 25555 89
+ 25544 636
= 142 25557
imp 25558 89
all 25559
imp 25560 89
imp 25561 89
imp 25556 25562
imp 25563 89
+ 2626 1
* 5374 142
s 25566
= 25565 25567
imp 25568 89
all 25569
imp 25570 89
* 1 25567
+ 25572 804
= 490 25573
imp 25574 89
all 25575
imp 25576 89
imp 25577 89
imp 25571 25578
imp 25579 89
= 7 25567
imp 25581 89
all 25582
imp 25583 89
+ 25572 5
= 490 25585
imp 25586 89
all 25587
imp 25588 89
imp 25589 89
imp 25584 25590
imp 25591 89
imp 25592 23853
imp 25580 25593
* 12432 490
s 25595
= 184 25596
imp 25597 89
all 25598
imp 25599 89
* 1 25596
+ 25601 17
= 292 25602
imp 25603 89
all 25604
imp 25605 89
imp 25606 89
imp 25600 25607
imp 25608 89
= 7 25596
imp 25610 89
all 25611
imp 25612 89
+ 25601 5
= 292 25614
imp 25615 89
all 25616
imp 25617 89
imp 25618 89
imp 25613 25619
imp 25620 89
imp 25621 119
imp 25609 25622
all 25623
= 184 25188
imp 25625 89
all 25626
imp 25627 89
+ 25193 17
= 636 25629
imp 25630 89
all 25631
imp 25632 89
imp 25633 89
imp 25628 25634
imp 25635 89
imp 25201 119
imp 25636 25637
all 25638
all 25639
= 804 580
imp 25641 89
all 25642
imp 25643 89
imp 25644 89
imp 578 25645
imp 25646 89
= 804 731
imp 25648 89
all 25649
imp 25650 89
imp 25651 89
imp 730 25652
imp 25653 89
imp 25654 119
imp 25647 25655
all 25656
all 25657
all 25658
spec 744 127 3279
spec 25659 17 25660
spec 25640 636 25661
spec 25624 292 25662
spec 25594 1 25663
* 2626 490
s 25665
= 6570 25666
imp 25667 89
all 25668
imp 25669 89
* 1 25666
+ 25671 636
= 292 25672
imp 25673 89
all 25674
imp 25675 89
imp 25676 89
imp 25670 25677
imp 25678 89
= 25565 2626
imp 25680 89
all 25681
imp 25682 89
+ 5374 1
= 25684 5374
imp 25685 89
all 25686
imp 25687 89
* 5374 292
s 25689
= 7 25690
imp 25691 89
all 25692
imp 25693 89
* 1 25690
+ 25695 5
= 636 25696
imp 25697 89
all 25698
imp 25699 89
imp 25700 89
imp 25694 25701
imp 25702 89
imp 25703 25592
imp 25688 25704
spec 25159 636 3279
spec 25705 292 25706
spec 107 2058 3279
mp 25683 25707 25708
mp 25679 25709 3279
mp 25564 25664 25710
= 184 543
imp 25712 89
all 25713
imp 25714 89
* 1 543
+ 25716 17
= 490 25717
imp 25718 89
all 25719
imp 25720 89
imp 25721 89
imp 25715 25722
imp 25723 89
subst 25724 5 636 3279 3279
mp 25552 25711 25725
subst 25537 292 1 25726 3279
subst 25500 636 5 25501 25727
mp 2579 3279 25728
intro 25729
mp 25101 25465 25730
intro 25731
dne 25732
intro 25733
intro 25734
gen 25735
gen 25736
mp 2664 3279 25737
mp 24865 25738 3279
intro 25739
mp 24868 25099 25740
intro 25741
mp 24871 25056 25742
intro 25743
mp 25054 25055 25744
intro 25745
intro 25746
mp 24992 3279 3689
mp 12740 3279 3279
intro 25749
dne 25750
intro 25751
mp 25005 25748 25752
intro 25753
mp 25008 25747 25754
intro 25755
mp 24894 3279 3279
intro 25757
intro 25758
mp 24896 3279 25759
intro 25760
dne 25761
mp 24894 25756 25762
intro 25763
mp 24865 3279 3279
intro 25765
intro 25766
mp 24896 3279 25767
intro 25768
dne 25769
mp 24865 25764 25770
intro 25771
mp 24897 25772 3279
mp 24991 3279 25773
intro 25774
gen 25775
mp 24899 3279 25776
intro 25777
dne 25778
mp 24966 3279 25779
intro 25780
gen 25781
mp 24902 24941 25782
intro 25783
dne 25784
intro 25785
mp 793 3279 3279
intro 25787
intro 25788
mp 889 3279 25789
intro 25790
dne 25791
mp 793 25786 25792
intro 25793
mp 887 3279 3279
intro 25795
intro 25796
mp 889 3279 25797
intro 25798
dne 25799
mp 887 25794 25800
intro 25801
mp 890 3279 3279
intro 25803
intro 25804
mp 892 3279 25805
intro 25806
dne 25807
mp 890 25802 25808
intro 25809
mp 892 3279 16921
intro 25811
dne 25812
mp 272 25810 25813
intro 25814
mp 893 25815 3279
mp 24877 3279 25816
intro 25817
gen 25818
mp 895 3279 25819
intro 25820
dne 25821
mp 15984 3279 25822
intro 25823
gen 25824
mp 898 3279 25825
intro 25826
dne 25827
intro 25828
intro 25829
gen 25830
gen 25831
gen 25832
mp 974 24852 25833
intro 25834
imp 25004 89
imp 2664 25836
imp 25837 89
imp 25838 89
imp 272 25839
imp 25840 89
imp 25841 89
all 25842
imp 25843 89
imp 25844 89
all 25845
imp 25846 89
imp 25004 24895
imp 25848 89
imp 25849 89
all 25850
imp 25851 89
imp 25852 89
all 25853
spec 24915 17 24940
= 5276 7845
imp 25856 89
all 25857
imp 25858 89
+ 7850 292
= 17 25860
imp 25861 89
all 25862
imp 25863 89
imp 25864 89
imp 25859 25865
imp 25866 89
imp 25867 89
imp 7842 25868
imp 25869 89
imp 25870 89
imp 272 25871
imp 25872 89
imp 25873 89
all 25874
imp 25875 89
imp 25876 89
all 25877
imp 25878 89
= 6570 12442
imp 25880 89
all 25881
imp 25882 89
+ 12447 636
= 17 25884
imp 25885 89
all 25886
imp 25887 89
imp 25888 89
imp 25883 25889
imp 25890 89
imp 25891 89
imp 12439 25892
imp 25893 89
imp 25894 89
imp 272 25895
imp 25896 89
imp 25897 89
all 25898
imp 25899 89
imp 25900 89
all 25901
imp 25902 89
= 127 25860
imp 25904 89
all 25905
imp 25906 89
imp 25907 89
imp 25859 25908
imp 25909 89
imp 25910 89
imp 25038 25911
imp 25912 89
imp 25913 89
imp 25015 25914
imp 25915 89
imp 25916 89
all 25917
imp 25918 89
spec 25901 5 3279
spec 25917 1 3279
mp 25004 25738 3279
intro 25922
mp 25838 25099 25923
intro 25924
mp 25841 25921 25925
intro 25926
mp 25919 25920 25927
intro 25928
intro 25929
mp 24992 3279 25752
mp 25005 25931 3689
intro 25932
mp 25008 25930 25933
intro 25934
mp 25848 3279 25759
intro 25936
dne 25937
mp 24894 25935 25938
intro 25939
mp 25004 3279 3279
intro 25941
intro 25942
mp 25848 3279 25943
intro 25944
dne 25945
mp 25004 25940 25946
intro 25947
mp 25849 25948 3279
mp 25903 3279 25949
intro 25950
gen 25951
mp 25851 3279 25952
intro 25953
dne 25954
mp 25879 3279 25955
intro 25956
gen 25957
mp 25854 25855 25958
intro 25959
dne 25960
intro 25961
mp 793 25962 25792
intro 25963
mp 887 25964 25800
intro 25965
mp 890 25966 25808
intro 25967
mp 272 25968 25813
intro 25969
mp 893 25970 3279
mp 25847 3279 25971
intro 25972
gen 25973
mp 895 3279 25974
intro 25975
dne 25976
mp 7799 3279 25977
intro 25978
gen 25979
mp 898 3279 25980
intro 25981
dne 25982
intro 25983
intro 25984
gen 25985
gen 25986
gen 25987
mp 943 25835 25988
intro 25989
* 424 636
s 25991
= 7 25992
imp 25993 89
all 25994
imp 25995 89
* 1 25992
+ 25997 5
= 804 25998
imp 25999 89
all 26000
imp 26001 89
imp 26002 89
imp 25996 26003
imp 26004 89
imp 26005 89
all 26006
imp 846 89
all 26008
imp 26009 89
= 2363 284
imp 26011 89
all 26012
imp 26013 89
imp 26014 89
imp 282 26015
imp 26016 89
imp 26017 89
all 26018
imp 26019 89
all 26020
spec 461 292 3279
spec 26021 490 26022
spec 26010 5 26023
= 184 25992
imp 26025 89
all 26026
imp 26027 89
+ 25997 17
= 804 26029
imp 26030 89
all 26031
imp 26032 89
imp 26033 89
imp 26028 26034
imp 26035 89
* 675 804
s 26037
= 7 26038
imp 26039 89
all 26040
imp 26041 89
* 1 26038
+ 26043 5
= 837 26044
imp 26045 89
all 26046
imp 26047 89
imp 26048 89
imp 26042 26049
imp 26050 89
* 675 292
s 26052
= 184 26053
imp 26054 89
all 26055
imp 26056 89
* 1 26053
+ 26058 17
= 636 26059
imp 26060 89
all 26061
imp 26062 89
imp 26063 89
imp 26057 26064
imp 26065 89
= 7 26053
imp 26067 89
all 26068
imp 26069 89
+ 26058 5
= 636 26071
imp 26072 89
all 26073
imp 26074 89
imp 26075 89
imp 26070 26076
imp 26077 89
imp 26078 119
imp 26066 26079
s 8781
= 184 26081
imp 26082 89
all 26083
imp 26084 89
* 1 26081
+ 26086 17
= 804 26087
imp 26088 89
all 26089
imp 26090 89
imp 26091 89
imp 26085 26092
imp 26093 89
= 7 26081
imp 26095 89
all 26096
imp 26097 89
+ 26086 5
= 804 26099
imp 26100 89
all 26101
imp 26102 89
imp 26103 89
imp 26098 26104
imp 26105 89
imp 26106 119
imp 26094 26107
all 26108
* 424 804
s 26110
= 184 26111
imp 26112 89
all 26113
imp 26114 89
* 1 26111
+ 26116 17
= 837 26117
imp 26118 89
all 26119
imp 26120 89
imp 26121 89
imp 26115 26122
imp 26123 89
= 7 26111
imp 26125 89
all 26126
imp 26127 89
+ 26116 5
= 837 26129
imp 26130 89
all 26131
imp 26132 89
imp 26133 89
imp 26128 26134
imp 26135 89
imp 26136 119
imp 26124 26137
all 26138
all 26139
= 2363 580
imp 26141 89
all 26142
imp 26143 89
imp 26144 89
imp 578 26145
imp 26146 89
= 2363 731
imp 26148 89
all 26149
imp 26150 89
imp 26151 89
imp 730 26152
imp 26153 89
imp 26154 119
imp 26147 26155
all 26156
all 26157
all 26158
spec 744 490 3279
spec 26159 142 26160
spec 26140 17 26161
spec 26109 1 26162
spec 26080 5 26163
imp 26051 26078
imp 21523 26165
imp 797 25293
all 26167
spec 26168 17 3279
spec 26166 1 26169
mp 19291 26170 3279
mp 26005 26171 3279
mp 16548 26164 26172
mp 16766 26173 3279
subst 26051 1 5 26174 3279
mp 26036 3279 26175
intro 26176
gen 26177
mp 26007 26024 26178
intro 26179
dne 26180
intro 26181
intro 26182
intro 26183
gen 26184
gen 26185
gen 26186
gen 26187
gen 26188
gen 26189
gen 26190
mp 871 25990 26191
intro 26192
imp 489 409
imp 370 26194
all 26195
= 22835 5
imp 26197 89
all 26198
imp 26199 89
imp 26200 89
imp 26196 26201
imp 26202 89
imp 26203 89
imp 370 26204
imp 26205 89
imp 26206 89
all 26207
+ 9094 1
= 26209 5
imp 26210 89
all 26211
imp 26212 89
imp 26213 89
imp 412 26214
imp 26215 89
imp 26216 89
imp 370 26217
imp 26218 89
imp 26219 89
all 26220
imp 26221 89
spec 422 128 3279
spec 26222 5 26223
imp 846 291
imp 1965 26225
all 26226
all 26227
imp 26228 89
imp 2039 26229
imp 26230 89
imp 26231 89
all 26232
imp 26233 89
imp 26234 89
all 26235
imp 26236 89
imp 813 764
imp 797 26238
all 26239
all 26240
imp 26241 89
all 26242
= 8 490
imp 26244 89
all 26245
imp 26246 89
imp 26247 409
imp 370 26248
all 26249
imp 846 764
imp 1965 26251
all 26252
all 26253
imp 26254 89
all 26255
imp 26256 89
imp 12215 26257
imp 26250 26258
imp 370 26259
= 16620 5
imp 26261 89
all 26262
imp 26263 89
imp 25292 764
imp 629 26265
all 26266
all 26267
imp 26268 89
all 26269
imp 26270 89
imp 26264 26271
imp 412 26272
imp 370 26273
all 26274
= 2523 638
imp 26276 89
all 26277
imp 26278 89
imp 26279 89
imp 635 26280
imp 26281 89
imp 26282 764
imp 629 26283
all 26284
all 26285
imp 26286 89
all 26287
imp 26288 89
imp 16633 26289
imp 412 26290
imp 370 26291
all 26292
all 26293
spec 777 142 3279
spec 26294 127 26295
spec 26275 17 26296
spec 26260 1 26297
mp 370 26298 3279
mp 26196 26299 3279
= 9746 17694
imp 26301 89
all 26302
imp 26303 89
= 9758 9094
imp 26305 89
all 26306
imp 26307 89
imp 26213 12215
imp 26308 26309
= 16620 17
imp 26311 89
all 26312
imp 26313 89
imp 123 26264
imp 26314 26315
all 26316
spec 140 142 3279
spec 26317 9817 26318
spec 26310 1 26319
= 9817 9817
spec 26302 5 3279
refl 9817
law 26323
mp 26321 26322 26324
intro 26325
mp 26304 26320 26326
mp 26200 26327 3279
mp 22828 26300 26328
imp 25292 291
imp 2522 26330
all 26331
all 26332
imp 26333 89
imp 4106 26334
imp 26335 89
imp 26336 89
all 26337
imp 26338 89
imp 26339 89
all 26340
imp 26341 89
s 19461
= 676 26343
imp 26344 89
all 26345
imp 26346 89
* 1 26343
+ 26348 142
= 5 26349
imp 26350 89
all 26351
imp 26352 89
imp 26353 89
imp 26347 26354
imp 26355 89
= 142 24883
imp 26357 89
all 26358
imp 26359 89
imp 26360 89
imp 24881 26361
imp 26362 89
= 127 24883
imp 26364 89
all 26365
imp 26366 89
imp 26367 89
imp 24881 26368
imp 26369 89
imp 26363 26370
imp 1965 26371
all 26372
all 26373
imp 26374 89
imp 26356 26375
imp 26376 89
imp 26377 89
all 26378
imp 26247 300
imp 370 26380
all 26381
imp 23734 615
imp 370 26383
all 26384
* 903 142
s 26386
= 184 26387
imp 26388 89
all 26389
imp 26390 89
* 1 26387
+ 26392 17
= 5 26393
imp 26394 89
all 26395
imp 26396 89
imp 26397 89
imp 26391 26398
imp 26399 89
= 490 638
imp 26401 89
all 26402
imp 26403 89
imp 26404 89
imp 635 26405
imp 26406 89
imp 26407 652
imp 2522 26408
all 26409
all 26410
imp 26411 89
imp 26400 26412
imp 26413 89
imp 26414 89
all 26415
imp 26416 89
imp 405 26417
imp 26385 26418
imp 611 26419
imp 405 494
imp 370 26421
all 26422
= 5 16759
imp 26424 89
all 26425
imp 26426 89
imp 26427 89
imp 16758 26428
imp 26429 89
= 292 806
imp 26431 89
all 26432
imp 26433 89
imp 26434 89
imp 803 26435
imp 26436 89
= 127 806
imp 26438 89
all 26439
imp 26440 89
imp 26441 89
imp 803 26442
imp 26443 89
imp 26437 26444
imp 629 26445
all 26446
all 26447
imp 26448 89
imp 26430 26449
imp 26450 89
imp 26451 89
all 26452
imp 26453 89
imp 489 26454
imp 26423 26455
imp 485 26456
all 26457
spec 668 1 3279
spec 667 5 26459
spec 26458 127 26460
spec 26420 17 26461
mp 366 26462 3279
mp 26382 26463 3279
= 26209 17
imp 26465 89
all 26466
imp 26467 89
= 128 9094
imp 26469 89
all 26470
imp 26471 89
= 143 9097
imp 26473 89
all 26474
imp 26475 89
+ 9097 1
= 26477 5
imp 26478 89
all 26479
imp 26480 89
imp 26481 749
imp 26476 26482
spec 23304 17694 23305
spec 26483 5 26484
= 22741 17694
spec 26470 490 3279
spec 8232 490 8233
mp 26486 26487 26488
intro 26489
mp 26472 26485 26490
mp 26468 26491 3279
mp 132 26464 26492
imp 25315 291
imp 4122 26494
all 26495
all 26496
imp 26497 89
imp 6557 26498
imp 26499 89
imp 26500 89
all 26501
imp 26502 89
imp 26503 89
all 26504
imp 26505 89
spec 26504 1 3279
imp 846 26370
imp 1965 26508
all 26509
all 26510
imp 26511 89
imp 26356 26512
imp 26513 89
spec 26337 17 3279
mp 26356 3279 3279
= 490 25194
imp 26517 89
all 26518
imp 26519 89
imp 26520 89
imp 25192 26521
imp 26522 89
= 142 25194
imp 26524 89
all 26525
imp 26526 89
imp 26527 89
imp 25192 26528
imp 26529 89
imp 26523 26530
imp 16628 26531
= 490 806
imp 26533 89
all 26534
imp 26535 89
imp 26536 89
imp 803 26537
imp 26538 89
imp 26437 26539
imp 4122 26540
all 26541
spec 26542 5 3279
spec 26532 1 26543
mp 1965 26544 3279
* 424 837
s 26546
= 7 26547
imp 26548 89
all 26549
imp 26550 89
* 1 26547
+ 26552 5
= 2363 26553
imp 26554 89
all 26555
imp 26556 89
imp 26557 89
imp 26551 26558
imp 26559 89
imp 26560 26523
imp 16628 26561
imp 25315 26437
imp 4122 26563
all 26564
spec 26565 5 3279
spec 26562 1 26566
mp 1965 26567 3279
mp 846 26568 3279
mp 26363 26545 26569
intro 26570
intro 26571
gen 26572
gen 26573
mp 26511 26516 26574
intro 26575
mp 26514 26515 26576
intro 26577
mp 26339 26507 26578
intro 26579
intro 26580
mp 26374 3279 3279
intro 26582
intro 26583
mp 26376 3279 26584
intro 26585
dne 26586
mp 26374 26581 26587
intro 26588
intro 26516
intro 26590
mp 26376 3279 26591
intro 26592
dne 26593
mp 26356 26589 26594
intro 26595
mp 26377 26596 3279
mp 26506 3279 26597
intro 26598
gen 26599
mp 26379 26493 26600
intro 26601
dne 26602
mp 26342 3279 26603
intro 26604
gen 26605
mp 26243 26329 26606
intro 26607
dne 26608
intro 26609
mp 26200 3279 3279
intro 26611
intro 26612
mp 26202 3279 26613
intro 26614
dne 26615
mp 26200 26610 26616
intro 26617
mp 26196 3279 3279
intro 26619
intro 26620
mp 26202 3279 26621
intro 26622
dne 26623
mp 26196 26618 26624
intro 26625
mp 26203 3279 3279
intro 26627
intro 26628
mp 26205 3279 26629
intro 26630
dne 26631
mp 26203 26626 26632
intro 26633
mp 370 3279 3279
intro 26635
intro 26636
mp 26205 3279 26637
intro 26638
dne 26639
mp 370 26634 26640
intro 26641
mp 26206 26642 3279
mp 26237 3279 26643
intro 26644
gen 26645
mp 26208 26224 26646
intro 26647
dne 26648
gen 26649
gen 26650
gen 26651
gen 26652
mp 830 26193 26653
intro 26654
imp 813 26370
imp 2192 26656
all 26657
all 26658
imp 26659 89
all 26660
imp 26661 89
imp 405 26662
all 26663
spec 26663 5 3279
mp 14811 26665 14837
intro 26666
= 184 675
imp 26668 89
all 26669
imp 26670 89
imp 26671 26656
all 26672
all 26673
imp 26674 89
all 26675
imp 26676 89
imp 541 26677
imp 26663 26678
all 26679
= 2 17
imp 26681 89
all 26682
imp 26683 89
imp 276 765
all 26685
all 26686
imp 26687 89
all 26688
imp 26689 89
imp 26684 26690
ind 26663
= 0 284
imp 26693 89
all 26694
imp 26695 89
imp 26696 89
imp 282 26697
imp 26698 89
imp 24890 26699
imp 276 26700
all 26701
all 26702
spec 26688 0 3279
= 779 0
imp 26705 89
all 26706
imp 26707 89
imp 112 5549
imp 26708 26709
spec 16646 0 16647
spec 26710 5 26711
mp 276 26712 3279
spec 112 5 3279
mp 26684 26713 26714
mp 19348 19349 26715
intro 26716
dne 26717
intro 26718
intro 26719
gen 26720
gen 26721
mp 26703 26704 26722
intro 26723
intro 26724
mp 26691 26692 26725
mp 405 3279 3279
= 184 677
imp 26728 89
all 26729
imp 26730 89
imp 846 652
imp 26731 26732
all 26733
all 26734
imp 26735 89
all 26736
imp 26737 89
imp 25201 89
all 26739
imp 813 89
all 26741
imp 26742 89
= 837 284
imp 26744 89
all 26745
imp 26746 89
imp 26747 89
imp 282 26748
imp 26749 89
imp 26750 89
all 26751
imp 26752 89
all 26753
spec 461 490 3279
spec 26754 142 26755
spec 26743 5 26756
imp 25292 26444
imp 907 26758
all 26759
all 26760
imp 26761 89
all 26762
imp 26763 89
= 184 8905
imp 26765 89
all 26766
imp 26767 89
* 1 8905
+ 26769 17
= 5 26770
imp 26771 89
all 26772
imp 26773 89
imp 26774 89
imp 26768 26775
imp 26776 89
imp 26539 26444
imp 797 26778
all 26779
all 26780
imp 26781 89
imp 26777 26782
imp 26783 89
imp 26784 89
all 26785
imp 26247 296
imp 370 26787
all 26788
* 677 292
s 26790
= 184 26791
imp 26792 89
all 26793
imp 26794 89
* 1 26791
+ 26796 17
= 5 26797
imp 26798 89
all 26799
imp 26800 89
imp 26801 89
imp 26795 26802
imp 26803 89
= 292 839
imp 26805 89
all 26806
imp 26807 89
imp 26808 89
imp 836 26809
imp 26810 89
= 127 839
imp 26812 89
all 26813
imp 26814 89
imp 26815 89
imp 836 26816
imp 26817 89
imp 26811 26818
imp 1965 26819
all 26820
all 26821
imp 26822 89
imp 26804 26823
imp 26824 89
imp 26825 89
all 26826
imp 26827 89
imp 26247 26828
imp 26789 26829
imp 1367 26830
imp 405 1922
imp 370 26832
all 26833
= 5 26029
imp 26835 89
all 26836
imp 26837 89
imp 26838 89
imp 26028 26839
imp 26840 89
= 636 25285
imp 26842 89
all 26843
imp 26844 89
imp 26845 89
imp 25283 26846
imp 26847 89
= 127 25285
imp 26849 89
all 26850
imp 26851 89
imp 26852 89
imp 25283 26853
imp 26854 89
imp 26848 26855
imp 629 26856
all 26857
all 26858
imp 26859 89
imp 26841 26860
imp 26861 89
imp 26862 89
all 26863
imp 26864 89
imp 23734 26865
imp 26834 26866
imp 5724 26867
all 26868
= 804 638
imp 26870 89
all 26871
imp 26872 89
imp 26873 89
imp 635 26874
imp 26875 89
imp 26876 652
imp 629 26877
all 26878
all 26879
imp 26880 89
imp 625 26881
imp 26882 89
imp 26883 89
all 26884
imp 26885 89
imp 405 26886
imp 618 26887
imp 611 26888
all 26889
all 26890
spec 668 5 3279
spec 26891 127 26892
spec 26869 17 26893
spec 26831 1 26894
mp 485 26895 3279
= 8 636
imp 26897 89
all 26898
imp 26899 89
imp 26900 296
imp 370 26901
spec 26902 1 3279
mp 370 26903 3279
= 143 292
imp 26905 89
all 26906
imp 26907 89
imp 22828 123
imp 14913 26909
spec 140 1 3279
spec 139 127 26911
spec 26910 490 26912
mp 489 26913 3279
mp 26908 26914 3279
mp 23734 26904 26915
intro 26916
intro 26917
gen 26918
mp 497 26896 26919
= 16620 142
imp 26921 89
all 26922
imp 26923 89
imp 16633 123
imp 25454 26925
spec 139 292 26911
spec 26926 127 26927
* 675 636
s 26929
= 7 26930
imp 26931 89
all 26932
imp 26933 89
* 1 26930
+ 26935 5
= 804 26936
imp 26937 89
all 26938
imp 26939 89
imp 26940 89
imp 26934 26941
imp 26942 89
= 8 804
imp 26944 89
all 26945
imp 26946 89
imp 26943 26947
= 8 837
imp 26949 89
all 26950
imp 26951 89
imp 846 26952
all 26953
= 8 2363
imp 26955 89
all 26956
imp 26957 89
imp 26017 26958
all 26959
all 26960
spec 673 292 3279
spec 26961 490 26962
spec 26954 17 26963
spec 26948 1 26964
mp 25201 26965 3279
mp 26900 26928 26966
mp 26924 26967 3279
mp 489 26920 26968
imp 25315 26818
imp 2062 26970
all 26971
all 26972
imp 26973 89
all 26974
imp 26975 89
spec 26974 1 3279
imp 21264 89
= 779 636
imp 26979 89
all 26980
imp 26981 89
= 292 26129
imp 26983 89
all 26984
imp 26985 89
imp 26986 89
imp 26128 26987
imp 26988 89
= 142 26129
imp 26990 89
all 26991
imp 26992 89
imp 26993 89
imp 26128 26994
imp 26995 89
imp 26989 26996
imp 26982 26997
= 490 25285
imp 26999 89
all 27000
imp 27001 89
imp 27002 89
imp 25283 27003
imp 27004 89
imp 26848 27005
imp 2522 27006
all 27007
spec 27008 5 3279
spec 26998 1 27009
mp 797 27010 3279
* 424 2363
s 27012
= 7 27013
imp 27014 89
all 27015
imp 27016 89
* 1 27013
+ 27018 5
= 2523 27019
imp 27020 89
all 27021
imp 27022 89
imp 27023 89
imp 27017 27024
imp 27025 89
imp 27026 26989
imp 26982 27027
imp 25339 26848
imp 2522 27029
all 27030
spec 27031 5 3279
spec 27028 1 27032
mp 797 27033 3279
mp 25292 27034 3279
mp 26539 27011 27035
intro 27036
spec 25456 490 25457
spec 7467 490 7468
mp 907 27039 3279
mp 14918 27038 27040
mp 26978 27041 3279
mp 797 27037 27042
mp 26444 3279 27043
intro 27044
* 6 804
s 27046
= 184 27047
imp 27048 89
all 27049
imp 27050 89
* 1 27047
+ 27052 17
= 142 27053
imp 27054 89
all 27055
imp 27056 89
imp 27057 89
imp 27051 27058
imp 27059 89
subst 1047 5 490 3279 5164
* 903 837
s 27062
= 7 27063
imp 27064 89
all 27065
imp 27066 89
* 1 27063
+ 27068 5
= 2363 27069
imp 27070 89
all 27071
imp 27072 89
imp 27073 89
imp 27067 27074
imp 27075 89
* 2058 804
s 27077
= 7 27078
imp 27079 89
all 27080
imp 27081 89
* 1 27078
+ 27083 5
= 142 27084
imp 27085 89
all 27086
imp 27087 89
imp 27088 89
imp 27082 27089
imp 27090 89
= 676 27063
imp 27092 89
all 27093
imp 27094 89
+ 27068 142
= 2363 27096
imp 27097 89
all 27098
imp 27099 89
imp 27100 89
imp 27095 27101
imp 27102 89
* 2058 2363
s 27104
= 4094 27105
imp 27106 89
all 27107
imp 27108 89
* 1 27105
+ 27110 490
= 2523 27111
imp 27112 89
all 27113
imp 27114 89
imp 27115 89
imp 27109 27116
imp 27117 89
= 7 27105
imp 27119 89
all 27120
imp 27121 89
+ 27110 5
= 2523 27123
imp 27124 89
all 27125
imp 27126 89
imp 27127 89
imp 27122 27128
imp 27129 89
imp 27130 5484
imp 27118 27131
* 2626 2523
s 27133
= 184 27134
imp 27135 89
all 27136
imp 27137 89
* 1 27134
+ 27139 17
= 5357 27140
imp 27141 89
all 27142
imp 27143 89
imp 27144 89
imp 27138 27145
imp 27146 89
= 7 27134
imp 27148 89
all 27149
imp 27150 89
+ 27139 5
= 5357 27152
imp 27153 89
all 27154
imp 27155 89
imp 27156 89
imp 27151 27157
imp 27158 89
imp 27159 119
imp 27147 27160
all 27161
* 424 5357
s 27163
= 184 27164
imp 27165 89
all 27166
imp 27167 89
* 1 27164
+ 27169 17
= 5837 27170
imp 27171 89
all 27172
imp 27173 89
imp 27174 89
imp 27168 27175
imp 27176 89
= 7 27164
imp 27178 89
all 27179
imp 27180 89
+ 27169 5
= 5837 27182
imp 27183 89
all 27184
imp 27185 89
imp 27186 89
imp 27181 27187
imp 27188 89
imp 27189 119
imp 27177 27190
all 27191
all 27192
= 5920 580
imp 27194 89
all 27195
imp 27196 89
imp 27197 89
imp 578 27198
imp 27199 89
= 5920 731
imp 27201 89
all 27202
imp 27203 89
imp 27204 89
imp 730 27205
imp 27206 89
imp 27207 119
imp 27200 27208
all 27209
all 27210
all 27211
spec 744 837 3279
spec 27212 804 27213
spec 27193 490 27214
spec 27162 127 27215
spec 27132 1 27216
mp 27103 27217 3279
mp 27076 27218 3279
subst 27091 127 1 27219 3279
intro 27220
* 6 2363
s 27222
= 184 27223
imp 27224 89
all 27225
imp 27226 89
* 1 27223
+ 27228 17
= 2523 27229
imp 27230 89
all 27231
imp 27232 89
imp 27233 89
imp 27227 27234
imp 27235 89
subst 5734 490 5 27061 5749
subst 27236 5 490 27237 3279
mp 27076 27221 27238
subst 27060 490 5 27061 27239
mp 26444 3279 27240
intro 27241
mp 26978 27045 27242
intro 27243
dne 27244
intro 27245
intro 27246
gen 27247
gen 27248
mp 26761 26977 27249
intro 27250
intro 27251
mp 26781 3279 3279
intro 27253
intro 27254
mp 26783 3279 27255
intro 27256
dne 27257
mp 26781 27252 27258
intro 27259
mp 26777 3279 3279
intro 27261
intro 27262
mp 26783 3279 27263
intro 27264
dne 27265
mp 26777 27260 27266
intro 27267
mp 26784 27268 3279
mp 26976 3279 27269
intro 27270
gen 27271
mp 26786 26969 27272
intro 27273
dne 27274
mp 26764 3279 27275
intro 27276
gen 27277
mp 26740 26757 27278
intro 27279
dne 27280
mp 26738 3279 27281
intro 27282
gen 27283
mp 26661 26727 27284
intro 27285
dne 27286
intro 27287
imp 201 123
imp 19921 27289
spec 139 208 26911
spec 27290 17 27291
mp 117 27292 12327
mp 541 27293 3279
mp 405 27288 27294
intro 27295
intro 27296
gen 27297
mp 26680 26726 27298
mp 26664 26667 27299
intro 27300
intro 27301
intro 27302
gen 27303
gen 27304
gen 27305
gen 27306
mp 778 26655 27307
intro 27308
+ 588 5
= 27310 490
imp 27311 89
all 27312
imp 27313 89
imp 27314 89
imp 730 27315
imp 27316 89
+ 588 17
= 27318 490
imp 27319 89
all 27320
imp 27321 89
imp 27322 89
imp 578 27323
imp 27324 89
= 779 8905
imp 27326 89
all 27327
imp 27328 89
* 8905 1
+ 27330 127
= 27331 292
imp 27332 89
all 27333
imp 27334 89
imp 27335 89
imp 27329 27336
imp 27337 89
= 7 8905
imp 27339 89
all 27340
imp 27341 89
+ 27330 5
= 27343 292
imp 27344 89
all 27345
imp 27346 89
imp 27347 89
imp 27342 27348
imp 27349 89
imp 27350 1193
imp 27338 27351
* 26791 1
+ 27353 17
= 27354 636
imp 27355 89
all 27356
imp 27357 89
imp 27358 89
imp 26795 27359
imp 27360 89
= 7 26791
imp 27362 89
all 27363
imp 27364 89
+ 27353 5
= 27366 636
imp 27367 89
all 27368
imp 27369 89
imp 27370 89
imp 27365 27371
imp 27372 89
imp 27373 119
imp 27361 27374
all 27375
= 701 804
imp 27377 89
all 27378
imp 27379 89
imp 27380 89
imp 700 27381
imp 27382 89
= 430 804
imp 27384 89
all 27385
imp 27386 89
imp 27387 89
imp 428 27388
imp 27389 89
imp 27390 119
imp 27383 27391
all 27392
all 27393
spec 720 142 3279
spec 27394 277 27395
spec 27376 5 27396
spec 27352 1 27397
+ 26769 5
= 292 27399
imp 27400 89
all 27401
imp 27402 89
imp 27403 89
imp 27342 27404
imp 27405 89
imp 27406 27350
* 631 1
+ 27408 5
= 27409 636
imp 27410 89
all 27411
imp 27412 89
imp 27413 89
imp 635 27414
imp 27415 89
imp 645 27416
all 27417
= 804 284
imp 27419 89
all 27420
imp 27421 89
imp 27422 89
imp 282 27423
imp 27424 89
= 444 804
imp 27426 89
all 27427
imp 27428 89
imp 27429 89
imp 282 27430
imp 27431 89
imp 27425 27432
all 27433
all 27434
spec 725 142 3279
spec 27435 127 27436
spec 27418 17 27437
spec 27407 5 27438
mp 587 27439 3279
mp 27325 27398 27440
spec 27407 1 27438
mp 738 27442 3279
mp 27317 27441 27443
intro 27444
intro 27445
gen 27446
gen 27447
gen 27448
gen 27449
gen 27450
mp 745 27309 27451
intro 27452
mp 282 3279 3279
intro 27454
intro 27455
mp 290 3279 27456
intro 27457
dne 27458
mp 282 3279 27459
mp 288 3279 3279
intro 27461
intro 27462
mp 290 3279 27463
intro 27464
dne 27465
spec 27320 1 3279
* 546 5
+ 27468 17
= 27469 1
subst 4403 142 284 3279 8223
= 27469 42
= 588 579
spec 66 278 3279
spec 27473 1 27474
refl 444
law 27476
subst 27472 443 283 27475 27477
subst 27470 284 142 27471 27478
mp 445 27467 27479
intro 27480
mp 27322 3279 27481
intro 27482
gen 27483
mp 287 27466 27484
intro 27485
dne 27486
mp 448 27460 27487
intro 27488
intro 27489
gen 27490
gen 27491
gen 27492
gen 27493
mp 726 27453 27494
intro 27495
imp 687 89
all 27497
+ 682 17
= 683 27499
= 10059 8231
= 142 127
imp 27501 27502
spec 23848 17 23849
spec 27503 682 27504
+ 16373 142
= 27506 1
= 292 1
* 677 1
+ 27509 127
+ 16373 127
= 27510 27511
= 779 677
imp 27513 89
all 27514
imp 27515 89
= 676 903
imp 27517 89
all 27518
imp 27519 89
+ 1982 127
= 27521 292
+ 27509 142
= 27523 292
imp 27524 219
imp 27522 27525
imp 27520 27526
= 4094 2058
imp 27528 89
all 27529
imp 27530 89
+ 2541 142
= 27532 636
* 903 1
+ 27534 490
= 27535 636
imp 27536 219
imp 27533 27537
imp 27531 27538
all 27539
= 5276 2626
imp 27541 89
all 27542
imp 27543 89
+ 4126 490
= 27545 804
* 2058 1
+ 27547 17
= 27548 804
imp 27549 219
imp 27546 27550
imp 27544 27551
all 27552
all 27553
= 676 5374
imp 27555 89
all 27556
imp 27557 89
+ 4175 127
= 27559 837
* 2626 1
+ 27561 17
= 27562 837
imp 27563 219
imp 27560 27564
imp 27558 27565
all 27566
all 27567
all 27568
all 23779
spec 695 490 3279
spec 27570 142 27571
spec 27569 17 27572
spec 27554 127 27573
spec 27540 1 27574
spec 27527 5 27575
mp 27516 27576 3279
mp 687 27577 3279
mp 684 27578 3279
mp 123 5148 27579
= 4094 903
imp 27581 89
all 27582
imp 27583 89
= 27506 292
= 27510 292
imp 27586 405
imp 27585 27587
imp 27584 27588
= 5276 2058
imp 27590 89
all 27591
imp 27592 89
+ 2541 490
= 27594 636
+ 27534 142
= 27596 636
imp 27597 219
imp 27595 27598
imp 27593 27599
all 27600
= 6570 2626
imp 27602 89
all 27603
imp 27604 89
+ 4126 292
= 27606 804
imp 27607 27550
imp 27605 27608
all 27609
all 27610
spec 27569 127 27572
spec 27611 17 27612
spec 27601 5 27613
spec 27589 1 27614
mp 681 27615 3279
mp 684 27616 3279
mp 687 27617 3279
mp 219 27580 27618
subst 1047 5 1 27619 5164
subst 1068 1 5 27620 3370
refl 27499
law 27622
subst 27512 5 1 27621 27623
= 1 27521
refl 686
law 27626
subst 27625 686 490 3279 27627
subst 27508 686 27499 27624 27628
subst 27507 490 27499 27629 3279
mp 27500 27505 27630
mp 16227 3279 27631
intro 27632
gen 27633
mp 27498 3279 27634
intro 27635
dne 27636
mp 37 3279 27637
intro 27638
gen 27639
mp 704 3279 27640
intro 27641
dne 27642
intro 27643
mp 712 3279 3279
intro 27645
intro 27646
mp 714 3279 27647
intro 27648
dne 27649
mp 712 27644 27650
intro 27651
mp 428 3279 3279
intro 27653
intro 27654
mp 714 3279 27655
intro 27656
dne 27657
mp 428 27652 27658
intro 27659
mp 715 27660 3279
intro 27661
mp 705 3279 3279
intro 27663
intro 27664
mp 707 3279 27665
intro 27666
dne 27667
mp 705 27662 27668
intro 27669
intro 24693
intro 27671
mp 707 3279 27672
intro 27673
dne 27674
mp 700 27670 27675
intro 27676
mp 708 27677 3279
intro 27678
intro 27679
gen 27680
gen 27681
gen 27682
gen 27683
mp 721 27496 27684
intro 27685
s 27506
+ 27687 1
= 27688 27506
imp 27689 89
all 27690
imp 27691 89
spec 196 683 3279
+ 27521 1
= 27694 27506
imp 27695 89
all 27696
imp 27697 89
= 27688 27521
imp 27699 89
all 27700
imp 27701 89
+ 16820 490
s 27703
+ 27704 1
+ 18802 142
= 27705 27706
imp 27707 89
all 27708
imp 27709 89
+ 27706 1
= 27711 5
imp 27712 89
all 27713
imp 27714 89
= 27705 5
imp 27716 89
all 27717
imp 27718 89
imp 27715 27719
imp 27710 27720
* 2058 142
+ 27722 292
s 27723
+ 27724 1
= 27725 17
imp 27726 89
all 27727
imp 27728 89
= 27725 5
imp 27730 89
all 27731
imp 27732 89
imp 123 27733
imp 27729 27734
all 27735
s 683
spec 140 27737 3279
spec 27736 686 27738
spec 27721 683 27739
+ 16373 677
+ 27741 1
= 27742 27521
imp 27743 89
all 27744
imp 27745 89
= 27688 27741
imp 27747 89
all 27748
imp 27749 89
+ 16820 903
= 27705 27751
imp 27752 89
all 27753
imp 27754 89
+ 27751 1
= 27756 5
imp 27757 89
all 27758
imp 27759 89
imp 27760 27719
imp 27755 27761
+ 682 675
spec 27736 27763 27738
spec 27762 686 27764
+ 16373 675
+ 27766 1
= 27767 27741
imp 27768 89
all 27769
imp 27770 89
= 27688 27766
imp 27772 89
all 27773
imp 27774 89
+ 16820 677
= 27705 27776
imp 27777 89
all 27778
imp 27779 89
+ 27776 1
= 27781 5
imp 27782 89
all 27783
imp 27784 89
imp 27785 27719
imp 27780 27786
+ 682 424
spec 27736 27788 27738
spec 27787 27763 27789
= 27737 27788
= 27687 1
imp 27792 27719
spec 125 27737 3279
spec 27793 27788 27794
= 1 27766
addS 682 127
law 27797
refl 27788
law 27799
subst 27796 27788 27737 27798 27800
mp 27791 27795 27801
mp 27775 27790 27802
= 18790 16373
imp 27804 89
all 27805
imp 27806 89
+ 16820 1
= 27808 16820
imp 27809 89
all 27810
imp 27811 89
+ 16820 5
= 27781 27813
imp 27814 89
all 27815
imp 27816 89
imp 18730 27817
imp 27812 27818
+ 27722 1
= 27820 27722
imp 27821 89
all 27822
imp 27823 89
+ 27722 17
+ 27825 1
+ 27722 5
= 27826 27827
imp 27828 89
all 27829
imp 27830 89
imp 123 27831
imp 27824 27832
all 27833
+ 25665 1
= 27835 127
imp 27836 89
all 27837
imp 27838 89
+ 25665 17
+ 27840 1
= 27841 150
imp 27842 89
all 27843
imp 27844 89
imp 123 27845
imp 27839 27846
all 27847
all 27848
spec 159 682 3279
spec 27849 682 27850
spec 27834 424 27851
spec 27819 675 27852
spec 107 682 3279
mp 27807 27853 27854
mp 681 27855 3279
mp 27771 27803 27856
mp 27750 27765 27857
+ 1982 1
= 27859 27521
imp 27860 89
all 27861
imp 27862 89
= 27742 1982
imp 27864 89
all 27865
imp 27866 89
= 27756 18802
imp 27868 89
all 27869
imp 27870 89
= 18803 5
imp 27872 89
all 27873
imp 27874 89
imp 27875 27760
imp 27871 27876
+ 27722 2058
+ 27878 1
= 27879 17
imp 27880 89
all 27881
imp 27882 89
= 27879 5
imp 27884 89
all 27885
imp 27886 89
imp 123 27887
imp 27883 27888
all 27889
spec 140 27763 3279
spec 27890 685 27891
spec 27877 686 27892
* 677 183
+ 27894 1
= 27895 1982
imp 27896 89
all 27897
imp 27898 89
= 27742 27894
imp 27900 89
all 27901
imp 27902 89
* 903 424
= 27756 27904
imp 27905 89
all 27906
imp 27907 89
+ 27904 1
= 27909 5
imp 27910 89
all 27911
imp 27912 89
imp 27913 27760
imp 27908 27914
* 675 6
spec 27890 27916 27891
spec 27915 685 27917
= 27763 27916
= 27741 1
imp 27920 27760
spec 125 27763 3279
spec 27921 27916 27922
= 1 27894
mulS 675 5
law 27925
refl 27916
law 27927
subst 27924 27916 27763 27926 27928
mp 27919 27923 27929
mp 27903 27918 27930
= 27909 2541
imp 27932 89
all 27933
imp 27934 89
imp 5549 27935
imp 16819 27936
= 6570 2058
imp 27938 89
all 27939
imp 27940 89
= 19740 4126
imp 27942 89
all 27943
imp 27944 89
imp 123 27945
imp 27941 27946
all 27947
= 25565 127
imp 27949 89
all 27950
imp 27951 89
* 2626 17
+ 27953 1
= 27954 163
imp 27955 89
all 27956
imp 27957 89
imp 123 27958
imp 27952 27959
all 27960
all 27961
spec 172 675 3279
spec 27962 675 27963
spec 27948 6 27964
spec 27937 1 27965
mp 16815 27966 16858
mp 201 27967 3279
mp 27899 27931 27968
mp 27867 27893 27969
= 686 686
spec 27861 17 3279
mp 27971 27972 27627
intro 27973
mp 27863 27970 27974
mp 27746 27858 27975
mp 27702 27740 27976
= 686 683
= 27521 1
imp 27979 27715
spec 125 686 3279
spec 27980 683 27981
= 1 27506
refl 683
law 27984
subst 27983 683 490 3279 27985
subst 27979 490 683 27986 3279
mp 27978 27982 27987
mp 27698 27977 27988
mp 27692 27693 27989
intro 27990
mp 201 27991 20754
intro 27992
dne 27993
intro 27994
intro 27995
intro 27996
gen 27997
gen 27998
gen 27999
gen 28000
gen 28001
gen 28002
mp 696 27686 28003
intro 28004
+ 5 283
= 28006 142
spec 14911 283 3279
* 5 546
+ 17 28009
= 28010 1
spec 8252 283 8253
subst 28011 284 142 27471 28012
mp 28007 28008 28013
intro 28014
mp 14913 3279 28015
intro 28016
gen 28017
mp 287 27466 28018
intro 28019
dne 28020
intro 28021
gen 28022
gen 28023
gen 28024
gen 28025
mp 674 28005 28026
intro 28027
s 23803
* 28029 1
* 8905 17
s 28031
= 28030 28032
imp 28033 89
all 28034
imp 28035 89
imp 1000 28036
all 28037
imp 28038 89
all 28039
imp 219 494
imp 370 28041
all 28042
* 6 292
s 28044
* 28045 1
* 25188 17
s 28047
= 28046 28048
imp 28049 89
all 28050
imp 28051 89
imp 541 28052
all 28053
imp 28054 89
all 28055
imp 28056 89
imp 28043 28057
imp 485 28058
spec 560 17 3279
spec 28059 5 28060
mp 611 28061 3279
mp 618 28062 3279
+ 26769 127
= 5 28064
imp 28065 89
all 28066
imp 28067 89
imp 28068 89
imp 27329 28069
imp 28070 89
imp 813 26444
imp 797 28072
all 28073
all 28074
imp 28075 89
imp 28071 28076
imp 28077 89
imp 28078 89
all 28079
imp 28080 89
s 27468
* 545 490
+ 28083 17
* 28082 28084
+ 490 28085
= 28086 580
imp 28087 89
all 28088
imp 28089 89
imp 28090 89
imp 578 28091
imp 28092 89
* 26791 127
s 28094
* 26790 636
+ 28096 142
* 28095 28097
+ 636 28098
= 28099 638
imp 28100 89
all 28101
imp 28102 89
imp 28103 89
imp 635 28104
imp 28105 89
imp 645 28106
imp 629 28107
all 28108
all 28109
imp 28110 89
imp 28093 28111
imp 28112 89
s 443
* 277 142
+ 28115 5
* 28114 28116
+ 142 28117
spec 28079 28118 3279
= 25 545
imp 28120 89
all 28121
imp 28122 89
spec 18899 277 18900
= 143 545
imp 28125 89
all 28126
imp 28127 89
imp 22828 136
imp 23730 28129
spec 22775 127 22776
spec 28130 277 28131
mp 14831 28132 3279
+ 25077 1
= 28134 545
imp 28135 89
all 28136
imp 28137 89
= 143 25077
imp 28139 89
all 28140
imp 28141 89
* 51 490
= 9746 28143
imp 28144 89
all 28145
imp 28146 89
+ 28143 1
= 28148 5
imp 28149 89
all 28150
imp 28151 89
imp 28152 22828
imp 28147 28153
= 9758 17
imp 28155 89
all 28156
imp 28157 89
imp 123 12215
imp 28158 28159
all 28160
spec 140 127 3279
spec 28161 8236 28162
spec 28154 277 28163
= 127 8236
spec 24161 8236 24162
= 1 25077
spec 56 127 3279
refl 8236
law 28169
subst 28167 8236 127 28168 28170
mp 28165 28166 28171
mp 28142 28164 28172
= 28148 682
imp 28174 89
all 28175
imp 28176 89
imp 22828 28177
imp 21113 28178
= 257 677
imp 28180 89
all 28181
imp 28182 89
+ 7420 1
= 28184 1982
imp 28185 89
all 28186
imp 28187 89
imp 123 28188
imp 28183 28189
all 28190
= 28184 163
imp 28192 89
all 28193
imp 28194 89
imp 123 28195
imp 611 28196
all 28197
all 28198
spec 172 51 3279
spec 28199 183 28200
spec 28191 127 28201
spec 28179 127 28202
spec 361 17 3279
mp 21109 28203 28204
spec 107 127 3279
mp 19129 28205 28206
mp 28138 28173 28207
mp 28128 28133 28208
mp 28123 28124 28209
mp 578 3279 28210
* 1 28116
+ 28212 142
* 28213 278
+ 28214 5
= 28118 28215
spec 28088 28213 3279
s 588
* 28218 28084
+ 490 28219
* 1 28084
+ 28221 490
* 28222 546
+ 28223 17
= 28220 28224
s 27330
* 8904 292
+ 28227 5
* 28226 28228
+ 292 28229
* 1 28228
+ 28231 292
* 28232 8905
+ 28233 5
= 28230 28234
all 28235
s 27353
* 26790 17
+ 28238 5
* 28237 28239
+ 17 28240
* 1 28239
+ 28242 17
* 28243 26791
+ 28244 5
= 28241 28245
all 28246
all 28247
spec 573 277 3279
spec 28248 142 28249
spec 28236 5 28250
spec 28225 1 28251
mp 28216 28217 28252
intro 28253
mp 28090 28211 28254
intro 28255
mp 28093 3279 28256
= 27408 28098
imp 28258 89
all 28259
imp 28260 89
* 25992 1
= 28262 5
imp 28263 89
all 28264
imp 28265 89
+ 804 5
= 28267 26029
imp 28268 89
all 28269
imp 28270 89
imp 28271 89
imp 26028 28272
imp 28273 89
imp 28266 28274
imp 26036 28275
+ 28227 127
* 28032 28277
= 184 26038
imp 28279 89
all 28280
imp 28281 89
+ 26043 17
= 837 28283
imp 28284 89
all 28285
imp 28286 89
imp 28287 89
imp 28282 28288
imp 28289 89
* 26038 1
= 28291 5
imp 28292 89
all 28293
imp 28294 89
+ 837 5
= 28296 28283
imp 28297 89
all 28298
imp 28299 89
imp 28300 89
imp 28282 28301
imp 28302 89
imp 28295 28303
imp 28290 28304
all 28305
= 184 26547
imp 28307 89
all 28308
imp 28309 89
+ 26552 17
= 2363 28311
imp 28312 89
all 28313
imp 28314 89
imp 28315 89
imp 28310 28316
imp 28317 89
* 26547 1
= 28319 5
imp 28320 89
all 28321
imp 28322 89
+ 2363 5
= 28324 28311
imp 28325 89
all 28326
imp 28327 89
imp 28328 89
imp 28310 28329
imp 28330 89
imp 28323 28331
imp 28318 28332
all 28333
all 28334
= 2523 580
imp 28336 89
all 28337
imp 28338 89
imp 28339 89
imp 578 28340
imp 28341 89
+ 2523 5
= 28343 580
imp 28344 89
all 28345
imp 28346 89
imp 28347 89
imp 578 28348
imp 28349 89
imp 592 28350
imp 28342 28351
all 28352
all 28353
all 28354
spec 606 292 3279
spec 28355 490 28356
spec 28335 5 28357
spec 28306 1 28358
spec 28276 28278 28359
mp 645 28360 3279
= 27408 28095
imp 28362 89
all 28363
imp 28364 89
* 903 636
s 28366
* 28367 142
s 28368
= 28262 28369
imp 28370 89
all 28371
imp 28372 89
* 28369 5
= 28262 28374
imp 28375 89
all 28376
imp 28377 89
imp 28373 28378
= 28291 17
imp 28380 89
all 28381
imp 28382 89
= 28291 69
imp 28384 89
all 28385
imp 28386 89
imp 28383 28387
all 28388
spec 390 28029 3279
spec 28389 28032 28390
spec 28379 28277 28391
* 6 636
s 28393
* 28394 1
= 28395 28369
imp 28396 89
all 28397
imp 28398 89
imp 11040 28399
spec 28400 5 3279
mp 629 28401 3279
mp 28365 28392 28402
mp 28261 28361 28403
intro 28404
intro 28405
gen 28406
gen 28407
mp 28110 28257 28408
intro 28409
mp 28113 28119 28410
intro 28411
mp 28081 3279 28412
intro 28413
gen 28414
mp 28040 28063 28415
intro 28416
dne 28417
intro 28418
intro 28419
intro 28420
gen 28421
gen 28422
gen 28423
gen 28424
mp 669 28028 28425
intro 28426
mp 578 3279 3279
intro 28428
intro 28429
mp 586 3279 28430
intro 28431
dne 28432
mp 578 3279 28433
mp 584 3279 3279
intro 28435
intro 28436
mp 586 3279 28437
intro 28438
dne 28439
= 22843 28064
imp 28441 89
all 28442
imp 28443 89
= 27330 17
imp 28445 89
all 28446
+ 26796 142
= 9511 28448
imp 28449 89
all 28450
imp 28451 89
* 8 8905
+ 28453 127
= 22843 28454
spec 28450 8 3279
* 18 26791
+ 28457 142
= 8231 28458
* 5 8905
+ 28460 127
subst 6090 292 28461 3279 6370
* 17 26791
+ 28463 142
+ 28464 1
= 28465 28458
* 26791 5
= 1 28467
refl 27330
law 28469
subst 28468 27330 17 3279 28470
subst 1028 17 27330 28471 10599
+ 28464 28467
= 28473 1
* 1 5856
* 5 5856
+ 23166 127
+ 28476 28477
+ 5 28478
+ 5485 28479
+ 28475 28480
+ 1 28481
= 1 28458
= 28458 1
+ 28476 23166
+ 5 28485
+ 5485 28486
+ 28475 28487
+ 1 28488
+ 28489 127
* 5 6401
* 17 6401
+ 28492 15635
+ 17 28493
+ 15758 28494
+ 28491 28495
+ 5 28496
+ 28497 142
= 28498 1
+ 28488 127
+ 1 28500
+ 28496 142
+ 5 28502
= 28503 8
= 28502 1
+ 28487 127
+ 28475 28506
+ 28495 142
+ 28491 28508
+ 28491 1
= 28509 28510
= 28508 1
+ 28486 127
+ 5485 28513
+ 28494 142
+ 15758 28515
= 28516 23125
= 28515 1
+ 28485 127
+ 5 28519
+ 28493 142
+ 17 28521
= 28522 25
+ 28493 1
+ 28492 23171
= 28524 28525
* 127 6466
+ 28527 5
+ 28528 1
+ 28527 8
= 28529 28530
all 28531
spec 23 28476 3279
spec 28532 23166 28533
spec 28526 127 28534
refl 28520
law 28536
subst 28523 28519 28478 28535 28537
+ 28494 1
+ 17 28524
= 28539 28540
spec 20647 28485 20648
spec 28541 127 28542
subst 28518 28520 28479 28538 28543
refl 28514
law 28545
subst 28517 28513 28479 28544 28546
+ 28495 1
+ 15758 28539
= 28548 28549
+ 15760 5
+ 28551 1
+ 15760 8
= 28552 28553
all 28554
spec 23 5485 3279
spec 28555 28486 28556
spec 28550 127 28557
subst 28512 28514 28480 28547 28558
refl 28507
law 28560
subst 28511 28506 28480 28559 28561
+ 28496 1
+ 28491 28548
= 28563 28564
* 17 6466
+ 28566 5
+ 28567 1
+ 28566 8
= 28568 28569
all 28570
spec 23 28475 3279
spec 28571 28487 28572
spec 28565 127 28573
subst 28505 28507 28481 28562 28574
refl 28501
law 28576
subst 28504 28500 28481 28575 28577
+ 28497 1
+ 5 28563
= 28579 28580
spec 22 28488 10102
spec 28581 127 28582
subst 28499 28501 28482 28578 28583
= 28458 10059
= 28457 1
+ 5856 490
+ 51 28587
* 13 28588
+ 6401 292
+ 51 28590
* 8434 28591
= 28592 1
+ 28475 5485
+ 1 28594
+ 28595 28486
+ 28491 15758
+ 5 28597
+ 28598 28494
= 28599 1
+ 28594 28486
+ 1 28601
+ 28597 28494
+ 5 28603
= 28604 8
+ 28597 1
+ 28491 23125
= 28606 28607
spec 28571 5485 28572
spec 28608 28486 28609
refl 28602
law 28611
subst 28605 28601 28488 28610 28612
+ 28598 1
+ 5 28606
= 28614 28615
spec 22 28594 10102
spec 28616 28486 28617
subst 28600 28602 28489 28613 28618
* 1 28588
* 5 28588
+ 28620 28621
* 5 28591
* 17 28591
+ 28623 28624
= 28625 1
+ 28595 28621
+ 28598 28624
= 28628 28614
= 28624 1
* 5 28587
+ 4242 28631
* 17 28590
+ 14182 28633
= 28634 1
+ 5 28631
+ 17 28633
= 28637 25
+ 6401 1
* 17 28639
+ 28492 70
= 28640 28641
spec 18216 5856 18217
spec 28642 490 28643
refl 28636
law 28645
subst 28638 28631 28485 28644 28646
+ 1 28633
= 28634 28648
refl 28632
law 28650
subst 28649 4242 5 4243 28651
subst 28635 28636 28486 28647 28652
spec 18212 28587 18218
subst 28630 28632 28486 28653 28654
refl 28627
law 28656
subst 28629 28621 28486 28655 28657
+ 1 28624
= 28625 28659
= 28623 1
* 1 28587
+ 52 28662
* 5 28590
+ 4242 28664
= 28665 1
+ 1 28662
+ 5 28664
= 28668 8
* 5 28639
+ 28491 59
= 28670 28671
spec 73 5856 10774
spec 28672 490 28673
refl 28667
law 28675
subst 28669 28662 28594 28674 28676
+ 1 28664
= 28665 28678
refl 28663
law 28680
subst 28679 52 1 4295 28681
subst 28666 28667 28595 28677 28682
spec 10773 28587 10775
subst 28661 28663 28595 28683 28684
refl 28622
law 28686
subst 28660 28620 28595 28685 28687
subst 28626 28627 28596 28658 28688
* 8434 1
+ 59 70
= 28690 28691
spec 80 1 3279
spec 79 5 28693
spec 28692 28588 28694
subst 28593 28622 28596 28689 28695
subst 28593 28596 28489 28619 28696
* 13 8905
* 8434 26791
= 28699 28690
= 26791 1
+ 28587 51
+ 28590 51
= 28703 1
+ 51 490
+ 5856 28705
+ 6401 257
+ 51 28639
= 28707 28708
+ 6466 8
+ 6466 1
+ 5 28711
= 28710 28712
all 28713
spec 34 5856 3279
spec 28714 51 28715
spec 28709 490 28716
+ 5856 9807
+ 292 51
+ 6401 28719
= 28720 28639
spec 22369 51 22370
refl 28718
law 28723
subst 28721 9807 28705 28722 28724
+ 28590 1
+ 6401 9758
= 28726 28727
+ 6466 5
+ 28729 1
= 28730 28710
all 28731
spec 23 5856 3279
spec 28732 490 28733
spec 28728 51 28734
subst 28704 28718 28706 28725 28735
subst 28704 28706 28588 28717 28736
s 28587
= 1 28703
+ 28587 0
s 28740
+ 28590 0
s 28742
= 28743 208
add0 28587
law 28745
refl 28741
law 28747
subst 28744 28740 28587 28746 28748
addS 28587 0
law 28750
subst 28704 28741 28738 28749 28751
refl 28702
law 28753
subst 28739 28702 28738 28752 28754
= 26791 208
= 26790 1
* 9793 490
* 28705 292
= 28759 1
+ 490 5856
spec 22369 5856 22370
+ 28143 5856
* 51 292
+ 28764 6401
+ 1 6401
= 28765 28766
spec 56 490 3279
refl 28763
law 28769
subst 28767 28143 490 28768 28770
* 28705 1
+ 55 1238
= 28772 28773
spec 4842 142 4843
spec 28774 490 28775
subst 28760 28763 28761 28771 28776
subst 28760 28761 28587 28762 28777
= 26790 6434
= 677 1
= 1 9807
= 9807 1
= 9263 208
add0 142
law 28784
refl 19683
law 28786
subst 28783 19682 142 28785 28787
addS 142 0
law 28789
subst 28782 19683 675 28788 28790
refl 9805
law 28792
subst 28781 9805 675 28791 28793
subst 28780 9805 9793 9810 28794
refl 8904
law 28796
subst 28779 675 9793 28795 28797
subst 28757 28758 28587 28778 28798
refl 8905
law 28800
subst 28756 8904 28587 28799 28801
subst 28701 28738 28702 28755 28802
subst 28701 28702 28588 28737 28803
refl 28698
law 28805
subst 28700 8905 28588 28804 28806
= 28457 26796
refl 28453
law 28809
subst 28808 8 13 10861 28810
subst 28586 28698 28589 28807 28811
subst 28586 28589 28489 28697 28812
refl 28454
law 28814
subst 28585 28453 28489 28813 28815
subst 28484 28490 28482 28584 28816
subst 28483 28454 28482 28817 28815
+ 28479 28595
+ 15635 142
+ 28492 28820
+ 17 28821
+ 28822 28598
= 28823 1
+ 5485 28478
+ 28475 28825
+ 1 28826
+ 5 28827
+ 15758 28821
+ 28491 28829
+ 5 28830
+ 17 28831
= 28832 1
+ 5 28826
+ 1 28834
+ 17 28830
+ 5 28836
= 28837 8
= 28836 1
+ 5 28825
+ 28475 28840
+ 17 28829
+ 28491 28842
= 28843 28510
+ 17 23125
+ 15758 25
= 28845 28846
spec 10740 5485 10741
spec 28847 28478 28848
refl 28841
law 28850
subst 28844 28840 28480 28849 28851
+ 17 28510
+ 28491 25
= 28853 28854
spec 10740 28475 10741
spec 28855 28825 28856
subst 28839 28841 28481 28852 28857
refl 28835
law 28859
subst 28838 28834 28481 28858 28860
spec 32 28826 10742
subst 28833 28835 28482 28861 28862
+ 28478 28595
+ 5 28864
+ 28821 28598
+ 17 28866
= 28867 25
= 28866 1
+ 5485 28477
+ 28475 28870
+ 1 28871
+ 28476 28872
+ 15758 28820
+ 28491 28874
+ 5 28875
+ 28492 28876
= 28877 1
+ 28476 28871
+ 1 28879
+ 28492 28875
+ 5 28881
= 28882 8
= 28881 1
+ 28476 28870
+ 28475 28885
+ 28492 28874
+ 28491 28887
= 28888 28510
+ 28492 23125
+ 28492 1
+ 15758 28891
= 28890 28892
+ 28527 1
+ 5 28894
= 28530 28895
all 28896
spec 34 28476 3279
spec 28897 5485 28898
spec 28893 28477 28899
refl 28886
law 28901
subst 28889 28885 28825 28900 28902
+ 28492 28510
+ 28491 28891
= 28904 28905
spec 28897 28475 28898
spec 28906 28870 28907
subst 28884 28886 28826 28903 28908
refl 28880
law 28910
subst 28883 28879 28826 28909 28911
+ 28492 8
+ 5 28891
= 28913 28914
spec 28897 1 28898
spec 28915 28871 28916
subst 28878 28880 28827 28912 28917
+ 28477 28595
+ 28476 28919
+ 28820 28598
+ 28492 28921
= 28922 28891
= 28921 1
+ 28475 23123
+ 1 28925
+ 23166 28926
+ 15758 142
+ 28491 28928
+ 5 28929
+ 15635 28930
= 28931 1
+ 23166 28925
+ 1 28933
+ 15635 28929
+ 5 28935
= 28936 8
= 28935 1
+ 23166 23123
+ 28475 28939
+ 15635 28928
+ 28491 28941
= 28942 28510
+ 15635 23125
+ 15758 23171
= 28944 28945
+ 5223 8
+ 5223 1
+ 5 28948
= 28947 28949
all 28950
spec 34 23166 3279
spec 28951 5485 28952
spec 28946 127 28953
refl 28940
law 28955
subst 28943 28939 28870 28954 28956
+ 15635 28510
+ 28491 23171
= 28958 28959
spec 28951 28475 28952
spec 28960 23123 28961
subst 28938 28940 28871 28957 28962
refl 28934
law 28964
subst 28937 28933 28871 28963 28965
+ 15635 8
+ 5 23171
= 28967 28968
spec 28951 1 28952
spec 28969 28925 28970
subst 28932 28934 28872 28966 28971
+ 127 28595
+ 23166 28973
+ 142 28598
+ 15635 28975
= 28976 23171
= 28975 1
+ 127 28594
+ 1 28979
+ 142 28597
+ 5 28981
= 28982 8
= 28981 1
+ 28475 23131
+ 28491 23133
= 28986 28510
refl 28985
law 28988
subst 28987 23131 23123 23136 28989
+ 142 28510
+ 28491 143
= 28991 28992
spec 10072 28475 10073
spec 28993 5485 28994
subst 28984 28985 28925 28990 28995
refl 28980
law 28997
subst 28983 28979 28925 28996 28998
spec 10072 1 10073
spec 9800 28594 29000
subst 28978 28980 28926 28999 29001
refl 28974
law 29003
subst 28977 28973 28926 29002 29004
+ 28820 1
+ 15635 143
= 29006 29007
+ 5223 5
+ 29009 1
= 29010 28947
all 29011
spec 23 23166 3279
spec 29012 127 29013
spec 29008 28595 29014
subst 28924 28974 28927 29005 29015
subst 28924 28927 28872 28972 29016
refl 28920
law 29018
subst 28923 28919 28872 29017 29019
+ 28821 1
+ 28492 29006
= 29021 29022
spec 28532 28477 28533
spec 29023 28595 29024
subst 28869 28920 28873 29020 29025
subst 28869 28873 28827 28918 29026
refl 28865
law 29028
subst 28868 28864 28827 29027 29029
+ 28822 1
+ 17 29021
= 29031 29032
spec 20647 28478 20648
spec 29033 28595 29034
subst 28824 28865 28828 29030 29035
subst 28824 28828 28482 28863 29036
+ 28479 27330
+ 28822 28467
= 29039 29031
= 28467 1
* 28588 1
* 28591 5
= 29043 1
* 28587 1
+ 55 29045
* 28590 5
+ 258 29047
= 29048 1
+ 1 29045
+ 5 29047
= 29051 8
= 29047 1
+ 7154 1238
* 6401 5
+ 29055 1393
= 29056 1
+ 28475 1238
+ 28491 1393
= 29059 28510
refl 29058
law 29061
subst 29060 1238 5485 7190 29062
= 29056 24298
= 29055 1
* 142 5485
* 490 15758
= 29067 1
* 5483 490
* 23166 1
* 5 1238
= 29070 29071
spec 85 142 14730
spec 29072 490 29073
* 1151 490
* 1235 292
= 29076 6434
refl 29075
law 29078
subst 29077 1151 5483 5488 29079
= 1 29076
spec 6427 1 6428
spec 7120 490 29082
subst 29081 29075 29066 29083 29079
subst 29068 29075 29069 29080 29084
subst 29068 29069 28475 29074 29085
* 490 1393
= 29087 1238
refl 7155
law 29089
subst 29088 1238 5485 7190 29090
spec 6475 1 6476
subst 29065 7155 29066 29091 29092
subst 29065 29066 28475 29086 29093
refl 29054
law 29095
subst 29064 7154 28475 29094 29096
subst 29057 29058 28594 29063 29097
* 28590 1
+ 6473 1395
= 29099 29100
* 28729 1
+ 6505 59
= 29102 29103
all 29104
spec 80 5856 3279
spec 29105 490 29106
spec 29101 1 29107
subst 29053 29054 28594 29098 29108
refl 29050
law 29110
subst 29052 29045 28594 29109 29111
+ 1 29047
= 29048 29113
refl 29046
law 29115
subst 29114 55 1 17103 29116
subst 29049 29050 28595 29112 29117
* 28591 1
+ 55 29099
= 29119 29120
spec 4842 28587 4843
spec 29121 1 29122
subst 29044 29046 28595 29118 29123
= 28467 64
subst 29125 8905 28588 28804 28470
subst 29041 29042 28595 29124 29126
refl 29038
law 29128
subst 29040 27330 28595 29127 29129
+ 1 28467
= 28473 29131
= 28464 1
= 28464 10059
= 28463 1
= 28463 70
refl 28460
law 29137
subst 29136 8905 28588 28804 29138
subst 29135 28621 28486 28655 29139
refl 28461
law 29141
subst 29134 28460 28486 29140 29142
subst 29133 28513 28479 28544 29143
+ 28461 27330
refl 29145
law 29146
subst 29132 28461 28479 29144 29147
subst 28474 29038 28819 29130 29148
subst 28474 28819 28482 29037 29149
subst 28474 28482 28454 28818 29150
subst 28466 27330 17 28472 29151
subst 28459 28461 292 28462 29152
mp 28455 28456 29153
intro 29154
mp 28452 3279 29155
intro 29156
gen 29157
mp 28447 3279 29158
intro 29159
dne 29160
mp 28444 3279 29161
intro 29162
gen 29163
mp 583 28440 29164
intro 29165
dne 29166
mp 597 28434 29167
intro 29168
intro 29169
intro 29170
gen 29171
gen 29172
gen 29173
gen 29174
gen 29175
mp 607 28427 29176
intro 29177
* 780 1178
+ 127 29179
= 29180 1
* 1 8933
* 17 18962
* 1 29183
+ 17 2270
+ 5 29185
+ 29184 29186
+ 14713 29187
+ 29182 29188
+ 64 29189
* 5 1178
+ 29191 127
* 29192 675
+ 29193 17
= 1 29194
= 29194 1
+ 29184 29185
+ 14713 29197
+ 29182 29198
+ 64 29199
+ 29200 5
* 5 2265
* 127 19011
* 5 29203
+ 127 2908
+ 29204 29205
+ 14626 29206
+ 29202 29207
+ 5912 29208
+ 29209 17
= 29210 1
+ 29199 5
+ 64 29212
+ 29208 17
+ 5912 29214
= 29215 10835
= 29214 1
+ 29198 5
+ 29182 29218
+ 29207 17
+ 29202 29220
+ 29202 1
= 29221 29222
= 29220 1
+ 29197 5
+ 14713 29225
+ 29206 17
+ 14626 29227
+ 14626 1
= 29228 29229
= 29227 1
+ 29185 5
+ 29184 29232
+ 29205 17
+ 29204 29234
+ 29204 1
= 29235 29236
= 29234 1
+ 5 2270
+ 17 29239
+ 127 25
+ 17 128
= 29241 29242
spec 9801 5 9802
spec 29243 2270 29244
+ 17 10876
+ 2908 17
+ 127 29247
= 29248 128
+ 2908 1
+ 1 2908
= 29250 29251
spec 15 2270 3279
spec 29252 5 29253
refl 29246
law 29255
subst 29249 10876 29239 29254 29256
+ 29205 1
+ 127 29250
= 29258 29259
spec 9820 2270 9821
spec 29260 5 29261
subst 29238 29246 29240 29257 29262
subst 29238 29240 29186 29245 29263
refl 29233
law 29265
subst 29237 29232 29186 29264 29266
+ 29206 1
+ 29204 29258
= 29268 29269
* 142 19110
* 17 29271
+ 29272 5
+ 29273 1
+ 29272 8
= 29274 29275
all 29276
spec 23 29184 3279
spec 29277 29185 29278
spec 29270 5 29279
subst 29231 29233 29187 29267 29280
refl 29226
law 29282
subst 29230 29225 29187 29281 29283
+ 29207 1
+ 14626 29268
= 29285 29286
* 17 5856
+ 29288 5
+ 29289 1
+ 29288 8
= 29290 29291
all 29292
spec 23 14713 3279
spec 29293 29197 29294
spec 29287 5 29295
subst 29224 29226 29188 29284 29296
refl 29219
law 29298
subst 29223 29218 29188 29297 29299
+ 29208 1
+ 29202 29285
= 29301 29302
* 17 2911
+ 29304 5
+ 29305 1
+ 29304 8
= 29306 29307
all 29308
spec 23 29182 3279
spec 29309 29198 29310
spec 29303 5 29311
subst 29217 29219 29189 29300 29312
refl 29213
law 29314
subst 29216 29212 29189 29313 29315
+ 29209 1
+ 5912 29301
= 29317 29318
spec 10879 29199 10880
spec 29319 5 29320
subst 29211 29213 29190 29316 29321
= 29194 42
= 29193 1
+ 14713 17
+ 64 29325
* 29326 9740
+ 14626 127
+ 5912 29328
* 29329 9793
= 29330 1
+ 64 29182
+ 29332 29198
+ 5912 29202
+ 29334 1
+ 5912 29222
= 29335 29336
spec 10879 29182 10880
spec 29337 29198 29338
* 64 9740
* 29325 9740
+ 29340 29341
* 5912 9793
* 29328 9793
+ 29343 29344
= 29345 1
+ 29332 29341
+ 29334 29344
= 29348 29335
= 29344 1
+ 14713 29184
+ 29351 29185
+ 14626 29204
+ 29353 1
+ 14626 29236
= 29354 29355
spec 29293 29184 29294
spec 29356 29185 29357
* 14713 9740
* 17 9740
+ 29359 29360
* 14626 9793
* 127 9793
+ 29362 29363
= 29364 1
+ 29351 29360
+ 29353 29363
= 29367 29354
= 29363 1
+ 14182 2270
+ 4308 2908
= 29371 29251
refl 29370
law 29373
subst 29372 14182 17 14183 29374
* 127 257
+ 4308 379
= 29376 29377
= 10301 10306
all 29379
spec 74 17 3279
spec 29380 51 29381
spec 29378 127 29382
subst 29369 29370 29185 29375 29383
refl 29366
law 29385
subst 29368 29360 29185 29384 29386
+ 1 29363
= 29364 29388
= 29362 1
* 14713 51
* 14713 127
+ 29391 29392
* 14626 51
* 14626 142
+ 29394 29395
= 29396 1
+ 14713 29392
+ 14626 29395
= 29399 29229
= 29395 1
* 2270 127
* 1 29402
* 2908 142
* 5 29404
= 29405 59
spec 14782 127 14783
refl 29403
law 29408
subst 29406 29402 29183 29407 29409
* 14626 1
* 5 14780
= 29411 29412
spec 85 2270 14730
spec 29413 127 29414
subst 29401 29403 29184 29410 29415
refl 29398
law 29417
subst 29400 29392 29184 29416 29418
+ 1 29395
= 29396 29420
spec 53 14713 3279
refl 29393
law 29423
subst 29421 29391 14713 29422 29424
subst 29397 29398 29351 29419 29425
* 14626 257
+ 29394 29411
= 29427 29428
* 29288 8
* 29288 5
* 29288 1
+ 29431 29432
= 29430 29433
all 29434
spec 74 14713 3279
spec 29435 51 29436
spec 29429 127 29437
subst 29390 29393 29351 29426 29438
refl 29361
law 29440
subst 29389 29359 29351 29439 29441
subst 29365 29366 29352 29387 29442
* 29328 1
+ 29411 379
= 29444 29445
* 29289 1
+ 29432 59
= 29447 29448
all 29449
spec 80 14713 3279
spec 29450 17 29451
spec 29446 9740 29452
subst 29350 29361 29352 29443 29453
subst 29350 29352 29198 29358 29454
refl 29347
law 29456
subst 29349 29341 29198 29455 29457
+ 1 29344
= 29345 29459
= 29343 1
* 64 51
* 64 127
+ 29462 29463
* 5912 51
* 5912 142
+ 29465 29466
= 29467 1
+ 64 29463
+ 5912 29466
= 29470 10835
* 5912 1
* 5 70
= 29472 29473
spec 85 5 14730
spec 29474 127 29475
refl 29469
law 29477
subst 29471 29463 29182 29476 29478
+ 1 29466
= 29467 29480
spec 53 64 3279
refl 29464
law 29483
subst 29481 29462 64 29482 29484
subst 29468 29469 29332 29479 29485
* 5912 257
+ 29465 29472
= 29487 29488
* 2270 8
* 2270 5
+ 29491 14752
= 29490 29492
all 29493
spec 74 64 3279
spec 29494 51 29495
spec 29489 127 29496
subst 29461 29464 29332 29486 29497
refl 29342
law 29499
subst 29460 29340 29332 29498 29500
subst 29346 29347 29333 29458 29501
* 29329 1
+ 29472 29444
= 29503 29504
* 10876 1
+ 14752 59
= 29506 29507
all 29508
spec 80 64 3279
spec 29509 29325 29510
spec 29505 9740 29511
subst 29331 29342 29333 29502 29512
subst 29331 29333 29200 29339 29513
* 29326 424
* 29329 675
= 29516 29503
refl 29515
law 29518
subst 29517 424 9740 19696 29519
* 1 675
= 29193 29521
= 29192 1
+ 64 14713
+ 29524 17
+ 5912 14626
+ 29526 1
+ 5912 29229
= 29527 29528
spec 10879 14713 10880
spec 29529 17 29530
= 29192 8231
= 29191 1
* 1 29239
* 5 25
+ 5912 59
= 29535 29536
spec 73 5 10774
spec 29537 2270 29538
= 29191 59
= 1178 1
= 1178 42
refl 563
law 29543
subst 29542 474 2270 14722 29544
subst 29541 10876 29239 29254 29545
refl 566
law 29547
subst 29540 563 29239 29546 29548
subst 29533 29534 29524 29539 29549
refl 567
law 29551
subst 29532 566 29524 29550 29552
subst 29523 29525 29326 29531 29553
refl 568
law 29555
subst 29522 567 29326 29554 29556
subst 29324 29515 29327 29520 29557
subst 29324 29327 29200 29514 29558
refl 569
law 29560
subst 29323 568 29200 29559 29561
subst 29196 29201 29190 29322 29562
subst 29195 569 29190 29563 29561
+ 29184 29239
+ 14713 29565
+ 29182 29566
+ 64 29567
+ 17 29568
+ 17 2908
+ 29204 29570
+ 14626 29571
+ 29202 29572
+ 5912 29573
+ 127 29574
= 29575 1
+ 17 29567
+ 64 29577
+ 127 29573
+ 5912 29579
= 29580 10835
= 29579 1
+ 17 29566
+ 29182 29583
+ 127 29572
+ 29202 29585
= 29586 29222
= 29585 1
+ 17 29565
+ 14713 29589
+ 127 29571
+ 14626 29591
= 29592 29229
= 29591 1
+ 29184 29240
+ 127 29570
+ 29204 29596
= 29597 29236
refl 29595
law 29599
subst 29598 29240 29186 29245 29600
+ 127 29236
+ 29204 128
= 29602 29603
spec 9801 29184 9802
spec 29604 29239 29605
subst 29594 29595 29187 29601 29606
refl 29590
law 29608
subst 29593 29589 29187 29607 29609
+ 127 29229
+ 14626 128
= 29611 29612
spec 9801 14713 9802
spec 29613 29565 29614
subst 29588 29590 29188 29610 29615
refl 29584
law 29617
subst 29587 29583 29188 29616 29618
+ 127 29222
+ 29202 128
= 29620 29621
spec 9801 29182 9802
spec 29622 29566 29623
subst 29582 29584 29189 29619 29624
refl 29578
law 29626
subst 29581 29577 29189 29625 29627
+ 127 10835
+ 5912 128
= 29629 29630
spec 9801 64 9802
spec 29631 29567 29632
subst 29576 29578 29190 29628 29633
= 29180 128
= 29179 1
+ 1 8215
+ 51 29637
* 29638 29239
+ 5 14360
+ 51 29640
* 29641 29570
= 29642 1
+ 29182 29351
+ 64 29644
+ 29239 29645
+ 29202 29353
+ 5912 29647
+ 29570 29648
= 29649 1
+ 29184 2270
+ 14713 29651
+ 29182 29652
+ 64 29653
+ 5 29654
+ 29204 2908
+ 14626 29656
+ 29202 29657
+ 5912 29658
+ 17 29659
= 29660 1
+ 5 29653
+ 64 29662
+ 17 29658
+ 5912 29664
= 29665 10835
= 29664 1
+ 5 29652
+ 29182 29668
+ 17 29657
+ 29202 29670
= 29671 29222
= 29670 1
+ 5 29651
+ 14713 29674
+ 17 29656
+ 14626 29676
= 29677 29229
+ 17 29236
+ 29204 25
= 29679 29680
spec 10740 29184 10741
spec 29681 2270 29682
refl 29675
law 29684
subst 29678 29674 29565 29683 29685
+ 17 29229
+ 14626 25
= 29687 29688
spec 10740 14713 10741
spec 29689 29651 29690
subst 29673 29675 29566 29686 29691
refl 29669
law 29693
subst 29672 29668 29566 29692 29694
+ 17 29222
+ 29202 25
= 29696 29697
spec 10740 29182 10741
spec 29698 29652 29699
subst 29667 29669 29567 29695 29700
refl 29663
law 29702
subst 29666 29662 29567 29701 29703
+ 17 10835
= 29705 10874
spec 10740 64 10741
spec 29706 29653 29707
subst 29661 29663 29568 29704 29708
+ 2270 29645
+ 5 29710
+ 2908 29648
+ 17 29712
= 29713 25
= 29712 1
+ 2270 29644
+ 64 29716
+ 2908 29647
+ 5912 29718
= 29719 10835
= 29718 1
+ 2270 29351
+ 29182 29722
+ 2908 29353
+ 29202 29724
= 29725 29222
= 29724 1
+ 2270 29184
+ 14713 29728
+ 2908 29204
+ 14626 29730
= 29731 29229
spec 29252 29184 29253
refl 29729
law 29734
subst 29732 29728 29651 29733 29735
+ 2908 29229
+ 14626 29250
= 29737 29738
+ 5856 8
+ 5856 1
+ 5 29741
= 29740 29742
all 29743
spec 34 2270 3279
spec 29744 14713 29745
spec 29739 29184 29746
subst 29727 29729 29652 29736 29747
refl 29723
law 29749
subst 29726 29722 29652 29748 29750
+ 2908 29222
+ 29202 29250
= 29752 29753
spec 29744 29182 29745
spec 29754 29351 29755
subst 29721 29723 29653 29751 29756
refl 29717
law 29758
subst 29720 29716 29653 29757 29759
+ 2908 10835
+ 5912 29250
= 29761 29762
spec 29744 64 29745
spec 29763 29644 29764
subst 29715 29717 29654 29760 29765
refl 29711
law 29767
subst 29714 29710 29654 29766 29768
+ 29570 1
+ 17 29250
= 29770 29771
spec 20647 2270 20648
spec 29772 29645 29773
subst 29650 29711 29655 29769 29774
subst 29650 29655 29568 29709 29775
* 51 29239
* 29637 29239
+ 29777 29778
* 51 29570
* 29640 29570
+ 29780 29781
= 29782 1
+ 29239 29778
+ 29570 29781
= 29785 29770
= 29781 1
+ 29182 29184
+ 29524 29788
+ 29202 29204
+ 29526 29790
= 29791 1
+ 14713 29788
+ 64 29793
+ 14626 29790
+ 5912 29795
= 29796 10835
+ 14626 29222
+ 29202 29229
= 29798 29799
+ 29288 1
+ 5 29801
= 29291 29802
all 29803
spec 34 14713 3279
spec 29804 29182 29805
spec 29800 29184 29806
refl 29794
law 29808
subst 29797 29793 29644 29807 29809
spec 29529 29788 29530
subst 29792 29794 29645 29810 29811
* 8215 29239
+ 29534 29813
* 5 29570
* 14360 29570
+ 29815 29816
= 29817 1
+ 29524 29813
+ 29526 29816
= 29820 29527
= 29816 1
* 8215 5
* 8215 2270
+ 29823 29824
* 14360 17
* 14360 2908
+ 29826 29827
= 29828 1
+ 29182 29824
+ 29202 29827
= 29831 29222
= 29827 1
* 127 2270
* 1 29834
* 142 2908
* 5 29836
= 29837 59
= 29836 1
* 474 127
* 1177 142
= 29841 5483
refl 29840
law 29843
subst 29842 474 2270 14722 29844
= 1 29841
* 142 379
= 14700 29847
spec 7121 17 7122
spec 29848 127 29849
subst 29846 29840 29834 29850 29844
subst 29839 29840 29402 29845 29851
subst 29839 29402 29183 29407 29852
refl 29835
law 29854
subst 29838 29834 29183 29853 29855
spec 14729 2270 14731
subst 29833 29835 29184 29856 29857
refl 29830
law 29859
subst 29832 29824 29184 29858 29860
+ 1 29827
= 29828 29862
= 29826 1
* 1 163
* 5 161
= 29866 59
refl 29865
law 29868
subst 29867 163 8933 11837 29869
spec 14729 5 14731
subst 29864 29865 29182 29870 29871
refl 29825
law 29873
subst 29863 29823 29182 29872 29874
subst 29829 29830 29788 29861 29875
* 14360 25
+ 29826 14727
= 29877 29878
* 2260 8
* 2260 5
* 2260 1
+ 29881 29882
= 29880 29883
all 29884
spec 74 8215 3279
spec 29885 5 29886
spec 29879 2270 29887
subst 29822 29825 29788 29876 29888
refl 29819
law 29890
subst 29821 29813 29788 29889 29891
+ 1 29816
= 29817 29893
refl 29814
law 29895
subst 29894 29534 29524 29539 29896
subst 29818 29819 29789 29892 29897
* 29640 1
+ 59 14727
= 29899 29900
spec 79 8215 28693
spec 29901 29239 29902
subst 29787 29814 29789 29898 29903
subst 29787 29789 29645 29812 29904
refl 29784
law 29906
subst 29786 29778 29645 29905 29907
+ 1 29781
= 29782 29909
= 29780 1
* 51 2270
+ 258 29912
* 51 2908
+ 7420 29914
= 29915 1
+ 5 29912
+ 17 29914
= 29918 25
spec 56 2270 3279
refl 29917
law 29921
subst 29919 29912 2270 29920 29922
+ 1 29914
= 29915 29924
refl 29913
law 29926
subst 29925 258 5 9012 29927
subst 29916 29917 29239 29923 29928
* 51 25
+ 7420 55
= 29930 29931
spec 4822 5 4823
spec 29932 2270 29933
subst 29911 29913 29239 29929 29934
refl 29779
law 29936
subst 29910 29777 29239 29935 29937
subst 29783 29784 29646 29908 29938
* 29641 1
+ 55 29899
= 29940 29941
spec 4842 29637 4843
spec 29942 29239 29943
subst 29643 29779 29646 29939 29944
subst 29643 29646 29568 29776 29945
* 29638 563
* 29641 1178
= 29948 29940
refl 29947
law 29950
subst 29949 563 29239 29546 29951
* 1 1178
= 29179 29953
= 780 1
+ 29637 51
+ 29640 51
= 29957 1
+ 51 8215
+ 1 29959
spec 10089 8215 10091
+ 8215 51
+ 1 29962
+ 14360 51
+ 5 29964
= 29965 8
+ 14360 1
+ 1 14360
= 29967 29968
spec 15 8215 3279
spec 29969 51 29970
refl 29963
law 29972
subst 29966 29962 29959 29971 29973
+ 29640 1
+ 5 29967
= 29975 29976
spec 22 8215 10102
spec 29977 51 29978
subst 29958 29963 29960 29974 29979
subst 29958 29960 29638 29961 29980
s 29637
= 1 29957
+ 29637 0
s 29984
+ 29640 0
s 29986
= 29987 208
add0 29637
law 29989
refl 29985
law 29991
subst 29988 29984 29637 29990 29992
addS 29637 0
law 29994
subst 29958 29985 29982 29993 29995
refl 29956
law 29997
subst 29983 29956 29982 29996 29998
= 780 208
= 682 1
* 9740 1
* 9793 5
= 30003 1
+ 55 379
+ 258 1149
= 30006 1
+ 1 379
+ 5 1149
= 30009 8
refl 30008
law 30011
subst 30010 379 8215 14736 30012
+ 1 1149
= 30006 30014
refl 30005
law 30016
subst 30015 55 1 17103 30017
subst 30007 30008 29637 30013 30018
spec 19674 1 19675
subst 30004 30005 29637 30019 30020
= 682 64
refl 429
law 30023
subst 30022 424 9740 19696 30024
subst 30001 30002 29637 30021 30025
refl 562
law 30027
subst 30000 429 29637 30026 30028
subst 29955 29982 29956 29999 30029
subst 29955 29956 29638 29981 30030
refl 564
law 30032
subst 29954 562 29638 30031 30033
subst 29636 29947 29639 29952 30034
subst 29636 29639 29568 29946 30035
refl 565
law 30037
subst 29635 564 29568 30036 30038
subst 29181 29569 29190 29634 30039
subst 29181 29190 569 29564 30040
gen 30041
gen 30042
gen 30043
gen 30044
mp 574 29178 30045
intro 30046
imp 541 28036
all 30048
imp 30049 89
all 30050
imp 30051 89
imp 219 30052
all 30053
spec 30053 1 3279
mp 107 30055 17168
intro 30056
imp 428 28036
all 30058
imp 30059 89
all 30060
imp 30061 89
imp 249 30062
imp 30053 30063
all 30064
imp 5535 552
all 30066
imp 30067 89
all 30068
imp 30069 89
imp 112 30070
ind 30053
s 8937
* 30073 1
* 278 0
s 30075
= 30074 30076
imp 30077 89
all 30078
imp 30079 89
imp 5535 30080
all 30081
spec 30068 0 3279
mp 30082 30083 5562
intro 30084
intro 30085
mp 30071 30072 30086
spec 27290 5 27291
mp 117 30088 12327
mp 249 30089 3279
mp 219 3279 30090
* 26791 17
s 30092
= 28046 30093
imp 30094 89
all 30095
imp 30096 89
imp 14926 30097
all 30098
imp 30099 89
all 30100
imp 30101 89
= 8790 28226
imp 30103 89
all 30104
imp 30105 89
imp 30106 89
all 30107
* 631 5
= 30109 28237
imp 30110 89
all 30111
imp 30112 89
imp 30113 89
all 30114
imp 30115 89
imp 1000 30116
imp 19129 30117
imp 26789 30118
imp 1367 30119
imp 23734 1922
imp 370 30121
all 30122
* 799 5
s 28262
= 30124 30125
imp 30126 89
all 30127
imp 30128 89
imp 30129 89
all 30130
imp 30131 89
imp 249 30132
imp 14913 30133
imp 30123 30134
imp 5724 30135
all 30136
imp 489 875
imp 370 30138
all 30139
* 832 5
* 26111 1
s 30142
= 30141 30143
imp 30144 89
all 30145
imp 30146 89
imp 30147 89
all 30148
imp 30149 89
imp 249 30150
imp 501 30151
imp 30140 30152
imp 15042 30153
all 30154
all 30155
spec 522 127 3279
spec 30156 17 30157
spec 30137 17 30158
spec 30120 5 30159
mp 485 30160 3279
mp 497 30161 3279
mp 14815 30162 19164
mp 854 30163 3279
* 28367 17
s 30165
= 28395 30166
imp 30167 89
all 30168
imp 30169 89
imp 24677 30170
all 30171
imp 30172 89
all 30173
imp 30174 89
= 7 903
imp 30176 89
all 30177
imp 30178 89
* 27047 1
* 27078 17
s 30181
= 30180 30182
imp 30183 89
all 30184
imp 30185 89
imp 30179 30186
all 30187
imp 30188 89
all 30189
imp 30190 89
* 142 30166
+ 30192 17
* 28367 30193
s 30194
= 28395 30195
imp 30196 89
all 30197
imp 30198 89
imp 24677 30199
all 30200
* 17 28226
+ 30202 1
spec 30189 30203 3279
* 832 1
= 30205 5
imp 30206 89
all 30207
imp 30208 89
s 28467
* 28095 30210
* 127 30210
+ 30212 5
* 26791 30213
s 30214
= 1 30195
* 28367 1
s 30217
* 142 30218
+ 30219 1
* 28367 30220
s 30221
* 28369 30218
= 30222 30223
* 27078 1
s 30225
* 5 30226
+ 30227 1
* 27078 30228
s 30229
* 27078 5
s 30231
* 30232 30226
= 30230 30233
all 30234
spec 533 26791 3279
spec 30235 127 30236
spec 30224 5 30237
refl 30215
law 30239
subst 30216 30215 30211 30238 30240
imp 2948 89
* 28369 30166
= 28395 30243
imp 30244 89
all 30245
imp 30246 89
* 27078 490
s 30248
= 30205 30249
imp 30250 89
all 30251
imp 30252 89
* 30249 5
= 30205 30254
imp 30255 89
all 30256
imp 30257 89
imp 30253 30258
= 28319 17
imp 30260 89
all 30261
imp 30262 89
= 28319 69
imp 30264 89
all 30265
imp 30266 89
imp 30263 30267
all 30268
* 208 292
s 30270
spec 390 30271 3279
spec 30269 28095 30272
spec 30259 30210 30273
= 30180 30249
imp 30275 89
all 30276
imp 30277 89
imp 11040 30278
spec 30279 1 3279
spec 224 142 20205
spec 392 142 14927
mp 24677 30282 3279
mp 26247 30281 30283
mp 30242 30284 3279
mp 1186 30280 30285
mp 28399 30274 30286
mp 30247 3279 30287
intro 30288
* 27078 127
s 30290
* 30249 30291
= 30180 30292
imp 30293 89
all 30294
imp 30295 89
subst 1068 1 142 3279 3370
* 903 804
s 30298
* 30299 1
= 30300 5
imp 30301 89
all 30302
imp 30303 89
* 30210 28095
= 1 30243
* 28369 1
* 1 28369
= 30307 30308
spec 66 28095 3279
spec 30309 30210 30310
refl 30211
law 30312
subst 30306 30211 30305 30311 30313
* 26081 1
= 30315 30166
imp 30316 89
all 30317
imp 30318 89
= 30300 30291
imp 30320 89
all 30321
imp 30322 89
* 30291 5
= 30300 30324
imp 30325 89
all 30326
imp 30327 89
imp 30323 30328
* 2058 837
s 30330
* 30331 1
= 30332 17
imp 30333 89
all 30334
imp 30335 89
= 30332 69
imp 30337 89
all 30338
imp 30339 89
imp 30336 30340
all 30341
spec 390 26053 3279
spec 30342 30210 30343
spec 30329 28095 30344
* 26053 17
= 30346 30210
spec 30317 17 3279
mp 30347 30348 3279
intro 30349
mp 30319 30345 30350
subst 30304 30305 30211 30314 30351
subst 30296 142 1 30297 30352
mp 30247 3279 30353
intro 30354
mp 30242 30289 30355
intro 30356
dne 30357
subst 30209 30211 30215 30241 30358
intro 30359
gen 30360
mp 30201 30204 30361
intro 30362
mp 30191 3279 30363
intro 30364
gen 30365
mp 30105 3279 30366
intro 30367
dne 30368
mp 30175 3279 30369
intro 30370
gen 30371
mp 30108 30164 30372
intro 30373
dne 30374
mp 30102 3279 30375
intro 30376
gen 30377
mp 30051 30091 30378
intro 30379
dne 30380
intro 30381
intro 30382
gen 30383
mp 30065 30087 30384
mp 30054 30057 30385
intro 30386
intro 30387
gen 30388
gen 30389
mp 561 30047 30390
intro 30391
* 17 11427
+ 30393 5
* 127 30394
s 30395
= 30396 1
* 5 1696
* 1 30398
+ 6520 5912
+ 30399 30400
+ 51 30401
s 474
* 30403 11427
= 1 30404
= 30404 1
+ 51 5912
* 30407 11429
+ 51 2270
* 30409 11855
= 30410 1
+ 30399 5912
+ 11429 30412
* 5 29183
+ 30414 2270
+ 11855 30415
= 30416 1
+ 6520 30412
+ 51 30418
+ 8933 30415
+ 51 30420
= 30421 257
+ 30414 1
+ 8933 30423
+ 30414 11434
= 30424 30425
+ 2265 8
= 30427 11867
all 30428
spec 34 6520 3279
spec 30429 30399 30430
spec 30426 5912 30431
refl 30419
law 30433
subst 30422 30418 30401 30432 30434
+ 11855 1
= 30436 11761
spec 4732 6520 4733
spec 30437 30412 30438
subst 30417 30419 30402 30435 30439
* 51 11429
* 5912 11429
+ 30441 30442
* 51 11855
* 2270 11855
+ 30444 30445
= 30446 1
+ 11429 30442
+ 11855 30445
= 30449 30436
= 30445 1
+ 5912 30399
= 8207 8238
spec 15 5912 3279
spec 30453 30399 30454
* 5912 6520
+ 29465 30456
* 2270 51
* 2270 8933
+ 30458 30459
= 30460 1
+ 5912 30456
+ 2270 30459
= 30463 8207
= 30459 1
* 1 1696
* 5 30466
* 5 18962
* 17 30468
= 30469 1
* 64 1696
spec 29474 1696 29475
* 59 1696
* 69 18962
* 1 18962
= 30474 30475
refl 30473
law 30477
subst 30476 59 64 6523 30478
= 1 30474
spec 14641 1 14642
spec 84 1696 30481
subst 30480 30473 30467 30482 30478
subst 30470 30473 30471 30479 30483
subst 30470 30471 30399 30472 30484
* 17 6520
* 5 30486
* 127 8933
* 17 30488
= 30489 70
= 30488 1
* 6520 17
spec 14759 17 14760
* 70 17
* 163 127
= 30495 8215
refl 30494
law 30497
subst 30496 70 6520 11441 30498
= 1 30495
spec 14640 17 14770
subst 30500 30494 30486 30501 30498
subst 30491 30494 30492 30499 30502
subst 30491 30492 30466 30493 30503
refl 30487
law 30505
subst 30490 30486 30466 30504 30506
spec 15764 6520 15765
subst 30465 30487 30467 30507 30508
subst 30465 30467 30399 30485 30509
refl 30462
law 30511
subst 30464 30456 30399 30510 30512
+ 1 30459
= 30460 30514
spec 53 5912 3279
refl 30457
law 30517
subst 30515 29465 5912 30516 30518
subst 30461 30462 30452 30513 30519
* 2270 257
+ 30458 14752
= 30521 30522
* 2908 8
+ 14628 14780
= 30524 30525
all 30526
spec 74 5912 3279
spec 30527 51 30528
spec 30523 6520 30529
subst 30451 30457 30452 30520 30530
subst 30451 30452 30412 30455 30531
refl 30448
law 30533
subst 30450 30442 30412 30532 30534
+ 1 30445
= 30446 30536
= 30444 1
* 51 6520
+ 1593 30539
* 51 8933
+ 1593 30541
= 30542 1
+ 51 30539
+ 51 30541
= 30545 257
spec 56 6520 3279
refl 30544
law 30548
subst 30546 30539 6520 30547 30549
+ 1 30541
= 30542 30551
refl 30540
law 30553
subst 30552 1593 51 4806 30554
subst 30543 30544 11429 30550 30555
spec 4818 6520 4824
subst 30538 30540 11429 30556 30557
refl 30443
law 30559
subst 30537 30441 11429 30558 30560
subst 30447 30448 30413 30535 30561
* 30409 1
+ 55 14752
= 30563 30564
spec 4842 5912 4843
spec 30565 11429 30566
subst 30411 30443 30413 30562 30567
subst 30411 30413 30402 30440 30568
* 30407 524
* 30409 11427
= 30571 30563
refl 30570
law 30573
subst 30572 524 11429 11472 30574
* 1 11427
= 30404 30576
= 30403 1
+ 5912 51
spec 30453 51 30454
s 5912
+ 2270 51
= 1 30582
= 30582 1
+ 5912 0
s 30585
+ 2270 0
s 30587
= 30588 208
add0 5912
law 30590
refl 30586
law 30592
subst 30589 30585 5912 30591 30593
addS 5912 0
law 30595
subst 30584 30586 30581 30594 30596
refl 30579
law 30598
subst 30583 30579 30581 30597 30599
= 30403 208
refl 529
law 30602
subst 30601 69 5912 14033 30603
subst 30578 30581 30579 30600 30604
subst 30578 30579 30407 30580 30605
refl 530
law 30607
subst 30577 529 30407 30606 30608
subst 30406 30570 30408 30575 30609
subst 30406 30408 30402 30569 30610
subst 30405 530 30402 30611 30608
+ 30401 51
+ 8933 2270
+ 30414 30614
+ 30615 51
= 30616 1
+ 51 30400
+ 30399 30618
+ 30414 257
+ 51 30423
= 30620 30621
* 17 29203
+ 30623 8
+ 30623 1
+ 5 30625
= 30624 30626
all 30627
spec 34 30399 3279
spec 30628 51 30629
spec 30622 30400 30630
+ 30400 51
+ 30399 30632
+ 30614 51
+ 30414 30634
= 30635 30423
= 30634 1
+ 6520 30407
= 11755 11761
spec 30429 51 30430
spec 30639 5912 30640
+ 6520 30579
+ 8933 30582
= 30643 11434
refl 30642
law 30645
subst 30644 30579 30407 30580 30646
+ 30614 1
+ 8933 8207
= 30648 30649
+ 11762 1
= 30651 30427
all 30652
spec 23 6520 3279
spec 30653 5912 30654
spec 30650 51 30655
subst 30637 30642 30638 30647 30656
subst 30637 30638 30618 30641 30657
refl 30633
law 30659
subst 30636 30632 30618 30658 30660
+ 30615 1
+ 30414 30648
= 30662 30663
+ 30623 5
+ 30665 1
= 30666 30624
all 30667
spec 23 30399 3279
spec 30668 30400 30669
spec 30664 51 30670
subst 30617 30633 30619 30661 30671
subst 30617 30619 30402 30631 30672
s 30401
= 1 30616
+ 30401 0
s 30676
+ 30615 0
s 30678
= 30679 208
add0 30401
law 30681
refl 30677
law 30683
subst 30680 30676 30401 30682 30684
addS 30401 0
law 30686
subst 30617 30677 30674 30685 30687
refl 30613
law 30689
subst 30675 30613 30674 30688 30690
= 30396 208
= 30395 1
* 1 5912
+ 30694 5
+ 1 30695
* 17 30696
* 5 2270
+ 30698 17
+ 5 30699
* 127 30700
= 30701 1
* 17 30695
+ 70 30703
* 127 30699
+ 163 30705
= 30706 1
+ 6520 30703
+ 8933 30705
= 30709 11434
= 30705 1
* 17 30694
+ 30712 69
* 127 30698
+ 30714 474
= 30715 1
+ 30399 69
+ 30414 474
= 30718 30423
refl 30717
law 30720
subst 30719 69 5912 14033 30721
+ 1 474
= 30715 30723
= 30714 1
* 17 5912
* 1 30726
* 5 29834
= 30728 59
= 29834 1
* 5912 17
spec 15764 17 15765
* 69 17
= 29840 8215
refl 30733
law 30735
subst 30734 69 5912 14033 30736
= 1 29840
spec 15774 17 15775
subst 30738 30733 30726 30739 30736
subst 30730 30733 30731 30737 30740
subst 30730 30731 30398 30732 30741
refl 30727
law 30743
subst 30729 30726 30398 30742 30744
* 6520 5912
spec 14759 5912 14760
* 70 5912
* 163 2270
= 30749 14713
refl 30748
law 30751
subst 30750 70 6520 11441 30752
= 1 30749
spec 14640 5912 14770
subst 30754 30748 30712 30755 30752
subst 30725 30748 30746 30753 30756
subst 30725 30746 30727 30747 30757
subst 30725 30727 30399 30745 30758
refl 30713
law 30760
subst 30724 30712 30399 30759 30761
subst 30716 30717 30412 30722 30762
+ 30698 1
* 127 30764
+ 30714 379
= 30765 30766
spec 29380 30694 29381
spec 30767 5 30768
subst 30711 30713 30412 30763 30769
refl 30708
law 30771
subst 30710 30703 30412 30770 30772
+ 1 30705
= 30706 30774
refl 30704
law 30776
subst 30775 70 6520 11441 30777
subst 30707 30708 30418 30773 30778
spec 29380 1 29381
spec 18215 30695 30780
subst 30702 30704 30418 30779 30781
subst 30702 30418 30401 30432 30782
= 30395 379
= 30394 1
+ 30695 1
+ 30699 5
= 30787 1
+ 30694 13
+ 30698 8
+ 5 30764
= 30790 30791
* 17 2908
+ 30793 8
+ 30793 1
+ 5 30795
= 30794 30796
all 30797
spec 34 30694 3279
spec 30798 1 30799
spec 30792 5 30800
+ 30694 8
+ 30698 18
= 30803 30764
refl 30802
law 30805
subst 30804 8 13 10861 30806
+ 30699 1
+ 30698 25
= 30808 30809
+ 30793 5
+ 30811 1
= 30812 30794
all 30813
spec 23 30694 3279
spec 30814 5 30815
spec 30810 1 30816
subst 30788 30802 30789 30807 30817
subst 30788 30789 30696 30801 30818
= 30394 13
= 30393 1
* 5 11429
* 17 11855
= 30823 1
+ 5 30694
spec 8252 30694 8253
* 5 6520
+ 4242 30827
* 17 8933
+ 14182 30829
= 30830 1
+ 5 30827
+ 17 30829
= 30833 25
= 30829 1
* 64 17
spec 29474 17 29475
* 59 17
* 69 127
= 30839 8215
refl 30838
law 30841
subst 30840 59 64 6523 30842
= 1 30839
spec 84 17 30481
subst 30844 30838 30827 30845 30842
subst 30835 30838 30836 30843 30846
subst 30835 30836 30694 30837 30847
refl 30832
law 30849
subst 30834 30827 30694 30848 30850
+ 1 30829
= 30830 30852
refl 30828
law 30854
subst 30853 4242 5 4243 30855
subst 30831 30832 30825 30851 30856
spec 18212 6520 18218
subst 30824 30828 30825 30857 30858
subst 30824 30825 30695 30826 30859
= 30393 70
refl 525
law 30862
subst 30861 524 11429 11472 30863
subst 30821 30822 30695 30860 30864
refl 526
law 30866
subst 30820 525 30695 30865 30867
subst 30785 30786 30696 30819 30868
refl 527
law 30870
subst 30784 526 30696 30869 30871
subst 30693 30697 30401 30783 30872
refl 528
law 30874
subst 30692 527 30401 30873 30875
subst 30397 30674 30613 30691 30876
subst 30397 30613 30402 30673 30877
subst 30397 30402 530 30612 30878
gen 30879
gen 30880
gen 30881
mp 534 30392 30882
intro 30883
* 25188 5
* 26053 1
s 30886
= 30885 30887
imp 30888 89
all 30889
imp 30890 89
imp 30891 89
all 30892
imp 30893 89
= 58 490
imp 30895 89
all 30896
spec 26788 208 3279
spec 361 1 3279
mp 361 30898 30899
spec 14934 127 14935
= 12839 17
spec 539 5 3279
+ 183 5
= 1 30904
= 30904 1
+ 8227 5
= 30907 1
spec 10750 1 10751
subst 30908 4730 10824 10864 30909
= 30904 13
refl 7
law 30912
subst 30911 6 4728 8272 30913
subst 30906 4729 10824 30910 30914
subst 30905 7 10824 30915 30913
subst 12842 10824 7 30916 12849
subst 12842 7 17 3279 30917
mp 30902 30903 30918
intro 30919
mp 541 30901 30920
mp 17256 30921 3279
mp 1000 30900 30922
* 26930 5
s 30315
= 30924 30925
imp 30926 89
all 30927
imp 30928 89
imp 30929 89
all 30930
imp 30931 89
* 25188 1
* 25187 25187
* 25187 30934
s 30935
= 30933 30936
imp 30937 89
all 30938
= 257 25187
imp 30940 89
all 30941
imp 30942 89
spec 472 502 3279
= 257 682
imp 30945 89
all 30946
imp 30947 89
imp 370 30948
imp 21113 30949
spec 377 183 3279
spec 30950 490 30951
mp 21109 30952 28204
mp 5724 30953 3279
mp 30943 30944 30954
* 677 804
s 30956
* 30957 5
s 30300
= 30958 30959
imp 30960 89
all 30961
imp 30962 89
imp 30963 89
all 30964
imp 30965 89
* 675 26929
* 19301 30967
+ 30968 5
* 26930 30969
= 30970 30925
imp 30971 89
all 30972
imp 30973 89
* 424 25187
* 3341 30975
+ 30976 1
spec 30964 30977 3279
* 25188 30977
* 26053 30976
s 30980
= 30979 30981
spec 30972 30976 3279
= 30970 1
* 25188 30976
+ 30985 30933
* 26930 30968
+ 30987 30924
= 30988 1
+ 30985 30936
* 26929 26929
* 26929 30991
s 30992
+ 30987 30993
= 30994 1
* 630 30976
s 30996
+ 30985 30997
* 25991 30968
s 30999
+ 30987 31000
= 31001 1
+ 25188 630
* 31003 30976
s 31004
+ 26930 25991
* 31006 30968
s 31007
* 1 30968
s 31009
= 31008 31010
= 1 26081
= 26081 1
+ 424 183
* 31014 292
s 31015
+ 675 424
* 31017 636
s 31018
= 31019 1
+ 25187 630
s 31021
= 1 31006
+ 26930 1
+ 26929 1
s 31025
= 31024 31026
spec 11 25187 3279
spec 31027 630 31028
refl 31003
law 31030
subst 31023 31003 31022 31029 31031
= 31019 208
* 31017 1
+ 685 429
= 31034 31035
+ 677 5
* 31037 1
+ 27509 59
= 31038 31039
all 31040
spec 80 424 3279
spec 31041 183 31042
spec 31036 292 31043
refl 31016
law 31045
subst 31033 31015 31021 31044 31046
subst 31020 31022 31003 31032 31047
s 6412
= 26081 31049
+ 424 17
s 31051
= 1 31017
addS 424 17
law 31054
refl 31014
law 31056
subst 31053 31014 31052 31055 31057
= 677 208
+ 675 127
= 1 31060
refl 31051
law 31062
subst 31061 31051 142 3279 31063
refl 675
law 31065
subst 31059 142 31051 31064 31066
subst 28780 31052 31014 31058 31067
refl 26053
law 31069
subst 31050 675 31014 31068 31070
subst 31013 31016 31003 31048 31071
subst 31012 26053 31003 31072 31070
refl 31005
law 31074
subst 31011 31003 26053 31073 31075
+ 30985 30996
s 31077
+ 30987 30999
s 31079
= 31080 208
= 1 31007
* 31006 1
* 26930 1
* 25991 1
+ 31084 31085
= 31083 31086
+ 30957 5
* 31088 1
* 30957 1
+ 31090 59
= 31089 31091
all 31092
spec 80 25188 3279
spec 31093 630 31094
spec 31087 30976 31095
refl 31004
law 31097
subst 31082 31004 31077 31096 31098
refl 31078
law 31100
subst 31081 31077 31004 31099 31101
addS 30985 30996
law 31103
subst 31002 31078 31005 31102 31104
subst 31002 31005 30981 31076 31105
+ 30987 208
= 30994 31107
= 1 30999
= 30999 1
* 183 3341
* 292 30975
* 31111 31112
* 636 30967
* 1 31114
= 31115 30992
* 424 19301
= 1 31117
= 31117 1
* 424 23750
* 675 19292
= 31121 685
refl 31120
law 31123
subst 31122 23750 292 3279 31124
+ 30698 8933
+ 5912 31126
+ 5 31127
= 1 31121
= 31121 1
* 9740 10722
* 9793 29185
= 31132 1
+ 10722 31126
+ 29185 1
+ 17 8207
= 31135 31136
spec 20647 5912 20648
spec 31137 31126 31138
* 51 10722
* 127 10722
+ 31140 31141
* 51 29185
* 142 29185
+ 31143 31144
= 31145 1
+ 10722 31141
+ 29185 31144
= 31148 31135
= 31144 1
+ 8933 30698
spec 11767 30698 11768
* 127 5912
+ 163 31153
* 142 2270
+ 161 31155
= 31156 1
+ 8933 31153
+ 2265 31155
= 31159 11765
= 31155 1
* 5 474
* 17 1177
= 31163 70
refl 31162
law 31165
subst 31164 474 2270 14722 31166
* 8933 17
spec 14637 17 14643
* 163 17
* 161 127
= 31171 8215
refl 31170
law 31173
subst 31172 163 8933 11837 31174
= 1 31171
spec 14652 17 14653
subst 31176 31170 31153 31177 31174
subst 31161 31170 31168 31175 31178
subst 31161 31168 31162 31169 31179
subst 31161 31162 30698 31167 31180
refl 31158
law 31182
subst 31160 31153 30698 31181 31183
+ 1 31155
= 31156 31185
refl 31154
law 31187
subst 31186 163 8933 11837 31188
subst 31157 31158 31151 31184 31189
* 142 25
+ 161 1151
= 31191 31192
* 490 8
+ 1235 1238
= 31194 31195
all 31196
spec 74 127 3279
spec 31197 5 31198
spec 31193 5912 31199
subst 31150 31154 31151 31190 31200
subst 31150 31151 31126 31152 31201
refl 31147
law 31203
subst 31149 31141 31126 31202 31204
+ 1 31144
= 31145 31206
= 31143 1
* 51 5912
+ 258 31209
+ 7420 29912
= 31211 1
+ 5 31209
+ 17 29912
= 31214 25
spec 56 5912 3279
refl 31213
law 31217
subst 31215 31209 5912 31216 31218
+ 1 29912
= 31211 31220
refl 31210
law 31222
subst 31221 258 5 9012 31223
subst 31212 31213 10722 31219 31224
spec 29932 5912 29933
subst 31208 31210 10722 31225 31226
refl 31142
law 31228
subst 31207 31140 10722 31227 31229
subst 31146 31147 31134 31205 31230
spec 19674 10722 19675
subst 31133 31142 31134 31231 31232
subst 31133 31134 31128 31139 31233
* 9740 23750
* 9793 19292
= 31236 19672
= 19292 1
* 8227 5
* 9740 17
= 31240 1
+ 258 69
+ 7420 474
= 31243 1
+ 5 69
+ 17 474
= 31246 25
refl 31245
law 31248
subst 31247 69 5912 14033 31249
= 31243 30723
refl 31242
law 31252
subst 31251 258 5 9012 31253
subst 31244 31245 10722 31250 31254
= 30002 30005
spec 4842 17 4843
spec 31256 5 31257
subst 31241 31242 10722 31255 31258
= 19292 6520
refl 23750
law 31261
subst 31260 183 8227 9783 31262
subst 31238 31239 10722 31259 31263
refl 31235
law 31265
subst 31237 23750 10722 31264 31266
* 1 19292
= 31121 31268
subst 31269 424 9740 19696 31124
subst 31130 31235 31131 31267 31270
subst 31130 31131 31128 31234 31271
subst 31129 31120 31128 31272 31124
* 8227 19651
+ 17 2265
* 9740 31275
= 31276 1
+ 5912 30698
+ 19651 31278
+ 2270 30793
+ 31275 31280
= 31281 1
+ 8933 31278
+ 5 31283
+ 2265 31280
+ 17 31285
= 31286 25
= 31285 1
+ 5912 31151
+ 2265 30793
+ 2270 31290
= 31291 8207
refl 31289
law 31293
subst 31292 31151 31126 31152 31294
+ 2265 8207
+ 2270 11765
= 31296 31297
spec 11780 5912 11781
spec 31298 30698 31299
subst 31288 31289 31127 31295 31300
refl 31284
law 31302
subst 31287 31283 31127 31301 31303
+ 31275 1
+ 17 11765
= 31305 31306
spec 20647 8933 20648
spec 31307 31278 31308
subst 31282 31284 31128 31304 31309
* 51 19651
* 17 19651
+ 31311 31312
* 51 31275
* 127 31275
+ 31314 31315
= 31316 1
+ 19651 31312
+ 31275 31315
= 31319 31305
= 31315 1
+ 69 30829
* 127 2265
+ 474 31323
= 31324 1
+ 5912 30829
+ 2270 31323
= 31327 8207
= 31323 1
* 5912 127
spec 15764 127 15765
* 474 142
= 31332 5483
refl 30839
law 31334
subst 31333 69 5912 14033 31335
= 1 31332
spec 15774 127 15775
subst 31337 30839 30829 31338 31335
subst 31329 30839 31330 31336 31339
subst 31329 31330 30698 31331 31340
refl 31326
law 31342
subst 31328 30829 30698 31341 31343
+ 1 31323
= 31324 31345
refl 31322
law 31347
subst 31346 69 5912 14033 31348
subst 31325 31326 31278 31344 31349
* 127 25
+ 474 379
= 31351 31352
spec 29380 5 29381
spec 31353 8933 31354
subst 31321 31322 31278 31350 31355
refl 31318
law 31357
subst 31320 31312 31278 31356 31358
+ 1 31315
= 31316 31360
= 31314 1
+ 258 30541
* 51 2265
+ 7420 31364
= 31365 1
+ 5 30541
+ 17 31364
= 31368 25
spec 56 8933 3279
refl 31367
law 31371
subst 31369 30541 8933 31370 31372
+ 1 31364
= 31365 31374
refl 31363
law 31376
subst 31375 258 5 9012 31377
subst 31366 31367 19651 31373 31378
spec 29932 8933 29933
subst 31362 31363 19651 31379 31380
refl 31313
law 31382
subst 31361 31311 19651 31381 31383
subst 31317 31318 31279 31359 31384
spec 31256 19651 31257
subst 31277 31313 31279 31385 31386
subst 31277 31279 31128 31310 31387
* 8227 3341
* 9740 19301
= 31390 30002
refl 31389
law 31392
subst 31391 3341 19651 19700 31393
* 1 19301
= 31117 31395
refl 31111
law 31397
subst 31396 183 8227 9783 31398
subst 31119 31389 31274 31394 31399
subst 31119 31274 31128 31388 31400
subst 31119 31128 31120 31273 31401
subst 31119 31120 25187 31125 31402
subst 31118 31111 25187 31403 31398
* 26929 1
= 31405 30992
= 1 31114
= 31114 1
* 292 424
* 31409 25187
* 636 675
* 31411 26929
* 1 26929
= 31412 31413
spec 6413 424 6414
refl 31410
law 31416
subst 31414 31409 25187 31415 31417
= 1 31412
* 31411 1
* 636 685
= 31420 31421
spec 6448 424 6449
spec 31422 25187 31423
subst 31419 31410 31112 31424 31417
subst 31408 31410 30934 31418 31425
refl 31112
law 31427
subst 31407 31112 30934 31426 31428
refl 30935
law 31430
subst 31406 30934 31112 31429 31431
subst 31116 25187 31111 31404 31432
* 19301 1
* 25991 31434
* 31117 6080
= 31435 31436
* 26037 59
* 682 6108
= 31438 31439
all 31440
* 16373 59
* 1982 70
= 31442 31443
all 31444
all 31445
spec 480 183 3279
spec 31446 292 31447
spec 31441 3341 31448
spec 31437 30975 31449
subst 31110 31113 30935 31433 31450
refl 30996
law 31452
subst 31109 30996 30935 31451 31453
refl 30990
law 31455
subst 31108 30935 30996 31454 31456
subst 30995 30998 30981 31106 31457
+ 30987 1
= 30988 31459
refl 30986
law 31461
subst 31460 30933 30936 3279 31462
subst 30989 30990 30981 31458 31463
+ 30968 1
* 26930 31465
+ 30987 31084
= 31466 31467
* 30957 8
+ 30958 31090
= 31469 31470
all 31471
spec 74 25188 3279
spec 31472 30976 31473
spec 31468 1 31474
subst 30984 30986 30981 31464 31475
mp 30982 30983 31476
intro 31477
mp 30974 30978 31478
intro 31479
mp 30966 3279 31480
intro 31481
gen 31482
mp 30939 30955 31483
intro 31484
dne 31485
mp 30932 3279 31486
intro 31487
gen 31488
mp 30897 30923 31489
intro 31490
dne 31491
mp 30894 3279 31492
intro 31493
gen 31494
mp 248 3279 31495
intro 31496
dne 31497
intro 31498
intro 31499
intro 31500
intro 31501
gen 31502
gen 31503
gen 31504
gen 31505
mp 523 30884 31506
intro 31507
* 1177 69
= 31509 1
* 127 83
* 127 69
* 142 31512
= 31513 1
* 127 29473
* 161 163
= 1 31516
spec 14652 70 14653
refl 476
law 31519
subst 31517 476 31515 31518 31520
= 31513 1151
= 31512 1
* 17 163
= 1 31524
= 31524 1
= 31524 70
refl 29473
law 31528
subst 31527 70 6520 11441 31529
subst 31526 30827 30694 30848 31530
subst 31525 29473 30694 31531 31529
* 17 64
= 31153 1
* 1 69
= 31162 59
refl 31535
law 31537
subst 31536 69 5912 14033 31538
* 6520 5
spec 14759 5 14760
* 70 5
= 31170 6520
refl 31542
law 31544
subst 31543 70 6520 11441 31545
= 1 31170
spec 14640 5 14770
subst 31547 31542 31533 31548 31545
subst 31534 31542 31540 31546 31549
subst 31534 31540 31535 31541 31550
subst 31534 31535 30694 31539 31551
= 31512 379
refl 83
law 31554
subst 31553 59 64 6523 31555
subst 31523 31533 30694 31552 31556
subst 31523 30694 29473 31532 31557
refl 31511
law 31559
subst 31522 83 29473 31558 31560
subst 31514 31515 476 31521 31561
spec 29848 59 29849
subst 31510 31511 476 31562 31563
gen 31564
gen 31565
gen 31566
gen 31567
mp 481 31508 31568
intro 31569
* 17 1696
s 31571
= 23753 31572
imp 31573 89
all 31574
imp 31575 89
s 59
* 6 31577
= 31578 467
spec 31574 31577 3279
s 64
* 208 31581
* 1 18776
s 31583
= 31582 31584
* 6 5
s 31586
* 305 31587
= 31588 1
+ 18776 31583
+ 18776 31590
+ 18776 31591
+ 1 31592
+ 1 31593
+ 1 31594
+ 51 31595
+ 51 31596
* 208 19248
s 31598
* 6 1603
s 31600
= 1 31601
= 31601 1
+ 31596 51
+ 465 466
+ 465 31605
+ 465 31606
+ 5 31607
+ 5 31608
+ 5 31609
+ 51 31610
+ 31611 51
= 31612 1
+ 31595 51
+ 51 31614
+ 31610 51
+ 51 31616
= 31617 257
= 31616 1
+ 51 31594
+ 1 31620
spec 10089 31594 10091
+ 31594 51
+ 1 31623
+ 31609 51
+ 5 31625
= 31626 8
= 31625 1
+ 51 31593
+ 1 31629
spec 10089 31593 10091
+ 31593 51
+ 1 31632
+ 31608 51
+ 5 31634
= 31635 8
= 31634 1
+ 51 31592
+ 1 31638
spec 10089 31592 10091
+ 31592 51
+ 1 31641
+ 31607 51
+ 5 31643
= 31644 8
= 31643 1
+ 51 31591
+ 18776 31647
+ 465 257
= 31649 20070
spec 20061 51 20062
spec 31650 31591 31651
+ 31591 51
+ 18776 31653
+ 31606 51
+ 465 31655
= 31656 1609
= 31655 1
+ 51 31590
+ 18776 31659
spec 31650 31590 31651
+ 31590 51
+ 18776 31662
+ 31605 51
+ 465 31664
= 31665 1609
= 31664 1
+ 51 31583
+ 18776 31668
spec 31650 31583 31651
+ 31583 51
+ 18776 31671
+ 466 51
+ 465 31673
= 31674 1609
+ 466 1
+ 1 466
= 31676 31677
spec 15 31583 3279
spec 31678 51 31679
refl 31672
law 31681
subst 31675 31671 31668 31680 31682
+ 31605 1
+ 465 31676
= 31684 31685
+ 1696 5
+ 31687 1
= 31688 20058
all 31689
spec 23 18776 3279
spec 31690 31583 31691
spec 31686 51 31692
subst 31667 31672 31669 31683 31693
subst 31667 31669 31659 31670 31694
refl 31663
law 31696
subst 31666 31662 31659 31695 31697
+ 31606 1
+ 465 31684
= 31699 31700
spec 31690 31590 31691
spec 31701 51 31702
subst 31658 31663 31660 31698 31703
subst 31658 31660 31647 31661 31704
refl 31654
law 31706
subst 31657 31653 31647 31705 31707
+ 31607 1
+ 465 31699
= 31709 31710
spec 31690 31591 31691
spec 31711 51 31712
subst 31646 31654 31648 31708 31713
subst 31646 31648 31638 31652 31714
refl 31642
law 31716
subst 31645 31641 31638 31715 31717
+ 31608 1
+ 5 31709
= 31719 31720
spec 22 31592 10102
spec 31721 51 31722
subst 31637 31642 31639 31718 31723
subst 31637 31639 31629 31640 31724
refl 31633
law 31726
subst 31636 31632 31629 31725 31727
+ 31609 1
+ 5 31719
= 31729 31730
spec 22 31593 10102
spec 31731 51 31732
subst 31628 31633 31630 31728 31733
subst 31628 31630 31620 31631 31734
refl 31624
law 31736
subst 31627 31623 31620 31735 31737
+ 31610 1
+ 5 31729
= 31739 31740
spec 22 31594 10102
spec 31741 51 31742
subst 31619 31624 31621 31738 31743
subst 31619 31621 31596 31622 31744
refl 31615
law 31746
subst 31618 31614 31596 31745 31747
+ 31611 1
+ 51 31739
= 31749 31750
spec 4732 31595 4733
spec 31751 51 31752
subst 31613 31615 31597 31748 31753
s 31596
= 1 31612
+ 31596 0
s 31757
+ 31611 0
s 31759
= 31760 208
add0 31596
law 31762
refl 31758
law 31764
subst 31761 31757 31596 31763 31765
addS 31596 0
law 31767
subst 31613 31758 31755 31766 31768
refl 31604
law 31770
subst 31756 31604 31755 31769 31771
= 31601 208
= 31600 1
* 257 19968
+ 5 465
+ 5 31776
+ 51 31777
* 4728 31778
= 31779 1
+ 1 31591
+ 19968 31781
+ 5 31606
+ 31778 31783
= 31784 1
+ 19967 31781
+ 51 31786
+ 31777 31783
+ 51 31788
= 31789 257
= 31788 1
+ 19966 31781
+ 1 31792
+ 31776 31783
+ 5 31794
= 31795 8
= 31794 1
+ 18776 31781
+ 1 31798
+ 465 31783
+ 5 31800
= 31801 8
spec 20057 31591 20063
refl 31799
law 31804
subst 31802 31798 31593 31803 31805
+ 31776 1
= 31807 20056
spec 22 18776 10102
spec 31808 31781 31809
subst 31797 31799 31594 31806 31810
refl 31793
law 31812
subst 31796 31792 31594 31811 31813
+ 31777 1
+ 5 31807
= 31815 31816
spec 22 19966 10102
spec 31817 31781 31818
subst 31791 31793 31595 31814 31819
refl 31787
law 31821
subst 31790 31786 31595 31820 31822
+ 31778 1
+ 51 31815
= 31824 31825
spec 4732 19967 4733
spec 31826 31781 31827
subst 31785 31787 31596 31823 31828
* 51 19968
* 1 19968
+ 31830 31831
* 51 31778
* 5 31778
+ 31833 31834
= 31835 1
+ 19968 31831
+ 31778 31834
= 31838 31824
= 31834 1
* 1 19967
+ 52 31841
* 5 31777
+ 4242 31843
= 31844 1
+ 1 31841
+ 5 31843
= 31847 8
= 31843 1
* 1 19966
+ 18776 31850
* 5 31776
+ 465 31852
= 31853 1609
* 5 8
+ 465 59
= 31855 31856
spec 73 1 10774
spec 31857 18776 31858
refl 31851
law 31860
subst 31854 31850 31590 31859 31861
spec 31857 19966 31858
subst 31849 31851 31591 31862 31863
refl 31846
law 31865
subst 31848 31841 31591 31864 31866
+ 1 31843
= 31844 31868
refl 31842
law 31870
subst 31869 52 1 4295 31871
subst 31845 31846 31781 31867 31872
spec 10773 19967 10775
subst 31840 31842 31781 31873 31874
refl 31837
law 31876
subst 31839 31831 31781 31875 31877
+ 1 31834
= 31835 31879
= 31833 1
* 51 19967
+ 1593 31882
* 51 31777
+ 1593 31884
= 31885 1
+ 51 31882
+ 51 31884
= 31888 257
= 31884 1
* 51 19966
+ 55 31891
* 51 31776
+ 258 31893
= 31894 1
+ 1 31891
+ 5 31893
= 31897 8
= 31893 1
* 51 18776
+ 55 31900
* 51 465
+ 258 31902
= 31903 1
+ 1 31900
+ 5 31902
= 31906 8
spec 56 18776 3279
refl 31905
law 31909
subst 31907 31900 18776 31908 31910
+ 1 31902
= 31903 31912
refl 31901
law 31914
subst 31913 55 1 17103 31915
subst 31904 31905 19966 31911 31916
spec 4821 18776 18345
subst 31899 31901 19966 31917 31918
refl 31896
law 31920
subst 31898 31891 19966 31919 31921
+ 1 31893
= 31894 31923
refl 31892
law 31925
subst 31924 55 1 17103 31926
subst 31895 31896 19967 31922 31927
spec 4821 19966 18345
subst 31890 31892 19967 31928 31929
refl 31887
law 31931
subst 31889 31882 19967 31930 31932
+ 1 31884
= 31885 31934
refl 31883
law 31936
subst 31935 1593 51 4806 31937
subst 31886 31887 19968 31933 31938
spec 4818 19967 4824
subst 31881 31883 19968 31939 31940
refl 31832
law 31942
subst 31880 31830 19968 31941 31943
subst 31836 31837 31782 31878 31944
spec 4841 19968 8951
subst 31780 31832 31782 31945 31946
subst 31780 31782 31596 31829 31947
* 257 19248
* 4728 1603
= 31950 4839
refl 31949
law 31952
subst 31951 19248 19968 20031 31953
* 1 1603
= 31600 31955
refl 31598
law 31957
subst 31956 208 257 4517 31958
subst 31774 31949 31775 31954 31959
subst 31774 31775 31596 31948 31960
refl 31599
law 31962
subst 31773 31598 31596 31961 31963
subst 31603 31755 31604 31772 31964
subst 31603 31604 31597 31754 31965
subst 31602 31599 31597 31966 31963
+ 51 19966
* 4726 31968
+ 51 31776
* 11752 31970
= 31971 1
+ 1 31781
+ 51 31973
+ 31968 31974
+ 5 31783
+ 51 31976
+ 31970 31977
= 31978 1
+ 19966 31974
+ 51 31980
+ 31776 31977
+ 51 31982
= 31983 257
= 31982 1
+ 18776 31974
+ 1 31986
+ 465 31977
+ 5 31988
= 31989 8
= 31988 1
+ 18776 31973
+ 51 31992
+ 465 31976
+ 51 31994
= 31995 257
= 31994 1
spec 20057 31781 20063
subst 31997 31799 31594 31806 31998
refl 31993
law 32000
subst 31996 31992 31594 31999 32001
spec 31650 31973 31651
subst 31991 31993 31620 32002 32003
refl 31987
law 32005
subst 31990 31986 31620 32004 32006
spec 31808 31974 31809
subst 31985 31987 31621 32007 32008
subst 31985 31621 31596 31622 32009
refl 31981
law 32011
subst 31984 31980 31596 32010 32012
+ 31970 1
+ 51 31807
= 32014 32015
spec 4732 19966 4733
spec 32016 31974 32017
subst 31979 31981 31597 32013 32018
* 51 31968
* 257 31968
+ 32020 32021
* 51 31970
* 4728 31970
+ 32023 32024
= 32025 1
+ 31968 32021
+ 31970 32024
= 32028 32014
= 32024 1
+ 1 31590
+ 31968 32031
+ 5 31605
+ 31970 32033
= 32034 1
+ 19966 32031
+ 51 32036
+ 31776 32033
+ 51 32038
= 32039 257
= 32038 1
+ 18776 32031
+ 1 32042
+ 465 32033
+ 5 32044
= 32045 8
spec 20057 31590 20063
refl 32043
law 32048
subst 32046 32042 31781 32047 32049
spec 31808 32031 31809
subst 32041 32043 31973 32050 32051
refl 32037
law 32053
subst 32040 32036 31973 32052 32054
spec 32016 32031 32017
subst 32035 32037 31974 32055 32056
* 1 31968
+ 32020 32058
* 5 31970
+ 32023 32060
= 32061 1
+ 31968 32058
+ 31970 32060
= 32064 32014
= 32060 1
+ 52 31850
+ 4242 31852
= 32068 1
+ 1 31850
+ 5 31852
= 32071 8
refl 32070
law 32073
subst 32072 31850 31590 31859 32074
+ 1 31852
= 32068 32076
refl 32067
law 32078
subst 32077 52 1 4295 32079
subst 32069 32070 32031 32075 32080
spec 10773 19966 10775
subst 32066 32067 32031 32081 32082
refl 32063
law 32084
subst 32065 32058 32031 32083 32085
+ 1 32060
= 32061 32087
= 32023 1
+ 1593 31891
+ 1593 31893
= 32091 1
+ 51 31891
+ 51 31893
= 32094 257
refl 32093
law 32096
subst 32095 31891 19966 31919 32097
= 32091 31923
refl 32090
law 32100
subst 32099 1593 51 4806 32101
subst 32092 32093 31968 32098 32102
spec 4818 19966 4824
subst 32089 32090 31968 32103 32104
refl 32059
law 32106
subst 32088 32020 31968 32105 32107
subst 32062 32063 32032 32086 32108
spec 4841 31968 8951
subst 32030 32059 32032 32109 32110
subst 32030 32032 31974 32057 32111
refl 32027
law 32113
subst 32029 32021 31974 32112 32114
+ 1 32024
= 32025 32116
refl 32022
law 32118
subst 32117 32020 31968 32105 32119
subst 32026 32027 31975 32115 32120
* 11752 1
+ 55 4839
= 32122 32123
spec 4842 257 4843
spec 32124 31968 32125
subst 31972 32022 31975 32121 32126
subst 31972 31975 31597 32019 32127
* 208 1
s 32129
* 4726 32130
* 11752 31587
= 32132 32122
= 31587 1
+ 19966 51
+ 31776 51
= 32136 1
+ 1 20033
spec 10089 18776 10091
+ 1 20078
+ 5 20080
= 32141 8
refl 32140
law 32143
subst 32142 20078 20033 20079 32144
spec 31808 51 31809
subst 32137 32140 32138 32145 32146
subst 32137 32138 31968 32139 32147
s 19966
= 1 32136
+ 19966 0
s 32151
+ 31776 0
s 32153
= 32154 208
add0 19966
law 32156
refl 32152
law 32158
subst 32155 32151 19966 32157 32159
addS 19966 0
law 32161
subst 32137 32152 32149 32160 32162
refl 32135
law 32164
subst 32150 32135 32149 32163 32165
= 31587 208
= 31586 1
* 257 1
* 4728 5
= 32170 1
+ 55 18776
+ 258 465
= 32173 19986
refl 32172
law 32175
subst 32174 55 1 17103 32176
spec 4841 1 8951
subst 32171 32172 19966 32177 32178
= 31586 64
refl 32129
law 32181
subst 32180 208 257 4517 32182
subst 32168 32169 19966 32179 32183
refl 32130
law 32185
subst 32167 32129 19966 32184 32186
subst 32134 32149 32135 32166 32187
subst 32134 32135 31968 32148 32188
refl 32131
law 32190
subst 32133 32130 31968 32189 32191
* 1 31587
= 31588 32193
* 11741 32130
refl 32195
law 32196
subst 32194 11741 4726 11829 32197
subst 31589 32131 31969 32192 32198
subst 31589 31969 31597 32128 32199
subst 31589 31597 31599 31967 32200
subst 31585 208 5 24650 32201
mp 31579 31580 32202
intro 32203
mp 31576 3279 32204
intro 32205
gen 32206
mp 211 24643 32207
intro 32208
dne 32209
intro 32210
gen 32211
mp 473 31570 32212
intro 32213
spec 213 1 3279
mp 207 32215 24505
intro 32216
gen 32217
mp 464 32214 32218
intro 32219
imp 451 89
all 32221
= 27310 17
imp 32223 89
all 32224
imp 32225 89
imp 32226 89
imp 730 32227
imp 32228 89
imp 32229 89
all 32230
imp 32231 89
spec 441 9001 3279
spec 32232 17 32233
imp 738 89
all 32235
imp 32236 89
spec 32235 1 3279
imp 27317 738
* 503 1
+ 32240 5
= 32241 292
imp 32242 89
all 32243
imp 32244 89
imp 32245 89
imp 24881 32246
imp 32247 89
imp 32248 24890
all 32249
= 444 636
imp 32251 89
all 32252
imp 32253 89
imp 32254 89
imp 282 32255
imp 32256 89
= 636 284
imp 32258 89
all 32259
imp 32260 89
imp 32261 89
imp 282 32262
imp 32263 89
imp 32257 32264
all 32265
all 32266
spec 455 127 3279
spec 32267 17 32268
spec 32250 5 32269
spec 32239 1 32270
mp 451 32271 3279
mp 291 32238 32272
intro 32273
mp 32237 3279 32274
intro 32275
gen 32276
mp 32222 32234 32277
intro 32278
dne 32279
gen 32280
gen 32281
gen 32282
mp 462 32220 32283
intro 32284
mp 450 3279 27456
intro 32286
dne 32287
mp 282 3279 32288
mp 448 3279 3279
intro 32290
intro 32291
mp 450 3279 32292
intro 32293
dne 32294
spec 582 1 3279
= 1 27469
subst 32297 444 142 3279 27477
subst 21563 444 284 27478 32298
mp 285 32296 32299
intro 32300
mp 584 3279 32301
intro 32302
gen 32303
mp 447 32295 32304
intro 32305
dne 32306
mp 288 32289 32307
intro 32308
intro 32309
gen 32310
gen 32311
gen 32312
gen 32313
mp 456 32285 32314
intro 32315
= 430 183
imp 32317 89
all 32318
imp 32319 89
imp 32320 89
imp 428 32321
imp 32322 89
imp 32323 89
all 32324
imp 32325 89
imp 440 32326
all 32327
= 24651 0
imp 32329 89
all 32330
imp 32331 89
imp 32332 89
imp 5521 32333
imp 32334 89
imp 32335 89
all 32336
imp 32337 89
ind 440
+ 58 0
= 32340 0
imp 32341 89
all 32342
imp 32343 89
imp 32344 89
imp 361 32345
imp 32346 89
spec 32336 0 3279
mp 361 3279 30899
* 208 0
+ 32350 0
= 32351 0
spec 32342 0 3279
* 6 0
+ 32354 0
= 32355 1
mul0 208
law 32357
add0 32350
law 32359
subst 32356 32350 0 32358 32360
mp 32352 32353 32361
intro 32362
mp 32344 32349 32363
intro 32364
mp 32347 32348 32365
intro 32366
mp 32338 32339 32367
+ 685 5
= 32369 424
imp 32370 89
all 32371
imp 32372 89
imp 32373 89
imp 14926 32374
imp 32375 89
imp 32376 89
all 32377
imp 32378 89
mp 434 3279 3279
intro 32380
intro 32381
mp 436 3279 32382
intro 32383
dne 32384
+ 27509 5
= 32386 675
imp 32387 89
all 32388
imp 32389 89
imp 32390 89
imp 24677 32391
imp 32392 89
imp 32393 89
all 32394
imp 32395 89
= 6 424
imp 32397 89
= 12194 675
imp 32399 89
all 32400
imp 32401 89
+ 685 183
= 32403 424
imp 32404 89
all 32405
imp 32406 89
imp 32407 89
imp 32402 32408
imp 32409 89
spec 32394 6 3279
imp 8251 89
imp 32412 12219
imp 5549 32413
spec 225 6 3279
spec 32414 424 32415
mp 26671 32416 3279
mp 32398 32417 3279
mp 32402 3279 32418
+ 429 6
= 32420 183
spec 32405 1 3279
+ 682 183
= 32423 1
s 430
s 27499
= 32426 208
refl 32425
law 32428
subst 32427 430 17 3279 32429
addS 429 5
law 32431
subst 32424 32425 183 32430 32432
mp 32421 32422 32433
intro 32434
mp 32407 32419 32435
intro 32436
mp 32410 32411 32437
intro 32438
mp 32396 3279 32439
intro 32440
+ 685 0
= 32442 424
imp 32443 89
all 32444
imp 32445 89
imp 32446 89
imp 21113 32447
imp 32448 89
spec 32394 0 3279
spec 361 127 3279
mp 21113 3279 32451
* 424 208
+ 32453 0
= 32454 183
spec 32444 208 3279
+ 27916 0
= 32457 1
+ 429 424
= 27763 1
+ 64 1
+ 64 183
= 32461 32462
= 1 675
subst 8218 6 424 3279 8220
refl 424
law 32466
subst 32464 424 6 32465 32467
+ 58 6
refl 32469
law 32470
subst 32463 6 424 32468 32471
subst 32460 32420 183 32433 32472
mulS 424 1
law 32474
add0 32453
law 32476
subst 32458 32453 32459 32475 32477
subst 32458 32459 183 32473 32478
mp 32455 32456 32479
intro 32480
mp 32446 32452 32481
intro 32482
mp 32449 32450 32483
intro 32484
mp 32396 3279 32485
intro 32486
mp 32398 32441 32487
intro 32488
dne 32489
mp 32396 3279 32490
intro 32491
gen 32492
mp 433 32385 32493
intro 32494
dne 32495
intro 32496
mp 436 3279 27655
intro 32498
dne 32499
mp 428 32497 32500
mp 32379 3279 32501
intro 32502
gen 32503
mp 439 3279 32504
intro 32505
dne 32506
intro 32507
gen 32508
mp 32328 32368 32509
gen 32510
mp 442 32316 32511
intro 32512
imp 19898 409
imp 370 32514
all 32515
imp 32516 413
imp 32517 89
imp 32518 89
imp 370 32519
imp 32520 89
imp 32521 89
all 32522
imp 32523 89
imp 421 32524
all 32525
imp 1112 409
imp 370 32527
all 32528
imp 32529 215
imp 32530 89
imp 32531 89
imp 370 32532
imp 32533 89
imp 32534 89
all 32535
imp 32536 89
ind 421
= 59 183
imp 32539 89
all 32540
imp 32541 89
imp 1112 32542
imp 370 32543
all 32544
imp 117 89
imp 32545 32546
imp 32547 89
imp 32548 89
imp 361 32549
imp 32550 89
spec 32535 208 3279
= 257 0
imp 32553 89
all 32554
imp 32555 89
spec 196 0 3279
spec 4482 1 4483
spec 4481 0 32558
mp 370 32559 3279
mp 1112 32560 3279
mp 32556 32557 32561
intro 32562
dne 32563
intro 32564
intro 32565
gen 32566
mp 32545 3279 32567
mp 117 32568 12327
intro 32569
mp 32548 32349 32570
intro 32571
mp 32551 32552 32572
intro 32573
mp 32537 32538 32574
= 8 675
imp 32576 89
all 32577
imp 32578 89
imp 32579 409
imp 370 32580
all 32581
imp 32582 19062
imp 32583 89
imp 32584 89
imp 370 32585
imp 32586 89
imp 32587 89
all 32588
imp 32589 89
* 5 183
= 257 32591
imp 32592 89
all 32593
imp 32594 89
* 17 424
= 59 32596
imp 32597 89
all 32598
imp 32599 89
imp 19898 32600
imp 370 32601
all 32602
= 128 32591
imp 32604 89
all 32605
imp 32606 89
imp 32607 89
imp 32603 32608
imp 32609 89
imp 32610 89
imp 32595 32611
imp 32612 89
spec 32588 20025 3279
spec 377 1 3279
spec 376 6 32615
mp 370 32616 3279
spec 361 5 3279
mp 24524 32617 32618
mp 32595 3279 32619
imp 8218 89
spec 14167 183 14169
imp 489 300
imp 370 32623
spec 32624 1 3279
mp 370 32625 3279
spec 392 17 14927
spec 224 183 20205
mp 19898 32628 3279
mp 32621 32629 3279
mp 428 32627 32630
mp 405 32626 32631
mp 409 32622 32632
mp 32600 3279 32633
intro 32634
= 64 32591
spec 32598 5 3279
= 6520 32596
subst 1068 1 183 3279 3370
* 1 424
= 429 32640
spec 66 183 3279
spec 32641 5 32642
subst 32638 183 1 32639 32643
mp 32636 32637 32644
intro 32645
mp 32600 3279 32646
intro 32647
mp 32621 32635 32648
intro 32649
dne 32650
intro 32651
intro 32652
gen 32653
mp 32603 3279 32654
= 8 32591
imp 32656 89
all 32657
imp 32658 89
spec 23304 1 23305
spec 22774 20025 32660
mp 136 32661 3279
spec 400 1 3279
spec 399 6 32663
mp 24524 32664 32618
mp 32659 32662 32665
mp 32607 32655 32666
intro 32667
mp 32610 32620 32668
intro 32669
mp 32613 32614 32670
intro 32671
intro 32672
mp 136 3279 3279
intro 32674
intro 32675
mp 414 3279 32676
intro 32677
dne 32678
mp 136 32673 32679
intro 32680
mp 412 3279 3279
intro 32682
intro 32683
mp 414 3279 32684
intro 32685
dne 32686
mp 412 32681 32687
intro 32688
mp 415 3279 3279
intro 32690
intro 32691
mp 417 3279 32692
intro 32693
dne 32694
mp 415 32689 32695
intro 32696
mp 417 3279 26637
intro 32698
dne 32699
mp 370 32697 32700
intro 32701
mp 418 32702 3279
mp 32590 3279 32703
intro 32704
gen 32705
mp 420 3279 32706
intro 32707
dne 32708
intro 32709
gen 32710
mp 32526 32575 32711
gen 32712
mp 423 32513 32713
intro 32714
+ 14182 1
= 32716 69
imp 32717 89
all 32718
imp 32719 89
= 25 14182
imp 32721 89
all 32722
imp 32723 89
= 128 4308
imp 32725 89
all 32726
imp 32727 89
+ 4308 1
= 32729 5
imp 32730 89
all 32731
imp 32732 89
imp 32733 136
imp 32728 32734
spec 22775 4242 22776
spec 32735 59 32736
= 5 4242
imp 1193 136
spec 125 5 3279
spec 32739 4242 32740
= 1 14182
refl 4242
law 32743
subst 32742 4242 5 4243 32744
mp 32738 32741 32745
mp 32724 32737 32746
= 32729 163
imp 32748 89
all 32749
imp 32750 89
imp 370 32751
imp 14815 32752
= 162 1149
imp 32754 89
all 32755
imp 32756 89
imp 123 32757
imp 19129 32758
all 32759
spec 19056 5 19057
spec 32760 51 32761
spec 32753 1 32762
mp 14811 32763 14837
mp 370 32764 3279
mp 32720 32747 32765
intro 32766
gen 32767
gen 32768
mp 401 32715 32769
intro 32770
+ 8255 1
= 32772 4498
imp 32773 89
all 32774
imp 32775 89
= 9818 18
imp 32777 89
all 32778
imp 32779 89
imp 32780 17348
all 32781
spec 181 5 3279
spec 32782 1 32783
spec 179 51 32784
= 184 4498
imp 32786 89
all 32787
imp 32788 89
= 32772 183
imp 32790 89
all 32791
imp 32792 89
+ 9769 1
= 32794 424
imp 32795 89
all 32796
imp 32797 89
= 32794 5
imp 32799 89
all 32800
imp 32801 89
imp 5549 32802
imp 32798 32803
+ 9805 1
= 32805 17
imp 32806 89
all 32807
imp 32808 89
= 32805 5
imp 32810 89
all 32811
imp 32812 89
imp 123 32813
imp 32809 32814
all 32815
spec 140 4498 3279
spec 32816 6 32817
spec 32804 3415 32818
= 4498 6
imp 8257 32802
spec 125 4498 3279
spec 32821 6 32822
subst 8218 6 4728 8272 8220
subst 8257 4728 6 32824 8254
mp 32820 32823 32825
mp 32793 32819 32826
= 7 4498
imp 32828 89
all 32829
imp 32830 89
spec 18896 3415 18897
mp 188 32832 3279
= 208 3415
spec 11231 3415 11232
subst 4499 3415 257 4497 4515
subst 4471 257 3415 32836 4517
mp 32834 32835 32837
mp 32831 32833 32838
mp 32789 32827 32839
mp 32776 32785 32840
intro 32841
gen 32842
gen 32843
mp 394 32771 32844
intro 32845
= 1151 474
imp 32847 89
all 32848
imp 32849 89
* 127 64
= 32851 69
spec 32848 64 3279
* 142 5912
= 32854 1
* 379 5
* 1149 17
= 32857 6520
refl 32856
law 32859
subst 32858 379 17 3279 32860
= 1 32857
spec 14742 5 14743
subst 32862 32856 32851 32863 32860
subst 32855 32856 69 32861 32864
mp 32852 32853 32865
intro 32866
mp 32850 3279 32867
intro 32868
gen 32869
mp 382 3279 32870
intro 32871
dne 32872
intro 32873
gen 32874
gen 32875
gen 32876
mp 391 32846 32877
intro 32878
+ 1593 1
= 32880 69
imp 32881 89
all 32882
imp 32883 89
= 32880 5
imp 32885 89
all 32886
imp 32887 89
imp 32888 370
imp 1597 32889
spec 4482 1593 4483
spec 32890 59 32891
= 51 1593
imp 3324 370
spec 125 51 3279
spec 32894 1593 32895
mp 32893 32896 20130
mp 1597 32892 32897
= 32880 163
imp 32899 89
all 32900
imp 32901 89
imp 370 32902
imp 611 32903
= 28184 1149
imp 32905 89
all 32906
imp 32907 89
imp 123 32908
imp 485 32909
all 32910
spec 28199 5 28200
spec 32911 51 32912
spec 32904 1 32913
mp 366 32914 3279
mp 370 32915 3279
mp 32884 32898 32916
intro 32917
intro 32918
gen 32919
gen 32920
mp 378 32879 32921
intro 32922
gen 24530
mp 362 32923 32924
intro 32925
= 0 265
imp 32927 89
all 32928
imp 32929 89
imp 32930 89
imp 263 32931
imp 32932 89
= 0 315
imp 32934 89
all 32935
imp 32936 89
imp 32937 89
imp 313 32938
imp 32939 89
imp 2518 32940
imp 2518 89
= 0 329
imp 32943 89
all 32944
imp 32945 89
imp 32946 89
imp 328 32947
imp 32948 89
imp 32942 32949
imp 32950 89
imp 32941 32951
imp 32952 89
imp 26699 32953
imp 276 32954
all 32955
all 32956
imp 32933 89
imp 32957 32958
imp 32959 89
imp 32960 89
imp 32933 32961
imp 32962 89
imp 32963 89
all 32964
imp 32965 89
spec 354 0 3279
* 51 0
s 32968
= 257 32969
imp 32970 89
all 32971
imp 32972 89
* 1 32969
+ 32974 0
= 0 32975
imp 32976 89
all 32977
imp 32978 89
imp 32979 89
imp 32973 32980
imp 32981 89
* 183 0
s 32983
= 7 32984
imp 32985 89
all 32986
imp 32987 89
* 1 32984
+ 32989 5
= 0 32990
imp 32991 89
all 32992
imp 32993 89
imp 32994 89
imp 32988 32995
imp 32996 89
* 307 0
s 32998
= 306 32999
imp 33000 89
all 33001
imp 33002 89
* 1 32999
+ 33004 6
= 0 33005
imp 33006 89
all 33007
imp 33008 89
imp 33009 89
imp 33003 33010
imp 33011 89
imp 901 33012
= 7 32999
imp 33014 89
all 33015
imp 33016 89
+ 33004 5
= 0 33018
imp 33019 89
all 33020
imp 33021 89
imp 33022 89
imp 33017 33023
imp 33024 89
imp 902 33025
imp 33026 89
imp 33013 33027
imp 33028 89
imp 32997 33029
imp 276 33030
all 33031
all 33032
imp 32982 89
imp 33033 33034
imp 33035 89
imp 33036 89
imp 32982 33037
imp 33038 89
spec 32964 0 3279
= 3426 32969
spec 32971 0 3279
= 1 32969
= 32969 208
mul0 51
law 33045
refl 32969
law 33047
subst 33044 32968 0 33046 33048
subst 33043 32969 51 33049 33048
subst 20126 51 32969 33050 3430
mp 33041 33042 33051
intro 33052
mp 32973 3279 33053
* 0 32969
+ 33055 0
= 0 33056
spec 32977 0 3279
= 1 33056
= 33056 1
= 33056 4501
= 33055 1
* 0 51
spec 49 51 3279
= 33055 48
refl 33055
law 33066
subst 33065 32969 51 33049 33067
subst 33062 33063 0 33064 33068
refl 33056
law 33070
subst 33061 33055 0 33069 33071
subst 33060 3995 0 4000 33072
subst 33059 33056 0 33073 33071
mp 33057 33058 33074
intro 33075
mp 32979 33054 33076
intro 33077
mp 32982 3279 33078
mp 33033 3279 26722
mp 32982 33080 33078
intro 33081
mp 33036 33079 33082
intro 33083
mp 33039 33040 33084
intro 33085
mp 32966 32967 33086
intro 33087
gen 33088
mp 357 32926 33089
intro 33090
mp 201 3279 20754
intro 33092
dne 33093
intro 33094
gen 33095
gen 33096
mp 256 33091 33097
intro 33098
mp 219 20206 18022
spec 32739 1 32740
subst 1068 1 5 3279 3370
mp 119 33101 33102
mp 123 3279 33103
intro 33104
mp 1546 33100 33105
intro 33106
gen 33107
gen 33108
mp 252 33099 33109
intro 33110
= 236 235
= 235 14605
imp 33113 14978
imp 17256 33114
= 14605 236
imp 33116 1192
imp 17348 33117
all 33118
spec 241 5 3279
spec 33119 17 33120
spec 33115 1 33121
mp 501 33122 19066
= 1 10702
refl 235
law 33125
subst 33124 235 236 3279 33126
mp 33112 33123 33127
subst 1047 5 17 33128 5164
mp 37 3279 33129
intro 33130
= 14605 235
imp 33132 16227
imp 147 33133
* 142 208
= 33135 236
imp 33136 21585
imp 17281 33137
all 33138
spec 241 17 3279
spec 33139 5 33140
spec 33134 1 33141
mp 132 33142 3279
mp 237 33143 3279
mp 37 3279 33144
intro 33145
mp 19061 33131 33146
intro 33147
dne 33148
intro 33149
gen 33150
gen 33151
gen 33152
mp 245 33111 33153
intro 33154
= 20025 0
= 142 143
= 1 19682
refl 9403
law 33159
subst 33158 9403 127 19686 33160
subst 33157 0 1 3371 33161
subst 5484 128 17 3279 33162
intro 33163
= 32461 0
= 10835 0
imp 33166 206
spec 233 64 3279
spec 33167 1 33168
+ 5912 5
= 33170 1
= 1 32591
mulS 1 5
law 33173
refl 20025
law 33175
subst 33172 20025 32461 33174 33176
subst 33171 20025 0 3279 33177
mp 33165 33169 33178
mp 206 33164 33179
intro 33180
+ 10702 20025
+ 10702 0
= 33182 33183
+ 1 32591
= 33185 4501
= 32591 0
imp 33186 33187
+ 1 32596
= 33189 13
= 32596 5
imp 33190 33191
all 33192
spec 46 20025 3279
spec 33193 0 33194
spec 33188 10702 33195
* 142 183
+ 33197 32591
= 33198 1
* 128 6
* 9817 183
= 33201 1
* 17 6
* 127 183
= 33204 1
+ 33197 0
= 1 33206
add0 10702
law 33208
refl 33183
law 33210
subst 33207 33183 10702 33209 33211
= 1 33197
refl 10702
law 33214
subst 33213 10702 33203 3279 33215
subst 33205 10702 33183 33212 33216
= 33201 10704
refl 33200
law 33219
subst 33218 128 17 3279 33220
subst 33202 33203 33183 33217 33221
+ 8933 127
+ 64 33223
+ 1 33224
= 1 33201
* 8231 4728
* 10084 8227
= 33228 1
+ 10720 33223
+ 10722 1
= 33231 10836
spec 22 64 10102
spec 33232 33223 33233
* 127 4728
+ 10755 33235
* 142 8227
+ 10758 33237
= 33238 1
+ 10720 33235
+ 10722 33237
= 33241 33231
= 33237 1
spec 10060 8933 10061
+ 4308 163
+ 14210 161
= 33246 1
+ 127 163
+ 142 161
= 33249 143
refl 33248
law 33251
subst 33250 163 8933 11837 33252
= 33246 19666
spec 53 127 3279
refl 33245
law 33256
subst 33254 4308 127 33255 33257
subst 33247 33248 8934 33253 33258
* 142 257
+ 14210 1151
= 33260 33261
spec 31197 51 31198
spec 33262 5 33263
subst 33243 33245 8934 33259 33264
subst 33243 8934 33223 33244 33265
refl 33240
law 33267
subst 33242 33235 33223 33266 33268
+ 1 33237
= 33238 33270
refl 33236
law 33272
subst 33271 10755 10720 10777 33273
subst 33239 33240 33230 33269 33274
* 10084 1
+ 59 1151
= 33276 33277
spec 79 127 28693
spec 33278 4728 33279
subst 33229 33236 33230 33275 33280
subst 33229 33230 33225 33234 33281
* 8231 6
* 10084 183
= 33284 33276
refl 33283
law 33286
subst 33285 6 4728 8272 33287
subst 33218 128 8231 10062 33220
subst 33202 33283 33227 33288 33289
subst 33202 33227 33225 33282 33290
subst 33226 33200 33225 33291 33220
+ 33223 10720
+ 2265 142
+ 33294 10722
= 33295 1
+ 64 127
+ 1 33297
+ 8933 33298
+ 5912 142
+ 5 33300
+ 2265 33301
= 33302 1
+ 8933 33297
+ 1 33304
+ 2265 33300
+ 5 33306
= 33307 8
+ 2265 10835
+ 5912 11765
= 33309 33310
spec 11780 64 11781
spec 33311 127 33312
refl 33305
law 33314
subst 33308 33304 33224 33313 33315
spec 11780 1 11781
spec 30428 33297 33317
subst 33303 33305 33225 33316 33318
+ 127 10720
+ 8933 33320
+ 142 10722
+ 2265 33322
= 33323 11765
= 33322 1
+ 127 64
+ 1 33326
+ 142 5912
+ 5 33328
= 33329 8
spec 10060 64 10061
refl 33327
law 33332
subst 33330 33326 33297 33331 33333
spec 9800 64 29000
subst 33325 33327 33298 33334 33335
refl 33321
law 33337
subst 33324 33320 33298 33336 33338
+ 33294 1
+ 2265 143
= 33340 33341
+ 2911 5
+ 33343 1
= 33344 11776
all 33345
spec 23 8933 3279
spec 33346 127 33347
spec 33342 10720 33348
subst 33296 33321 33299 33339 33349
subst 33296 33299 33225 33319 33350
+ 33223 20025
+ 33294 32591
= 33353 33340
= 32591 1
= 32591 59
subst 33356 6 4728 8272 33176
subst 33355 10755 10720 10777 33357
refl 33352
law 33359
subst 33354 20025 10720 33358 33360
= 33198 33185
= 33197 1
= 33197 1151
subst 33364 6 4728 8272 33215
subst 33363 33235 33223 33266 33365
refl 33182
law 33367
subst 33362 10702 33223 33366 33368
subst 33199 33352 33293 33361 33369
subst 33199 33293 33225 33351 33370
subst 33199 33225 33200 33292 33371
subst 33199 33200 33183 33222 33372
mp 33184 33196 33373
mp 33156 33181 33374
mp 16227 3279 33375
intro 33376
gen 33377
mp 131 3279 33378
intro 33379
dne 33380
intro 33381
intro 33382
gen 33383
gen 33384
gen 33385
mp 242 33155 33386
intro 33387
= 13761 0
= 208 0
imp 33389 33390
imp 232 33391
all 33392
= 4501 0
imp 33394 18046
ind 232
mp 33395 33396 18059
= 9 0
nz 8
law 33399
addS 5 1
law 33401
subst 13763 13761 9 33402 13767
subst 13760 13761 0 3279 33403
mp 33398 33400 33404
intro 33405
dne 33406
intro 33407
intro 33408
gen 33409
mp 33393 33397 33410
gen 33411
mp 234 33388 33412
intro 33413
spec 16646 1 16647
spec 5551 5 33415
spec 25456 1 25457
mp 123 33417 3279
mp 202 33418 3279
mp 201 33416 33419
mp 219 33420 3279
mp 19348 19349 33421
intro 33422
dne 33423
intro 33424
intro 33425
gen 33426
gen 33427
mp 230 33414 33428
intro 33429
mp 207 32215 3279
spec 1667 1 3279
+ 675 5
= 33433 1
= 1 148
refl 150
law 33436
subst 33435 150 17 3279 33437
subst 1028 17 150 33438 10599
= 33433 143
+ 9740 1
+ 9793 5
= 33442 1
+ 9793 1
= 33444 10067
spec 4732 127 4733
spec 33445 1 33446
subst 33443 9796 10051 10065 33447
= 33433 13
refl 779
law 33450
subst 33449 424 9740 19696 33451
subst 33434 33441 10051 33448 33452
subst 33434 10051 10048 10082 33453
subst 33440 208 5 24650 33454
subst 33434 150 17 33439 33455
mp 5542 33432 33456
intro 33457
mp 1669 3279 33458
intro 33459
gen 33460
mp 211 33431 33461
intro 33462
dne 33463
mp 5545 3279 33464
intro 33465
= 127 128
subst 33467 0 1 3371 9409
subst 16362 25 5 3279 33468
mp 37 3279 33469
intro 33470
dne 33471
mp 5545 3279 33472
intro 33473
mp 207 33466 33474
intro 33475
dne 33476
mp 5545 3279 33477
intro 33478
gen 33479
mp 122 3279 33480
intro 33481
dne 33482
intro 33483
intro 33484
gen 33485
gen 33486
mp 226 33430 33487
intro 33488
= 8 183
imp 33490 89
all 33491
imp 33492 89
imp 253 33493
all 33494
imp 221 33495
all 33496
imp 112 89
imp 33498 1112
all 33499
ind 221
mp 112 3279 3336
intro 33502
dne 33503
intro 33504
gen 33505
mp 33500 33501 33506
spec 189 17 12325
spec 19063 1 3279
imp 749 23715
spec 190 17 3279
spec 33510 1 33511
mp 136 33512 3279
subst 16643 208 5 24650 33513
mp 5545 3279 33514
intro 33515
mp 413 33509 33516
mp 405 33508 33517
subst 32579 208 5 24650 33518
mp 14846 3279 33519
intro 33520
gen 33521
mp 211 33431 33522
intro 33523
dne 33524
mp 33493 3279 33525
intro 33526
spec 112 6 3279
subst 19898 0 1 3371 33528
mp 33493 3279 33529
intro 33530
mp 207 33527 33531
intro 33532
dne 33533
intro 33534
gen 33535
intro 33536
gen 33537
mp 33497 33507 33538
mp 222 33489 33539
intro 33540
imp 33390 89
= 6 208
imp 33543 89
all 33544
imp 33545 89
imp 33542 33546
imp 213 33547
all 33548
imp 18046 89
= 0 208
imp 33551 89
all 33552
imp 33553 89
imp 33550 33554
ind 213
mp 18046 3279 3378
intro 33557
dne 33558
intro 33559
mp 33555 33556 33560
= 208 208
spec 33544 1 3279
refl 208
law 33564
mp 33562 33563 33565
intro 33566
intro 33567
intro 33568
gen 33569
mp 33549 33561 33570
mp 214 33541 33571
intro 33572
mp 201 33416 3279
spec 125 1 3279
spec 124 5 33575
mp 1068 33576 22093
mp 219 33574 33577
mp 19348 19349 33578
intro 33579
intro 33580
gen 33581
gen 33582
mp 205 33573 33583
intro 33584
nz 1
law 33586
= 13761 4503
= 10891 4501
imp 33589 12238
+ 1 183
= 33591 13
= 183 5
imp 33592 33593
all 33594
spec 46 208 3279
spec 33595 0 33596
spec 33590 5 33597
subst 30906 5 4503 9413 3279
subst 13764 10824 7 30916 13769
subst 13764 7 4503 33599 33600
mp 33588 33598 33601
mp 33390 33587 33602
mp 89 3279 33603
intro 33604
gen 33605
mp 194 3279 33606
intro 33607
dne 33608
intro 33609
gen 33610
mp 197 33585 33611
intro 33612
spec 18892 1 3279
+ 424 5
= 33615 208
subst 1047 5 25 17734 5164
= 33615 1
+ 51 42
s 25
s 150
= 1 33621
= 33621 1
+ 42 51
+ 1296 51
= 33625 1
+ 1 8227
spec 10089 17 10091
+ 1 8255
+ 5 9769
= 33630 8
refl 33629
law 33632
subst 33631 8255 8227 9768 33633
= 22720 10738
spec 22 17 10102
spec 33635 51 33636
subst 33626 33629 33627 33634 33637
subst 33626 33627 33619 33628 33638
s 42
= 1 33625
+ 42 0
s 33642
+ 1296 0
s 33644
= 33645 208
add0 42
law 33647
refl 33643
law 33649
subst 33646 33642 42 33648 33650
addS 42 0
law 33652
subst 33626 33643 33640 33651 33653
refl 33624
law 33655
subst 33641 33624 33640 33654 33656
= 33621 208
refl 33620
law 33659
subst 33658 25 42 22300 33660
subst 33623 33640 33624 33657 33661
subst 33623 33624 33619 33639 33662
subst 33622 33620 33619 33663 33660
+ 9740 5
= 33665 1
+ 51 150
= 33667 257
refl 10749
law 33669
subst 33668 25 42 22300 33670
= 33441 9796
spec 4732 17 4733
spec 33672 1 33673
subst 33666 10749 33619 33671 33674
= 33615 13
refl 184
law 33677
subst 33676 183 8227 9783 33678
subst 33618 10748 33619 33675 33679
subst 33618 33619 33620 33664 33680
subst 33616 25 5 33617 33681
mp 185 33614 33682
intro 33683
mp 18894 3279 33684
intro 33685
gen 33686
mp 122 3279 33687
intro 33688
dne 33689
intro 33690
gen 33691
gen 33692
mp 191 33613 33693
intro 33694
spec 145 1 3279
+ 128 5
= 33697 18
= 9818 128
= 9817 127
imp 33699 33700
= 22835 8
= 17694 5
imp 33702 33703
all 33704
spec 40 128 3279
spec 33705 17 33706
spec 33701 5 33707
+ 9817 17
= 33709 1
+ 1 1296
+ 148 5
= 1 33712
= 33712 1
+ 1234 5
= 33715 1
+ 5 8231
spec 32 127 10742
+ 17 9817
= 33719 25
refl 10738
law 33721
subst 33720 128 8231 10062 33722
+ 17 143
= 22729 33724
spec 20647 127 20648
spec 33725 1 33726
subst 33716 10738 33717 33723 33727
subst 33716 33717 33711 33718 33728
= 33712 13
refl 174
law 33731
subst 33730 150 1296 22584 33732
subst 33714 22720 33711 33729 33733
subst 33713 174 33711 33734 33732
+ 8231 5
+ 10084 17
= 33737 1
+ 1 150
+ 5 148
= 33740 8
refl 33739
law 33742
subst 33741 150 1296 22584 33743
spec 10101 5 10103
subst 33738 33739 33711 33744 33745
= 33709 42
refl 33697
law 33748
subst 33747 128 8231 10062 33749
subst 33710 33736 33711 33746 33750
subst 33710 33711 174 33735 33751
subst 33710 174 18 3279 33752
mp 33698 33708 33753
mp 129 33696 33754
intro 33755
mp 147 3279 33756
intro 33757
gen 33758
mp 177 3279 33759
intro 33760
dne 33761
intro 33762
gen 33763
gen 33764
gen 33765
mp 182 33695 33766
intro 33767
= 19597 161
imp 33769 89
all 33770
imp 33771 89
= 19609 7125
imp 33773 89
all 33774
imp 33775 89
+ 8933 1151
+ 7125 33777
= 33778 161
spec 33774 33777 3279
+ 2265 64
+ 6431 33781
= 33782 8215
= 1 22843
refl 593
law 33785
subst 33784 593 142 3279 33786
subst 4403 142 593 33787 8223
* 22843 5
+ 2265 33789
+ 6431 33790
* 22843 1
= 33791 33792
= 1 9817
subst 33794 128 17 3279 9890
subst 1028 17 128 33795 10599
= 33791 1
+ 8933 2911
+ 5485 33798
+ 64 33799
* 593 128
* 22843 9817
= 1 33802
= 33802 1
* 22637 8231
+ 17 292
* 33806 10084
= 33807 1
+ 64 8933
+ 5485 2911
+ 33809 33810
+ 5912 2265
+ 15758 6419
+ 33812 33813
= 33814 1
+ 8933 33810
+ 64 33816
+ 2265 33813
+ 5912 33818
= 33819 10835
+ 2265 23125
+ 15758 11765
= 33821 33822
spec 11780 5485 11781
spec 33823 2911 33824
refl 33817
law 33826
subst 33820 33816 33799 33825 33827
+ 33812 1
= 33829 33310
spec 10879 8933 10880
spec 33830 33810 33831
subst 33815 33817 33800 33828 33832
* 5 8231
* 490 8231
+ 33834 33835
* 17 10084
* 292 10084
+ 33837 33838
= 33839 1
+ 33809 33835
+ 33812 33838
= 33842 33829
= 33838 1
+ 1238 7125
+ 1393 6431
= 33846 1
+ 5485 7125
+ 15758 6431
= 33849 23125
refl 33848
law 33851
subst 33850 7125 2911 7128 33852
+ 1 6431
= 33846 33854
refl 33845
law 33856
subst 33855 1238 5485 7190 33857
subst 33847 33848 33810 33853 33858
spec 24327 1 24328
spec 10325 127 33860
subst 33844 33845 33810 33859 33861
refl 33841
law 33863
subst 33843 33835 33810 33862 33864
+ 1 33838
= 33839 33866
= 33837 1
+ 59 8933
+ 69 2265
= 33870 11766
refl 33869
law 33872
subst 33871 59 64 6523 33873
spec 18216 1 18217
spec 72 127 33875
subst 33868 33869 33809 33874 33876
refl 33836
law 33878
subst 33867 33834 33809 33877 33879
subst 33840 33841 33811 33865 33880
* 33806 1
+ 70 1395
= 33882 33883
* 150 1
+ 379 59
= 33885 33886
all 33887
spec 80 5 3279
spec 33888 490 33889
spec 33884 8231 33890
subst 33808 33836 33811 33881 33891
subst 33808 33811 33800 33833 33892
* 22637 128
* 33806 9817
= 33895 33882
refl 33894
law 33897
subst 33896 128 8231 10062 33898
* 1 9817
= 33802 33900
spec 22369 5 22370
refl 33801
law 33903
subst 33901 593 22637 33902 33904
subst 33804 33894 33805 33899 33905
subst 33804 33805 33800 33893 33906
subst 33803 33801 33800 33907 33904
+ 5485 8933
+ 64 33909
+ 2911 33910
+ 15758 2265
+ 5912 33912
+ 6419 33913
= 33914 1
+ 2911 33909
+ 64 33916
+ 6419 33912
+ 5912 33918
= 33919 10835
= 33918 1
+ 2911 8933
+ 5485 33922
+ 6419 2265
+ 15758 33924
= 33925 23125
+ 6419 1
+ 1 6419
= 33927 33928
spec 15 2911 3279
spec 33929 8933 33930
refl 33923
law 33932
subst 33926 33922 33798 33931 33933
+ 6419 23125
+ 15758 33927
= 33935 33936
+ 2900 8
+ 2900 1
+ 5 33939
= 33938 33940
all 33941
spec 34 2911 3279
spec 33942 5485 33943
spec 33937 8933 33944
subst 33921 33923 33799 33934 33945
refl 33917
law 33947
subst 33920 33916 33799 33946 33948
+ 6419 10835
+ 5912 33927
= 33950 33951
spec 33942 64 33943
spec 33952 33909 33953
subst 33915 33917 33800 33949 33954
* 593 1
+ 8933 33956
+ 2911 33957
+ 6419 33790
= 33959 33927
= 33790 1
+ 64 5485
+ 8933 33962
+ 5912 15758
+ 2265 33964
= 33965 1
+ 8933 5485
+ 64 33967
+ 2265 15758
+ 5912 33969
= 33970 10835
spec 11767 5485 11768
refl 33968
law 33973
subst 33971 33967 33909 33972 33974
spec 33311 5485 33312
subst 33966 33968 33910 33975 33976
= 33790 11765
= 33789 1
* 22637 1
* 33806 5
= 33981 1
+ 59 1238
+ 69 1393
= 33984 1
+ 64 1238
+ 5912 1393
= 33987 10835
refl 33986
law 33989
subst 33988 1238 5485 7190 33990
= 33984 24298
refl 33983
law 33993
subst 33992 59 64 6523 33994
subst 33985 33986 33962 33991 33995
spec 33884 1 33890
subst 33982 33983 33962 33996 33997
= 33789 64
refl 33956
law 34000
subst 33999 593 22637 33902 34001
subst 33979 33980 33962 33998 34002
refl 33957
law 34004
subst 33978 33956 33962 34003 34005
subst 33961 33963 33910 33977 34006
refl 33958
law 34008
subst 33960 33957 33910 34007 34009
+ 1 33790
= 33791 34011
+ 7125 33957
refl 34013
law 34014
subst 34012 7125 2911 7128 34015
subst 33797 33958 33911 34010 34016
subst 33797 33911 33800 33955 34017
subst 33797 33800 33801 33908 34018
subst 33793 128 17 33796 34019
subst 33783 593 142 33788 34020
mp 33779 33780 34021
intro 34022
mp 33776 3279 34023
intro 34024
gen 34025
mp 131 3279 34026
intro 34027
dne 34028
mp 33772 3279 34029
intro 34030
gen 34031
mp 146 3279 34032
intro 34033
dne 34034
intro 34035
intro 34036
gen 34037
gen 34038
gen 34039
gen 34040
mp 173 33768 34041
intro 34042
+ 2862 1
= 34044 148
imp 34045 89
all 34046
imp 34047 89
+ 2865 1
= 34049 2862
imp 34050 89
all 34051
imp 34052 89
+ 2862 8
= 34054 148
spec 34051 8 3279
+ 2865 18
= 34057 8231
= 34057 22844
= 34057 1
+ 5 9790
+ 1 34061
+ 593 128
+ 22843 9817
= 1 34064
= 34064 1
+ 22637 8231
+ 33806 10084
= 34068 1
+ 1 9790
+ 5 34070
spec 32 9790 10742
+ 490 8231
+ 5 34073
+ 292 10084
+ 17 34075
= 34076 25
= 34075 1
+ 1 2862
+ 5 2865
= 34080 8
spec 22369 127 22370
refl 34079
law 34083
subst 34081 2862 9790 34082 34084
+ 636 8
+ 5 16620
= 34086 34087
all 34088
spec 34 490 3279
spec 34089 1 34090
spec 9760 127 34091
subst 34078 34079 34070 34085 34092
refl 34074
law 34094
subst 34077 34073 34070 34093 34095
+ 33806 1
+ 17 9758
= 34097 34098
spec 20647 490 20648
spec 34099 8231 34100
subst 34069 34074 34071 34096 34101
subst 34069 34071 34062 34072 34102
+ 22637 128
+ 33806 9817
= 34105 34097
refl 34104
law 34107
subst 34106 128 8231 10062 34108
+ 1 9817
= 34064 34110
refl 34063
law 34112
subst 34111 593 22637 33902 34113
subst 34066 34104 34067 34109 34114
subst 34066 34067 34062 34103 34115
subst 34065 34063 34062 34116 34113
+ 9790 13
+ 23092 8434
= 34119 1
+ 1 22637
+ 127 34121
+ 5 33806
+ 142 34123
= 34124 1
+ 127 22637
+ 1 34126
+ 142 33806
+ 5 34128
= 34129 8
+ 142 25
= 34131 33724
spec 10072 5 10073
spec 34132 490 34133
refl 34127
law 34135
subst 34130 34126 34061 34134 34136
spec 9800 22637 29000
subst 34125 34127 34062 34137 34138
+ 490 13
+ 127 34140
+ 292 8434
+ 142 34142
= 34143 143
= 34142 1
+ 1 593
+ 5 22843
= 34147 8
refl 34146
law 34149
subst 34148 593 22637 33902 34150
spec 9760 5 34091
subst 34145 34146 34121 34151 34152
refl 34141
law 34154
subst 34144 34140 34121 34153 34155
+ 23092 1
+ 142 9758
= 34157 34158
= 24090 10069
all 34160
spec 23 127 3279
spec 34161 490 34162
spec 34159 13 34163
subst 34120 34141 34122 34156 34164
subst 34120 34122 34062 34139 34165
+ 9790 8
+ 23092 18
= 34168 34157
refl 34167
law 34170
subst 34169 8 13 10861 34171
+ 1 18
= 34057 34173
refl 34054
law 34175
subst 34174 2862 9790 34082 34176
subst 34060 34167 34118 34172 34177
subst 34060 34118 34062 34166 34178
subst 34060 34062 34063 34117 34179
subst 34059 128 17 33796 34180
subst 34058 593 142 33788 34181
mp 34055 34056 34182
intro 34183
mp 34053 3279 34184
intro 34185
gen 34186
mp 131 3279 34187
intro 34188
dne 34189
mp 34048 3279 34190
intro 34191
gen 34192
mp 146 3279 34193
intro 34194
dne 34195
intro 34196
intro 34197
gen 34198
gen 34199
gen 34200
gen 34201
mp 160 34043 34202
intro 34203
= 9798 17
spec 19045 8 3279
+ 490 18
= 34207 1
= 34207 13
= 1 17694
subst 34210 9817 127 3279 26324
subst 2948 127 9817 34211 10707
+ 1 10084
+ 17694 5
= 1 34214
= 34214 1
+ 22741 5
= 34217 1
+ 5 10059
spec 32 142 10742
+ 17 593
= 34221 25
spec 9748 1 9749
refl 9799
law 34224
subst 34222 143 10059 34223 34225
+ 17 9746
= 22742 34227
spec 20647 142 20648
spec 34228 1 34229
subst 34218 9799 34219 34226 34230
subst 34218 34219 34213 34220 34231
= 34214 13
spec 9748 5 9749
refl 9818
law 34235
subst 34233 9817 10084 34234 34236
subst 34216 10100 34213 34232 34237
subst 34215 9818 34213 34238 34236
+ 142 13
+ 490 8434
= 34241 1
+ 5 17694
= 34243 8
refl 34110
law 34245
subst 34244 9817 10084 34234 34246
spec 9761 1 9762
spec 10071 5 34248
subst 34242 34110 34213 34247 34249
= 34207 9746
refl 9798
law 34252
subst 34251 8 13 10861 34253
subst 34208 34240 34213 34250 34254
subst 34208 34213 9818 34239 34255
subst 34209 9817 127 34212 34256
subst 34208 128 17 33796 34257
mp 34205 34206 34258
intro 34259
mp 19047 3279 34260
intro 34261
gen 34262
mp 131 3279 34263
intro 34264
dne 34265
mp 17348 3279 34266
intro 34267
gen 34268
mp 131 3279 34269
intro 34270
dne 34271
intro 34272
intro 34273
gen 34274
gen 34275
gen 34276
mp 141 34204 34277
intro 34278
spec 121 0 3279
= 8258 1
subst 34281 5 1 3279 8262
mp 18052 34280 34282
intro 34283
intro 34284
gen 34285
gen 34286
mp 126 34279 34287
intro 34288
= 3415 208
spec 115 51 3279
subst 2094 208 257 4517 33565
subst 4500 257 208 34292 4497
mp 34290 34291 34293
intro 34294
gen 34295
mp 118 34289 34296
intro 34297
spec 110 1 3279
mp 3 34299 10570
intro 34300
gen 34301
mp 113 34298 34302
intro 34303
= 4501 1
spec 105 0 3279
mp 34305 34306 4507
intro 34307
gen 34308
mp 108 34304 34309
intro 34310
= 3422 0
spec 100 0 3279
mul0 1
law 34314
mp 34312 34313 34315
intro 34316
gen 34317
mp 103 34311 34318
intro 34319
spec 95 1 3279
mp 56 34321 17103
intro 34322
gen 34323
mp 98 34320 34324
intro 34325
spec 90 51 3279
mp 53 34327 4295
intro 34328
gen 34329
mp 93 34326 34330
intro 34331
* 69 208
* 17 236
= 34333 34334
imp 84 34335
all 34336
* 59 0
* 5 3422
= 34338 34339
ind 84
* 69 0
= 34342 1
= 10531 70
= 1 10530
refl 3422
law 34346
subst 34345 3422 0 34315 34347
subst 34344 0 3422 34348 10536
subst 3330 10530 34339 34349 10537
mul0 59
law 34351
subst 34343 0 34339 34350 34352
mp 34340 34341 34353
* 474 6
= 34355 1
+ 82 69
* 474 5
+ 34358 474
= 34359 1
+ 83 69
+ 31512 474
= 34362 1
+ 59 5
* 17 34364
+ 69 17
* 127 34366
= 34367 379
= 1 33203
mulS 5 1
law 34370
refl 236
law 34372
subst 34369 236 34364 34371 34373
refl 34365
law 34375
subst 34368 34364 236 34374 34376
= 1 34367
* 127 980
+ 31512 379
= 34379 34380
spec 29380 59 29381
spec 34381 5 34382
subst 34378 34365 34361 34383 34376
subst 34363 34365 34334 34377 34384
= 34359 30723
refl 34357
law 34387
subst 34386 82 83 3279 34388
subst 34360 34361 34334 34385 34389
mulS 69 1
law 34391
subst 34356 34357 34334 34390 34392
intro 34393
gen 34394
mp 34337 34354 34395
gen 34396
gen 34397
mp 87 34332 34398
intro 34399
* 1269 5
= 34401 1
* 1 18
* 5 1269
= 34404 1
+ 6520 64
+ 8933 5912
= 34407 1
+ 70 64
+ 163 5912
= 34410 23283
spec 66 1 3279
spec 65 5 34412
refl 34409
law 34414
subst 34411 64 59 34413 34415
= 34407 9010
spec 65 17 34412
refl 34406
law 34419
subst 34417 6520 70 34418 34420
subst 34408 34409 77 34416 34421
* 5 128
+ 8933 59
= 34423 34424
spec 73 17 10774
spec 34425 5 34426
subst 34405 34406 77 34422 34427
* 1269 1
* 1 1269
= 34429 34430
spec 66 18 3279
spec 34431 1 34432
subst 34402 34403 77 34428 34433
gen 34434
gen 34435
gen 34436
mp 81 34400 34437
intro 34438
* 17 13761
+ 69 235
= 34440 34441
imp 72 34442
all 34443
* 5 4501
+ 59 10530
= 34445 34446
ind 72
* 17 4503
= 34449 1
+ 59 0
+ 69 0
= 34452 980
refl 34451
law 34454
subst 34453 0 10530 10537 34455
= 1 34452
add0 59
law 34458
subst 34457 34451 59 34459 34455
subst 17172 34451 34446 34456 34460
= 34449 70
refl 34445
law 34463
subst 34462 4501 1 4507 34464
subst 34450 59 34446 34461 34465
mp 34447 34448 34466
* 127 13762
= 34468 1
* 17 9
* 127 13749
= 34471 1
+ 68 17
* 127 18
+ 34474 127
= 34475 1
+ 71 17
+ 474 163
+ 34478 127
= 34479 1
+ 70 17
+ 69 34481
+ 163 127
+ 474 34483
= 34484 1001
mulS 17 1
law 34486
subst 33124 235 34481 34487 33126
refl 34482
law 34489
subst 34485 34481 235 34488 34490
+ 34478 1
+ 474 23283
= 34492 34493
+ 23595 1
+ 1177 8
= 34495 34496
all 34497
spec 23 69 3279
spec 34498 70 34499
spec 34494 17 34500
subst 34480 34482 34441 34491 34501
= 34475 8231
refl 34473
law 34504
subst 34503 68 71 3279 34505
subst 34476 34477 34441 34502 34506
mulS 17 8
law 34508
subst 34472 34473 34441 34507 34509
= 34468 379
refl 34440
law 34512
subst 34511 13761 9 33402 34513
subst 34469 34470 34441 34510 34514
intro 34515
gen 34516
mp 34444 34467 34517
gen 34518
gen 34519
mp 75 34439 34520
intro 34521
= 236 9001
imp 65 34523
all 34524
= 3422 48
ind 65
= 10530 1
subst 34528 0 48 8897 34315
mp 34526 34527 34529
= 33203 1
= 34366 1
spec 62 1 3279
spec 61 5 34533
subst 9004 9001 9003 34534 9021
= 34366 42
refl 34364
law 34537
subst 34536 59 64 3279 34538
subst 34532 9003 9001 34535 34539
subst 34531 34364 9001 34540 34371
intro 34541
gen 34542
mp 34525 34530 34543
gen 34544
mp 67 34522 34545
intro 34546
* 6 208
+ 236 208
= 34548 34549
imp 61 34550
all 34551
+ 3422 0
= 32350 34553
ind 61
= 32354 1
= 1 21484
add0 3422
law 34558
refl 34553
law 34560
subst 34557 34553 3422 34559 34561
subst 3330 3422 34553 34562 34348
subst 34556 0 34553 34563 32358
mp 34554 34555 34564
* 183 6
= 34566 1
+ 23750 183
= 34568 1
+ 60 6
+ 69 5
+ 34571 183
= 34572 1
+ 60 5
s 34574
+ 34571 17
s 34576
= 34577 1
+ 34364 1
s 34579
+ 34366 5
s 34581
= 34582 1
+ 34364 208
+ 34366 6
= 34585 10891
refl 34584
law 34587
subst 34586 34364 236 34374 34588
= 1 34585
addS 34364 1
law 34591
subst 34590 34584 34580 34592 34588
subst 34583 34584 34549 34589 34593
= 34577 208
+ 34571 1
+ 980 5
= 34596 34597
+ 563 1
+ 1001 5
= 34599 34600
all 34601
spec 29 59 3279
spec 34602 1 34603
spec 34598 5 34604
refl 34575
law 34606
subst 34595 34574 34579 34605 34607
subst 34578 34580 34549 34594 34608
addS 60 5
law 34610
subst 34573 34575 34549 34609 34611
= 34568 33591
subst 34613 58 60 3279 32471
subst 34569 34570 34549 34612 34614
mulS 6 1
law 34616
subst 34567 32469 34549 34615 34617
intro 34618
gen 34619
mp 34552 34565 34620
gen 34621
mp 63 34547 34622
intro 34623
* 51 208
= 34625 208
imp 56 34626
all 34627
= 32968 0
ind 56
mp 34629 34630 33046
* 51 6
= 34632 1
+ 55 51
+ 258 51
= 34635 1
+ 55 0
s 34637
+ 258 0
s 34639
= 34640 1
subst 17102 55 1 3279 17105
= 34640 208
add0 55
law 34644
refl 34638
law 34646
subst 34643 34637 55 34645 34647
subst 34641 17095 208 34642 34648
addS 55 0
law 34650
subst 34636 34638 208 34649 34651
mulS 51 1
law 34653
subst 34633 34634 208 34652 34654
intro 34655
gen 34656
mp 34628 34631 34657
mp 57 34624 34658
intro 34659
= 4242 1
+ 3422 1
+ 10530 5
= 34663 1
= 34663 13
refl 34662
law 34666
subst 34665 3422 0 34315 34667
subst 34664 2 1 10570 34668
mulS 1 0
law 34670
subst 34661 34662 1 34669 34671
gen 34672
mp 54 34660 34673
intro 34674
* 0 208
= 34676 0
imp 49 34677
all 34678
= 1587 0
ind 49
mp 34680 34681 20116
* 0 6
= 34683 1
+ 48 0
+ 1344 0
= 34686 1
add0 48
law 34688
subst 34687 48 0 3279 34689
mulS 0 1
law 34691
subst 34684 34685 0 34690 34692
intro 34693
gen 34694
mp 34679 34682 34695
mp 50 34675 34696
intro 34697
= 128 25
imp 34699 16227
= 143 8
imp 34701 21585
all 34702
spec 40 17 3279
spec 34703 5 34704
spec 34700 1 34705
spec 14 5 4496
subst 8214 13 8 34707 3279
subst 22866 42 8 34708 22300
mp 36 34706 34709
intro 34710
gen 34711
gen 34712
gen 34713
mp 47 34698 34714
intro 34715
+ 17 208
= 34717 13761
imp 34718 37
imp 38 34719
all 34720
= 4503 4501
imp 34722 119
ind 38
subst 34281 4501 1 4507 3279
subst 1193 4503 1 34725 9413
intro 34726
mp 34723 34724 34727
= 33620 9
inj 25 8
law 34730
+ 127 6
= 34732 1
subst 34733 13761 9 33402 3279
= 1 34732
addS 17 1
law 34736
refl 34717
law 34738
subst 34735 34717 33620 34737 34739
subst 33623 34717 9 34734 34740
mp 34729 34731 34741
mp 36 3279 34742
intro 34743
intro 34744
gen 34745
mp 34721 34728 34746
gen 34747
gen 34748
mp 41 34716 34749
intro 34750
+ 127 18
= 34752 1
+ 1269 5
= 34754 1
= 1286 29242
spec 20647 17 20648
spec 34756 1 34757
= 34754 13
refl 19
law 34760
subst 34759 18 8434 22706 34761
subst 34755 12862 31 34758 34762
= 1 34754
+ 1269 1
= 34765 29241
spec 9820 5 9821
spec 34766 1 34767
subst 34764 19 20 34768 34761
subst 34753 19 31 34763 34769
gen 34770
gen 34771
gen 34772
mp 35 34751 34773
intro 34774
+ 17 13
+ 150 17
= 1 34777
spec 9820 1 9821
spec 20646 5 34779
refl 26
law 34781
subst 34778 26 34776 34780 34782
= 34752 128
refl 20
law 34785
subst 34784 8 13 10861 34786
subst 34753 34776 26 34783 34787
subst 34755 20 26 34788 34768
gen 34789
gen 34790
gen 34791
mp 30 34775 34792
intro 34793
+ 18 208
+ 17 13761
= 34795 34796
imp 21 34797
all 34798
+ 8 0
+ 5 4501
= 34800 34801
ind 21
+ 18 0
= 34804 1
= 1 4503
refl 4501
law 34807
subst 34806 4501 1 4507 34808
subst 13528 1 4501 34809 10573
add0 8
law 34811
subst 34805 8 34801 34810 34812
mp 34802 34803 34813
+ 1269 6
= 34815 1
s 19
s 34754
= 34818 1
s 20
s 34752
= 34821 1
+ 17 9
+ 127 13749
= 34824 128
refl 34823
law 34826
subst 34825 9 13761 33403 34827
= 1 34824
addS 17 8
law 34830
subst 34829 34823 34820 34831 34827
subst 34822 34823 34796 34828 34832
= 34818 208
refl 34817
law 34835
subst 34834 19 20 3279 34836
subst 34819 34820 34796 34833 34837
addS 18 1
law 34839
subst 34816 34817 34796 34838 34840
intro 34841
gen 34842
mp 34799 34814 34843
gen 34844
gen 34845
mp 24 34794 34846
intro 34847
= 13761 12839
imp 14 34849
all 34850
= 4501 2
ind 14
= 1 24080
refl 2
law 34855
subst 34854 2 1 10570 34856
subst 18052 1 2 34857 4507
mp 34852 34853 34858
spec 11 1 3279
spec 10 5 34860
subst 12841 12839 12783 34861 12847
subst 13771 8 13 3279 13773
subst 13760 12783 12839 34862 34863
subst 13764 9 12839 34864 33402
intro 34865
gen 34866
mp 34851 34859 34867
gen 34868
mp 16 34848 34869
intro 34870
+ 6 208
s 13761
= 34872 34873
imp 10 34874
all 34875
+ 208 0
= 34877 4502
ind 10
+ 6 0
= 34880 1
subst 33543 1 4501 34809 33565
add0 208
law 34883
subst 34881 208 4502 34882 34884
mp 34878 34879 34885
+ 183 6
= 34887 1
s 7
s 30904
= 34890 1
s 9
s 13749
= 34893 208
refl 34892
law 34895
subst 34894 9 13761 33403 34896
= 34890 208
refl 34889
law 34899
subst 34898 7 9 3279 34900
subst 34891 34892 34873 34897 34901
addS 6 1
law 34903
subst 34888 34889 34873 34902 34904
intro 34905
gen 34906
mp 34876 34886 34907
gen 34908
mp 12 34871 34909
intro 34910
+ 0 208
= 34912 208
imp 3 34913
all 34914
= 3995 0
ind 3
mp 34916 34917 4000
+ 0 6
= 34919 1
s 2
s 24080
= 34922 208
refl 34921
law 34924
subst 34923 2 1 3279 34925
addS 0 1
law 34927
subst 34920 34921 208 34926 34928
intro 34929
gen 34930
mp 34915 34918 34931
mp 4 34911 34932"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 11
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 10
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 10
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 15
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 3
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 4
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 2
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 6
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 11
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 7
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 7
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 5
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 6
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 7
theorem result24 : part24.passed := by decide +kernel
noncomputable def part25 := take Peanis.Theory.pa part24.rest 5
theorem result25 : part25.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part25.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 11 result10
    (link Peanis.Theory.pa target part10.rest 10 result11
    (link Peanis.Theory.pa target part11.rest 7 result12
    (link Peanis.Theory.pa target part12.rest 10 result13
    (link Peanis.Theory.pa target part13.rest 15 result14
    (link Peanis.Theory.pa target part14.rest 3 result15
    (link Peanis.Theory.pa target part15.rest 4 result16
    (link Peanis.Theory.pa target part16.rest 2 result17
    (link Peanis.Theory.pa target part17.rest 6 result18
    (link Peanis.Theory.pa target part18.rest 11 result19
    (link Peanis.Theory.pa target part19.rest 7 result20
    (link Peanis.Theory.pa target part20.rest 7 result21
    (link Peanis.Theory.pa target part21.rest 5 result22
    (link Peanis.Theory.pa target part22.rest 6 result23
    (link Peanis.Theory.pa target part23.rest 7 result24
    (link Peanis.Theory.pa target part24.rest 5 result25 bodyOk))))))))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False))) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0))))) → (((((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0)))) → (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False)))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))))) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0))))) ∧ ((((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0)))) → (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (∃ n2 : Nat, (n1 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))))))))) :=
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
