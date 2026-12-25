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
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n9
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 23 5
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
s 39
+ 72 3
v n7
s 74
* 75 5
s 76
= 73 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 39
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 71 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
+ 1 3
v n6
+ 1 104
= 103 105
imp 106 9
all 107
imp 108 9
v n5
+ 1 110
= 103 111
imp 109 112
+ 105 3
= 114 1
imp 115 9
all 116
imp 117 9
= 3 0
imp 118 119
imp 120 9
imp 113 121
imp 122 9
= 31 104
imp 124 9
all 125
imp 126 9
= 5 0
imp 127 128
+ 104 3
= 130 5
imp 131 9
all 132
imp 133 9
+ 25 32
= 135 39
s 110
+ 137 3
= 138 77
imp 139 9
all 140
imp 141 9
+ 82 110
= 13 143
imp 144 9
all 145
imp 146 9
imp 147 9
imp 142 148
imp 149 9
imp 150 9
imp 71 151
imp 152 9
imp 153 9
imp 22 154
imp 155 9
imp 156 9
all 157
imp 158 9
imp 159 9
all 160
imp 161 9
v n14
= 24 163
imp 164 9
all 165
imp 166 9
imp 167 68
all 168
all 169
v n12
s 171
* 172 5
s 173
= 73 174
imp 175 9
all 176
imp 177 9
* 3 174
+ 179 39
= 13 180
imp 181 9
all 182
imp 183 9
imp 184 9
imp 178 185
imp 186 9
imp 187 9
imp 170 188
imp 189 9
imp 190 9
imp 22 191
imp 192 9
imp 193 9
all 194
imp 195 9
imp 196 9
all 197
imp 198 9
v n8
= 24 200
imp 201 9
all 202
imp 203 9
imp 204 68
all 205
all 206
s 32
+ 208 3
s 104
* 210 5
s 211
= 209 212
imp 213 9
all 214
imp 215 9
* 3 212
+ 217 32
= 13 218
imp 219 9
all 220
imp 221 9
imp 222 9
imp 216 223
imp 224 9
imp 225 9
imp 207 226
imp 227 9
imp 228 9
imp 22 229
imp 230 9
imp 231 9
all 232
imp 233 9
imp 234 9
all 235
imp 236 9
* 5 3
* 238 110
= 239 13
imp 240 9
imp 237 241
imp 242 9
imp 243 9
imp 199 244
imp 245 9
imp 246 9
imp 162 247
imp 248 9
imp 249 9
imp 136 250
imp 251 9
imp 252 9
all 253
imp 254 9
imp 255 9
all 256
imp 257 9
imp 258 9
all 259
imp 260 9
imp 261 9
all 262
imp 263 9
imp 134 264
imp 265 9
imp 129 266
imp 267 9
imp 268 9
imp 123 269
imp 270 9
imp 271 9
all 272
imp 273 9
= 32 238
imp 275 9
imp 274 276
imp 277 9
imp 278 9
imp 102 279
imp 280 9
imp 281 9
all 282
imp 283 9
imp 284 9
all 285
imp 286 9
= 24 74
imp 288 9
all 289
imp 290 9
imp 291 68
all 292
all 293
* 137 5
s 295
= 209 296
imp 297 9
all 298
imp 299 9
* 3 296
+ 301 32
= 13 302
imp 303 9
all 304
imp 305 9
imp 306 9
imp 300 307
imp 308 9
imp 309 9
imp 294 310
imp 311 9
imp 312 9
imp 22 313
imp 314 9
imp 315 9
all 316
imp 317 9
imp 318 9
all 319
imp 320 9
= 5 3
imp 321 322
imp 287 323
all 324
all 325
all 326"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
= 7 17
imp 231 89
all 232
imp 233 89
imp 200 234
all 235
all 236
s 127
+ 238 1
v n5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 238 5
+ 246 112
= 247 240
* 238 1
+ 249 17
= 250 240
imp 251 204
imp 248 252
imp 245 253
all 254
all 255
all 256
all 257
all 258
all 259
s 112
= 169 261
imp 262 89
all 263
imp 264 89
* 261 1
+ 266 17
= 267 127
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
= 7 261
imp 275 89
all 276
imp 277 89
+ 266 5
= 279 127
imp 280 89
all 281
imp 282 89
imp 283 89
imp 278 284
imp 285 89
imp 286 104
imp 274 287
all 288
all 289
all 290
all 291
* 168 112
s 293
= 7 294
imp 295 89
all 296
imp 297 89
* 1 294
+ 299 5
= 127 300
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
* 294 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 298 314
imp 315 89
imp 307 316
all 317
all 318
all 319
all 320
* 261 127
s 322
= 169 323
imp 324 89
all 325
imp 326 89
* 1 323
+ 328 17
= 240 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
= 7 323
imp 337 89
all 338
imp 339 89
+ 328 5
= 240 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 340 346
imp 347 89
imp 348 104
imp 336 349
all 350
all 351
all 352
all 353
all 354
s 51
+ 356 1
* 51 5
s 358
= 357 359
imp 360 89
all 361
imp 362 89
* 1 359
+ 364 51
= 17 365
imp 366 89
all 367
imp 368 89
imp 369 89
imp 363 370
imp 371 89
= 169 0
imp 373 89
all 374
imp 375 89
* 168 5
s 377
+ 378 1
s 168
* 380 112
s 381
= 379 382
imp 383 89
all 384
imp 385 89
* 1 382
+ 387 377
= 127 388
imp 389 89
all 390
imp 391 89
imp 392 89
imp 386 393
imp 394 89
imp 307 395
imp 376 396
all 397
all 398
+ 261 1
= 400 359
imp 401 89
all 402
imp 403 89
+ 364 112
= 17 405
imp 406 89
all 407
imp 408 89
imp 409 89
imp 404 410
imp 411 89
imp 412 89
imp 399 413
imp 414 89
imp 415 89
imp 372 416
imp 417 89
imp 418 89
all 419
imp 420 89
imp 421 89
all 422
imp 423 89
= 1 51
imp 424 425
all 426
+ 51 1
= 428 6
imp 429 89
all 430
imp 431 89
all 432
= 279 17
imp 434 89
all 435
imp 436 89
imp 437 89
imp 278 438
imp 439 89
imp 440 89
all 441
imp 442 89
all 443
all 444
imp 316 307
all 446
all 447
all 448
all 449
imp 307 89
all 451
imp 452 89
all 453
all 454
all 455
v n6
s 457
= 169 458
imp 459 89
all 460
imp 461 89
imp 462 396
all 463
all 464
s 238
* 466 5
s 467
= 400 468
imp 469 89
all 470
imp 471 89
* 1 468
+ 473 112
= 17 474
imp 475 89
all 476
imp 477 89
imp 478 89
imp 472 479
imp 480 89
imp 481 89
imp 465 482
imp 483 89
imp 484 89
imp 372 485
imp 486 89
imp 487 89
all 488
imp 489 89
imp 490 89
all 491
imp 492 89
v n7
= 169 494
imp 495 89
all 496
imp 497 89
imp 498 396
all 499
all 500
* 241 5
s 502
= 400 503
imp 504 89
all 505
imp 506 89
* 1 503
+ 508 112
= 17 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 507 514
imp 515 89
imp 516 89
imp 501 517
imp 518 89
imp 519 89
imp 372 520
imp 521 89
imp 522 89
all 523
imp 524 89
imp 525 89
all 526
imp 527 89
* 168 1
= 5 529
imp 530 89
imp 528 531
imp 532 89
imp 533 89
all 534
imp 535 89
imp 493 536
all 537
all 538
= 239 503
imp 540 89
all 541
imp 542 89
+ 508 127
= 17 544
imp 545 89
all 546
imp 547 89
imp 548 89
imp 543 549
imp 550 89
imp 551 89
imp 501 552
imp 553 89
imp 554 89
imp 372 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 560 89
all 561
imp 562 89
imp 528 104
imp 563 564
all 565
all 566
all 567
imp 186 89
imp 569 204
all 570
all 571
imp 372 89
imp 399 573
imp 574 89
imp 575 89
imp 372 576
imp 577 89
imp 578 89
all 579
imp 580 89
imp 581 89
all 582
imp 583 89
= 428 17
imp 585 89
all 586
imp 587 89
= 428 5
imp 589 89
all 590
imp 591 89
= 428 69
imp 593 89
all 594
imp 595 89
imp 592 596
imp 588 597
all 598
all 599
* 112 1
= 601 17
imp 602 89
all 603
imp 604 89
= 601 69
imp 606 89
all 607
imp 608 89
imp 605 609
all 610
all 611
all 612
imp 173 108
all 614
all 615
= 25 69
imp 617 89
all 618
imp 619 89
imp 592 620
all 621
all 622
= 8 112
imp 624 89
all 625
imp 626 89
= 59 17
imp 628 89
all 629
imp 630 89
imp 627 631
imp 592 632
all 633
imp 121 89
imp 634 635
imp 636 89
imp 637 89
imp 592 638
imp 639 89
imp 640 89
all 641
imp 642 89
all 643
all 644
imp 592 197
all 646
* 5 5
* 5 648
s 649
= 58 650
imp 651 89
all 652
imp 653 89
imp 592 654
all 655
* 112 17
* 657 59
* 148 70
= 658 659
all 660
all 661
all 662
all 663
= 428 127
imp 665 89
all 666
imp 667 89
= 8 127
imp 669 89
all 670
imp 671 89
= 59 240
imp 673 89
all 674
imp 675 89
imp 672 676
imp 592 677
all 678
= 25 112
imp 680 89
all 681
imp 682 89
* 168 240
s 684
* 685 5
* 261 240
s 687
* 688 1
s 689
= 686 690
imp 691 89
all 692
imp 693 89
imp 694 89
all 695
imp 696 89
imp 234 697
imp 683 698
imp 679 699
imp 668 700
all 701
all 702
all 703
all 704
s 70
* 5 706
+ 707 1
* 17 708
s 709
s 69
* 711 706
= 710 712
all 713
all 714
all 715
= 59 112
imp 717 89
all 718
imp 719 89
imp 204 720
imp 592 721
all 722
= 7 112
imp 724 89
all 725
imp 726 89
* 6 127
s 728
* 729 1
* 323 17
s 731
= 730 732
imp 733 89
all 734
imp 735 89
imp 727 736
all 737
imp 738 89
all 739
imp 740 89
imp 723 741
imp 588 742
all 743
all 744
s 266
+ 657 5
* 746 747
+ 17 748
* 1 747
+ 750 17
* 751 261
+ 752 5
= 749 753
all 754
all 755
all 756
all 757
* 323 1
= 759 5
imp 760 89
all 761
imp 762 89
+ 240 5
= 764 329
imp 765 89
all 766
imp 767 89
imp 768 89
imp 327 769
imp 770 89
imp 763 771
imp 336 772
all 773
all 774
all 775
all 776
all 777
= 428 112
imp 779 89
all 780
imp 781 89
= 59 127
imp 783 89
all 784
imp 785 89
imp 627 786
imp 592 787
all 788
= 5 329
imp 790 89
all 791
imp 792 89
imp 793 89
imp 327 794
imp 795 89
= 169 240
imp 797 89
all 798
imp 799 89
* 168 457
s 801
= 7 802
imp 803 89
all 804
imp 805 89
* 1 802
+ 807 5
= 494 808
imp 809 89
all 810
imp 811 89
imp 812 89
imp 806 813
imp 814 89
= 112 808
imp 816 89
all 817
imp 818 89
imp 819 89
imp 806 820
imp 821 89
imp 815 822
imp 800 823
all 824
all 825
imp 826 89
imp 796 827
imp 828 89
imp 829 89
all 830
imp 831 89
imp 627 832
imp 789 833
imp 782 834
all 835
all 836
all 837
all 838
imp 307 672
all 840
all 841
all 842
all 843
= 128 5
imp 845 89
all 846
imp 847 89
* 168 127
s 849
= 7 850
imp 851 89
all 852
imp 853 89
* 1 850
+ 855 5
= 112 856
imp 857 89
all 858
imp 859 89
imp 860 89
imp 854 861
imp 862 89
imp 815 863
imp 800 864
all 865
all 866
imp 867 89
all 868
imp 869 89
imp 848 870
imp 634 871
imp 592 872
all 873
all 874
all 875
all 876
s 246
= 400 878
imp 879 89
all 880
imp 881 89
* 1 878
+ 883 112
= 17 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 882 889
imp 890 89
= 169 457
imp 892 89
all 893
imp 894 89
* 168 494
s 896
= 7 897
imp 898 89
all 899
imp 900 89
v n8
* 1 897
+ 903 5
= 902 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 901 909
imp 910 89
imp 911 307
imp 895 912
all 913
all 914
imp 915 89
imp 891 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 921 89
all 922
imp 923 89
all 924
all 925
all 926
all 927
* 168 902
s 929
= 7 930
imp 931 89
all 932
imp 933 89
v n9
* 1 930
+ 936 5
= 935 937
imp 938 89
all 939
imp 940 89
imp 941 89
imp 934 942
imp 943 89
imp 944 815
imp 800 945
all 946
all 947
= 169 112
imp 949 89
all 950
imp 951 89
= 240 856
imp 953 89
all 954
imp 955 89
imp 956 89
imp 854 957
imp 958 89
imp 959 815
imp 952 960
imp 948 961
all 962
all 963
all 964
all 965
all 966
all 967
all 968
imp 895 396
all 970
all 971
imp 891 89
imp 972 973
imp 974 89
imp 975 89
imp 372 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 981 89
all 982
imp 983 89
* 238 112
s 985
+ 986 1
= 987 468
imp 988 89
all 989
imp 990 89
+ 473 985
= 17 992
imp 993 89
all 994
imp 995 89
imp 996 89
imp 991 997
imp 998 89
imp 999 89
imp 465 1000
imp 1001 89
imp 1002 89
imp 372 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 984 1011
all 1012
all 1013
imp 984 89
all 1015
imp 1016 89
all 1017
imp 984 592
all 1019
all 1020
s 494
+ 1022 1
= 1023 457
imp 1024 89
all 1025
imp 1026 89
= 127 0
imp 1027 1028
+ 457 1
= 1030 494
imp 1031 89
all 1032
imp 1033 89
+ 935 112
v n10
= 1035 1036
v n15
= 169 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 396
all 1043
all 1044
+ 241 1
v n13
s 1047
* 1048 5
s 1049
= 1046 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 240
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1045 1064
imp 1065 89
imp 1066 89
imp 372 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
v n14
= 169 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 396
all 1081
all 1082
v n12
s 1084
* 1085 5
s 1086
= 239 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 127
= 17 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
imp 1100 89
imp 1083 1101
imp 1102 89
imp 1103 89
imp 372 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 169 902
imp 1113 89
all 1114
imp 1115 89
imp 1116 396
all 1117
all 1118
* 458 5
s 1120
= 400 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 112
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
imp 1134 89
imp 1119 1135
imp 1136 89
imp 1137 89
imp 372 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
* 59 902
= 1147 17
imp 1148 89
imp 1146 1149
imp 1150 89
imp 1151 89
imp 1112 1152
imp 1153 89
imp 1154 89
imp 1075 1155
imp 1156 89
imp 1157 89
imp 1037 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1034 1172
imp 1173 89
imp 1029 1174
imp 1175 89
+ 240 112
= 1177 457
v n11
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 396
all 1184
all 1185
s 935
* 1187 5
s 1188
= 1046 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 240
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
imp 1202 89
imp 1186 1203
imp 1204 89
imp 1205 89
imp 372 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
= 169 1036
imp 1215 89
all 1216
imp 1217 89
imp 1218 396
all 1219
all 1220
s 902
* 1222 5
s 1223
= 239 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 127
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1221 1238
imp 1239 89
imp 1240 89
imp 372 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
* 59 127
= 1250 17
imp 1146 1251
imp 1249 1252
imp 1214 1253
imp 1178 1254
imp 1176 1255
all 1256
all 1257
all 1258
all 1259
all 1260
all 1261
all 1262
= 400 17
imp 1264 89
all 1265
imp 1266 89
imp 1267 191
imp 1251 89
imp 1146 1269
imp 1270 89
imp 1271 89
imp 1249 1272
imp 1273 89
imp 1274 89
imp 1214 1275
imp 1276 89
imp 1277 89
imp 1178 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 683 1292
imp 1293 89
imp 1268 1294
imp 1295 89
imp 1296 191
imp 1267 1297
all 1298
all 1299
all 1300
= 239 112
imp 1302 89
all 1303
imp 1304 89
= 5 0
imp 1305 1306
= 113 127
imp 1308 89
all 1309
imp 1310 89
+ 457 112
= 1312 494
= 169 1084
imp 1314 89
all 1315
imp 1316 89
imp 1317 396
all 1318
all 1319
s 1036
* 1321 5
s 1322
= 1046 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 240
= 17 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
imp 1336 89
imp 1320 1337
imp 1338 89
imp 1339 89
imp 372 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 239 1189
imp 1349 89
all 1350
imp 1351 89
+ 1194 127
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1186 1361
imp 1362 89
imp 1363 89
imp 372 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
* 59 240
= 1373 17
imp 1374 89
imp 1146 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 1348 1381
imp 1382 89
imp 1383 89
imp 1313 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1311 1398
imp 1399 89
imp 1307 1400
imp 1401 89
imp 1305 191
imp 1372 1272
imp 1404 89
imp 1405 89
imp 1348 1406
imp 1407 89
imp 1408 89
imp 1313 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1311 1423
imp 1424 89
imp 1403 1425
imp 1426 89
imp 1427 104
imp 1402 1428
all 1429
all 1430
all 1431
all 1432
imp 1027 191
imp 1112 1272
imp 1435 89
imp 1436 89
imp 1075 1437
imp 1438 89
imp 1439 89
imp 1037 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 1034 1454
imp 1455 89
imp 1434 1456
imp 1457 89
= 127 59
imp 1459 89
imp 1458 1460
imp 1461 89
imp 1462 89
imp 1249 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
= 239 1121
imp 1472 89
all 1473
imp 1474 89
+ 1126 127
= 17 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1475 1481
imp 1482 89
imp 1483 89
imp 1119 1484
imp 1485 89
imp 1486 89
imp 372 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
= 1046 127
imp 1496 89
all 1497
imp 1498 89
imp 1499 191
= 128 240
imp 1501 89
all 1502
imp 1503 89
+ 494 112
= 1505 902
= 169 1047
imp 1507 89
all 1508
imp 1509 89
imp 1510 396
all 1511
all 1512
s 1179
* 1514 5
s 1515
= 1046 1516
imp 1517 89
all 1518
imp 1519 89
* 1 1516
+ 1521 240
= 17 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
imp 1520 1527
imp 1528 89
imp 1529 89
imp 1513 1530
imp 1531 89
imp 1532 89
imp 372 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
= 239 1323
imp 1542 89
all 1543
imp 1544 89
+ 1328 127
= 17 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1545 1551
imp 1552 89
imp 1553 89
imp 1320 1554
imp 1555 89
imp 1556 89
imp 372 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 1272
imp 1566 89
imp 1567 89
imp 1541 1568
imp 1569 89
imp 1570 89
imp 1506 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1504 1585
imp 1586 89
imp 1500 1587
imp 1588 89
= 17 59
imp 1589 1590
imp 1495 1591
imp 1471 1592
all 1593
all 1594
all 1595
all 1596
all 1597
imp 1251 1176
imp 1146 1599
imp 1249 1600
imp 1214 1601
imp 1178 1602
all 1603
all 1604
all 1605
all 1606
all 1607
all 1608
all 1609
= 51 0
imp 180 1611
+ 127 112
= 1613 127
= 169 935
imp 1615 89
all 1616
imp 1617 89
imp 1618 396
all 1619
all 1620
* 1022 5
s 1622
= 1046 1623
imp 1624 89
all 1625
imp 1626 89
* 1 1623
+ 1628 240
= 17 1629
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
imp 1627 1634
imp 1635 89
imp 1636 89
imp 1621 1637
imp 1638 89
imp 1639 89
imp 372 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
= 239 1623
imp 1649 89
all 1650
imp 1651 89
+ 1628 127
= 17 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1652 1658
imp 1659 89
imp 1660 89
imp 1621 1661
imp 1662 89
imp 1663 89
imp 372 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
* 59 51
= 1673 17
imp 1674 89
imp 1146 1675
imp 1676 89
imp 1677 89
imp 1672 1678
imp 1679 89
imp 1680 89
imp 1648 1681
imp 1682 89
imp 1683 89
imp 1614 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 92 1698
imp 1699 89
imp 1612 1700
imp 1701 89
all 1702
= 1046 240
imp 1704 89
all 1705
imp 1706 89
imp 1707 191
+ 240 1
= 1709 240
imp 1710 89
all 1711
imp 1712 89
+ 902 112
= 1714 902
= 239 1516
imp 1716 89
all 1717
imp 1718 89
+ 1521 127
= 17 1720
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
imp 1719 1725
imp 1726 89
imp 1727 89
imp 1513 1728
imp 1729 89
imp 1730 89
imp 372 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 1739 1272
imp 1740 89
imp 1741 89
imp 1541 1742
imp 1743 89
imp 1744 89
imp 1715 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1713 1759
imp 1760 89
imp 1708 1761
imp 1762 89
= 112 59
imp 1764 89
imp 1763 1765
imp 1766 89
imp 1767 89
imp 1672 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 564
all 1777
all 1778
all 1779
imp 683 201
imp 117 191
imp 1782 89
imp 1781 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
all 1788
all 1789
= 0 0
imp 186 1791
= 1613 240
= 1046 1224
imp 1794 89
all 1795
imp 1796 89
+ 1229 240
= 17 1798
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
imp 1797 1803
imp 1804 89
imp 1805 89
imp 1221 1806
imp 1807 89
imp 1808 89
imp 372 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
* 59 0
= 1818 17
imp 1819 89
imp 1146 1820
imp 1821 89
imp 1822 89
imp 1672 1823
imp 1824 89
imp 1825 89
imp 1817 1826
imp 1827 89
imp 1828 89
imp 1793 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 204 1843
imp 1844 89
imp 1792 1845
imp 1846 89
imp 186 1847
all 1848
all 1849
= 7 0
imp 1851 89
all 1852
imp 1853 89
imp 1854 1611
+ 0 112
= 1856 127
= 239 359
imp 1858 89
all 1859
imp 1860 89
+ 364 127
= 17 1862
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
imp 1861 1867
imp 1868 89
imp 1869 89
imp 399 1870
imp 1871 89
imp 1872 89
imp 372 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
imp 1881 1678
imp 1882 89
imp 1883 89
imp 1648 1884
imp 1885 89
imp 1886 89
imp 1857 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 97 1901
imp 1902 89
imp 1855 1903
imp 1904 89
all 1905
+ 261 17
= 1907 127
imp 1499 1306
imp 1565 1378
imp 1910 89
imp 1911 89
imp 1541 1912
imp 1913 89
imp 1914 89
imp 1506 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1504 1929
imp 1930 89
imp 1909 1931
imp 1932 89
= 1046 238
imp 1934 89
all 1935
imp 1936 89
imp 1937 191
= 239 240
imp 1939 89
all 1940
imp 1941 89
+ 1022 112
= 1943 902
= 169 1085
imp 1945 89
all 1946
imp 1947 89
imp 1948 396
all 1949
all 1950
s 1321
* 1952 5
s 1953
= 239 1954
imp 1955 89
all 1956
imp 1957 89
* 1 1954
+ 1959 127
= 17 1960
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
imp 1958 1965
imp 1966 89
imp 1967 89
imp 1951 1968
imp 1969 89
imp 1970 89
imp 372 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1979 1272
imp 1980 89
imp 1981 89
imp 1541 1982
imp 1983 89
imp 1984 89
imp 1944 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1942 1999
imp 2000 89
imp 1938 2001
imp 2002 89
s 241
+ 2004 1
= 2005 238
imp 2006 89
all 2007
imp 2008 89
imp 2009 216
= 1943 1222
= 169 1048
imp 2012 89
all 2013
imp 2014 89
imp 2015 396
all 2016
all 2017
s 1514
* 2019 5
s 2020
= 1046 2021
imp 2022 89
all 2023
imp 2024 89
* 1 2021
+ 2026 240
= 17 2027
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
imp 2025 2032
imp 2033 89
imp 2034 89
imp 2018 2035
imp 2036 89
imp 2037 89
imp 372 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
+ 240 127
* 59 2047
= 2048 17
imp 2049 89
imp 1146 2050
imp 2051 89
imp 2052 89
imp 1979 2053
imp 2054 89
imp 2055 89
imp 2046 2056
imp 2057 89
imp 2058 89
imp 2011 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 245 2073
imp 2074 89
imp 2010 2075
imp 2076 89
imp 2003 2077
imp 1933 2078
imp 1908 2079
all 2080
all 2081
all 2082
all 2083
all 2084
= 239 261
imp 2086 89
all 2087
imp 2088 89
imp 2089 191
= 400 127
imp 2091 89
all 2092
imp 2093 89
+ 458 112
= 2095 494
= 169 1514
imp 2097 89
all 2098
imp 2099 89
imp 2100 396
all 2101
all 2102
s 1187
* 2104 5
s 2105
= 239 2106
imp 2107 89
all 2108
imp 2109 89
* 1 2106
+ 2111 127
= 17 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 2110 2117
imp 2118 89
imp 2119 89
imp 2103 2120
imp 2121 89
imp 2122 89
imp 372 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 1272
imp 2132 89
imp 2133 89
imp 1348 2134
imp 2135 89
imp 2136 89
imp 2096 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2094 2151
imp 2152 89
imp 2090 2153
imp 2154 89
+ 466 1
= 2156 261
imp 2157 89
all 2158
imp 2159 89
imp 2160 216
= 400 238
imp 2162 89
all 2163
imp 2164 89
= 2095 1022
= 1046 1954
imp 2167 89
all 2168
imp 2169 89
+ 1959 240
= 17 2171
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
imp 2170 2176
imp 2177 89
imp 2178 89
imp 1951 2179
imp 2180 89
imp 2181 89
imp 372 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2131 2053
imp 2191 89
imp 2192 89
imp 2190 2193
imp 2194 89
imp 2195 89
imp 2166 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2165 2210
imp 2211 89
imp 2161 2212
imp 2213 89
imp 2155 2214
imp 1402 2215
all 2216
all 2217
all 2218
all 2219
imp 1296 89
all 2221
imp 2222 89
all 2223
all 2224
= 428 1613
imp 2226 89
all 2227
imp 2228 89
+ 112 17
= 428 2230
imp 2229 2231
+ 1613 1
= 2233 51
imp 2234 89
all 2235
imp 2236 89
imp 2237 191
imp 2238 89
imp 2232 2239
imp 2240 89
imp 727 1306
= 1312 127
imp 1648 1381
imp 2244 89
imp 2245 89
imp 2243 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 121 2260
imp 2261 89
imp 2242 2262
imp 2263 89
imp 2264 89
imp 2241 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
all 2273
all 2274
= 18 112
imp 1311 2276
imp 132 1306
imp 2278 89
imp 2277 2279
imp 2280 89
imp 1311 680
imp 132 191
imp 2283 89
imp 2282 2284
imp 2285 89
imp 2286 104
imp 2281 2287
all 2288
all 2289
all 2290
all 2291
= 428 2047
imp 2293 89
all 2294
imp 2295 89
imp 2296 2226
+ 2047 1
= 2298 51
imp 2299 89
all 2300
imp 2301 89
imp 2302 191
imp 2303 89
imp 2297 2304
imp 2305 89
= 7 127
imp 2307 89
all 2308
imp 2309 89
= 17 0
imp 2310 2311
= 1505 127
* 59 457
= 2314 17
imp 2315 89
imp 1146 2316
imp 2317 89
imp 2318 89
imp 1565 2319
imp 2320 89
imp 2321 89
imp 1648 2322
imp 2323 89
imp 2324 89
imp 2313 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
imp 848 2339
imp 2340 89
imp 2312 2341
imp 2342 89
imp 2343 89
imp 2306 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2241 2264
imp 2349 2350
all 2351
all 2352
all 2353
all 2354
imp 2310 1306
imp 1648 1912
imp 2357 89
imp 2358 89
imp 2313 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 848 2373
imp 2374 89
imp 2356 2375
imp 2376 89
imp 2377 89
imp 2306 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 104
imp 2349 2384
all 2385
all 2386
all 2387
all 2388
+ 902 494
= 428 2390
imp 2391 89
all 2392
imp 2393 89
+ 494 457
= 428 2395
imp 2394 2396
+ 2390 1
= 2398 51
imp 2399 89
all 2400
imp 2401 89
imp 2402 191
imp 2403 89
imp 2397 2404
imp 2405 89
= 7 494
imp 2407 89
all 2408
imp 2409 89
imp 2410 1306
+ 494 1
= 2412 5
imp 2413 89
all 2414
imp 2415 89
+ 1036 112
= 2417 127
= 239 1050
imp 2419 89
all 2420
imp 2421 89
+ 1055 127
= 17 2423
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 2422 2428
imp 2429 89
imp 2430 89
imp 1045 2431
imp 2432 89
imp 2433 89
imp 372 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2442 1378
imp 2443 89
imp 2444 89
imp 1648 2445
imp 2446 89
imp 2447 89
imp 2418 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2416 2462
imp 2463 89
imp 2411 2464
imp 2465 89
imp 2466 89
imp 2406 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 1460
imp 2473 89
imp 2474 89
imp 1249 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
+ 457 240
= 428 2484
imp 2485 89
all 2486
imp 2487 89
imp 2488 2293
+ 2484 1
= 2490 51
imp 2491 89
all 2492
imp 2493 89
imp 2494 191
imp 2495 89
imp 2489 2496
imp 2497 89
= 7 240
imp 2499 89
all 2500
imp 2501 89
imp 2502 1306
= 1709 5
imp 2504 89
all 2505
imp 2506 89
= 1714 127
imp 1739 1378
imp 2509 89
imp 2510 89
imp 1648 2511
imp 2512 89
imp 2513 89
imp 2508 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2507 2528
imp 2529 89
imp 2503 2530
imp 2531 89
imp 2532 89
imp 2498 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2538 1590
imp 1495 2539
imp 2483 2540
all 2541
all 2542
all 2543
all 2544
all 2545
imp 2396 89
all 2547
imp 2548 89
imp 2549 2485
+ 2395 1
= 2551 51
imp 2552 89
all 2553
imp 2554 89
imp 2555 191
imp 2556 89
imp 2550 2557
imp 2558 89
= 7 457
imp 2560 89
all 2561
imp 2562 89
imp 2563 1306
= 1030 5
imp 2565 89
all 2566
imp 2567 89
= 1035 127
imp 1112 1378
imp 2570 89
imp 2571 89
imp 1648 2572
imp 2573 89
imp 2574 89
imp 2569 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2568 2589
imp 2590 89
imp 2564 2591
imp 2592 89
imp 2593 89
imp 2559 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 1765
imp 2600 89
imp 2601 89
imp 1672 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
= 400 240
imp 2611 89
all 2612
imp 2613 89
imp 2614 191
= 1709 112
imp 2616 89
all 2617
imp 2618 89
= 1714 457
imp 1214 1742
imp 2621 89
imp 2622 89
imp 2620 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2619 2637
imp 2638 89
imp 2615 2639
imp 2640 89
imp 2641 1765
imp 2642 89
imp 2643 89
imp 1672 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2241 2652
imp 2610 2653
all 2654
all 2655
all 2656
all 2657
imp 201 1785
all 2659
all 2660
all 2661
+ 458 1
= 2663 457
imp 2664 89
all 2665
imp 2666 89
imp 2667 191
= 1030 457
imp 2669 89
all 2670
imp 2671 89
= 1035 935
= 1046 1087
imp 2674 89
all 2675
imp 2676 89
+ 1092 240
= 17 2678
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
imp 2677 2683
imp 2684 89
imp 2685 89
imp 1083 2686
imp 2687 89
imp 2688 89
imp 372 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2697 1437
imp 2698 89
imp 2699 89
imp 2673 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2672 2714
imp 2715 89
imp 2668 2716
imp 2717 89
imp 2718 1460
imp 2719 89
imp 2720 89
imp 1249 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
= 17 1
imp 1146 2730
imp 2729 2731
= 1023 494
imp 2733 89
all 2734
imp 2735 89
imp 2736 191
= 2412 494
imp 2738 89
all 2739
imp 2740 89
= 2417 1036
imp 2442 1272
imp 2743 89
imp 2744 89
imp 1075 2745
imp 2746 89
imp 2747 89
imp 2742 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2741 2762
imp 2763 89
imp 2737 2764
imp 2765 89
imp 2766 1765
imp 2767 89
imp 2768 89
imp 1372 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
= 400 1623
imp 2778 89
all 2779
imp 2780 89
+ 1628 112
= 17 2782
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
imp 2781 2787
imp 2788 89
imp 2789 89
imp 1621 2790
imp 2791 89
imp 2792 89
imp 372 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
imp 2801 104
imp 2777 2802
all 2803
hyp
spec 1779 17 2805
spec 2804 5 2806
spec 2732 1 2807
+ 51 112
= 428 2809
imp 2810 89
all 2811
imp 2812 89
+ 51 17
= 2814 2814
imp 2813 2815
+ 2809 1
= 2817 51
imp 2818 89
all 2819
imp 2820 89
imp 2821 2311
imp 2822 89
imp 2816 2823
imp 2824 89
+ 51 457
= 428 2826
imp 2827 89
all 2828
imp 2829 89
+ 51 240
= 428 2831
imp 2830 2832
+ 2826 1
= 2834 51
imp 2835 89
all 2836
imp 2837 89
imp 2838 191
imp 2839 89
imp 2833 2840
imp 2841 89
imp 2842 2594
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 1765
imp 2848 89
imp 2849 89
imp 1672 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
+ 51 494
= 428 2859
imp 2860 89
all 2861
imp 2862 89
imp 2863 2827
+ 2859 1
= 2865 51
imp 2866 89
all 2867
imp 2868 89
imp 2869 191
imp 2870 89
imp 2864 2871
imp 2872 89
imp 2873 2467
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2878 1460
imp 2879 89
imp 2880 89
imp 1249 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
+ 51 127
= 428 2890
imp 2891 89
all 2892
imp 2893 89
imp 2894 2810
+ 2890 1
= 2896 51
imp 2897 89
all 2898
imp 2899 89
imp 2900 191
imp 2901 89
imp 2895 2902
imp 2903 89
= 400 457
imp 2905 89
all 2906
imp 2907 89
imp 2908 191
= 1030 112
imp 2910 89
all 2911
imp 2912 89
= 1035 457
imp 1214 1437
imp 2915 89
imp 2916 89
imp 2914 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2913 2931
imp 2932 89
imp 2909 2933
imp 2934 89
imp 2935 1460
imp 2936 89
imp 2937 89
imp 1249 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2904 2946
imp 2889 2947
+ 51 902
= 428 2949
imp 2950 89
all 2951
imp 2952 89
imp 2953 2860
+ 2949 1
= 2955 51
imp 2956 89
all 2957
imp 2958 89
imp 2959 191
imp 2960 89
imp 2954 2961
imp 2962 89
= 7 902
imp 2964 89
all 2965
imp 2966 89
imp 2967 1306
+ 902 1
= 2969 5
imp 2970 89
all 2971
imp 2972 89
+ 1179 112
= 2974 127
v n16
= 169 2976
imp 2977 89
all 2978
imp 2979 89
imp 2980 396
all 2981
all 2982
s 1076
* 2984 5
s 2985
= 239 2986
imp 2987 89
all 2988
imp 2989 89
* 1 2986
+ 2991 127
= 17 2992
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
imp 2990 2997
imp 2998 89
imp 2999 89
imp 2983 3000
imp 3001 89
imp 3002 89
imp 372 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 3011 1378
imp 3012 89
imp 3013 89
imp 1648 3014
imp 3015 89
imp 3016 89
imp 2975 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 2973 3031
imp 3032 89
imp 2968 3033
imp 3034 89
imp 3035 89
imp 2963 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 3041 1765
imp 3042 89
imp 3043 89
imp 1372 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 2832 89
all 3053
imp 3054 89
imp 3055 2891
+ 2831 1
= 3057 51
imp 3058 89
all 3059
imp 3060 89
imp 3061 191
imp 3062 89
imp 3056 3063
imp 3064 89
= 400 494
imp 3066 89
all 3067
imp 3068 89
imp 3069 191
= 2412 112
imp 3071 89
all 3072
imp 3073 89
= 2417 457
imp 1214 2745
imp 3076 89
imp 3077 89
imp 3075 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3074 3092
imp 3093 89
imp 3070 3094
imp 3095 89
imp 3096 1765
imp 3097 89
imp 3098 89
imp 1372 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 3065 3107
imp 3052 3108
all 3109
= 428 2814
imp 2813 3111
imp 2821 191
imp 3113 89
imp 3112 3114
imp 3115 89
imp 3116 2652
imp 2858 3117
all 3118
all 3119
spec 2657 51 2805
spec 3120 17 3121
spec 3110 5 3122
spec 2948 17 3123
mp 2858 3124 2805
imp 2810 2904
= 8 2890
= 25 2831
imp 3128 89
all 3129
imp 3130 89
imp 3131 3127
= 3057 17
imp 3133 89
all 3134
imp 3135 89
imp 3136 191
imp 3137 89
imp 3132 3138
imp 3139 89
imp 3127 3140
all 3141
spec 2661 2814 2805
spec 3142 51 3143
spec 3126 17 3144
refl 2814
law 3146
mp 2815 3145 3147
mp 2825 3125 3148
mp 1776 2808 3149
mp 528 3150 2805
intro 3151
intro 3152
gen 3153
gen 3154
gen 3155
intro 3156
imp 2286 89
all 3158
= 25 240
imp 3160 89
all 3161
imp 3162 89
imp 3163 669
= 1709 17
imp 3165 89
all 3166
imp 3167 89
imp 3168 191
imp 3169 89
imp 3164 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
spec 1789 17 2805
spec 3175 5 3176
imp 1504 1308
= 1709 127
imp 3179 89
all 3180
imp 3181 89
imp 3182 191
imp 3183 89
imp 3178 3184
imp 3185 89
= 25 18
= 13 42
= 5 17
imp 3188 3189
spec 46 1 2805
spec 45 5 3191
spec 3190 17 3192
= 135 1
= 1 2230
refl 18
law 3196
subst 3195 18 112 2805 3197
mp 2282 2805 2805
intro 3199
intro 3200
mp 2285 2805 3201
intro 3202
dne 3203
spec 1309 5 2805
mp 2276 3205 2805
intro 3206
mp 1311 3204 3207
subst 3194 112 18 3198 3208
mp 3187 3193 3209
subst 3186 1 5 3210 2805
mp 2281 2805 3211
intro 3212
gen 3213
mp 3159 3177 3214
intro 3215
dne 3216
intro 3217
gen 3218
gen 3219
gen 3220
mp 2662 3157 3221
intro 3222
imp 1146 89
all 3224
spec 1017 17 2805
= 239 457
imp 3227 89
all 3228
imp 3229 89
imp 3230 191
= 1030 127
imp 3232 89
all 3233
imp 3234 89
= 1035 494
imp 1348 1437
imp 3237 89
imp 3238 89
imp 3236 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3235 3253
imp 3254 89
imp 3231 3255
imp 3256 89
imp 3257 1460
imp 3258 89
imp 3259 89
imp 1249 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 2599 89
all 3269
= 428 1714
imp 3271 89
all 3272
imp 3273 89
+ 494 17
= 428 3275
imp 3274 3276
+ 1714 1
= 3278 51
imp 3279 89
all 3280
imp 3281 89
imp 3282 191
imp 3283 89
imp 3277 3284
imp 3285 89
imp 3286 2265
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
spec 2274 127 2805
spec 3294 112 3295
= 1046 494
imp 3297 89
all 3298
imp 3299 89
imp 3300 191
= 2412 240
imp 3302 89
all 3303
imp 3304 89
= 2417 902
imp 1541 2745
imp 3307 89
imp 3308 89
imp 3306 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
imp 3305 3323
imp 3324 89
imp 3301 3325
imp 3326 89
= 240 59
imp 3328 89
imp 3327 3329
imp 3330 89
imp 3331 89
imp 1372 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
= 127 70
imp 3341 89
imp 3257 3342
imp 3343 89
imp 3344 89
imp 1817 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
spec 3338 5 2805
spec 3348 1 2805
mp 1672 2805 2805
= 2814 2047
imp 2488 3354
imp 2494 2311
imp 3356 89
imp 3355 3357
imp 3358 89
imp 2410 2311
imp 2442 2319
imp 3361 89
imp 3362 89
imp 1648 3363
imp 3364 89
imp 3365 89
imp 2418 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 2416 3380
imp 3381 89
imp 3360 3382
imp 3383 89
imp 3384 89
imp 2406 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 2559 2593
imp 3390 3391
+ 935 902
= 428 3393
imp 3394 89
all 3395
imp 3396 89
imp 3397 2391
+ 3393 1
= 3399 51
imp 3400 89
all 3401
imp 3402 89
imp 3403 191
imp 3404 89
imp 3398 3405
imp 3406 89
imp 2967 2311
imp 3011 2319
imp 3409 89
imp 3410 89
imp 1648 3411
imp 3412 89
imp 3413 89
imp 2975 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 2973 3428
imp 3429 89
imp 3408 3430
imp 3431 89
imp 3432 89
imp 3407 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 2406 2466
imp 3438 3439
all 3440
+ 1036 127
= 428 3442
imp 3443 89
all 3444
imp 3445 89
= 428 1035
imp 3446 3447
+ 3442 1
= 3449 51
imp 3450 89
all 3451
imp 3452 89
imp 3453 191
imp 3454 89
imp 3448 3455
imp 3456 89
imp 3457 2344
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3447 89
all 3463
imp 3464 89
+ 902 17
= 428 3466
imp 3465 3467
+ 1035 1
= 3469 51
imp 3470 89
all 3471
imp 3472 89
imp 3473 191
imp 3474 89
imp 3468 3475
imp 3476 89
imp 3477 2264
imp 3462 3478
all 3479
all 3480
spec 2354 240 2805
spec 3481 127 3482
spec 3441 1 3483
spec 3392 17 3484
mp 2599 3485 2805
mp 3359 3486 2805
mp 2641 2805 3487
imp 3407 3036
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 3329
imp 3494 89
imp 3495 89
imp 1372 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
+ 1036 935
= 428 3505
imp 3506 89
all 3507
imp 3508 89
imp 3509 3394
+ 3505 1
= 3511 51
imp 3512 89
all 3513
imp 3514 89
imp 3515 191
imp 3516 89
imp 3510 3517
imp 3518 89
= 7 935
imp 3520 89
all 3521
imp 3522 89
imp 3523 1306
+ 935 1
= 3525 5
imp 3526 89
all 3527
imp 3528 89
+ 1084 112
= 3530 127
v n17
= 169 3532
imp 3533 89
all 3534
imp 3535 89
imp 3536 396
all 3537
all 3538
s 1038
* 3540 5
s 3541
= 239 3542
imp 3543 89
all 3544
imp 3545 89
* 1 3542
+ 3547 127
= 17 3548
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 3546 3553
imp 3554 89
imp 3555 89
imp 3539 3556
imp 3557 89
imp 3558 89
imp 372 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3567 1378
imp 3568 89
imp 3569 89
imp 1648 3570
imp 3571 89
imp 3572 89
imp 3531 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3529 3587
imp 3588 89
imp 3524 3589
imp 3590 89
imp 3591 89
imp 3519 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
= 457 59
imp 3598 89
imp 3597 3599
imp 3600 89
imp 3601 89
imp 1565 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 2472 3341
imp 1817 3611
imp 3610 3612
+ 1179 1036
= 428 3614
imp 3615 89
all 3616
imp 3617 89
imp 3618 3506
+ 3614 1
= 3620 51
imp 3621 89
all 3622
imp 3623 89
imp 3624 191
imp 3625 89
imp 3619 3626
imp 3627 89
= 7 1036
imp 3629 89
all 3630
imp 3631 89
imp 3632 1306
+ 1036 1
= 3634 5
imp 3635 89
all 3636
imp 3637 89
+ 1047 112
= 3639 127
v n18
= 169 3641
imp 3642 89
all 3643
imp 3644 89
imp 3645 396
all 3646
all 3647
s 2976
* 3649 5
s 3650
= 239 3651
imp 3652 89
all 3653
imp 3654 89
* 1 3651
+ 3656 127
= 17 3657
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
imp 3655 3662
imp 3663 89
imp 3664 89
imp 3648 3665
imp 3666 89
imp 3667 89
imp 372 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 1378
imp 3677 89
imp 3678 89
imp 1648 3679
imp 3680 89
imp 3681 89
imp 3640 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3638 3696
imp 3697 89
imp 3633 3698
imp 3699 89
imp 3700 89
imp 3628 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
= 494 59
imp 3707 89
imp 3706 3708
imp 3709 89
imp 3710 89
imp 1739 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3493 3328
imp 1372 3720
imp 3719 3721
all 3722
+ 1084 1179
= 428 3724
imp 3725 89
all 3726
imp 3727 89
imp 3728 3615
+ 3724 1
= 3730 51
imp 3731 89
all 3732
imp 3733 89
imp 3734 191
imp 3735 89
imp 3729 3736
imp 3737 89
= 7 1179
imp 3739 89
all 3740
imp 3741 89
imp 3742 1306
+ 1179 1
= 3744 5
imp 3745 89
all 3746
imp 3747 89
+ 1076 112
= 3749 127
v n19
= 169 3751
imp 3752 89
all 3753
imp 3754 89
imp 3755 396
all 3756
all 3757
s 3532
* 3759 5
s 3760
= 239 3761
imp 3762 89
all 3763
imp 3764 89
* 1 3761
+ 3766 127
= 17 3767
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
imp 3765 3772
imp 3773 89
imp 3774 89
imp 3758 3775
imp 3776 89
imp 3777 89
imp 372 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3786 1378
imp 3787 89
imp 3788 89
imp 1648 3789
imp 3790 89
imp 3791 89
imp 3750 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3748 3806
imp 3807 89
imp 3743 3808
imp 3809 89
imp 3810 89
imp 3738 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3816 1460
imp 3817 89
imp 3818 89
imp 1112 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3597 1590
imp 1565 3828
imp 3827 3829
all 3830
all 3831
+ 1047 494
= 428 3833
imp 3834 89
all 3835
imp 3836 89
+ 1084 457
= 428 3838
imp 3837 3839
+ 3833 1
= 3841 51
imp 3842 89
all 3843
imp 3844 89
imp 3845 191
imp 3846 89
imp 3840 3847
imp 3848 89
imp 3849 2467
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 3854 1460
imp 3855 89
imp 3856 89
imp 1249 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
+ 1179 240
= 428 3866
imp 3867 89
all 3868
imp 3869 89
imp 3870 3443
+ 3866 1
= 3872 51
imp 3873 89
all 3874
imp 3875 89
imp 3876 191
imp 3877 89
imp 3871 3878
imp 3879 89
imp 3880 2533
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3885 1590
imp 1495 3886
imp 3865 3887
all 3888
all 3889
all 3890
spec 2545 240 2805
spec 3891 127 3892
spec 3832 112 3893
spec 3723 5 3894
spec 3613 1 3895
mp 3504 3896 2805
mp 1672 3897 2805
mp 2599 3898 2805
mp 1764 3488 3899
intro 3900
mp 2643 3353 3901
intro 3902
mp 2646 3352 3903
intro 3904
mp 3350 3351 3905
intro 3906
mp 3340 2805 3907
intro 3908
gen 3909
mp 3270 3296 3910
intro 3911
dne 3912
mp 3268 2805 3913
intro 3914
gen 3915
mp 3225 3226 3916
intro 3917
dne 3918
intro 3919
intro 3920
gen 3921
gen 3922
gen 3923
gen 3924
mp 2658 3223 3925
intro 3926
= 112 69
= 127 657
= 240 1
* 127 112
= 64 3931
= 1 17
= 2663 1224
imp 3934 89
all 3935
imp 3936 89
+ 1229 457
= 17 3938
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
imp 3937 3943
imp 3944 89
imp 3945 89
imp 1221 3946
imp 3947 89
imp 3948 89
imp 372 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
= 400 1189
imp 3958 89
all 3959
imp 3960 89
+ 1194 112
= 17 3962
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
imp 3961 3967
imp 3968 89
imp 3969 89
imp 1186 3970
imp 3971 89
imp 3972 89
imp 372 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 3981 2730
imp 1214 3982
= 400 1323
imp 3984 89
all 3985
imp 3986 89
+ 1328 112
= 17 3988
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 3987 3993
imp 3994 89
imp 3995 89
imp 1320 3996
imp 3997 89
imp 3998 89
imp 372 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 104
imp 1565 4008
all 4009
spec 567 240 2805
spec 4010 5 4011
spec 3983 112 4012
mp 1249 4013 2805
mp 3957 4014 2805
refl 5
law 4016
subst 3933 5 112 4015 4017
* 127 1
= 4019 3931
= 1 5
= 112 0
imp 2410 4022
* 59 494
= 4024 17
imp 4025 89
imp 1146 4026
imp 4027 89
imp 4028 89
imp 2442 4029
imp 4030 89
imp 4031 89
imp 1648 4032
imp 4033 89
imp 4034 89
imp 2418 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 2416 4049
imp 4050 89
imp 4023 4051
imp 4052 89
imp 4053 89
imp 2406 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 3493 104
imp 3438 4060
imp 3523 2311
imp 3567 2319
imp 4063 89
imp 4064 89
imp 1648 4065
imp 4066 89
imp 4067 89
imp 3531 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 3529 4082
imp 4083 89
imp 4062 4084
imp 4085 89
imp 4086 89
imp 3519 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 3597 104
imp 4092 4093
all 4094
+ 1179 127
= 428 4096
imp 4097 89
all 4098
imp 4099 89
= 428 2417
imp 4100 4101
+ 4096 1
= 4103 51
imp 4104 89
all 4105
imp 4106 89
imp 4107 191
imp 4108 89
imp 4102 4109
imp 4110 89
imp 4111 2344
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4111 2378
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 104
imp 4116 4122
all 4123
all 4124
spec 2388 457 2805
spec 4125 240 4126
spec 4095 1 4127
spec 4061 17 4128
mp 2472 4129 2805
mp 4059 4130 2805
refl 1
law 4132
subst 4021 1 17 4131 4133
refl 657
law 4135
subst 4020 17 1 4134 4136
subst 3932 112 5 4018 4137
subst 3930 59 657 4138 2805
intro 4139
mp 1459 2805 2805
intro 4141
intro 4142
mp 2473 2805 4143
intro 4144
dne 4145
mp 1459 4140 4146
intro 4147
mp 2472 2805 2805
intro 4149
intro 4150
mp 2473 2805 4151
intro 4152
dne 4153
mp 2472 4148 4154
intro 4155
mp 2474 2805 2805
intro 4157
intro 4158
mp 2476 2805 4159
intro 4160
dne 4161
mp 2474 4156 4162
intro 4163
mp 1249 2805 2805
intro 4165
intro 4166
mp 2476 2805 4167
intro 4168
dne 4169
mp 1249 4164 4170
intro 4171
mp 2477 4172 2805
mp 3929 2805 4173
intro 4174
gen 4175
mp 2479 2805 4176
intro 4177
dne 4178
mp 3928 2805 4179
intro 4180
gen 4181
mp 2482 2805 4182
intro 4183
dne 4184
intro 4185
intro 4186
intro 4187
gen 4188
gen 4189
gen 4190
gen 4191
gen 4192
mp 2546 3927 4193
intro 4194
imp 800 4022
= 1714 240
imp 1739 4029
imp 4198 89
imp 4199 89
imp 1817 4200
imp 4201 89
imp 4202 89
imp 4197 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 3168 4217
imp 4218 89
imp 4196 4219
imp 4220 89
imp 800 191
imp 1817 1742
imp 4223 89
imp 4224 89
imp 4197 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 3168 4239
imp 4240 89
imp 4222 4241
imp 4242 89
= 112 1
imp 4243 4244
imp 4221 4245
imp 2908 1306
imp 1214 2572
imp 4248 89
imp 4249 89
imp 2914 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 2913 4264
imp 4265 89
imp 4247 4266
imp 4267 89
imp 2935 104
imp 4268 4269
all 4270
spec 1432 1 2805
spec 1431 112 4272
spec 4271 17 4273
spec 4246 5 4274
mp 2343 4275 2805
imp 2502 2311
imp 1739 2319
imp 4278 89
imp 4279 89
imp 1648 4280
imp 4281 89
imp 4282 89
imp 2508 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 2507 4297
imp 4298 89
imp 4277 4299
imp 4300 89
imp 4301 89
imp 2498 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 2563 4022
imp 1112 4029
imp 4309 89
imp 4310 89
imp 1648 4311
imp 4312 89
imp 4313 89
imp 2569 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 2568 4328
imp 4329 89
imp 4308 4330
imp 4331 89
imp 4332 89
imp 2559 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 2498 4301
imp 4338 4339
all 3392
+ 935 127
= 428 4342
imp 4343 89
all 4344
imp 4345 89
imp 4346 3271
+ 4342 1
= 4348 51
imp 4349 89
all 4350
imp 4351 89
imp 4352 191
imp 4353 89
imp 4347 4354
imp 4355 89
imp 4356 2344
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 3286 2264
imp 4361 4362
all 4363
all 4364
spec 2354 127 2805
spec 4365 112 4366
spec 4341 5 4367
spec 4340 1 4368
mp 4307 4369 2805
mp 2306 4370 2805
mp 2377 4276 4371
intro 4372
mp 2343 2805 2805
intro 4374
intro 4375
mp 2345 2805 4376
intro 4377
dne 4378
mp 2343 4373 4379
intro 4380
mp 2306 2805 2805
intro 4382
intro 4383
mp 2345 2805 4384
intro 4385
dne 4386
mp 2306 4381 4387
intro 4388
mp 2346 4389 2805
mp 37 2805 4390
intro 4391
gen 4392
mp 2348 2805 4393
intro 4394
dne 4395
intro 4396
intro 4397
gen 4398
gen 4399
gen 4400
gen 4401
mp 2389 4195 4402
intro 4403
= 169 127
imp 4405 89
all 4406
imp 4407 89
imp 4408 2311
= 128 17
imp 4410 89
all 4411
imp 4412 89
= 1505 240
imp 1817 2322
imp 4415 89
imp 4416 89
imp 4414 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4413 4431
imp 4432 89
imp 4409 4433
imp 4434 89
imp 2502 4022
imp 1648 4200
imp 4437 89
imp 4438 89
imp 2508 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 2507 4453
imp 4454 89
imp 4436 4455
imp 4456 89
+ 51 5
= 4458 1613
imp 2296 4459
imp 2302 1306
imp 4461 89
imp 4460 4462
imp 4463 89
= 4458 2047
imp 2488 4465
imp 2494 1306
imp 4467 89
imp 4466 4468
imp 4469 89
imp 2498 104
imp 4470 4471
= 4458 2484
imp 2549 4473
imp 2555 1306
imp 4475 89
imp 4474 4476
imp 4477 89
imp 2559 104
imp 4478 4479
all 4480
= 113 2390
imp 4482 89
all 4483
imp 4484 89
= 18 2395
imp 4485 4486
= 2398 112
imp 4488 89
all 4489
imp 4490 89
imp 4491 1306
imp 4492 89
imp 4487 4493
imp 4494 89
= 25 2395
imp 4485 4496
imp 4491 191
imp 4498 89
imp 4497 4499
imp 4500 89
imp 4501 104
imp 4495 4502
all 4503
all 4504
spec 2291 1613 2805
spec 4505 51 4506
spec 4481 1 4507
spec 4472 5 4508
mp 2306 4509 2805
mp 4464 4510 2805
subst 4457 1 5 4511 2805
intro 4512
mp 2343 4513 4379
intro 4514
mp 2306 4515 4387
intro 4516
mp 2346 4517 2805
mp 4435 2805 4518
intro 4519
gen 4520
mp 2348 2805 4521
intro 4522
dne 4523
intro 4524
intro 4525
gen 4526
gen 4527
gen 4528
gen 4529
mp 2355 4404 4530
intro 4531
imp 132 89
= 18 25
+ 1 112
= 4535 13
= 112 5
imp 4536 4537
all 4538
spec 46 5 2805
spec 4539 1 4540
spec 44 17 4541
= 2230 1
= 1 135
imp 2507 89
= 8 240
imp 4546 89
all 4547
imp 4548 89
imp 4545 4549
spec 206 112 2805
spec 4550 17 4551
mp 4533 4552 2805
mp 1311 3204 4553
refl 25
law 4555
subst 4544 25 112 4554 4556
mp 2277 2805 2805
intro 4558
intro 4559
mp 2280 2805 4560
intro 4561
dne 4562
mp 1311 4563 4553
subst 4543 112 25 4557 4564
mp 4534 4542 4565
mp 104 2805 4566
intro 4567
mp 2283 2805 2805
intro 4569
intro 4570
mp 2285 2805 4571
intro 4572
dne 4573
mp 132 4574 2805
subst 4021 1 0 4575 4133
mp 2278 2805 2805
intro 4577
intro 4578
mp 2280 2805 4579
intro 4580
dne 4581
mp 132 4582 2805
subst 2730 0 1 4576 4583
mp 104 2805 4584
intro 4585
mp 4533 4568 4586
intro 4587
dne 4588
intro 4589
intro 4590
gen 4591
gen 4592
gen 4593
gen 4594
mp 2292 4532 4595
intro 4596
imp 2231 89
all 4598
imp 4599 89
= 428 18
imp 4600 4601
+ 2230 1
= 4603 51
imp 4604 89
all 4605
imp 4606 89
imp 4607 191
imp 4608 89
imp 4602 4609
imp 4610 89
imp 4611 89
all 4612
= 25 1613
imp 4614 89
all 4615
imp 4616 89
= 8 2230
imp 4617 4618
= 2233 17
imp 4620 89
all 4621
imp 4622 89
imp 4623 191
imp 4624 89
imp 4619 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
spec 1789 8 2805
spec 4630 51 4631
imp 2383 89
all 4633
imp 4634 89
imp 952 191
= 1312 240
imp 1817 1406
imp 4638 89
imp 4639 89
imp 4637 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 117 4654
imp 4655 89
imp 4636 4656
imp 4657 89
imp 4658 89
all 4659
spec 2224 1 2805
spec 2223 5 4661
imp 2538 89
all 4663
imp 4664 89
spec 4663 1 2805
= 4458 2230
imp 2229 4667
imp 2237 1306
imp 4669 89
imp 4668 4670
imp 4671 89
imp 4672 4659
imp 4673 89
spec 2381 5 2805
mp 4672 2805 2805
mp 4658 4676 2805
intro 4677
mp 4674 4675 4678
intro 4679
mp 2383 4666 4680
intro 4681
mp 4665 2805 4682
intro 4683
gen 4684
mp 4660 4662 4685
intro 4686
dne 4687
mp 4635 2805 4688
intro 4689
gen 4690
mp 4613 4632 4691
intro 4692
dne 4693
gen 4694
gen 4695
mp 2275 4597 4696
intro 4697
s 261
+ 4699 1
= 4700 17
imp 4701 89
all 4702
imp 4703 89
imp 4704 191
= 25 261
imp 4706 89
all 4707
imp 4708 89
= 1177 458
= 1046 2106
imp 4711 89
all 4712
imp 4713 89
+ 2111 240
= 17 4715
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
imp 4714 4720
imp 4721 89
imp 4722 89
imp 2103 4723
imp 4724 89
imp 4725 89
imp 372 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4734 1275
imp 4735 89
imp 4736 89
imp 4710 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 4709 4751
imp 4752 89
imp 4705 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
all 4758
imp 2224 4759
all 4760
imp 588 191
= 25 0
imp 4763 89
all 4764
imp 4765 89
= 1177 0
= 1046 359
imp 4768 89
all 4769
imp 4770 89
+ 364 240
= 17 4772
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
imp 4771 4777
imp 4778 89
imp 4779 89
imp 399 4780
imp 4781 89
imp 4782 89
imp 372 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
imp 4791 1275
imp 4792 89
imp 4793 89
imp 4767 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4766 4808
imp 4809 89
imp 4762 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
all 4815
ind 2224
imp 592 1791
imp 216 89
all 4819
imp 4820 89
= 1613 0
imp 4791 1826
imp 4823 89
imp 4824 89
imp 4822 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 4821 4839
imp 4840 89
imp 4818 4841
imp 4842 89
spec 4813 0 2805
imp 592 4843
spec 1849 0 2805
spec 4845 1 4846
= 0 1
imp 4848 89
imp 4849 592
imp 97 4850
spec 210 0 2805
spec 4851 1 4852
spec 97 1 2805
mp 97 4853 4854
refl 0
law 4856
subst 191 0 1 2805 4857
mp 191 2805 4858
intro 4859
mp 4849 4855 4860
mp 592 4847 4861
mp 4843 4844 4862
intro 4863
mp 4815 2805 4864
intro 4865
imp 592 1611
imp 4791 1681
imp 4868 89
imp 4869 89
imp 4822 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4821 4884
imp 4885 89
imp 4867 4886
imp 4887 89
spec 4813 51 2805
subst 4021 1 0 2805 4133
spec 1905 0 2805
subst 4888 0 1 4890 4891
mp 4888 4889 4892
intro 4893
mp 4815 2805 4894
intro 4895
mp 192 4866 4896
intro 4897
dne 4898
gen 4899
mp 4816 4817 4900
spec 198 1 2805
mp 192 4902 2805
= 2156 112
imp 4904 89
all 4905
imp 4906 89
imp 4907 191
= 113 238
imp 4909 89
all 4910
imp 4911 89
= 1312 1022
imp 2190 1406
imp 4914 89
imp 4915 89
imp 4913 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4912 4930
imp 4931 89
imp 4908 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
= 239 17
imp 4938 89
all 4939
imp 4940 89
imp 4941 191
= 25 127
imp 4943 89
all 4944
imp 4945 89
= 1177 494
imp 1348 1275
imp 4948 89
imp 4949 89
imp 4947 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4946 4964
imp 4965 89
imp 4942 4966
imp 4967 89
imp 4968 89
all 4969
= 1046 17
imp 4971 89
all 4972
imp 4973 89
imp 4974 191
= 1177 902
imp 1541 1275
imp 4977 89
imp 4978 89
imp 4976 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 3163 4993
imp 4994 89
imp 4975 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
spec 5000 1 2805
= 2005 127
imp 5002 89
all 5003
imp 5004 89
imp 5005 191
= 128 241
imp 5007 89
all 5008
imp 5009 89
= 1505 1222
imp 2046 1568
imp 5012 89
imp 5013 89
imp 5011 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 5010 5028
imp 5029 89
imp 5006 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
= 1046 261
imp 5036 89
all 5037
imp 5038 89
imp 5039 191
= 2095 902
imp 1541 2134
imp 5042 89
imp 5043 89
imp 5041 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 2614 5058
imp 5059 89
imp 5040 5060
imp 5061 89
imp 5062 89
all 5063
= 2663 17
imp 5065 89
all 5066
imp 5067 89
imp 5068 191
= 25 457
imp 5070 89
all 5071
imp 5072 89
= 1177 935
imp 2697 1275
imp 5075 89
imp 5076 89
imp 5074 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 5073 5091
imp 5092 89
imp 5069 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
spec 5098 6 2805
s 458
+ 5100 1
= 5101 240
imp 5102 89
all 5103
imp 5104 89
imp 5105 191
= 1709 458
imp 5107 89
all 5108
imp 5109 89
= 1714 1187
= 169 2984
imp 5112 89
all 5113
imp 5114 89
imp 5115 396
all 5116
all 5117
s 1085
* 5119 5
s 5120
= 1046 5121
imp 5122 89
all 5123
imp 5124 89
* 1 5121
+ 5126 240
= 17 5127
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
imp 5125 5132
imp 5133 89
imp 5134 89
imp 5118 5135
imp 5136 89
imp 5137 89
imp 372 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5146 1742
imp 5147 89
imp 5148 89
imp 5111 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5110 5163
imp 5164 89
imp 5106 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
imp 5005 216
imp 1565 2053
imp 5172 89
imp 5173 89
imp 2046 5174
imp 5175 89
imp 5176 89
imp 5011 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5010 5191
imp 5192 89
imp 5171 5193
imp 5194 89
spec 5168 8 2805
= 5101 5
imp 5197 89
all 5198
imp 5199 89
= 18 0
imp 5200 5201
= 8 458
imp 5203 89
all 5204
imp 5205 89
= 1613 1187
* 59 2484
= 5208 17
imp 5209 89
imp 1146 5210
imp 5211 89
imp 5212 89
imp 1672 5213
imp 5214 89
imp 5215 89
imp 5146 5216
imp 5217 89
imp 5218 89
imp 5207 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5206 5233
imp 5234 89
imp 5202 5235
imp 5236 89
= 1 127
refl 112
law 5239
subst 5238 112 168 2805 5240
= 1046 112
imp 5242 89
all 5243
imp 5244 89
imp 5245 1306
= 113 240
imp 5247 89
all 5248
imp 5249 89
= 1312 902
imp 1541 1381
imp 5252 89
imp 5253 89
imp 5251 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5250 5268
imp 5269 89
imp 5246 5270
imp 5271 89
= 2663 127
imp 5273 89
all 5274
imp 5275 89
imp 5276 2311
= 128 457
imp 5278 89
all 5279
imp 5280 89
= 1505 935
imp 2697 2322
imp 5283 89
imp 5284 89
imp 5282 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5281 5299
imp 5300 89
imp 5277 5301
imp 5302 89
= 2663 238
imp 5304 89
all 5305
imp 5306 89
imp 5307 191
= 1943 935
imp 2697 1982
imp 5310 89
imp 5311 89
imp 5309 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 3230 5326
imp 5327 89
imp 5308 5328
imp 5329 89
= 5101 238
imp 5331 89
all 5332
imp 5333 89
imp 5334 4763
= 239 458
imp 5336 89
all 5337
imp 5338 89
= 1943 1187
+ 457 127
* 59 5341
= 5342 17
imp 5343 89
imp 1146 5344
imp 5345 89
imp 5346 89
imp 1979 5347
imp 5348 89
imp 5349 89
imp 5146 5350
imp 5351 89
imp 5352 89
imp 5340 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5339 5367
imp 5368 89
imp 5335 5369
imp 5370 89
imp 5330 5371
imp 5303 5372
= 1023 240
imp 5374 89
all 5375
imp 5376 89
imp 5377 1306
= 1709 494
imp 5379 89
all 5380
imp 5381 89
= 1714 1036
imp 1075 2511
imp 5384 89
imp 5385 89
imp 5383 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5382 5400
imp 5401 89
imp 5378 5402
imp 5403 89
= 1023 241
imp 5405 89
all 5406
imp 5407 89
imp 5408 191
+ 1222 112
= 5410 1036
= 239 2021
imp 5412 89
all 5413
imp 5414 89
+ 2026 127
= 17 5416
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 5415 5421
imp 5422 89
imp 5423 89
imp 2018 5424
imp 5425 89
imp 5426 89
imp 372 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5435 1272
imp 5436 89
imp 5437 89
imp 1075 5438
imp 5439 89
imp 5440 89
imp 5411 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 3300 5455
imp 5456 89
imp 5409 5457
imp 5458 89
s 1022
+ 5460 1
= 5461 241
imp 5462 89
all 5463
imp 5464 89
imp 5465 216
= 1046 1022
imp 5467 89
all 5468
imp 5469 89
= 5410 1321
= 169 3540
imp 5472 89
all 5473
imp 5474 89
imp 5475 396
all 5476
all 5477
s 1048
* 5479 5
s 5480
= 1046 5481
imp 5482 89
all 5483
imp 5484 89
* 1 5481
+ 5486 240
= 17 5487
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
imp 5485 5492
imp 5493 89
imp 5494 89
imp 5478 5495
imp 5496 89
imp 5497 89
imp 372 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
imp 5435 2053
imp 5507 89
imp 5508 89
imp 5506 5509
imp 5510 89
imp 5511 89
imp 5471 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5470 5526
imp 5527 89
imp 5466 5528
imp 5529 89
imp 5459 5530
imp 5404 5531
all 5532
+ 1222 1
= 5534 112
imp 5535 89
all 5536
imp 5537 89
imp 5538 1306
= 113 902
imp 5540 89
all 5541
imp 5542 89
= 1312 1179
= 1046 2986
imp 5545 89
all 5546
imp 5547 89
+ 2991 240
= 17 5549
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 5548 5554
imp 5555 89
imp 5556 89
imp 2983 5557
imp 5558 89
imp 5559 89
imp 372 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5568 1381
imp 5569 89
imp 5570 89
imp 5544 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 5543 5585
imp 5586 89
imp 5539 5587
imp 5588 89
= 5534 261
imp 5590 89
all 5591
imp 5592 89
imp 5593 191
= 400 902
imp 5595 89
all 5596
imp 5597 89
= 2095 1179
imp 5568 2134
imp 5600 89
imp 5601 89
imp 5599 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5598 5616
imp 5617 89
imp 5594 5618
imp 5619 89
s 1222
+ 5621 1
= 5622 261
imp 5623 89
all 5624
imp 5625 89
imp 5626 216
= 400 1222
imp 5628 89
all 5629
imp 5630 89
= 2095 1514
= 169 3649
imp 5633 89
all 5634
imp 5635 89
imp 5636 396
all 5637
all 5638
s 2984
* 5640 5
s 5641
= 1046 5642
imp 5643 89
all 5644
imp 5645 89
* 1 5642
+ 5647 240
= 17 5648
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
imp 5646 5653
imp 5654 89
imp 5655 89
imp 5639 5656
imp 5657 89
imp 5658 89
imp 372 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 5667 2193
imp 5668 89
imp 5669 89
imp 5632 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5631 5684
imp 5685 89
imp 5627 5686
imp 5687 89
imp 5620 5688
imp 5589 5689
all 5690
all 5691
spec 2219 127 2805
spec 5692 17 5693
spec 5533 5 5694
spec 5373 1 5695
mp 5272 5696 2805
mp 5062 5697 2805
subst 5237 168 112 5241 5698
mp 5195 5196 5699
intro 5700
mp 5170 2805 5701
intro 5702
gen 5703
mp 5064 5099 5704
intro 5705
dne 5706
mp 5035 2805 5707
intro 5708
gen 5709
mp 4970 5001 5710
intro 5711
dne 5712
mp 4937 2805 5713
intro 5714
gen 5715
mp 196 4903 5716
intro 5717
dne 5718
mp 4758 2805 5719
intro 5720
+ 380 1
= 5722 5
imp 5723 89
all 5724
imp 5725 89
imp 5726 1611
= 8 168
imp 5728 89
all 5729
imp 5730 89
= 1613 241
= 169 1321
imp 5733 89
all 5734
imp 5735 89
imp 5736 396
all 5737
all 5738
* 5621 5
s 5740
= 1046 5741
imp 5742 89
all 5743
imp 5744 89
* 1 5741
+ 5746 240
= 17 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 5745 5752
imp 5753 89
imp 5754 89
imp 5739 5755
imp 5756 89
imp 5757 89
imp 372 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5766 1681
imp 5767 89
imp 5768 89
imp 5732 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 5731 5783
imp 5784 89
imp 5727 5785
imp 5786 89
spec 4756 51 2805
= 4700 5
imp 5789 89
all 5790
imp 5791 89
imp 5792 1611
= 8 261
imp 5794 89
all 5795
imp 5796 89
= 1613 458
imp 4734 1681
imp 5799 89
imp 5800 89
imp 5798 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5797 5815
imp 5816 89
imp 5793 5817
imp 5818 89
spec 1905 6 2805
subst 5819 0 1 4890 5820
mp 5787 5788 5821
intro 5822
mp 4758 2805 5823
intro 5824
mp 192 5721 5825
intro 5826
dne 5827
gen 5828
intro 5829
gen 5830
mp 4761 4901 5831
mp 2225 4698 5832
intro 5833
imp 1305 89
= 112 17
imp 5836 89
= 17 112
imp 5838 89
imp 4244 89
= 239 5
imp 5841 89
all 5842
imp 5843 89
imp 5840 5844
imp 848 5845
spec 210 17 2805
spec 5846 112 5847
= 1046 5
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
imp 5853 4549
spec 571 112 2805
spec 5854 17 5855
mp 5835 5856 2805
mp 1311 5848 5857
= 1 112
refl 17
law 5860
subst 5859 17 112 2805 5861
mp 5836 2805 5862
intro 5863
mp 5839 5858 5864
imp 2009 5201
imp 1979 5213
imp 5867 89
imp 5868 89
imp 2046 5869
imp 5870 89
imp 5871 89
imp 2011 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 245 5886
imp 5887 89
imp 5866 5888
imp 5889 89
imp 1937 1306
imp 1979 1378
imp 5892 89
imp 5893 89
imp 1541 5894
imp 5895 89
imp 5896 89
imp 1944 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 1942 5911
imp 5912 89
imp 5891 5913
imp 5914 89
imp 1499 2311
imp 1541 2322
imp 5917 89
imp 5918 89
imp 1506 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
imp 1504 5933
imp 5934 89
imp 5916 5935
imp 5936 89
+ 238 5
= 5938 240
= 2663 240
imp 5940 89
all 5941
imp 5942 89
imp 5943 4022
= 1709 457
imp 5945 89
all 5946
imp 5947 89
= 1714 935
imp 2697 4200
imp 5950 89
imp 5951 89
imp 5949 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
imp 5948 5966
imp 5967 89
imp 5944 5968
imp 5969 89
= 2663 241
imp 5971 89
all 5972
imp 5973 89
imp 5974 191
= 1046 457
imp 5976 89
all 5977
imp 5978 89
= 5410 935
imp 2697 5438
imp 5981 89
imp 5982 89
imp 5980 5983
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5979 5997
imp 5998 89
imp 5975 5999
imp 6000 89
= 5101 241
imp 6002 89
all 6003
imp 6004 89
= 113 0
imp 6005 6006
= 1046 458
imp 6008 89
all 6009
imp 6010 89
= 5410 1187
+ 494 127
* 59 6013
= 6014 17
imp 6015 89
imp 1146 6016
imp 6017 89
imp 6018 89
imp 5435 6019
imp 6020 89
imp 6021 89
imp 5146 6022
imp 6023 89
imp 6024 89
imp 6012 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6011 6039
imp 6040 89
imp 6007 6041
imp 6042 89
imp 6001 6043
imp 5970 6044
imp 5939 6045
+ 241 17
= 6047 457
imp 1027 1306
imp 1075 2572
imp 6050 89
imp 6051 89
imp 1037 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 1034 6066
imp 6067 89
imp 6049 6068
imp 6069 89
= 1023 458
imp 6071 89
all 6072
imp 6073 89
imp 6074 191
= 2663 494
imp 6076 89
all 6077
imp 6078 89
+ 1187 112
= 6080 1036
= 239 5121
imp 6082 89
all 6083
imp 6084 89
+ 5126 127
= 17 6086
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
imp 6085 6091
imp 6092 89
imp 6093 89
imp 5118 6094
imp 6095 89
imp 6096 89
imp 372 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 6105 1272
imp 6106 89
imp 6107 89
imp 1075 6108
imp 6109 89
imp 6110 89
imp 6081 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6079 6125
imp 6126 89
imp 6075 6127
imp 6128 89
= 5461 458
imp 6130 89
all 6131
imp 6132 89
imp 6133 216
= 2663 1022
imp 6135 89
all 6136
imp 6137 89
= 6080 1321
imp 6105 2053
imp 6140 89
imp 6141 89
imp 5506 6142
imp 6143 89
imp 6144 89
imp 6139 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
imp 6138 6159
imp 6160 89
imp 6134 6161
imp 6162 89
imp 6129 6163
imp 6070 6164
imp 6048 6165
all 6166
+ 458 17
= 6168 494
= 5534 494
imp 6170 89
all 6171
imp 6172 89
imp 6173 1306
= 2412 902
imp 6175 89
all 6176
imp 6177 89
= 2417 1179
imp 5568 2445
imp 6180 89
imp 6181 89
imp 6179 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
imp 6178 6196
imp 6197 89
imp 6174 6198
imp 6199 89
= 5534 1022
imp 6201 89
all 6202
imp 6203 89
imp 6204 191
= 1023 902
imp 6206 89
all 6207
imp 6208 89
+ 1321 112
= 6210 1179
= 239 5481
imp 6212 89
all 6213
imp 6214 89
+ 5486 127
= 17 6216
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
imp 6215 6221
imp 6222 89
imp 6223 89
imp 5478 6224
imp 6225 89
imp 6226 89
imp 372 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 1272
imp 6236 89
imp 6237 89
imp 5568 6238
imp 6239 89
imp 6240 89
imp 6211 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
imp 6209 6255
imp 6256 89
imp 6205 6257
imp 6258 89
= 5622 1022
imp 6260 89
all 6261
imp 6262 89
imp 6263 216
= 1023 1222
imp 6265 89
all 6266
imp 6267 89
= 6210 1514
imp 6235 2053
imp 6270 89
imp 6271 89
imp 5667 6272
imp 6273 89
imp 6274 89
imp 6269 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 6268 6289
imp 6290 89
imp 6264 6291
imp 6292 89
imp 6259 6293
imp 6200 6294
imp 6169 6295
all 6296
all 6297
= 1907 902
+ 1187 1
= 6300 127
imp 6301 89
all 6302
imp 6303 89
imp 6304 1306
= 128 935
imp 6306 89
all 6307
imp 6308 89
= 1505 1084
= 1046 3542
imp 6311 89
all 6312
imp 6313 89
+ 3547 240
= 17 6315
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
imp 6314 6320
imp 6321 89
imp 6322 89
imp 3539 6323
imp 6324 89
imp 6325 89
imp 372 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 6334 1912
imp 6335 89
imp 6336 89
imp 6310 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
imp 6309 6351
imp 6352 89
imp 6305 6353
imp 6354 89
= 6300 238
imp 6356 89
all 6357
imp 6358 89
imp 6359 191
= 239 935
imp 6361 89
all 6362
imp 6363 89
= 1943 1084
imp 6334 1982
imp 6366 89
imp 6367 89
imp 6365 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 6364 6382
imp 6383 89
imp 6360 6384
imp 6385 89
+ 2104 1
= 6387 238
imp 6388 89
all 6389
imp 6390 89
imp 6391 216
= 239 1187
imp 6393 89
all 6394
imp 6395 89
= 1943 1085
= 169 3759
imp 6398 89
all 6399
imp 6400 89
imp 6401 396
all 6402
all 6403
s 3540
* 6405 5
s 6406
= 1046 6407
imp 6408 89
all 6409
imp 6410 89
* 1 6407
+ 6412 240
= 17 6413
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
imp 6411 6418
imp 6419 89
imp 6420 89
imp 6404 6421
imp 6422 89
imp 6423 89
imp 372 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 6432 2056
imp 6433 89
imp 6434 89
imp 6397 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6396 6449
imp 6450 89
imp 6392 6451
imp 6452 89
imp 6386 6453
imp 6355 6454
imp 6299 6455
all 6456
all 6457
all 6458
spec 2084 127 2805
spec 6459 112 6460
spec 6298 1 6461
spec 6167 17 6462
spec 6046 5 6463
mp 2091 6464 2805
mp 5937 6465 2805
mp 5915 6466 2805
mp 5890 2805 6467
intro 6468
gen 6469
mp 2093 5865 6470
intro 6471
dne 6472
mp 2214 2805 6473
intro 6474
imp 2009 191
imp 2046 1982
imp 6477 89
imp 6478 89
imp 2011 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 245 6493
imp 6494 89
imp 6476 6495
imp 6496 89
= 1 18
= 13 51
= 400 112
imp 6500 89
all 6501
imp 6502 89
imp 6503 1611
= 113 112
imp 6505 89
all 6506
imp 6507 89
= 1312 457
imp 1372 1678
imp 6510 89
imp 6511 89
imp 1214 6512
imp 6513 89
imp 6514 89
imp 6509 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
all 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
imp 6508 6529
imp 6530 89
imp 6504 6531
imp 6532 89
imp 6503 1306
imp 1214 1381
imp 6535 89
imp 6536 89
imp 6509 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 6508 6551
imp 6552 89
imp 6534 6553
imp 6554 89
= 239 127
imp 6556 89
all 6557
imp 6558 89
imp 6559 2311
= 128 127
imp 6561 89
all 6562
imp 6563 89
= 1505 494
imp 1348 2322
imp 6566 89
imp 6567 89
imp 6565 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
imp 6564 6582
imp 6583 89
imp 6560 6584
imp 6585 89
imp 6559 191
imp 1348 1568
imp 6588 89
imp 6589 89
imp 6565 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
all 6602
imp 6603 89
imp 6564 6604
imp 6605 89
imp 6587 6606
imp 6607 89
imp 6608 2730
imp 6586 6609
imp 1707 1306
imp 1541 2511
imp 6612 89
imp 6613 89
imp 1715 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
imp 1713 6628
imp 6629 89
imp 6611 6630
imp 6631 89
imp 1763 104
imp 6632 6633
all 6634
= 2663 112
imp 6636 89
all 6637
imp 6638 89
imp 6639 1306
= 113 457
imp 6641 89
all 6642
imp 6643 89
= 1312 935
imp 2697 1381
imp 6646 89
imp 6647 89
imp 6645 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
imp 6644 6662
imp 6663 89
imp 6640 6664
imp 6665 89
imp 6639 191
imp 2697 1406
imp 6668 89
imp 6669 89
imp 6645 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
imp 6644 6684
imp 6685 89
imp 6667 6686
imp 6687 89
imp 6688 104
imp 6666 6689
all 6690
all 6691
spec 1432 17 2805
spec 6692 17 6693
spec 6635 5 6694
spec 6610 51 6695
subst 2343 112 17 2805 2805
mp 6555 6696 6697
spec 1702 17 2805
mp 6533 6698 6699
subst 3933 5 51 6700 4017
= 428 51
imp 2003 191
imp 1937 6703
imp 5095 191
imp 5068 6705
all 6706
spec 1300 112 2805
spec 6707 168 6708
spec 6704 1 6709
= 7 238
imp 6711 89
all 6712
imp 6713 89
subst 5238 112 17 2805 5240
spec 92 168 2805
subst 6714 17 112 6715 6716
mp 2089 6710 6717
mp 2155 6718 2805
subst 4021 1 0 6719 4133
add0 51
law 6721
subst 6702 0 1 6720 6722
subst 6499 51 5 6701 6723
refl 8
law 6725
subst 6498 8 51 6724 6726
imp 6714 1611
= 1943 127
imp 1979 1678
imp 6730 89
imp 6731 89
imp 1648 6732
imp 6733 89
imp 6734 89
imp 6729 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
imp 5844 6749
imp 6750 89
imp 6728 6751
imp 6752 89
= 261 193
refl 168
law 6755
subst 6754 17 112 6715 6756
spec 1702 168 2805
subst 6753 168 261 6757 6758
subst 6497 51 8 6727 6759
mp 2214 2805 6760
intro 6761
mp 5837 6475 6762
intro 6763
dne 6764
mp 2214 2805 6765
intro 6766
= 13 0
imp 1589 191
imp 1499 6769
spec 6707 17 6708
spec 6770 5 6771
mp 1305 6772 2805
mp 1402 6773 2805
subst 3933 5 0 6774 4017
= 2 0
= 113 261
imp 6777 89
all 6778
imp 6779 89
imp 848 5852
imp 1499 6781
= 2663 5
imp 6783 89
all 6784
imp 6785 89
imp 108 6786
imp 5068 6787
all 6788
spec 125 261 2805
spec 6789 17 6790
spec 6782 168 6791
mp 1305 6792 2805
spec 102 17 2805
mp 6780 6793 6794
mp 2089 6710 6795
mp 2155 6796 2805
subst 4021 1 0 6797 4133
add0 0
law 6799
subst 6776 0 1 6798 6800
subst 6768 0 5 6775 6801
subst 6498 8 0 6802 6726
= 2005 5
imp 6804 89
all 6805
imp 6806 89
imp 6807 1791
= 8 241
imp 6809 89
all 6810
imp 6811 89
= 1613 1222
imp 2046 1826
imp 6814 89
imp 6815 89
imp 6813 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
imp 6812 6830
imp 6831 89
imp 6808 6832
imp 6833 89
imp 6807 6834
spec 1849 261 2805
spec 6835 168 6836
= 2005 6
imp 6838 89
all 6839
imp 6840 89
imp 5852 6841
spec 175 261 2805
spec 6842 17 6843
mp 1305 6844 2805
mp 2160 6837 6845
subst 6497 0 8 6803 6846
mp 2214 2805 6847
intro 6848
mp 5835 6767 6849
intro 6850
dne 6851
intro 6852
intro 6853
gen 6854
gen 6855
gen 6856
gen 6857
mp 2220 5834 6858
intro 6859
= 400 1224
imp 6861 89
all 6862
imp 6863 89
+ 1229 112
= 17 6865
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
imp 6864 6870
imp 6871 89
imp 6872 89
imp 1221 6873
imp 6874 89
imp 6875 89
imp 372 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
all 6885
spec 1017 127 2805
imp 6005 5201
imp 5435 5213
imp 6889 89
imp 6890 89
imp 5146 6891
imp 6892 89
imp 6893 89
imp 6012 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
all 6906
imp 6907 89
imp 6011 6908
imp 6909 89
imp 6888 6910
imp 6911 89
= 2230 0
imp 6133 6913
* 59 2395
= 6915 17
imp 6916 89
imp 1146 6917
imp 6918 89
imp 6919 89
imp 6105 6920
imp 6921 89
imp 6922 89
imp 5506 6923
imp 6924 89
imp 6925 89
imp 6139 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
imp 6138 6940
imp 6941 89
imp 6914 6942
imp 6943 89
imp 6263 4822
* 59 2390
= 6946 17
imp 6947 89
imp 1146 6948
imp 6949 89
imp 6950 89
imp 6235 6951
imp 6952 89
imp 6953 89
imp 5667 6954
imp 6955 89
imp 6956 89
imp 6269 6957
imp 6958 89
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
imp 6268 6971
imp 6972 89
imp 6945 6973
imp 6974 89
* 241 1
* 1120 6976
* 6977 1613
* 1022 17
= 6978 6979
* 1222 112
s 6981
+ 6982 1
= 6983 5741
imp 6984 89
all 6985
imp 6986 89
+ 5746 6981
= 17 6988
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
imp 6987 6993
imp 6994 89
imp 6995 89
imp 5739 6996
imp 6997 89
imp 6998 89
imp 372 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
all 7005
imp 7006 89
* 1187 127
s 7008
+ 7009 1
= 7010 2106
imp 7011 89
all 7012
imp 7013 89
+ 2111 7008
= 17 7015
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
imp 7014 7020
imp 7021 89
imp 7022 89
imp 2103 7023
imp 7024 89
imp 7025 89
imp 372 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
* 1321 240
s 7035
+ 7036 1
= 7037 1954
imp 7038 89
all 7039
imp 7040 89
+ 1959 7035
= 17 7042
imp 7043 89
all 7044
imp 7045 89
imp 7046 89
imp 7041 7047
imp 7048 89
imp 7049 89
imp 1951 7050
imp 7051 89
imp 7052 89
imp 372 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
+ 458 241
= 7062 1022
+ 1022 458
= 7064 1222
* 1514 457
s 7066
+ 7067 1
= 7068 2021
imp 7069 89
all 7070
imp 7071 89
+ 2026 7066
= 17 7073
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
imp 7072 7078
imp 7079 89
imp 7080 89
imp 2018 7081
imp 7082 89
imp 7083 89
imp 372 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
= 400 2106
imp 7093 89
all 7094
imp 7095 89
+ 2111 112
= 17 7097
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
imp 7096 7102
imp 7103 89
imp 7104 89
imp 2103 7105
imp 7106 89
imp 7107 89
imp 372 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
* 6979 1
* 7117 2047
= 7118 6981
= 6387 1222
imp 7120 89
all 7121
imp 7122 89
= 2047 0
imp 7123 7124
= 5534 1187
imp 7126 89
all 7127
imp 7128 89
+ 1514 112
= 7130 1085
= 239 5642
imp 7132 89
all 7133
imp 7134 89
+ 5647 127
= 17 7136
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
imp 7135 7141
imp 7142 89
imp 7143 89
imp 5639 7144
imp 7145 89
imp 7146 89
imp 372 7147
imp 7148 89
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
all 7153
imp 7154 89
* 59 3393
= 7156 17
imp 7157 89
imp 1146 7158
imp 7159 89
imp 7160 89
imp 7155 7161
imp 7162 89
imp 7163 89
imp 6432 7164
imp 7165 89
imp 7166 89
imp 7131 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
imp 7129 7181
imp 7182 89
imp 7125 7183
imp 7184 89
imp 7119 7185
imp 7116 7186
imp 7061 7187
imp 7092 7188
imp 7065 7189
+ 1222 1022
= 7191 1187
* 1085 494
s 7193
+ 7194 1
= 7195 5121
imp 7196 89
all 7197
imp 7198 89
+ 5126 7193
= 17 7200
imp 7201 89
all 7202
imp 7203 89
imp 7204 89
imp 7199 7205
imp 7206 89
imp 7207 89
imp 5118 7208
imp 7209 89
imp 7210 89
imp 372 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
= 400 1954
imp 7220 89
all 7221
imp 7222 89
+ 1959 112
= 17 7224
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
imp 7223 7229
imp 7230 89
imp 7231 89
imp 1951 7232
imp 7233 89
imp 7234 89
imp 372 7235
imp 7236 89
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
all 7241
imp 7242 89
= 5208 7008
+ 1952 1
= 7245 1187
imp 7246 89
all 7247
imp 7248 89
= 2484 0
imp 7249 7250
= 6300 1321
imp 7252 89
all 7253
imp 7254 89
+ 1085 112
= 7256 1048
s 3641
= 169 7258
imp 7259 89
all 7260
imp 7261 89
imp 7262 396
all 7263
all 7264
s 3649
* 7266 5
s 7267
= 1046 7268
imp 7269 89
all 7270
imp 7271 89
* 1 7268
+ 7273 240
= 17 7274
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
imp 7272 7279
imp 7280 89
imp 7281 89
imp 7265 7282
imp 7283 89
imp 7284 89
imp 372 7285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
= 239 6407
imp 7294 89
all 7295
imp 7296 89
+ 6412 127
= 17 7298
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
imp 7297 7303
imp 7304 89
imp 7305 89
imp 6404 7306
imp 7307 89
imp 7308 89
imp 372 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
* 59 3505
= 7318 17
imp 7319 89
imp 1146 7320
imp 7321 89
imp 7322 89
imp 7317 7323
imp 7324 89
imp 7325 89
imp 7293 7326
imp 7327 89
imp 7328 89
imp 7257 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
all 7341
imp 7342 89
imp 7255 7343
imp 7344 89
imp 7251 7345
imp 7346 89
imp 7244 7347
imp 7243 7348
imp 5435 7349
imp 7219 7350
imp 7192 7351
all 7352
+ 1187 1222
= 7354 1321
= 400 2021
imp 7356 89
all 7357
imp 7358 89
+ 2026 112
= 17 7360
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
imp 7359 7365
imp 7366 89
imp 7367 89
imp 2018 7368
imp 7369 89
imp 7370 89
imp 372 7371
imp 7372 89
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
+ 2019 1
= 7380 1321
imp 7381 89
all 7382
imp 7383 89
= 2395 0
imp 7384 7385
+ 1321 1
= 7387 1514
imp 7388 89
all 7389
imp 7390 89
+ 1048 112
= 7392 2984
s 3751
= 169 7394
imp 7395 89
all 7396
imp 7397 89
imp 7398 396
all 7399
all 7400
s 3759
* 7402 5
s 7403
= 1046 7404
imp 7405 89
all 7406
imp 7407 89
* 1 7404
+ 7409 240
= 17 7410
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
imp 7408 7415
imp 7416 89
imp 7417 89
imp 7401 7418
imp 7419 89
imp 7420 89
imp 372 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
all 7427
imp 7428 89
= 239 7268
imp 7430 89
all 7431
imp 7432 89
+ 7273 127
= 17 7434
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
imp 7433 7439
imp 7440 89
imp 7441 89
imp 7265 7442
imp 7443 89
imp 7444 89
imp 372 7445
imp 7446 89
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
* 59 3614
= 7454 17
imp 7455 89
imp 1146 7456
imp 7457 89
imp 7458 89
imp 7453 7459
imp 7460 89
imp 7461 89
imp 7429 7462
imp 7463 89
imp 7464 89
imp 7393 7465
imp 7466 89
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 7391 7479
imp 7480 89
imp 7386 7481
imp 7482 89
imp 6916 7483
imp 7379 7484
imp 6105 7485
imp 5506 7486
imp 7355 7487
all 7488
all 7489
+ 5119 1
= 7491 1514
imp 7492 89
all 7493
imp 7494 89
= 2390 0
imp 7495 7496
+ 1514 1
= 7498 1085
imp 7499 89
all 7500
imp 7501 89
+ 2984 112
= 7503 3540
v n20
s 7505
= 169 7506
imp 7507 89
all 7508
imp 7509 89
imp 7510 396
all 7511
all 7512
s 7258
* 7514 5
s 7515
= 1046 7516
imp 7517 89
all 7518
imp 7519 89
* 1 7516
+ 7521 240
= 17 7522
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
imp 7520 7527
imp 7528 89
imp 7529 89
imp 7513 7530
imp 7531 89
imp 7532 89
imp 372 7533
imp 7534 89
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
= 239 7404
imp 7542 89
all 7543
imp 7544 89
+ 7409 127
= 17 7546
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
imp 7545 7551
imp 7552 89
imp 7553 89
imp 7401 7554
imp 7555 89
imp 7556 89
imp 372 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
* 59 3724
= 7566 17
imp 7567 89
imp 1146 7568
imp 7569 89
imp 7570 89
imp 7565 7571
imp 7572 89
imp 7573 89
imp 7541 7574
imp 7575 89
imp 7576 89
imp 7504 7577
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
all 7589
imp 7590 89
imp 7502 7591
imp 7592 89
imp 7497 7593
imp 7594 89
imp 6947 7595
imp 1146 7596
imp 6235 7597
imp 5667 7598
imp 6269 7599
all 7600
all 7601
all 7602
+ 5479 1
= 7604 1085
imp 7605 89
all 7606
imp 7607 89
imp 7608 1028
+ 1085 1
= 7610 1048
imp 7611 89
all 7612
imp 7613 89
+ 3540 112
= 7615 3649
v n21
s 7617
= 169 7618
imp 7619 89
all 7620
imp 7621 89
imp 7622 396
all 7623
all 7624
s 7394
* 7626 5
s 7627
= 1046 7628
imp 7629 89
all 7630
imp 7631 89
* 1 7628
+ 7633 240
= 17 7634
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
imp 7632 7639
imp 7640 89
imp 7641 89
imp 7625 7642
imp 7643 89
imp 7644 89
imp 372 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
= 239 7516
imp 7654 89
all 7655
imp 7656 89
+ 7521 127
= 17 7658
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
imp 7657 7663
imp 7664 89
imp 7665 89
imp 7513 7666
imp 7667 89
imp 7668 89
imp 372 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
imp 7677 1152
imp 7678 89
imp 7679 89
imp 7653 7680
imp 7681 89
imp 7682 89
imp 7616 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
imp 7614 7697
imp 7698 89
imp 7609 7699
imp 7700 89
imp 1251 7701
imp 1146 7702
imp 7155 7703
imp 6432 7704
imp 7131 7705
all 7706
all 7707
all 7708
all 7709
= 1177 1048
+ 5640 1
= 7712 457
imp 7713 89
all 7714
imp 7715 89
imp 7716 1028
= 1030 2984
imp 7718 89
all 7719
imp 7720 89
= 1035 3759
v n22
s 7723
= 169 7724
imp 7725 89
all 7726
imp 7727 89
imp 7728 396
all 7729
all 7730
s 7506
* 7732 5
s 7733
= 1046 7734
imp 7735 89
all 7736
imp 7737 89
* 1 7734
+ 7739 240
= 17 7740
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
imp 7738 7745
imp 7746 89
imp 7747 89
imp 7731 7748
imp 7749 89
imp 7750 89
imp 372 7751
imp 7752 89
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
imp 7759 1155
imp 7760 89
imp 7761 89
imp 7722 7762
imp 7763 89
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
all 7774
imp 7775 89
imp 7721 7776
imp 7777 89
imp 7717 7778
imp 7779 89
imp 1251 7780
imp 1146 7781
imp 1249 7782
imp 7293 7783
imp 7711 7784
all 7785
all 7786
all 7787
all 7788
all 7789
spec 1609 1022 2805
spec 7790 458 7791
spec 7710 1613 7792
spec 7603 241 7793
spec 7490 6979 7794
spec 7353 1120 7795
spec 7190 6976 7796
= 7064 1
+ 458 240
s 7799
+ 1022 457
s 7801
= 7802 193
refl 7800
law 7804
subst 7803 7799 494 2805 7805
+ 240 457
+ 51 7807
+ 51 7808
= 1 7802
= 7802 1
+ 7808 51
+ 457 494
+ 51 7813
+ 7814 51
= 7815 1
+ 7807 51
+ 51 7817
+ 7813 51
+ 51 7819
= 7820 428
= 7819 1
+ 240 2826
+ 457 428
+ 51 1030
= 7824 7825
+ 494 8
+ 5 2412
= 7827 7828
all 7829
spec 34 240 2805
spec 7830 51 7831
spec 7826 457 7832
+ 457 51
+ 240 7834
+ 494 51
+ 457 7836
= 7837 1030
+ 1 494
= 2412 7839
spec 15 457 2805
spec 7840 51 7841
refl 7835
law 7843
subst 7838 7834 2826 7842 7844
+ 7813 1
+ 457 2412
= 7846 7847
+ 494 5
+ 7849 1
= 7850 7827
all 7851
spec 23 240 2805
spec 7852 457 7853
spec 7848 51 7854
subst 7822 7835 7823 7845 7855
subst 7822 7823 7808 7833 7856
refl 7818
law 7858
subst 7821 7817 7808 7857 7859
+ 7814 1
+ 51 7846
= 7861 7862
+ 4458 1
+ 51 8
= 7864 7865
all 7866
spec 23 51 2805
spec 7867 7807 7868
spec 7863 51 7869
subst 7816 7818 7809 7860 7870
s 7808
= 1 7815
+ 7808 0
s 7874
+ 7814 0
s 7876
= 7877 193
add0 7808
law 7879
refl 7875
law 7881
subst 7878 7874 7808 7880 7882
addS 7808 0
law 7884
subst 7816 7875 7872 7883 7885
refl 7812
law 7887
subst 7873 7812 7872 7886 7888
= 7801 1
+ 2826 240
+ 2859 457
= 7892 1
+ 51 2484
+ 51 2395
= 7895 428
spec 7840 240 7841
refl 7894
law 7898
subst 7896 2484 7807 7897 7899
+ 51 2412
= 2865 7901
spec 7867 457 7868
spec 7902 240 7903
subst 7893 7894 7808 7900 7904
+ 1 457
= 7801 7906
= 1022 1
= 1 7836
= 7836 1
+ 457 0
s 7911
+ 494 0
s 7913
= 7914 193
add0 457
law 7916
refl 7912
law 7918
subst 7915 7911 457 7917 7919
addS 457 0
law 7921
subst 7910 7912 458 7920 7922
refl 7834
law 7924
subst 7909 7834 458 7923 7925
subst 7908 7834 2826 7842 7926
refl 7799
law 7928
subst 7907 458 2826 7927 7929
subst 7890 7891 7808 7905 7930
subst 7803 7799 7808 7931 7805
subst 7811 7872 7812 7889 7932
subst 7811 7812 7809 7871 7933
subst 7810 7800 7809 7934 7805
+ 2826 2831
+ 2859 2826
= 7937 1
+ 457 2831
+ 51 7939
+ 494 2826
+ 51 7941
= 7942 428
= 7941 1
+ 494 428
= 7945 7901
+ 902 8
+ 5 2969
= 7947 7948
all 7949
spec 34 457 2805
spec 7950 51 7951
spec 7946 240 7952
subst 7944 7894 7808 7900 7953
refl 7940
law 7955
subst 7943 7939 7808 7954 7956
spec 7902 2831 7903
subst 7938 7940 7809 7957 7958
+ 2826 241
+ 2859 458
= 7961 2865
= 458 1
+ 240 51
= 1030 7906
spec 15 240 2805
spec 7965 51 7966
= 1 7834
= 7834 1
+ 240 0
s 7970
= 7912 193
add0 240
law 7973
refl 7971
law 7975
subst 7972 7970 240 7974 7976
addS 240 0
law 7978
subst 7969 7971 241 7977 7979
refl 7964
law 7981
subst 7968 7964 241 7980 7982
subst 7963 7964 2831 7967 7983
refl 7960
law 7985
subst 7962 241 2831 7984 7986
+ 1 458
= 7064 7988
refl 7062
law 7990
subst 7989 458 2826 7927 7991
subst 7798 7960 7936 7987 7992
subst 7798 7936 7809 7959 7993
subst 7798 7809 7800 7935 7994
subst 7798 7800 1022 7806 7995
mp 7063 7797 7996
= 400 1516
imp 7998 89
all 7999
imp 8000 89
+ 1521 112
= 17 8002
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
imp 8001 8007
imp 8008 89
imp 8009 89
imp 1513 8010
imp 8011 89
imp 8012 89
imp 372 8013
imp 8014 89
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
all 8019
imp 8020 89
* 1514 112
s 8022
+ 8023 1
= 8024 2021
imp 8025 89
all 8026
imp 8027 89
+ 2026 8022
= 17 8029
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
imp 8028 8034
imp 8035 89
imp 8036 89
imp 2018 8037
imp 8038 89
imp 8039 89
imp 372 8040
imp 8041 89
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
imp 8021 8048
spec 1013 494 2805
spec 8049 17 8050
mp 1348 8051 2805
mp 7061 7997 8052
* 1321 112
s 8054
+ 8055 1
= 8056 1954
imp 8057 89
all 8058
imp 8059 89
+ 1959 8054
= 17 8061
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
imp 8060 8066
imp 8067 89
imp 8068 89
imp 1951 8069
imp 8070 89
imp 8071 89
imp 372 8072
imp 8073 89
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
imp 4007 8080
spec 1013 457 2805
spec 8081 5 8082
mp 1372 8083 2805
mp 7034 8053 8084
* 1187 112
s 8086
+ 8087 1
= 8088 2106
imp 8089 89
all 8090
imp 8091 89
+ 2111 8086
= 17 8093
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
imp 8092 8098
imp 8099 89
imp 8100 89
imp 2103 8101
imp 8102 89
imp 8103 89
imp 372 8104
imp 8105 89
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
all 8110
imp 8111 89
imp 3981 8112
spec 1013 240 2805
spec 8113 1 8114
mp 6884 8115 2805
mp 7007 8085 8116
* 6979 1120
* 8118 2047
= 8119 1
* 5 6976
* 8121 127
* 458 8122
* 1120 1
* 8124 112
* 241 8125
+ 8123 8126
* 17 1120
* 8128 240
* 1022 8129
* 6979 5
* 8131 127
* 458 8132
+ 8130 8133
= 8134 1
* 458 17
* 241 17
+ 8136 8137
* 1022 112
* 458 112
+ 8139 8140
* 193 112
= 8141 8142
= 1 902
= 1 7801
subst 8145 7799 494 2805 7929
refl 494
law 8147
subst 8144 494 7799 8146 8148
= 8141 1
* 17 240
* 17 457
+ 8151 8152
+ 17 8153
+ 17 8154
* 7800 17
* 7802 112
= 1 8157
= 8157 1
* 7809 17
+ 51 7814
* 8161 112
= 8162 1
* 51 17
* 7808 17
+ 8164 8165
* 51 112
* 7814 112
+ 8167 8168
= 8169 1
+ 17 8165
+ 112 8168
= 8172 113
= 8168 1
* 7807 17
+ 8164 8175
* 7813 112
+ 8167 8177
= 8178 1
+ 17 8175
+ 112 8177
= 8181 113
= 8177 1
* 240 17
* 457 17
+ 8184 8185
* 457 112
* 494 112
+ 8187 8188
= 8189 1
+ 8151 8185
* 112 457
+ 8192 8188
+ 8192 1
= 8193 8194
* 494 1
* 1 494
= 8196 8197
spec 66 457 2805
spec 8198 17 8199
refl 8191
law 8201
subst 8195 8185 8152 8200 8202
+ 1 8188
= 8189 8204
* 457 1
* 1 457
= 8206 8207
spec 66 240 2805
spec 8208 17 8209
refl 8186
law 8211
subst 8205 8184 8151 8210 8212
subst 8190 8191 8153 8203 8213
* 7813 1
+ 8206 8196
= 8215 8216
* 7849 1
+ 8196 59
= 8218 8219
all 8220
spec 80 240 2805
spec 8221 457 8222
spec 8217 17 8223
subst 8183 8186 8153 8214 8224
refl 8180
law 8226
subst 8182 8175 8153 8225 8227
+ 1 8177
= 8178 8229
spec 56 17 2805
refl 8176
law 8232
subst 8230 8164 17 8231 8233
subst 8179 8180 8154 8228 8234
* 7814 1
+ 55 8215
= 8236 8237
* 4458 1
+ 55 59
= 8239 8240
all 8241
spec 80 51 2805
spec 8242 7807 8243
spec 8238 17 8244
subst 8174 8176 8154 8235 8245
refl 8171
law 8247
subst 8173 8165 8154 8246 8248
+ 1 8168
= 8169 8250
refl 8166
law 8252
subst 8251 8164 17 8231 8253
subst 8170 8171 8155 8249 8254
* 8161 1
+ 55 8236
= 8256 8257
spec 8242 7808 8243
spec 8258 17 8259
subst 8163 8166 8155 8255 8260
* 1 112
= 8157 8262
refl 8156
law 8264
subst 8263 7800 7809 7934 8265
subst 8159 8160 8155 8261 8266
subst 8158 8156 8155 8267 8265
+ 17 8152
+ 17 8151
+ 8269 8270
* 112 494
+ 112 8272
+ 112 8192
+ 8273 8274
= 8275 1
+ 8152 8270
+ 17 8277
+ 8272 8274
+ 112 8279
= 8280 113
= 8279 1
+ 8152 8151
+ 17 8283
+ 8272 8192
+ 112 8285
= 8286 113
+ 8272 1
+ 1 8272
= 8288 8289
spec 15 8152 2805
spec 8290 8151 8291
refl 8284
law 8293
subst 8287 8283 8153 8292 8294
+ 8272 113
+ 112 8288
= 8296 8297
* 127 902
+ 8299 8
+ 8299 1
+ 5 8301
= 8300 8302
all 8303
spec 34 8152 2805
spec 8304 17 8305
spec 8298 8151 8306
subst 8282 8284 8154 8295 8307
refl 8278
law 8309
subst 8281 8277 8154 8308 8310
+ 8273 1
= 8312 8297
+ 127 5
+ 8314 1
+ 127 8
= 8315 8316
all 8317
spec 23 17 2805
spec 8318 8152 8319
spec 8313 8270 8320
subst 8276 8278 8155 8311 8321
+ 8269 8137
+ 8273 8140
= 8324 8312
= 8140 1
* 2831 17
* 2826 112
= 8328 1
+ 8164 8184
+ 8167 8187
= 8331 1
+ 17 8184
+ 112 8187
= 8334 113
refl 8333
law 8336
subst 8335 8184 8151 8210 8337
+ 1 8187
= 8331 8339
refl 8330
law 8341
subst 8340 8164 17 8231 8342
subst 8332 8333 8270 8338 8343
* 2826 1
+ 55 8206
= 8345 8346
spec 8242 240 8243
spec 8347 17 8348
subst 8329 8330 8270 8344 8349
= 8140 8262
refl 8137
law 8352
subst 8351 241 2831 7984 8353
subst 8326 8327 8270 8350 8354
refl 8323
law 8356
subst 8325 8137 8270 8355 8357
+ 1 8140
= 8141 8359
= 8139 1
* 2826 17
* 2859 112
= 8363 1
+ 8164 8185
+ 8167 8188
= 8366 1
+ 17 8185
+ 112 8188
= 8369 113
refl 8368
law 8371
subst 8370 8185 8152 8200 8372
= 8366 8204
refl 8365
law 8375
subst 8374 8164 17 8231 8376
subst 8367 8368 8269 8373 8377
* 2859 1
+ 55 8196
= 8379 8380
spec 8242 457 8243
spec 8381 17 8382
subst 8364 8365 8269 8378 8383
= 8139 8262
refl 8136
law 8386
subst 8385 458 2826 7927 8387
subst 8361 8362 8269 8384 8388
refl 8138
law 8390
subst 8360 8136 8269 8389 8391
subst 8150 8323 8271 8358 8392
subst 8150 8271 8155 8322 8393
subst 8150 8155 8156 8268 8394
subst 8143 7799 494 8149 8395
* 1022 1
+ 8397 8133
= 8398 8141
= 1 8129
+ 457 241
= 8401 494
imp 6173 1028
imp 2442 1152
imp 8404 89
imp 8405 89
imp 5568 8406
imp 8407 89
imp 8408 89
imp 6179 8409
imp 8410 89
imp 8411 89
all 8412
imp 8413 89
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
all 8418
imp 8419 89
imp 8420 89
all 8421
imp 8422 89
imp 6178 8423
imp 8424 89
imp 8403 8425
imp 8426 89
= 6300 902
imp 8428 89
all 8429
imp 8430 89
= 240 0
imp 8431 8432
= 2969 935
imp 8434 89
all 8435
imp 8436 89
= 2974 1084
* 59 935
= 8439 17
imp 8440 89
imp 1146 8441
imp 8442 89
imp 8443 89
imp 3011 8444
imp 8445 89
imp 8446 89
imp 6334 8447
imp 8448 89
imp 8449 89
imp 8438 8450
imp 8451 89
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
all 8462
imp 8463 89
imp 8437 8464
imp 8465 89
imp 8433 8466
imp 8467 89
+ 494 458
= 8469 902
= 2663 1516
imp 8471 89
all 8472
imp 8473 89
+ 1521 457
= 17 8475
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
imp 8474 8480
imp 8481 89
imp 8482 89
imp 1513 8483
imp 8484 89
imp 8485 89
imp 372 8486
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
* 70 240
= 8495 112
imp 7116 8496
imp 1348 8497
imp 8494 8498
imp 8470 8499
imp 8468 8500
= 7387 935
imp 8502 89
all 8503
imp 8504 89
= 457 0
imp 8505 8506
= 3525 1036
imp 8508 89
all 8509
imp 8510 89
= 3530 1047
= 1046 3651
imp 8513 89
all 8514
imp 8515 89
+ 3656 240
= 17 8517
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
imp 8516 8522
imp 8523 89
imp 8524 89
imp 3648 8525
imp 8526 89
imp 8527 89
imp 372 8528
imp 8529 89
imp 8530 89
all 8531
imp 8532 89
imp 8533 89
all 8534
imp 8535 89
* 59 1036
= 8537 17
imp 8538 89
imp 1146 8539
imp 8540 89
imp 8541 89
imp 3567 8542
imp 8543 89
imp 8544 89
imp 8536 8545
imp 8546 89
imp 8547 89
imp 8512 8548
imp 8549 89
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
all 8560
imp 8561 89
imp 8511 8562
imp 8563 89
imp 8507 8564
imp 8565 89
+ 902 1022
= 8567 935
= 1023 1087
imp 8569 89
all 8570
imp 8571 89
+ 1092 494
= 17 8573
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
imp 8572 8578
imp 8579 89
imp 8580 89
imp 1083 8581
imp 8582 89
imp 8583 89
imp 372 8584
imp 8585 89
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
all 8590
imp 8591 89
= 2314 127
imp 7243 8593
imp 1739 8594
imp 8592 8595
imp 8568 8596
imp 8566 8597
all 8598
= 7498 1036
imp 8600 89
all 8601
imp 8602 89
= 494 0
imp 8603 8604
= 3634 1179
imp 8606 89
all 8607
imp 8608 89
= 3639 1076
= 1046 3761
imp 8611 89
all 8612
imp 8613 89
+ 3766 240
= 17 8615
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
imp 8614 8620
imp 8621 89
imp 8622 89
imp 3758 8623
imp 8624 89
imp 8625 89
imp 372 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
all 8632
imp 8633 89
* 59 1179
= 8635 17
imp 8636 89
imp 1146 8637
imp 8638 89
imp 8639 89
imp 3676 8640
imp 8641 89
imp 8642 89
imp 8634 8643
imp 8644 89
imp 8645 89
imp 8610 8646
imp 8647 89
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
all 8655
imp 8656 89
imp 8657 89
all 8658
imp 8659 89
imp 8609 8660
imp 8661 89
imp 8605 8662
imp 8663 89
+ 935 1222
= 8665 1036
imp 7379 4025
imp 1112 8667
imp 1075 8668
imp 8666 8669
imp 8664 8670
all 8671
all 8672
= 7610 1179
imp 8674 89
all 8675
imp 8676 89
= 902 0
imp 8677 8678
= 3744 1084
imp 8680 89
all 8681
imp 8682 89
= 3749 1038
= 169 7505
imp 8685 89
all 8686
imp 8687 89
imp 8688 396
all 8689
all 8690
* 7258 5
s 8692
= 1046 8693
imp 8694 89
all 8695
imp 8696 89
* 1 8693
+ 8698 240
= 17 8699
imp 8700 89
all 8701
imp 8702 89
imp 8703 89
imp 8697 8704
imp 8705 89
imp 8706 89
imp 8691 8707
imp 8708 89
imp 8709 89
imp 372 8710
imp 8711 89
imp 8712 89
all 8713
imp 8714 89
imp 8715 89
all 8716
imp 8717 89
* 59 1084
= 8719 17
imp 8720 89
imp 1146 8721
imp 8722 89
imp 8723 89
imp 3786 8724
imp 8725 89
imp 8726 89
imp 8718 8727
imp 8728 89
imp 8729 89
imp 8684 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
all 8742
imp 8743 89
imp 8683 8744
imp 8745 89
imp 8679 8746
imp 8747 89
imp 1146 1148
imp 2442 8749
imp 5568 8750
imp 6179 8751
imp 8748 8752
all 8753
all 8754
all 8755
+ 1048 1
= 8757 1084
imp 8758 89
all 8759
imp 8760 89
imp 8761 1028
+ 1084 1
= 8763 1047
imp 8764 89
all 8765
imp 8766 89
+ 1038 112
= 8768 2976
= 169 7617
imp 8770 89
all 8771
imp 8772 89
imp 8773 396
all 8774
all 8775
* 7394 5
s 8777
= 1046 8778
imp 8779 89
all 8780
imp 8781 89
* 1 8778
+ 8783 240
= 17 8784
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
imp 8782 8789
imp 8790 89
imp 8791 89
imp 8776 8792
imp 8793 89
imp 8794 89
imp 372 8795
imp 8796 89
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
= 239 8693
imp 8804 89
all 8805
imp 8806 89
+ 8698 127
= 17 8808
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
imp 8807 8813
imp 8814 89
imp 8815 89
imp 8691 8816
imp 8817 89
imp 8818 89
imp 372 8819
imp 8820 89
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
imp 8827 1152
imp 8828 89
imp 8829 89
imp 8803 8830
imp 8831 89
imp 8832 89
imp 8769 8833
imp 8834 89
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
all 8842
imp 8843 89
imp 8844 89
all 8845
imp 8846 89
imp 8767 8847
imp 8848 89
imp 8762 8849
imp 8850 89
imp 3011 1252
imp 6334 8852
imp 8438 8853
imp 8851 8854
all 8855
all 8856
all 8857
all 8858
+ 2984 1
= 8860 457
imp 8861 89
all 8862
imp 8863 89
imp 8864 1028
= 1030 1076
imp 8866 89
all 8867
imp 8868 89
= 1035 3532
= 169 7723
imp 8871 89
all 8872
imp 8873 89
imp 8874 396
all 8875
all 8876
* 7506 5
s 8878
= 1046 8879
imp 8880 89
all 8881
imp 8882 89
* 1 8879
+ 8884 240
= 17 8885
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
imp 8883 8890
imp 8891 89
imp 8892 89
imp 8877 8893
imp 8894 89
imp 8895 89
imp 372 8896
imp 8897 89
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
all 8902
imp 8903 89
imp 8904 1155
imp 8905 89
imp 8906 89
imp 8870 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
imp 8869 8921
imp 8922 89
imp 8865 8923
imp 8924 89
= 1177 1047
imp 8536 1253
imp 8926 8927
imp 8925 8928
all 8929
all 8930
all 8931
all 8932
all 8933
spec 1262 494 2805
spec 8934 457 8935
spec 8859 127 8936
spec 8756 241 8937
spec 8673 17 8938
spec 8599 5 8939
spec 8501 6976 8940
mp 8427 8941 2805
= 8469 1
subst 8145 7799 7808 7931 7929
= 8469 2412
refl 8401
law 8946
subst 8945 241 2831 7984 8947
subst 8943 7939 7808 7954 8948
subst 8943 7808 7799 8944 8949
subst 8943 7799 494 2805 8950
mp 8402 8942 8951
mp 1348 8952 2805
mp 1372 8953 2805
mp 7007 8954 8116
refl 8122
law 8956
subst 8400 8122 17 8955 8957
* 458 1
+ 8139 8959
= 8960 8141
= 1 8132
= 7799 494
imp 6204 4022
imp 6235 4029
imp 8965 89
imp 8966 89
imp 5568 8967
imp 8968 89
imp 8969 89
imp 6211 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
imp 6209 8984
imp 8985 89
imp 8964 8986
imp 8987 89
= 6300 1222
imp 8989 89
all 8990
imp 8991 89
imp 8992 1028
= 5534 935
imp 8994 89
all 8995
imp 8996 89
= 7130 1084
imp 7155 1152
imp 8999 89
imp 9000 89
imp 6334 9001
imp 9002 89
imp 9003 89
imp 8998 9004
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
imp 9015 89
all 9016
imp 9017 89
imp 8997 9018
imp 9019 89
imp 8993 9020
imp 9021 89
= 7801 902
* 7117 127
= 9024 112
imp 3981 9025
imp 7061 9026
imp 8494 9027
imp 9023 9028
imp 9022 9029
= 7387 1187
imp 9031 89
all 9032
imp 9033 89
imp 9034 8432
= 6300 1036
imp 9036 89
all 9037
imp 9038 89
= 7256 1047
imp 7317 8444
imp 9041 89
imp 9042 89
imp 8536 9043
imp 9044 89
imp 9045 89
imp 9040 9046
imp 9047 89
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
all 9058
imp 9059 89
imp 9039 9060
imp 9061 89
imp 9035 9062
imp 9063 89
+ 1222 494
= 9065 935
= 1373 127
imp 4007 9067
imp 5435 9068
imp 8592 9069
imp 9066 9070
imp 9064 9071
all 9072
= 7498 1321
imp 9074 89
all 9075
imp 9076 89
imp 9077 8506
= 7387 1179
imp 9079 89
all 9080
imp 9081 89
= 7392 1076
imp 7453 8542
imp 9084 89
imp 9085 89
imp 8634 9086
imp 9087 89
imp 9088 89
imp 9083 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
all 9098
imp 9099 89
imp 9100 89
all 9101
imp 9102 89
imp 9082 9103
imp 9104 89
imp 9078 9105
imp 9106 89
+ 1187 902
= 9108 1036
imp 8021 2315
imp 6105 9110
imp 1075 9111
imp 9109 9112
imp 9107 9113
all 9114
all 9115
= 7610 1514
imp 9117 89
all 9118
imp 9119 89
imp 9120 8604
= 7498 1084
imp 9122 89
all 9123
imp 9124 89
= 7503 1038
imp 7565 8640
imp 9127 89
imp 9128 89
imp 8718 9129
imp 9130 89
imp 9131 89
imp 9126 9132
imp 9133 89
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
all 9138
imp 9139 89
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
all 9144
imp 9145 89
imp 9125 9146
imp 9147 89
imp 9121 9148
imp 9149 89
imp 1146 4025
imp 6235 9151
imp 5568 9152
imp 6211 9153
imp 9150 9154
all 9155
all 9156
all 9157
= 8757 1085
imp 9159 89
all 9160
imp 9161 89
imp 9162 1028
= 7610 1047
imp 9164 89
all 9165
imp 9166 89
= 7615 2976
imp 8803 7680
imp 9169 89
imp 9170 89
imp 9168 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
all 9183
imp 9184 89
imp 9167 9185
imp 9186 89
imp 9163 9187
imp 9188 89
imp 7155 1252
imp 6334 9190
imp 8998 9191
imp 9189 9192
all 9193
all 9194
all 9195
all 9196
spec 8934 458 8935
spec 9197 112 9198
spec 9158 240 9199
spec 9116 17 9200
spec 9073 1120 9201
spec 9030 1 9202
mp 8988 9203 2805
mp 8963 9204 2805
mp 1348 9205 2805
mp 7034 9206 8084
mp 6884 9207 2805
refl 8125
law 9209
subst 8962 8125 17 9208 9210
subst 8961 17 8125 9211 8391
subst 8399 17 8122 8958 9212
subst 8135 8138 6979 8396 9213
* 5 112
* 1 9215
* 112 240
* 5 9217
* 1 9218
* 240 457
* 112 9220
* 5 9221
* 1 9222
* 5 8192
* 1 9224
* 5 127
* 1 9226
* 127 240
* 5 9228
* 1 9229
* 127 9220
* 5 9231
* 1 9232
* 127 457
* 5 9234
* 1 9235
+ 9233 9236
+ 9230 9237
+ 9227 9238
+ 9225 9239
+ 9223 9240
+ 9219 9241
+ 9216 9242
= 1 8134
+ 9223 9225
+ 9219 9245
+ 9216 9246
+ 9239 9247
* 5 8151
* 17 9220
* 5 9250
* 457 494
* 240 9252
* 17 9253
* 5 9254
* 240 494
* 17 9256
* 5 9257
+ 9255 9258
+ 9251 9259
+ 9249 9260
* 17 127
* 5 9262
* 17 9234
* 5 9264
* 127 9252
* 17 9266
* 5 9267
* 127 494
* 17 9269
* 5 9270
+ 9268 9271
+ 9265 9272
+ 9263 9273
+ 9261 9274
= 9275 1
+ 9225 9238
+ 9223 9277
+ 9219 9278
+ 9216 9279
+ 9227 9280
+ 9271 9260
+ 9268 9282
+ 9265 9283
+ 9263 9284
+ 9249 9285
= 9286 1
+ 9227 9279
+ 9216 9288
+ 9249 9284
+ 9263 9290
+ 9263 1
= 9291 9292
= 9290 1
+ 9227 9278
+ 9219 9295
+ 9249 9283
+ 9265 9297
+ 9265 1
= 9298 9299
= 9297 1
+ 9227 9277
+ 9223 9302
+ 9249 9282
+ 9268 9304
+ 9268 1
= 9305 9306
+ 9271 1
+ 9249 9308
+ 9249 1
+ 9271 9310
= 9309 9311
* 17 8192
+ 9313 8
+ 9313 1
+ 5 9315
= 9314 9316
all 9317
spec 34 9227 2805
spec 9318 9225 9319
spec 9312 9238 9320
refl 9303
law 9322
subst 9307 9302 9240 9321 9323
+ 9249 9306
+ 9268 9310
= 9325 9326
spec 9318 9223 9319
spec 9327 9277 9328
subst 9301 9303 9241 9324 9329
refl 9296
law 9331
subst 9300 9295 9241 9330 9332
+ 9249 9299
+ 9265 9310
= 9334 9335
spec 9318 9219 9319
spec 9336 9278 9337
subst 9294 9296 9242 9333 9338
refl 9289
law 9340
subst 9293 9288 9242 9339 9341
+ 9249 9292
+ 9263 9310
= 9343 9344
spec 9318 9216 9319
spec 9345 9279 9346
subst 9287 9289 9243 9342 9347
+ 9238 9247
+ 9227 9349
+ 9260 9274
+ 9249 9351
= 9352 9310
= 9351 1
+ 9225 9237
+ 9223 9355
+ 9219 9356
+ 9216 9357
+ 9230 9358
+ 9271 9259
+ 9268 9360
+ 9265 9361
+ 9263 9362
+ 9251 9363
= 9364 1
+ 9230 9357
+ 9216 9366
+ 9251 9362
+ 9263 9368
= 9369 9292
= 9368 1
+ 9230 9356
+ 9219 9372
+ 9251 9361
+ 9265 9374
= 9375 9299
= 9374 1
+ 9230 9355
+ 9223 9378
+ 9251 9360
+ 9268 9380
= 9381 9306
+ 9251 9308
+ 9251 1
+ 9271 9384
= 9383 9385
* 112 9252
* 17 9387
+ 9388 8
+ 9388 1
+ 5 9390
= 9389 9391
all 9392
spec 34 9230 2805
spec 9393 9225 9394
spec 9386 9237 9395
refl 9379
law 9397
subst 9382 9378 9277 9396 9398
+ 9251 9306
+ 9268 9384
= 9400 9401
spec 9393 9223 9394
spec 9402 9355 9403
subst 9377 9379 9278 9399 9404
refl 9373
law 9406
subst 9376 9372 9278 9405 9407
+ 9251 9299
+ 9265 9384
= 9409 9410
spec 9393 9219 9394
spec 9411 9356 9412
subst 9371 9373 9279 9408 9413
refl 9367
law 9415
subst 9370 9366 9279 9414 9416
+ 9251 9292
+ 9263 9384
= 9418 9419
spec 9393 9216 9394
spec 9420 9357 9421
subst 9365 9367 9280 9417 9422
+ 9237 9247
+ 9230 9424
+ 9259 9274
+ 9251 9426
= 9427 9384
= 9426 1
+ 9225 9236
+ 9223 9430
+ 9219 9431
+ 9216 9432
+ 9233 9433
+ 9271 9258
+ 9268 9435
+ 9265 9436
+ 9263 9437
+ 9255 9438
= 9439 1
+ 9233 9432
+ 9216 9441
+ 9255 9437
+ 9263 9443
= 9444 9292
= 9443 1
+ 9233 9431
+ 9219 9447
+ 9255 9436
+ 9265 9449
= 9450 9299
= 9449 1
+ 9233 9430
+ 9223 9453
+ 9255 9435
+ 9268 9455
= 9456 9306
+ 9255 9308
+ 9255 1
+ 9271 9459
= 9458 9460
* 494 902
* 457 9462
* 112 9463
* 17 9464
+ 9465 8
+ 9465 1
+ 5 9467
= 9466 9468
all 9469
spec 34 9233 2805
spec 9470 9225 9471
spec 9461 9236 9472
refl 9454
law 9474
subst 9457 9453 9355 9473 9475
+ 9255 9306
+ 9268 9459
= 9477 9478
spec 9470 9223 9471
spec 9479 9430 9480
subst 9452 9454 9356 9476 9481
refl 9448
law 9483
subst 9451 9447 9356 9482 9484
+ 9255 9299
+ 9265 9459
= 9486 9487
spec 9470 9219 9471
spec 9488 9431 9489
subst 9446 9448 9357 9485 9490
refl 9442
law 9492
subst 9445 9441 9357 9491 9493
+ 9255 9292
+ 9263 9459
= 9495 9496
spec 9470 9216 9471
spec 9497 9432 9498
subst 9440 9442 9358 9494 9499
+ 9236 9247
+ 9233 9501
+ 9258 9274
+ 9255 9503
= 9504 9459
= 9503 1
+ 9236 9246
+ 9216 9507
+ 9258 9273
+ 9263 9509
= 9510 9292
= 9509 1
+ 9236 9245
+ 9219 9513
+ 9258 9272
+ 9265 9515
= 9516 9299
= 9515 1
+ 9236 9225
+ 9223 9519
+ 9258 9271
+ 9268 9521
= 9522 9306
+ 9258 1
+ 1 9258
= 9524 9525
spec 15 9236 2805
spec 9526 9225 9527
refl 9520
law 9529
subst 9523 9519 9430 9528 9530
+ 9258 9306
+ 9268 9524
= 9532 9533
* 457 902
* 112 9535
* 17 9536
+ 9537 8
+ 9537 1
+ 5 9539
= 9538 9540
all 9541
spec 34 9236 2805
spec 9542 9223 9543
spec 9534 9225 9544
subst 9518 9520 9431 9531 9545
refl 9514
law 9547
subst 9517 9513 9431 9546 9548
+ 9258 9299
+ 9265 9524
= 9550 9551
spec 9542 9219 9543
spec 9552 9245 9553
subst 9512 9514 9432 9549 9554
refl 9508
law 9556
subst 9511 9507 9432 9555 9557
+ 9258 9292
+ 9263 9524
= 9559 9560
spec 9542 9216 9543
spec 9561 9246 9562
subst 9506 9508 9433 9558 9563
refl 9502
law 9565
subst 9505 9501 9433 9564 9566
+ 9259 1
+ 9255 9524
= 9568 9569
+ 9465 5
+ 9571 1
= 9572 9466
all 9573
spec 23 9233 2805
spec 9574 9236 9575
spec 9570 9247 9576
subst 9429 9502 9434 9567 9577
subst 9429 9434 9358 9500 9578
refl 9425
law 9580
subst 9428 9424 9358 9579 9581
+ 9260 1
+ 9251 9568
= 9583 9584
+ 9388 5
+ 9586 1
= 9587 9389
all 9588
spec 23 9230 2805
spec 9589 9237 9590
spec 9585 9247 9591
subst 9354 9425 9359 9582 9592
subst 9354 9359 9280 9423 9593
refl 9350
law 9595
subst 9353 9349 9280 9594 9596
+ 9261 1
+ 9249 9583
= 9598 9599
+ 9313 5
+ 9601 1
= 9602 9314
all 9603
spec 23 9227 2805
spec 9604 9238 9605
spec 9600 9247 9606
subst 9276 9350 9281 9597 9607
subst 9276 9281 9243 9348 9608
+ 9239 8126
+ 9261 8133
= 9611 9598
= 8133 1
+ 9216 9225
* 2831 9614
+ 9263 9271
* 2826 9616
= 9617 1
+ 9219 9223
+ 9614 9619
+ 9265 9268
+ 9616 9621
= 9622 1
+ 9225 9619
+ 9216 9624
+ 9271 9621
+ 9263 9626
= 9627 9292
= 9626 1
+ 9225 9223
+ 9219 9630
+ 9271 9268
+ 9265 9632
= 9633 9299
+ 1 9271
= 9308 9635
spec 15 9225 2805
spec 9636 9223 9637
refl 9631
law 9639
subst 9634 9630 9245 9638 9640
+ 9271 9299
+ 9265 9308
= 9642 9643
* 240 902
* 112 9645
* 17 9646
+ 9647 8
+ 9647 1
+ 5 9649
= 9648 9650
all 9651
spec 34 9225 2805
spec 9652 9219 9653
spec 9644 9223 9654
subst 9629 9631 9246 9641 9655
refl 9625
law 9657
subst 9628 9624 9246 9656 9658
+ 9616 1
+ 9263 9308
= 9660 9661
* 17 9217
+ 9663 5
+ 9664 1
+ 9663 8
= 9665 9666
all 9667
spec 23 9216 2805
spec 9668 9225 9669
spec 9662 9619 9670
subst 9623 9625 9247 9659 9671
* 51 9614
* 240 9614
+ 9673 9674
* 51 9616
* 457 9616
+ 9676 9677
= 9678 1
+ 9614 9674
+ 9616 9677
= 9681 9660
= 9677 1
* 240 9216
* 240 9225
+ 9684 9685
* 457 9263
* 457 9271
+ 9687 9688
= 9689 1
+ 9219 9685
+ 9265 9688
= 9692 9299
= 9688 1
* 240 9224
* 1 9695
* 457 9270
* 5 9697
= 9698 59
= 9697 1
* 240 8192
* 5 9701
* 457 9269
* 17 9703
= 9704 70
= 9703 1
* 9217 457
* 9234 1
* 127 8206
= 9708 9709
* 240 5
* 9711 1
* 240 59
= 9712 9713
all 9714
spec 86 112 2805
spec 9715 240 9716
spec 9710 457 9717
* 240 112
* 9719 457
* 457 127
* 9721 494
= 9722 8197
spec 8208 112 8209
refl 9720
law 9725
subst 9723 9719 9217 9724 9726
= 1 9722
* 9721 1
* 457 4019
= 9729 9730
* 494 5
* 9732 1
* 494 59
= 9733 9734
all 9735
spec 86 240 2805
spec 9736 112 9737
spec 9731 457 9738
subst 9728 9720 9701 9739 9726
subst 9706 9720 9707 9727 9740
subst 9706 9707 9221 9718 9741
refl 9702
law 9743
subst 9705 9701 9221 9742 9744
* 5 240
* 9746 8192
* 8152 1
* 17 8206
= 9748 9749
* 148 1
* 112 59
= 9751 9752
all 9753
spec 86 5 2805
spec 9754 240 9755
spec 9750 8192 9756
* 9711 8192
* 8185 9269
* 1 9269
= 9759 9760
spec 8208 5 8209
refl 9758
law 9763
subst 9761 9711 9746 9762 9764
= 1 9759
* 8185 1
* 457 70
= 9767 9768
spec 9736 5 9737
spec 9769 8192 9770
subst 9766 9758 9695 9771 9764
subst 9700 9758 9747 9765 9772
subst 9700 9747 9702 9757 9773
subst 9700 9702 9222 9745 9774
refl 9696
law 9776
subst 9699 9695 9222 9775 9777
* 1 240
* 9779 9224
* 5 457
* 9781 1
* 5 8206
= 9782 9783
spec 86 1 2805
spec 85 240 9785
spec 9784 9224 9786
* 240 1
* 9788 9224
* 457 5
* 9790 9270
* 1 9270
= 9791 9792
spec 8208 1 8209
refl 9789
law 9795
subst 9793 9788 9779 9794 9796
= 1 9791
* 9790 1
* 457 59
= 9799 9800
spec 9736 1 9737
spec 9801 9224 9802
subst 9798 9789 9685 9803 9796
subst 9694 9789 9780 9797 9804
subst 9694 9780 9696 9787 9805
subst 9694 9696 9223 9778 9806
refl 9691
law 9808
subst 9693 9685 9223 9807 9809
+ 1 9688
= 9689 9811
= 9687 1
* 240 9215
* 1 9814
* 457 9262
* 5 9816
= 9817 59
= 9816 1
* 5 9719
* 17 9721
= 9821 70
refl 9820
law 9823
subst 9822 9719 9217 9724 9824
* 9746 112
spec 9750 112 9756
* 9711 112
* 8185 127
* 1 127
= 9829 9830
refl 9828
law 9832
subst 9831 9711 9746 9762 9833
= 1 9829
spec 9769 112 9770
subst 9835 9828 9814 9836 9833
subst 9819 9828 9826 9834 9837
subst 9819 9826 9820 9827 9838
subst 9819 9820 9218 9825 9839
refl 9815
law 9841
subst 9818 9814 9218 9840 9842
* 9779 9215
spec 9784 9215 9786
* 9788 9215
* 9790 9262
* 1 9262
= 9847 9848
refl 9846
law 9850
subst 9849 9788 9779 9794 9851
= 1 9847
spec 9801 9215 9802
subst 9853 9846 9684 9854 9851
subst 9813 9846 9844 9852 9855
subst 9813 9844 9815 9845 9856
subst 9813 9815 9219 9843 9857
refl 9686
law 9859
subst 9812 9684 9219 9858 9860
subst 9690 9691 9619 9810 9861
* 457 9292
+ 9687 8206
= 9863 9864
* 494 8
+ 9732 8196
= 9866 9867
all 9868
spec 74 240 2805
spec 9869 9216 9870
spec 9865 9225 9871
subst 9683 9686 9619 9862 9872
refl 9680
law 9874
subst 9682 9674 9619 9873 9875
+ 1 9677
= 9678 9877
= 9676 1
* 51 9216
* 51 9225
+ 9880 9881
* 51 9263
* 51 9271
+ 9883 9884
= 9885 1
+ 9216 9881
+ 9263 9884
= 9888 9292
spec 56 9225 2805
refl 9887
law 9891
subst 9889 9881 9225 9890 9892
+ 1 9884
= 9885 9894
spec 56 9216 2805
refl 9882
law 9897
subst 9895 9880 9216 9896 9898
subst 9886 9887 9614 9893 9899
* 51 9292
+ 9883 55
= 9901 9902
* 51 8
+ 358 55
= 9904 9905
all 9906
spec 74 51 2805
spec 9907 9216 9908
spec 9903 9225 9909
subst 9879 9882 9614 9900 9910
refl 9675
law 9912
subst 9878 9673 9614 9911 9913
subst 9679 9680 9620 9876 9914
spec 8347 9614 8348
subst 9618 9675 9620 9915 9916
subst 9618 9620 9247 9672 9917
* 2831 8125
* 2826 8132
= 9920 8345
= 8132 1
* 1 9781
+ 64 9923
* 9924 112
* 5 17
* 17 494
* 5 9927
+ 9926 9928
* 9929 127
= 9930 1
* 64 112
* 9923 112
+ 9932 9933
* 9926 127
* 9928 127
+ 9935 9936
= 9937 1
+ 9216 9933
+ 9263 9936
= 9940 9292
= 9936 1
* 9781 112
* 1 9943
* 9927 127
* 5 9945
= 9946 59
= 9945 1
* 5 8187
* 494 127
* 17 9950
= 9951 70
spec 8198 112 8199
refl 9949
law 9954
subst 9952 8187 8192 9953 9955
* 9927 1
* 17 8196
= 9957 9958
spec 9754 457 9755
spec 9959 112 9960
subst 9948 9949 9224 9956 9961
refl 9944
law 9963
subst 9947 9943 9224 9962 9964
* 9928 1
* 5 9957
= 9966 9967
spec 85 9781 9785
spec 9968 112 9969
subst 9942 9944 9225 9965 9970
refl 9939
law 9972
subst 9941 9933 9225 9971 9973
+ 1 9936
= 9937 9975
* 9926 1
* 5 70
= 9977 9978
spec 85 5 9785
spec 9979 112 9980
refl 9934
law 9982
subst 9976 9932 9216 9981 9983
subst 9938 9939 9614 9974 9984
* 9929 1
+ 9977 9966
= 9986 9987
* 17 112
+ 9989 5
* 9990 1
* 9989 1
+ 9992 59
= 9991 9993
all 9994
spec 80 64 2805
spec 9995 9923 9996
spec 9988 112 9997
subst 9931 9934 9614 9985 9998
= 8132 9830
= 8131 1
+ 5 9781
* 10002 1
+ 17 9927
* 10004 5
= 10005 1
+ 59 9782
* 9927 5
+ 69 10008
= 10009 1
+ 64 9782
+ 9926 10008
+ 9926 1
= 10012 10013
= 10008 1
* 5 8207
* 5 494
* 17 10017
= 10018 1
* 64 457
spec 9979 457 9980
* 69 494
= 10022 8197
* 1 17
= 70 10024
spec 66 5 2805
spec 10025 1 10026
refl 2314
law 10028
subst 10023 59 64 10027 10029
= 1 10022
spec 9754 1 9755
spec 84 457 10032
subst 10031 2314 10016 10033 10029
subst 10019 2314 10020 10030 10034
subst 10019 10020 9923 10021 10035
* 17 9732
= 10037 70
spec 8198 1 8199
refl 9783
law 10040
subst 10038 8206 8207 10039 10041
spec 9959 1 9960
subst 10015 9783 10016 10042 10043
subst 10015 10016 9923 10036 10044
refl 10011
law 10046
subst 10014 9782 9923 10045 10047
+ 1 10008
= 10009 10049
refl 10007
law 10051
subst 10050 59 64 10027 10052
subst 10010 10011 9924 10048 10053
* 10004 1
+ 70 9957
= 10055 10056
* 135 1
+ 601 59
= 10058 10059
all 10060
spec 80 5 2805
spec 10061 9781 10062
spec 10057 1 10063
subst 10006 10007 9924 10054 10064
= 8131 64
= 6979 1
* 2826 5
* 2859 17
= 10069 1
+ 358 9790
* 494 17
+ 8164 10072
= 10073 1
+ 5 9790
+ 17 10072
= 10076 25
spec 8198 5 8199
refl 10075
law 10079
subst 10077 9790 9781 10078 10080
+ 1 10072
= 10073 10082
spec 56 5 2805
refl 10071
law 10085
subst 10083 358 5 10084 10086
subst 10074 10075 10002 10081 10087
spec 8381 5 8382
subst 10070 10071 10002 10088 10089
= 6979 10024
refl 1120
law 10092
subst 10091 458 2826 7927 10093
subst 10067 10068 10002 10090 10094
refl 8124
law 10096
subst 10066 1120 10002 10095 10097
subst 10001 10003 9924 10065 10098
subst 10000 8124 9924 10099 9210
subst 9922 9925 9614 9999 10100
refl 9919
law 10102
subst 9921 8125 9614 10101 10103
* 1 8132
= 8133 10105
refl 8126
law 10107
subst 10106 241 2831 7984 10108
subst 9613 9919 9615 10104 10109
subst 9613 9615 9247 9918 10110
refl 9610
law 10112
subst 9612 8126 9247 10111 10113
+ 1 8133
= 8134 10115
= 8130 1
+ 9227 9230
* 2826 10118
+ 9249 9251
* 2859 10120
= 10121 1
+ 10118 9237
+ 10120 1
+ 9249 9384
= 10124 10125
spec 9604 9230 9605
spec 10126 9237 10127
* 51 10118
* 457 10118
+ 10129 10130
* 51 10120
* 494 10120
+ 10132 10133
= 10134 1
+ 10118 10130
+ 10120 10133
= 10137 10124
= 10133 1
+ 9236 9233
spec 9526 9233 9527
* 457 9227
* 457 9230
+ 10142 10143
* 494 9249
* 494 9251
+ 10145 10146
= 10147 1
+ 9236 10143
+ 9258 10146
= 10150 9524
= 10146 1
* 457 9229
* 1 10153
* 494 9250
* 5 10155
= 10156 59
= 10155 1
* 457 9228
* 5 10159
* 494 9220
* 17 10161
= 10162 70
= 10161 1
* 457 240
* 127 10165
* 494 457
* 240 10167
= 10168 9788
spec 8198 240 8199
refl 10166
law 10171
subst 10169 10165 9220 10170 10172
* 9234 240
* 9256 1
* 240 8196
= 10175 10176
all 9801
spec 86 127 2805
spec 10178 457 10179
spec 10177 240 10180
* 9721 240
* 494 240
* 10183 457
= 10184 8207
spec 8198 127 8199
refl 10182
law 10187
subst 10185 9721 9234 10186 10188
= 1 10184
* 10183 1
* 494 9788
= 10191 10192
* 902 5
* 10194 1
* 902 59
= 10195 10196
all 10197
spec 86 457 2805
spec 10198 127 10199
spec 10193 240 10200
subst 10190 10182 10159 10201 10188
subst 10164 10182 10174 10189 10202
subst 10164 10174 10166 10181 10203
subst 10164 10166 9231 10173 10204
refl 10160
law 10206
subst 10163 10159 9231 10205 10207
* 9781 9228
spec 9959 9228 9960
* 9790 9228
* 10072 9220
* 1 9220
= 10212 10213
refl 10211
law 10215
subst 10214 9790 9781 10078 10216
= 1 10212
* 10072 1
* 494 70
= 10219 10220
spec 10198 5 10199
spec 10221 9228 10222
subst 10218 10211 10153 10223 10216
subst 10158 10211 10209 10217 10224
subst 10158 10209 10160 10210 10225
subst 10158 10160 9232 10208 10226
refl 10154
law 10228
subst 10157 10153 9232 10227 10229
* 8207 9229
* 10017 1
* 5 8196
= 10232 10233
spec 85 457 9785
spec 10234 9229 10235
* 8206 9229
* 9732 9250
* 1 9250
= 10238 10239
refl 10237
law 10241
subst 10240 8206 8207 10039 10242
= 1 10238
spec 10198 1 10199
spec 9735 9229 10245
subst 10244 10237 10143 10246 10242
subst 10152 10237 10231 10243 10247
subst 10152 10231 10154 10236 10248
subst 10152 10154 9233 10230 10249
refl 10149
law 10251
subst 10151 10143 9233 10250 10252
+ 1 10146
= 10147 10254
= 10145 1
* 457 9226
* 1 10257
* 494 8151
* 5 10259
= 10260 59
= 10259 1
* 5 9721
* 17 10183
= 10264 70
refl 10263
law 10266
subst 10265 9721 9234 10186 10267
* 9781 127
spec 9959 127 9960
* 9790 127
* 10072 240
= 10272 9779
refl 10271
law 10274
subst 10273 9790 9781 10078 10275
= 1 10272
spec 10221 127 10222
subst 10277 10271 10257 10278 10275
subst 10262 10271 10269 10276 10279
subst 10262 10269 10263 10270 10280
subst 10262 10263 9235 10268 10281
refl 10258
law 10283
subst 10261 10257 9235 10282 10284
* 8207 9226
spec 10234 9226 10235
* 8206 9226
* 9732 8151
* 1 8151
= 10289 10290
refl 10288
law 10292
subst 10291 8206 8207 10039 10293
= 1 10289
spec 9735 9226 10245
subst 10295 10288 10142 10296 10293
subst 10256 10288 10286 10294 10297
subst 10256 10286 10258 10287 10298
subst 10256 10258 9236 10285 10299
refl 10144
law 10301
subst 10255 10142 9236 10300 10302
subst 10148 10149 10140 10253 10303
* 494 9310
+ 10145 8196
= 10305 10306
* 902 8
* 902 1
+ 10194 10309
= 10308 10310
all 10311
spec 74 457 2805
spec 10312 9227 10313
spec 10307 9230 10314
subst 10139 10144 10140 10304 10315
subst 10139 10140 9237 10141 10316
refl 10136
law 10318
subst 10138 10130 9237 10317 10319
+ 1 10133
= 10134 10321
= 10132 1
* 51 9227
* 51 9230
+ 10324 10325
* 51 9249
* 51 9251
+ 10327 10328
= 10329 1
+ 9227 10325
+ 9249 10328
= 10332 9310
spec 56 9230 2805
refl 10331
law 10335
subst 10333 10325 9230 10334 10336
+ 1 10328
= 10329 10338
spec 56 9227 2805
refl 10326
law 10341
subst 10339 10324 9227 10340 10342
subst 10330 10331 10118 10337 10343
* 51 9310
+ 10327 55
= 10345 10346
spec 9907 9227 9908
spec 10347 9230 10348
subst 10323 10326 10118 10344 10349
refl 10131
law 10351
subst 10322 10129 10118 10350 10352
subst 10135 10136 10123 10320 10353
spec 8381 10118 8382
subst 10122 10131 10123 10354 10355
subst 10122 10123 9239 10128 10356
* 2826 8122
* 2859 8129
= 10359 8379
= 8129 1
* 1 9746
+ 64 10362
* 10363 127
* 5 8152
+ 9926 10365
* 10366 240
= 10367 1
* 64 127
* 10362 127
+ 10369 10370
* 9926 240
* 10365 240
+ 10372 10373
= 10374 1
+ 9227 10370
+ 9249 10373
= 10377 9310
= 10373 1
* 9746 127
* 1 10380
* 8152 240
* 5 10382
= 10383 59
= 10382 1
* 240 127
* 5 10386
* 17 10165
= 10388 70
spec 8208 127 8209
refl 10387
law 10391
subst 10389 10386 9228 10390 10392
spec 9750 127 9756
subst 10385 10387 9229 10393 10394
refl 10381
law 10396
subst 10384 10380 9229 10395 10397
* 10365 1
* 5 9748
= 10399 10400
spec 85 9746 9785
spec 10401 127 10402
subst 10379 10381 9230 10398 10403
refl 10376
law 10405
subst 10378 10370 9230 10404 10406
+ 1 10373
= 10374 10408
spec 9979 127 9980
refl 10371
law 10411
subst 10409 10369 9227 10410 10412
subst 10375 10376 10118 10407 10413
* 10366 1
+ 9977 10399
= 10415 10416
spec 9995 10362 9996
spec 10417 127 10418
subst 10368 10371 10118 10414 10419
= 8129 9779
= 8128 1
+ 1 9779
* 5 10423
* 17 10002
= 10425 1
* 5 9779
+ 59 10427
* 17 9781
+ 69 10429
= 10430 1
+ 64 10427
+ 9926 10429
= 10433 10013
= 10429 1
* 64 240
spec 9979 240 9980
* 69 457
= 10438 8207
refl 1373
law 10440
subst 10439 59 64 10027 10441
= 1 10438
spec 84 240 10032
subst 10443 1373 10427 10444 10441
subst 10435 1373 10436 10442 10445
subst 10435 10436 10362 10437 10446
refl 10432
law 10448
subst 10434 10427 10362 10447 10449
+ 1 10429
= 10430 10451
refl 10428
law 10453
subst 10452 59 64 10027 10454
subst 10431 10432 10363 10450 10455
* 112 8
+ 148 601
= 10457 10458
all 10459
spec 74 5 2805
spec 10460 1 10461
spec 72 9779 10462
subst 10426 10428 10363 10456 10463
= 8128 70
= 1120 1
* 2831 1
= 10068 1
+ 55 9788
= 10071 1
+ 1 9788
= 10075 8
refl 10471
law 10473
subst 10472 9788 9779 9794 10474
+ 1 9790
= 10071 10476
spec 56 1 2805
refl 10469
law 10479
subst 10477 55 1 10478 10480
subst 10470 10471 10423 10475 10481
spec 8347 1 8348
subst 10468 10469 10423 10482 10483
= 1120 64
refl 6976
law 10486
subst 10485 241 2831 7984 10487
subst 10466 10467 10423 10484 10488
refl 8121
law 10490
subst 10465 6976 10423 10489 10491
subst 10422 10424 10363 10464 10492
subst 10421 8121 10363 10493 8957
subst 10361 10364 10118 10420 10494
refl 10358
law 10496
subst 10360 8122 10118 10495 10497
* 1 8129
= 8130 10499
refl 8123
law 10501
subst 10500 458 2826 7927 10502
subst 10117 10358 10119 10498 10503
subst 10117 10119 9239 10357 10504
refl 8127
law 10506
subst 10116 8123 9239 10505 10507
subst 8135 9610 9248 10114 10508
subst 8135 9248 9243 9609 10509
subst 9244 8127 9243 10510 10507
* 5 9220
* 1 10512
+ 10513 9923
+ 10362 10514
+ 64 10515
+ 112 127
* 10516 10517
* 17 9252
* 5 10519
+ 10520 9928
+ 10365 10521
+ 9926 10522
+ 127 240
* 10523 10524
= 10525 1
+ 9216 9227
+ 10527 9279
+ 9263 9249
+ 10529 9284
= 10530 1
+ 10529 1
= 10532 9344
spec 9668 9227 9669
spec 10533 9279 10534
subst 10531 9289 9243 9342 10535
* 64 10517
* 10515 10517
+ 10537 10538
* 9926 10524
* 10522 10524
+ 10540 10541
= 10542 1
+ 10527 10538
+ 10529 10541
= 10545 10532
= 10541 1
+ 9219 9230
+ 10548 9356
+ 9265 9251
+ 10550 9361
= 10551 1
+ 10550 1
= 10553 9410
* 112 9256
* 17 10555
+ 10556 5
+ 10557 1
+ 10556 8
= 10558 10559
all 10560
spec 23 9219 2805
spec 10561 9230 10562
spec 10554 9356 10563
subst 10552 9373 9279 9408 10564
* 10362 10517
* 10514 10517
+ 10566 10567
* 10365 10524
* 10521 10524
+ 10569 10570
= 10571 1
+ 10548 10567
+ 10550 10570
= 10574 10553
= 10570 1
+ 9223 9233
+ 10577 9430
+ 9268 9255
+ 10579 9435
= 10580 1
+ 10579 1
= 10582 9478
* 240 9462
* 112 10584
* 17 10585
+ 10586 5
+ 10587 1
+ 10586 8
= 10588 10589
all 10590
spec 23 9223 2805
spec 10591 9233 10592
spec 10583 9430 10593
subst 10581 9454 9356 9476 10594
* 10513 10517
* 9923 10517
+ 10596 10597
* 10520 10524
* 9928 10524
+ 10599 10600
= 10601 1
+ 10577 10597
+ 10579 10600
= 10604 10582
= 10600 1
* 9923 127
+ 9933 10607
* 9928 240
+ 9936 10609
= 10610 1
+ 9225 10607
+ 9271 10609
= 10613 9308
= 10609 1
* 1 10269
* 9927 240
* 5 10617
= 10618 59
= 10617 1
subst 10620 10263 9235 10268 10270
refl 10616
law 10622
subst 10619 10269 9235 10621 10623
spec 9968 127 9969
subst 10615 10616 9236 10624 10625
refl 10612
law 10627
subst 10614 10607 9236 10626 10628
+ 1 10609
= 10610 10630
refl 10608
law 10632
subst 10631 9933 9225 9971 10633
subst 10611 10612 9430 10629 10634
* 9928 128
+ 9936 9966
= 10636 10637
* 112 902
* 17 10639
* 10640 8
* 10640 5
* 10640 1
+ 10642 10643
= 10641 10644
all 10645
spec 74 9923 2805
spec 10646 112 10647
spec 10638 127 10648
subst 10606 10608 9430 10635 10649
refl 10603
law 10651
subst 10605 10597 9430 10650 10652
+ 1 10600
= 10601 10654
= 10599 1
* 10513 112
* 10513 127
+ 10657 10658
* 10520 127
* 10520 240
+ 10660 10661
= 10662 1
+ 9223 10658
+ 9268 10661
= 10665 9306
= 10661 1
* 10512 127
* 1 10668
* 10519 240
* 5 10670
= 10671 59
= 10670 1
* 9220 127
* 5 10674
* 9252 240
* 17 10676
= 10677 70
= 10676 1
* 240 9234
* 457 9256
= 10681 1
* 9228 457
* 9220 1
* 240 8206
= 10684 10685
spec 10178 240 10179
spec 10686 457 10687
* 10386 457
* 10165 494
= 10690 8197
refl 10689
law 10692
subst 10691 10386 9228 10390 10693
= 1 10690
* 10165 1
* 457 9788
= 10696 10697
spec 9736 127 9737
spec 10698 457 10699
subst 10695 10689 10680 10700 10693
subst 10682 10689 10683 10694 10701
subst 10682 10683 9231 10688 10702
* 240 9721
* 457 10183
= 10705 8206
refl 10704
law 10707
subst 10706 9721 9234 10186 10708
* 9252 1
* 457 8196
= 10710 10711
spec 9736 457 9737
spec 10712 127 10713
subst 10679 10704 10680 10709 10714
subst 10679 10680 9231 10703 10715
refl 10675
law 10717
subst 10678 10674 9231 10716 10718
* 10519 1
* 17 10710
= 10720 10721
spec 9754 9220 9755
spec 10722 127 10723
subst 10673 10675 9232 10719 10724
refl 10669
law 10726
subst 10672 10668 9232 10725 10727
* 10520 1
* 5 10720
= 10729 10730
spec 85 10512 9785
spec 10731 127 10732
subst 10667 10669 9233 10728 10733
refl 10664
law 10735
subst 10666 10658 9233 10734 10736
+ 1 10661
= 10662 10738
= 10660 1
* 10512 112
* 1 10741
* 10519 127
* 5 10743
= 10744 59
= 10743 1
* 9220 112
* 5 10747
* 9252 127
* 17 10749
= 10750 70
= 10749 1
* 240 8187
* 457 9950
= 10754 8206
refl 10753
law 10756
subst 10755 8187 8192 9953 10757
spec 10712 112 10713
subst 10752 10753 9701 10758 10759
subst 10752 9701 9221 9742 10760
refl 10748
law 10762
subst 10751 10747 9221 10761 10763
spec 10722 112 10723
subst 10746 10748 9222 10764 10765
refl 10742
law 10767
subst 10745 10741 9222 10766 10768
spec 10731 112 10732
subst 10740 10742 9223 10769 10770
refl 10659
law 10772
subst 10739 10657 9223 10771 10773
subst 10663 10664 10577 10737 10774
* 10520 128
+ 10660 10729
= 10776 10777
* 112 9462
* 17 10779
* 10780 8
* 10780 5
* 10780 1
+ 10782 10783
= 10781 10784
all 10785
spec 74 10513 2805
spec 10786 112 10787
spec 10778 127 10788
subst 10656 10659 10577 10775 10789
refl 10598
law 10791
subst 10655 10596 10577 10790 10792
subst 10602 10603 10578 10653 10793
* 10521 1
+ 10729 9966
= 10795 10796
+ 10780 5
* 10798 1
+ 10783 59
= 10799 10800
all 10801
spec 80 10513 2805
spec 10802 9923 10803
spec 10797 10517 10804
subst 10576 10598 10578 10794 10805
subst 10576 10578 9356 10595 10806
refl 10573
law 10808
subst 10575 10567 9356 10807 10809
+ 1 10570
= 10571 10811
= 10569 1
* 10362 112
+ 10814 10370
* 10365 127
+ 10816 10373
= 10817 1
+ 9219 10370
+ 9265 10373
= 10820 9299
refl 10819
law 10822
subst 10821 10370 9230 10404 10823
= 10817 10408
= 10816 1
* 1 9826
* 8152 127
* 5 10828
= 10829 59
= 10828 1
subst 10831 9820 9218 9825 9827
refl 10827
law 10833
subst 10830 9826 9218 10832 10834
spec 10401 112 10402
subst 10826 10827 9219 10835 10836
refl 10815
law 10838
subst 10825 10814 9219 10837 10839
subst 10818 10819 10548 10824 10840
* 10365 128
+ 10816 10399
= 10842 10843
* 17 8272
* 10845 8
* 10845 5
* 10845 1
+ 10847 10848
= 10846 10849
all 10850
spec 74 10362 2805
spec 10851 112 10852
spec 10844 127 10853
subst 10813 10815 10548 10841 10854
refl 10568
law 10856
subst 10812 10566 10548 10855 10857
subst 10572 10573 10549 10810 10858
* 10522 1
+ 10399 10795
= 10860 10861
+ 10845 5
* 10863 1
+ 10848 59
= 10864 10865
all 10866
spec 80 10362 2805
spec 10867 10514 10868
spec 10862 10517 10869
subst 10547 10568 10549 10859 10870
subst 10547 10549 9279 10565 10871
refl 10544
law 10873
subst 10546 10538 9279 10872 10874
+ 1 10541
= 10542 10876
= 10540 1
+ 9932 10369
+ 9935 10372
= 10880 1
+ 9216 10369
+ 9263 10372
= 10883 9292
refl 10882
law 10885
subst 10884 10369 9227 10410 10886
+ 1 10372
= 10880 10888
refl 10879
law 10890
subst 10889 9932 9216 9981 10891
subst 10881 10882 10527 10887 10892
* 9926 128
+ 9935 9977
= 10894 10895
* 9989 8
* 9989 5
+ 10898 9992
= 10897 10899
all 10900
spec 74 64 2805
spec 10901 112 10902
spec 10896 127 10903
subst 10878 10879 10527 10893 10904
refl 10539
law 10906
subst 10877 10537 10527 10905 10907
subst 10543 10544 10528 10875 10908
* 10523 1
+ 9977 10860
= 10910 10911
spec 9995 10515 9996
spec 10912 10517 10913
subst 10526 10539 10528 10909 10914
subst 10526 10528 9243 10536 10915
* 10516 1613
* 10523 2047
= 10918 10910
+ 1 240
= 1709 10920
spec 15 127 2805
spec 10921 112 10922
refl 10917
law 10924
subst 10919 1613 10517 10923 10925
* 1 2047
= 8119 10927
= 8118 1
* 10002 10423
* 10004 10002
= 10931 1
+ 10363 10514
+ 10366 1
+ 10365 1
+ 9926 10935
= 10934 10936
+ 9990 1
+ 9989 8
= 10938 10939
all 10940
spec 23 64 2805
spec 10941 10362 10942
spec 10937 10514 10943
* 9781 10423
+ 10424 10945
* 9927 10002
+ 10425 10947
= 10948 1
+ 10363 10945
+ 10366 10947
= 10951 10934
= 10947 1
+ 9923 10513
+ 9928 1
+ 1 9928
= 10955 10956
spec 15 9923 2805
spec 10957 10513 10958
* 9781 9779
+ 9782 10960
* 9927 9781
+ 10008 10962
= 10963 1
+ 9923 10960
+ 9928 10962
= 10966 10955
= 10962 1
* 5 10213
* 5 9252
* 17 10970
= 10971 1
* 64 9220
spec 9979 9220 9980
* 59 9220
* 69 9252
* 1 9252
= 10976 10977
refl 10975
law 10979
subst 10978 59 64 10027 10980
= 1 10976
spec 84 9220 10032
subst 10982 10975 10969 10983 10980
subst 10972 10975 10973 10981 10984
subst 10972 10973 10513 10974 10985
* 457 9779
* 5 10987
* 494 9781
* 17 10989
= 10990 70
= 10989 1
* 1 10165
* 5 10167
= 10994 59
refl 10993
law 10996
subst 10995 10165 9220 10170 10997
* 8207 240
spec 10234 240 10235
* 8206 240
* 9732 457
= 11002 8207
refl 11001
law 11004
subst 11003 8206 8207 10039 11005
= 1 11002
spec 9735 240 10245
subst 11007 11001 10987 11008 11005
subst 10992 11001 10999 11006 11009
subst 10992 10999 10993 11000 11010
subst 10992 10993 10213 10998 11011
refl 10988
law 11013
subst 10991 10987 10213 11012 11014
spec 9959 9779 9960
subst 10968 10988 10969 11015 11016
subst 10968 10969 10513 10986 11017
refl 10965
law 11019
subst 10967 10960 10513 11018 11020
+ 1 10962
= 10963 11022
refl 10961
law 11024
subst 11023 9782 9923 10045 11025
subst 10964 10965 10954 11021 11026
* 9927 8
+ 10008 9957
= 11028 11029
* 10639 8
* 10639 5
* 10639 1
+ 11032 11033
= 11031 11034
all 11035
spec 74 9781 2805
spec 11036 1 11037
spec 11030 9779 11038
subst 10953 10961 10954 11027 11039
subst 10953 10954 10514 10959 11040
refl 10950
law 11042
subst 10952 10945 10514 11041 11043
+ 1 10947
= 10948 11045
refl 10946
law 11047
subst 11046 10424 10363 10464 11048
subst 10949 10950 10933 11044 11049
spec 10057 10423 10063
subst 10932 10946 10933 11050 11051
subst 10932 10933 10516 10944 11052
* 10002 6976
* 10004 1120
= 11055 10055
refl 11054
law 11057
subst 11056 6976 10423 10489 11058
* 1 1120
= 8118 11060
refl 6977
law 11062
subst 11061 1120 10002 10095 11063
subst 10929 11054 10930 11059 11064
subst 10929 10930 10516 11053 11065
refl 6978
law 11067
subst 10928 6977 10516 11066 11068
subst 8120 10917 10518 10926 11069
subst 8120 10518 9243 10916 11070
subst 8120 9243 8127 10511 11071
subst 8120 8127 6979 9214 11072
mp 6980 8117 11073
mp 6975 2805 11074
intro 11075
gen 11076
mp 6886 6887 11077
intro 11078
dne 11079
mp 6944 2805 11080
intro 11081
gen 11082
mp 6886 6887 11083
intro 11084
dne 11085
mp 6912 2805 11086
intro 11087
gen 11088
mp 6886 6887 11089
intro 11090
dne 11091
intro 11092
intro 11093
intro 11094
gen 11095
gen 11096
gen 11097
gen 11098
gen 11099
mp 2085 6860 11100
intro 11101
spec 1017 1 2805
imp 376 1611
= 2 17
imp 11105 89
all 11106
imp 11107 89
= 1856 240
imp 1817 1884
imp 11110 89
imp 11111 89
imp 11109 11112
imp 11113 89
imp 11114 89
all 11115
imp 11116 89
imp 11117 89
all 11118
imp 11119 89
imp 11120 89
all 11121
imp 11122 89
imp 11123 89
all 11124
imp 11125 89
imp 11108 11126
imp 11127 89
imp 11104 11128
imp 11129 89
* 55 51
= 11131 1
+ 0 5
= 11133 5
+ 0 17
= 11135 17
= 11131 5
= 400 0
imp 11138 89
all 11139
imp 11140 89
imp 11141 1611
= 2 112
imp 11143 89
all 11144
imp 11145 89
= 1856 457
imp 1214 1884
imp 11148 89
imp 11149 89
imp 11147 11150
imp 11151 89
imp 11152 89
all 11153
imp 11154 89
imp 11155 89
all 11156
imp 11157 89
imp 11158 89
all 11159
imp 11160 89
imp 11161 89
all 11162
imp 11163 89
imp 11146 11164
imp 11165 89
imp 11142 11166
imp 11167 89
imp 11137 11168
imp 528 11169
imp 584 11170
imp 563 11171
imp 11136 11172
= 1856 112
= 1046 1121
imp 11175 89
all 11176
imp 11177 89
+ 1126 240
= 17 11179
imp 11180 89
all 11181
imp 11182 89
imp 11183 89
imp 11178 11184
imp 11185 89
imp 11186 89
imp 1119 11187
imp 11188 89
imp 11189 89
imp 372 11190
imp 11191 89
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
= 239 0
imp 11199 89
all 11200
imp 11201 89
imp 11202 1611
= 2 127
imp 11204 89
all 11205
imp 11206 89
= 1856 494
imp 1348 1884
imp 11209 89
imp 11210 89
imp 11208 11211
imp 11212 89
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
all 11217
imp 11218 89
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
imp 11207 11225
imp 11226 89
imp 11203 11227
imp 11228 89
imp 1674 11229
imp 1146 11230
imp 1881 11231
imp 11198 11232
imp 11174 11233
all 11234
+ 0 127
= 11236 127
= 1046 0
imp 11238 89
all 11239
imp 11240 89
imp 11241 1611
= 2 240
imp 11243 89
all 11244
imp 11245 89
= 1856 902
imp 1541 1884
imp 11248 89
imp 11249 89
imp 11247 11250
imp 11251 89
imp 11252 89
all 11253
imp 11254 89
imp 11255 89
all 11256
imp 11257 89
imp 11258 89
all 11259
imp 11260 89
imp 11261 89
all 11262
imp 11263 89
imp 11246 11264
imp 11265 89
imp 11242 11266
imp 11267 89
imp 1674 11268
imp 2801 11269
imp 1881 11270
imp 1648 11271
imp 11237 11272
all 11273
all 11274
= 2663 0
imp 11276 89
all 11277
imp 11278 89
imp 11279 1611
= 2 457
imp 11281 89
all 11282
imp 11283 89
= 1856 935
imp 2697 1884
imp 11286 89
imp 11287 89
imp 11285 11288
imp 11289 89
imp 11290 89
all 11291
imp 11292 89
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
all 11297
imp 11298 89
imp 11299 89
all 11300
imp 11301 89
imp 11284 11302
imp 11303 89
imp 11280 11304
imp 11305 89
imp 1674 11306
imp 1146 11307
imp 1881 11308
imp 1817 11309
imp 11109 11310
all 11311
all 11312
all 11313
= 1023 0
imp 11315 89
all 11316
imp 11317 89
imp 11318 1028
= 2 494
imp 11320 89
all 11321
imp 11322 89
= 1856 1036
imp 1881 1152
imp 11325 89
imp 11326 89
imp 1075 11327
imp 11328 89
imp 11329 89
imp 11324 11330
imp 11331 89
imp 11332 89
all 11333
imp 11334 89
imp 11335 89
all 11336
imp 11337 89
imp 11338 89
all 11339
imp 11340 89
imp 11341 89
all 11342
imp 11343 89
imp 11323 11344
imp 11345 89
imp 11319 11346
imp 11347 89
imp 1251 11348
imp 1146 11349
imp 1881 11350
imp 1214 11351
imp 11147 11352
all 11353
all 11354
all 11355
all 11356
= 5534 457
imp 11358 89
all 11359
imp 11360 89
imp 11361 1028
= 1030 902
imp 11363 89
all 11364
imp 11365 89
= 1035 1179
imp 5568 1155
imp 11368 89
imp 11369 89
imp 11367 11370
imp 11371 89
imp 11372 89
all 11373
imp 11374 89
imp 11375 89
all 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
all 11382
imp 11383 89
imp 11366 11384
imp 11385 89
imp 11362 11386
imp 11387 89
imp 1251 11388
imp 1146 11389
imp 1249 11390
imp 1348 11391
imp 4947 11392
all 11393
all 11394
all 11395
all 11396
all 11397
spec 1609 5 2805
spec 11398 0 11399
spec 11357 51 11400
spec 11314 5 11401
spec 11275 1 11402
spec 11235 51 11403
spec 11173 1 11404
spec 3 5 2805
mp 11134 11405 11406
mp 984 11407 2805
mp 584 11408 2805
mp 984 11409 2805
* 358 51
= 11411 1
spec 53 1 2805
= 11411 52
refl 11131
law 11415
subst 11414 55 1 10478 11416
subst 11412 52 1 11413 11417
mp 11132 11410 11418
mp 11130 2805 11419
intro 11420
gen 11421
mp 1016 11103 11422
intro 11423
dne 11424
gen 11425
mp 1906 11102 11426
intro 11427
intro 4857
mp 1792 2805 11429
= 169 17
imp 11431 89
all 11432
imp 11433 89
spec 181 5 2805
= 400 5
imp 11436 89
all 11437
imp 11438 89
imp 108 11439
imp 1267 11440
imp 108 5844
imp 4941 11442
all 11443
spec 125 6 2805
spec 11444 1 11445
spec 11441 5 11446
mp 186 11447 2805
mp 204 11448 2805
mp 11434 11435 11449
intro 11450
dne 11451
intro 11452
mp 1844 11430 11453
intro 11454
intro 11455
gen 11456
gen 11457
mp 1850 11428 11458
intro 11459
imp 635 627
spec 206 5 2805
spec 11461 1 11462
mp 200 11463 2805
imp 3159 89
spec 3158 1 2805
intro 2805
mp 1781 2805 11467
mp 117 2805 2805
intro 11469
dne 11470
intro 11471
mp 1782 11468 11472
intro 11473
mp 1785 11466 11474
intro 11475
mp 11465 2805 11476
intro 11477
gen 11478
mp 203 11464 11479
intro 11480
dne 11481
mp 1788 2805 11482
intro 11483
+ 1 0
= 11485 5
imp 204 11486
imp 108 1791
imp 11488 89
imp 11487 11489
imp 11490 89
spec 1786 0 2805
+ 5 0
= 11493 1
spec 214 1 2805
spec 213 5 11495
mp 204 11496 2805
mp 108 11497 2805
add0 1
law 11499
subst 11494 1 5 11498 11500
intro 11501
mp 11487 2805 11502
mp 11488 11503 11429
intro 11504
mp 11491 11492 11505
intro 11506
mp 1788 2805 11507
intro 11508
mp 200 11484 11509
intro 11510
dne 11511
gen 11512
gen 11513
mp 1790 11460 11514
intro 11515
imp 6608 1590
imp 1495 11517
imp 2729 11518
imp 2766 3329
imp 11520 89
imp 11521 89
imp 1372 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
imp 11527 89
all 11528
imp 11529 89
imp 1763 1764
imp 1672 11531
imp 11530 11532
all 11533
= 5534 902
imp 11535 89
all 11536
imp 11537 89
imp 11538 191
= 2969 902
imp 11540 89
all 11541
imp 11542 89
= 2974 1179
imp 3011 1272
imp 11545 89
imp 11546 89
imp 5568 11547
imp 11548 89
imp 11549 89
imp 11544 11550
imp 11551 89
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
all 11556
imp 11557 89
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
imp 11543 11564
imp 11565 89
imp 11539 11566
imp 11567 89
imp 11568 1460
imp 11569 89
imp 11570 89
imp 1565 11571
imp 11572 89
imp 11573 89
all 11574
imp 11575 89
imp 11576 89
all 11577
imp 11578 89
imp 2718 1590
imp 1249 11580
imp 11579 11581
all 11582
all 11583
= 6300 457
imp 11585 89
all 11586
imp 11587 89
imp 11588 191
= 1030 935
imp 11590 89
all 11591
imp 11592 89
= 1035 1084
imp 6334 1437
imp 11595 89
imp 11596 89
imp 11594 11597
imp 11598 89
imp 11599 89
all 11600
imp 11601 89
imp 11602 89
all 11603
imp 11604 89
imp 11605 89
all 11606
imp 11607 89
imp 11608 89
all 11609
imp 11610 89
imp 11593 11611
imp 11612 89
imp 11589 11613
imp 11614 89
imp 11615 1460
imp 11616 89
imp 11617 89
imp 1249 11618
imp 11619 89
imp 11620 89
all 11621
imp 11622 89
imp 11623 89
all 11624
imp 11625 89
= 1023 127
imp 11627 89
all 11628
imp 11629 89
imp 11630 191
= 128 494
imp 11632 89
all 11633
imp 11634 89
= 1505 1036
imp 1075 1568
imp 11637 89
imp 11638 89
imp 11636 11639
imp 11640 89
imp 11641 89
all 11642
imp 11643 89
imp 11644 89
all 11645
imp 11646 89
imp 11647 89
all 11648
imp 11649 89
imp 11650 89
all 11651
imp 11652 89
imp 11635 11653
imp 11654 89
imp 11631 11655
imp 11656 89
imp 11657 1590
imp 1495 11658
imp 11626 11659
all 11660
all 11661
all 11662
spec 1597 17 2805
spec 11663 17 11664
spec 11584 5 11665
spec 11534 1 11666
spec 11519 51 11667
mp 1776 11668 2805
mp 528 11669 2805
mp 6533 11670 6699
subst 2730 52 1 11413 11671
intro 11672
intro 11673
gen 11674
gen 11675
gen 11676
mp 1780 11516 11677
intro 11678
imp 11434 1611
= 25 17
imp 11681 89
all 11682
imp 11683 89
= 1177 240
imp 1249 1678
imp 11686 89
imp 11687 89
imp 1817 11688
imp 11689 89
imp 11690 89
imp 11685 11691
imp 11692 89
imp 11693 89
all 11694
imp 11695 89
imp 11696 89
all 11697
imp 11698 89
imp 11699 89
all 11700
imp 11701 89
imp 11702 89
all 11703
imp 11704 89
imp 11684 11705
imp 11706 89
imp 11680 11707
imp 11708 89
* 52 51
= 11710 1
= 11493 5
+ 17 0
= 11713 17
= 1673 5
imp 11715 6533
imp 424 11716
imp 563 11717
imp 563 11718
imp 11714 11719
+ 112 0
= 11721 112
imp 6559 1611
imp 1565 1678
imp 11724 89
imp 11725 89
imp 1348 11726
imp 11727 89
imp 11728 89
imp 6565 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
imp 11740 89
all 11741
imp 11742 89
imp 6564 11743
imp 11744 89
imp 11723 11745
imp 11746 89
imp 1674 11747
imp 424 11748
imp 1495 11749
imp 11198 11750
imp 11722 11751
all 11752
+ 127 0
= 11754 127
imp 1707 1611
imp 1739 1678
imp 11757 89
imp 11758 89
imp 1541 11759
imp 11760 89
imp 11761 89
imp 1715 11762
imp 11763 89
imp 11764 89
all 11765
imp 11766 89
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
all 11771
imp 11772 89
imp 11773 89
all 11774
imp 11775 89
imp 1713 11776
imp 11777 89
imp 11756 11778
imp 11779 89
imp 1674 11780
imp 424 11781
imp 1672 11782
imp 1648 11783
imp 11755 11784
all 11785
all 11786
imp 2667 1611
imp 1112 1678
imp 11789 89
imp 11790 89
imp 2697 11791
imp 11792 89
imp 11793 89
imp 2673 11794
imp 11795 89
imp 11796 89
all 11797
imp 11798 89
imp 11799 89
all 11800
imp 11801 89
imp 11802 89
all 11803
imp 11804 89
imp 11805 89
all 11806
imp 11807 89
imp 2672 11808
imp 11809 89
imp 11788 11810
imp 11811 89
imp 1674 11812
imp 1146 11813
imp 1249 11814
imp 1817 11815
imp 11685 11816
all 11817
all 11818
all 11819
imp 2736 1028
imp 1075 8406
imp 11822 89
imp 11823 89
imp 2742 11824
imp 11825 89
imp 11826 89
all 11827
imp 11828 89
imp 11829 89
all 11830
imp 11831 89
imp 11832 89
all 11833
imp 11834 89
imp 11835 89
all 11836
imp 11837 89
imp 2741 11838
imp 11839 89
imp 11821 11840
imp 11841 89
imp 1251 11842
imp 1146 11843
imp 1372 11844
imp 1214 11845
imp 6509 11846
all 11847
all 11848
all 11849
all 11850
spec 11398 5 11399
spec 11851 51 11852
spec 11820 0 11853
spec 11787 1 11854
spec 11753 1 11855
spec 11720 51 11856
add0 5
law 11858
mp 11712 11857 11859
mp 984 11860 2805
mp 984 11861 2805
mp 584 11862 2805
* 5 51
* 11864 51
= 11865 1
= 11865 52
refl 11710
law 11868
subst 11867 52 1 11413 11869
subst 11866 52 1 11413 11870
mp 11711 11863 11871
mp 11709 2805 11872
intro 11873
gen 11874
mp 1016 11103 11875
intro 11876
dne 11877
gen 11878
mp 1703 11679 11879
intro 11880
spec 181 457 2805
= 5534 5
imp 11883 89
all 11884
imp 11885 89
imp 2416 11886
imp 6173 11887
= 6300 17
imp 11889 89
all 11890
imp 11891 89
= 6300 5
imp 11893 89
all 11894
imp 11895 89
imp 108 11896
imp 11892 11897
all 11898
spec 125 458 2805
spec 11899 240 11900
spec 11888 457 11901
mp 1027 11902 2805
spec 1032 112 2805
mp 1178 11904 2805
intro 11905
mp 1034 11903 11906
mp 2736 11882 11907
intro 11908
dne 11909
intro 11910
mp 1029 2805 11911
+ 902 457
= 11913 935
imp 3981 4026
imp 11915 89
imp 11916 89
imp 1739 11917
imp 11918 89
imp 11919 89
imp 2697 11920
imp 11921 89
imp 11922 89
imp 11914 11923
imp 11924 89
imp 11925 89
all 11926
imp 11927 89
imp 11928 89
all 11929
imp 11930 89
imp 11931 89
all 11932
imp 11933 89
spec 1170 112 2805
+ 494 240
= 11936 902
= 1023 1516
imp 11938 89
all 11939
imp 11940 89
+ 1521 494
= 17 11942
imp 11943 89
all 11944
imp 11945 89
imp 11946 89
imp 11941 11947
imp 11948 89
imp 11949 89
imp 1513 11950
imp 11951 89
imp 11952 89
imp 372 11953
imp 11954 89
imp 11955 89
all 11956
imp 11957 89
imp 11958 89
all 11959
imp 11960 89
imp 8593 89
imp 6884 11962
imp 11963 89
imp 11964 89
imp 1565 11965
imp 11966 89
imp 11967 89
imp 11961 11968
imp 11969 89
imp 11970 89
imp 11937 11971
imp 11972 89
imp 11973 89
all 11974
imp 11975 89
imp 11976 89
all 11977
imp 11978 89
spec 11932 17 2805
= 5341 494
= 2663 1323
imp 11982 89
all 11983
imp 11984 89
+ 1328 457
= 17 11986
imp 11987 89
all 11988
imp 11989 89
imp 11990 89
imp 11985 11991
imp 11992 89
imp 11993 89
imp 1320 11994
imp 11995 89
imp 11996 89
imp 372 11997
imp 11998 89
imp 11999 89
all 12000
imp 12001 89
imp 12002 89
all 12003
imp 12004 89
imp 8496 89
imp 2801 12006
imp 12007 89
imp 12008 89
imp 1214 12009
imp 12010 89
imp 12011 89
imp 12005 12012
imp 12013 89
imp 12014 89
imp 11981 12015
imp 12016 89
imp 12017 89
all 12018
imp 12019 89
spec 11977 5 2805
spec 12018 1 2805
mp 1178 2805 2805
mp 1214 2805 2805
mp 1146 2805 2805
mp 1251 12025 2805
intro 12026
mp 1271 4165 12027
intro 12028
mp 1274 12024 12029
intro 12030
mp 1277 12023 12031
intro 12032
mp 1280 12022 12033
intro 12034
mp 12020 12021 12035
intro 12036
mp 11979 11980 12037
intro 12038
mp 11934 11935 12039
intro 12040
intro 12041
mp 1173 11912 12042
intro 12043
intro 12044
intro 12045
intro 12046
intro 12047
intro 12048
gen 12049
gen 12050
gen 12051
gen 12052
gen 12053
gen 12054
gen 12055
mp 1610 11881 12056
intro 12057
imp 1027 2311
imp 1112 2319
imp 12060 89
imp 12061 89
imp 1075 12062
imp 12063 89
imp 12064 89
imp 1037 12065
imp 12066 89
imp 12067 89
all 12068
imp 12069 89
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 12076 89
all 12077
imp 12078 89
imp 1034 12079
imp 12080 89
imp 12059 12081
imp 12082 89
imp 6173 191
imp 5568 2745
imp 12085 89
imp 12086 89
imp 6179 12087
imp 12088 89
imp 12089 89
all 12090
imp 12091 89
imp 12092 89
all 12093
imp 12094 89
imp 12095 89
all 12096
imp 12097 89
imp 12098 89
all 12099
imp 12100 89
imp 6178 12101
imp 12102 89
imp 12084 12103
imp 12104 89
imp 12105 104
imp 6200 12106
imp 8431 1306
imp 6334 3014
imp 12109 89
imp 12110 89
imp 8438 12111
imp 12112 89
imp 12113 89
all 12114
imp 12115 89
imp 12116 89
all 12117
imp 12118 89
imp 12119 89
all 12120
imp 12121 89
imp 12122 89
all 12123
imp 12124 89
imp 8437 12125
imp 12126 89
imp 12108 12127
imp 12128 89
imp 8431 191
imp 6334 11547
imp 12131 89
imp 12132 89
imp 8438 12133
imp 12134 89
imp 12135 89
all 12136
imp 12137 89
imp 12138 89
all 12139
imp 12140 89
imp 12141 89
all 12142
imp 12143 89
imp 12144 89
all 12145
imp 12146 89
imp 8437 12147
imp 12148 89
imp 12130 12149
imp 12150 89
imp 12151 104
imp 12129 12152
all 12153
= 7387 112
imp 12155 89
all 12156
imp 12157 89
imp 12158 1306
= 113 1036
imp 12160 89
all 12161
imp 12162 89
= 1312 1047
imp 8536 1381
imp 12165 89
imp 12166 89
imp 12164 12167
imp 12168 89
imp 12169 89
all 12170
imp 12171 89
imp 12172 89
all 12173
imp 12174 89
imp 12175 89
all 12176
imp 12177 89
imp 12178 89
all 12179
imp 12180 89
imp 12163 12181
imp 12182 89
imp 12159 12183
imp 12184 89
imp 12158 191
imp 8536 1406
imp 12187 89
imp 12188 89
imp 12164 12189
imp 12190 89
imp 12191 89
all 12192
imp 12193 89
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
all 12198
imp 12199 89
imp 12200 89
all 12201
imp 12202 89
imp 12163 12203
imp 12204 89
imp 12186 12205
imp 12206 89
imp 12207 104
imp 12185 12208
all 12209
all 12210
spec 1432 457 2805
spec 12211 240 12212
spec 12154 1 12213
spec 12107 17 12214
mp 1458 12215 2805
mp 12083 12216 2805
subst 4021 1 17 12217 4133
subst 4020 17 1 12218 4136
subst 3932 112 5 4018 12219
subst 3930 59 657 12220 2805
intro 12221
mp 1461 2805 4143
intro 12223
dne 12224
mp 1459 12222 12225
intro 12226
mp 1458 2805 2805
intro 12228
intro 12229
mp 1461 2805 12230
intro 12231
dne 12232
mp 1458 12227 12233
intro 12234
mp 1462 2805 2805
intro 12236
intro 12237
mp 1464 2805 12238
intro 12239
dne 12240
mp 1462 12235 12241
intro 12242
mp 1464 2805 4167
intro 12244
dne 12245
mp 1249 12243 12246
intro 12247
mp 1465 12248 2805
mp 3929 2805 12249
intro 12250
gen 12251
mp 1467 2805 12252
intro 12253
dne 12254
mp 3928 2805 12255
intro 12256
gen 12257
mp 1470 2805 12258
intro 12259
dne 12260
intro 12261
intro 12262
intro 12263
gen 12264
gen 12265
gen 12266
gen 12267
gen 12268
mp 1598 12058 12269
intro 12270
= 127 112
= 240 127
= 69 193
imp 12274 89
all 12275
= 59 0
imp 12277 89
spec 198 59 2805
= 0 59
imp 592 4849
spec 189 0 2805
spec 12281 59 12282
= 428 148
imp 12284 89
all 12285
imp 12286 89
imp 592 12287
imp 782 12288
spec 599 5 2805
spec 12289 1 12290
imp 4007 592
spec 1020 457 2805
spec 12292 5 12293
mp 1372 12294 2805
mp 588 12291 12295
imp 2801 592
spec 1020 112 2805
spec 12297 1 12298
mp 1146 12299 2805
mp 592 12296 12300
mp 596 12283 12301
= 1 69
refl 59
law 12304
subst 12303 59 0 2805 12305
mp 12280 12302 12306
intro 12307
mp 12278 12279 12308
= 457 240
* 457 193
* 240 193
= 12311 12312
* 494 193
= 12314 12311
= 494 457
imp 12315 12316
* 902 193
= 12318 221
= 902 5
imp 12319 12320
all 12321
spec 229 457 2805
spec 12322 240 12323
spec 12317 1 12324
= 8196 8206
* 494 657
= 12327 1
* 240 69
* 657 494
= 12330 1
= 127 1
* 69 240
* 657 457
= 12334 1
* 457 657
= 1 12336
= 12336 1
* 240 9926
* 457 9989
= 12340 1
* 5 8184
* 17 8187
= 12343 70
refl 12342
law 12345
subst 12344 8184 8151 8210 12346
* 9746 17
spec 9750 17 9756
* 9711 17
* 8185 112
= 12351 8262
refl 12350
law 12353
subst 12352 9711 9746 9762 12354
= 1 12351
spec 9769 17 9770
subst 12356 12350 12339 12357 12354
subst 12341 12350 12348 12355 12358
subst 12341 12348 12342 12349 12359
subst 12341 12342 9249 12347 12360
= 12336 8206
= 601 8262
spec 66 17 2805
spec 12363 5 12364
refl 12329
law 12366
subst 12362 69 9926 12365 12367
subst 12338 12339 9249 12361 12368
subst 12337 12329 9249 12369 12367
* 17 601
= 9992 12371
spec 9754 17 9755
spec 12372 240 12373
= 12334 8207
refl 12333
law 12376
subst 12375 69 9926 12365 12377
subst 12335 10372 9249 12374 12378
subst 12335 9249 12329 12370 12379
= 1 12334
= 6013 902
+ 902 240
= 12383 935
* 601 457
= 12385 127
imp 6884 12386
imp 8494 12387
imp 8592 12388
imp 12384 12389
imp 8566 12390
+ 935 457
= 12392 1036
= 5534 1050
imp 12394 89
all 12395
imp 12396 89
+ 1055 902
= 17 12398
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
imp 12397 12403
imp 12404 89
imp 12405 89
imp 1045 12406
imp 12407 89
imp 12408 89
imp 372 12409
imp 12410 89
imp 12411 89
all 12412
imp 12413 89
imp 12414 89
all 12415
imp 12416 89
= 4024 240
imp 3981 12418
imp 1112 12419
imp 12417 12420
imp 12393 12421
imp 8664 12422
all 12423
+ 1036 494
= 12425 1179
imp 4007 1148
imp 2442 12427
imp 5568 12428
imp 12426 12429
imp 8748 12430
all 12431
all 12432
= 935 0
imp 8761 12434
* 59 1047
= 12436 17
imp 12437 89
imp 1146 12438
imp 12439 89
imp 12440 89
imp 8827 12441
imp 12442 89
imp 12443 89
imp 8803 12444
imp 12445 89
imp 12446 89
imp 8769 12447
imp 12448 89
imp 12449 89
all 12450
imp 12451 89
imp 12452 89
all 12453
imp 12454 89
imp 12455 89
all 12456
imp 12457 89
imp 12458 89
all 12459
imp 12460 89
imp 8767 12461
imp 12462 89
imp 12435 12463
imp 12464 89
imp 1146 8440
imp 3011 12466
imp 6334 12467
imp 8438 12468
imp 12465 12469
all 12470
all 12471
all 12472
= 8860 1047
imp 12474 89
all 12475
imp 12476 89
imp 12477 1028
+ 1047 1
= 12479 1076
imp 12480 89
all 12481
imp 12482 89
+ 2976 112
= 12484 3532
= 239 8778
imp 12486 89
all 12487
imp 12488 89
+ 8783 127
= 17 12490
imp 12491 89
all 12492
imp 12493 89
imp 12494 89
imp 12489 12495
imp 12496 89
imp 12497 89
imp 8776 12498
imp 12499 89
imp 12500 89
imp 372 12501
imp 12502 89
imp 12503 89
all 12504
imp 12505 89
imp 12506 89
all 12507
imp 12508 89
imp 12509 1152
imp 12510 89
imp 12511 89
imp 8904 12512
imp 12513 89
imp 12514 89
imp 12485 12515
imp 12516 89
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
all 12521
imp 12522 89
imp 12523 89
all 12524
imp 12525 89
imp 12526 89
all 12527
imp 12528 89
imp 12483 12529
imp 12530 89
imp 12478 12531
imp 12532 89
imp 3567 1252
imp 8536 12534
imp 8512 12535
imp 12533 12536
all 12537
all 12538
all 12539
all 12540
+ 3540 1
= 12542 457
imp 12543 89
all 12544
imp 12545 89
imp 12546 1028
= 1030 1038
imp 12548 89
all 12549
imp 12550 89
= 1035 3641
v n23
= 169 12553
imp 12554 89
all 12555
imp 12556 89
imp 12557 396
all 12558
all 12559
* 7618 5
s 12561
= 1046 12562
imp 12563 89
all 12564
imp 12565 89
* 1 12562
+ 12567 240
= 17 12568
imp 12569 89
all 12570
imp 12571 89
imp 12572 89
imp 12566 12573
imp 12574 89
imp 12575 89
imp 12560 12576
imp 12577 89
imp 12578 89
imp 372 12579
imp 12580 89
imp 12581 89
all 12582
imp 12583 89
imp 12584 89
all 12585
imp 12586 89
imp 12587 1155
imp 12588 89
imp 12589 89
imp 12552 12590
imp 12591 89
imp 12592 89
all 12593
imp 12594 89
imp 12595 89
all 12596
imp 12597 89
imp 12598 89
all 12599
imp 12600 89
imp 12601 89
all 12602
imp 12603 89
imp 12551 12604
imp 12605 89
imp 12547 12606
imp 12607 89
= 1177 1076
imp 8634 1253
imp 12609 12610
imp 12608 12611
all 12612
all 12613
all 12614
all 12615
all 12616
spec 1262 902 2805
spec 12617 494 12618
spec 12541 240 12619
spec 12473 127 12620
spec 12433 112 12621
spec 12424 17 12622
spec 12391 5 12623
mp 8468 12624 2805
mp 12382 12625 2805
mp 8494 12626 2805
mp 1348 12627 2805
mp 1672 12628 2805
subst 12381 12333 112 12629 12377
subst 12332 12333 12329 12380 12630
imp 8431 8506
imp 3011 8542
imp 12633 89
imp 12634 89
imp 6334 12635
imp 12636 89
imp 12637 89
imp 8438 12638
imp 12639 89
imp 12640 89
all 12641
imp 12642 89
imp 12643 89
all 12644
imp 12645 89
imp 12646 89
all 12647
imp 12648 89
imp 12649 89
all 12650
imp 12651 89
imp 8437 12652
imp 12653 89
imp 12632 12654
imp 12655 89
imp 8505 8604
imp 3567 8640
imp 12658 89
imp 12659 89
imp 8536 12660
imp 12661 89
imp 12662 89
imp 8512 12663
imp 12664 89
imp 12665 89
all 12666
imp 12667 89
imp 12668 89
all 12669
imp 12670 89
imp 12671 89
all 12672
imp 12673 89
imp 12674 89
all 12675
imp 12676 89
imp 8511 12677
imp 12678 89
imp 12657 12679
imp 12680 89
* 601 494
= 12682 127
imp 6884 12683
imp 8494 12684
imp 8592 12685
imp 12384 12686
imp 12681 12687
imp 8603 8678
imp 3676 8724
imp 12690 89
imp 12691 89
imp 8634 12692
imp 12693 89
imp 12694 89
imp 8610 12695
imp 12696 89
imp 12697 89
all 12698
imp 12699 89
imp 12700 89
all 12701
imp 12702 89
imp 12703 89
all 12704
imp 12705 89
imp 12706 89
all 12707
imp 12708 89
imp 8609 12709
imp 12710 89
imp 12689 12711
imp 12712 89
= 1147 240
imp 3981 12714
imp 1112 12715
imp 12417 12716
imp 12393 12717
imp 12713 12718
all 12719
imp 8677 12434
imp 3786 12441
imp 12722 89
imp 12723 89
imp 8718 12724
imp 12725 89
imp 12726 89
imp 8684 12727
imp 12728 89
imp 12729 89
all 12730
imp 12731 89
imp 12732 89
all 12733
imp 12734 89
imp 12735 89
all 12736
imp 12737 89
imp 12738 89
all 12739
imp 12740 89
imp 8683 12741
imp 12742 89
imp 12721 12743
imp 12744 89
imp 4007 8440
imp 2442 12746
imp 5568 12747
imp 12426 12748
imp 12745 12749
all 12750
all 12751
= 1036 0
imp 8761 12753
* 59 1076
= 12755 17
imp 12756 89
imp 1146 12757
imp 12758 89
imp 12759 89
imp 8827 12760
imp 12761 89
imp 12762 89
imp 8803 12763
imp 12764 89
imp 12765 89
imp 8769 12766
imp 12767 89
imp 12768 89
all 12769
imp 12770 89
imp 12771 89
all 12772
imp 12773 89
imp 12774 89
all 12775
imp 12776 89
imp 12777 89
all 12778
imp 12779 89
imp 8767 12780
imp 12781 89
imp 12754 12782
imp 12783 89
imp 1146 8538
imp 3011 12785
imp 6334 12786
imp 8438 12787
imp 12784 12788
all 12789
all 12790
all 12791
spec 12541 457 12619
spec 12792 127 12793
spec 12752 112 12794
spec 12720 17 12795
spec 12688 5 12796
mp 12656 12797 2805
mp 12382 12798 2805
mp 8494 12799 2805
mp 1348 12800 2805
mp 1672 12801 2805
subst 12331 112 12329 12631 12802
= 1 12330
* 9926 457
spec 12372 457 12373
= 12330 8197
refl 10438
law 12808
subst 12807 69 9926 12365 12809
subst 12331 12805 10365 12806 12810
subst 12804 10438 10365 12811 12809
* 457 9926
* 494 9989
= 12814 1
* 5 8185
* 17 8188
= 12817 70
refl 12816
law 12819
subst 12818 8185 8152 8200 12820
* 9781 17
spec 9959 17 9960
* 9790 17
* 10072 112
= 12825 8262
refl 12824
law 12827
subst 12826 9790 9781 10078 12828
= 1 12825
spec 10221 17 10222
subst 12830 12824 12813 12831 12828
subst 12815 12824 12822 12829 12832
subst 12815 12822 12816 12823 12833
subst 12815 12816 10365 12821 12834
= 12327 8196
* 457 69
refl 12837
law 12838
subst 12836 69 9926 12365 12839
subst 12328 12813 10365 12835 12840
subst 12328 10365 10438 12812 12841
subst 12328 10438 12329 12803 12842
subst 12326 69 193 2805 12843
mp 12313 12325 12844
mp 12310 2805 12845
intro 12846
gen 12847
mp 12276 12309 12848
intro 12849
dne 12850
mp 12273 2805 12851
intro 12852
gen 12853
mp 3225 3226 12854
intro 12855
dne 12856
mp 12272 2805 12857
intro 12858
gen 12859
mp 6886 6887 12860
intro 12861
dne 12862
mp 5836 2805 12863
intro 12864
gen 12865
mp 6886 6887 12866
intro 12867
dne 12868
mp 37 2805 12869
intro 12870
gen 12871
mp 1310 5857 12872
intro 12873
dne 12874
mp 104 2805 12875
intro 12876
spec 6770 1 6771
mp 1305 12878 2805
mp 1427 12879 2805
subst 4021 1 0 12880 4133
subst 2730 0 1 12881 6774
mp 104 2805 12882
intro 12883
mp 5835 12877 12884
intro 12885
dne 12886
intro 12887
intro 12888
gen 12889
gen 12890
gen 12891
gen 12892
mp 1433 12271 12893
intro 12894
mp 1268 2805 2805
intro 12896
intro 12897
mp 1295 2805 12898
intro 12899
dne 12900
mp 1267 12901 2805
intro 12902
intro 12903
gen 12904
gen 12905
gen 12906
mp 1301 12895 12907
intro 12908
mp 1173 2805 2805
intro 12910
intro 12911
mp 1175 2805 12912
intro 12913
dne 12914
mp 1034 12915 11906
= 12333 112
= 12334 127
* 3931 494
= 12919 240
* 10386 902
= 12921 457
* 10165 935
= 12923 1
= 1 494
= 6300 1050
imp 12926 89
all 12927
imp 12928 89
+ 1055 935
= 17 12930
imp 12931 89
all 12932
imp 12933 89
imp 12934 89
imp 12929 12935
imp 12936 89
imp 12937 89
imp 1045 12938
imp 12939 89
imp 12940 89
imp 372 12941
imp 12942 89
imp 12943 89
all 12944
imp 12945 89
imp 12946 89
all 12947
imp 12948 89
= 7387 2986
imp 12950 89
all 12951
imp 12952 89
+ 2991 1036
= 17 12954
imp 12955 89
all 12956
imp 12957 89
imp 12958 89
imp 12953 12959
imp 12960 89
imp 12961 89
imp 2983 12962
imp 12963 89
imp 12964 89
imp 372 12965
imp 12966 89
imp 12967 89
all 12968
imp 12969 89
imp 12970 89
all 12971
imp 12972 89
= 400 2986
imp 12974 89
all 12975
imp 12976 89
+ 2991 112
= 17 12978
imp 12979 89
all 12980
imp 12981 89
imp 12982 89
imp 12977 12983
imp 12984 89
imp 12985 89
imp 2983 12986
imp 12987 89
imp 12988 89
imp 372 12989
imp 12990 89
imp 12991 89
all 12992
imp 12993 89
imp 12994 89
all 12995
imp 12996 89
= 494 1
imp 12997 12998
imp 12973 12999
= 400 3542
imp 13001 89
all 13002
imp 13003 89
+ 3547 112
= 17 13005
imp 13006 89
all 13007
imp 13008 89
imp 13009 89
imp 13004 13010
imp 13011 89
imp 13012 89
imp 3539 13013
imp 13014 89
imp 13015 89
imp 372 13016
imp 13017 89
imp 13018 89
all 13019
imp 13020 89
imp 13021 89
all 13022
imp 13023 89
imp 13024 104
imp 3567 13025
all 13026
spec 567 1036 2805
spec 13027 457 13028
spec 13000 17 13029
mp 12949 13030 2805
mp 1075 13031 2805
refl 457
law 13033
subst 12925 457 17 13032 13034
* 9779 935
= 13036 112
= 1 457
= 5534 1087
imp 13039 89
all 13040
imp 13041 89
+ 1092 902
= 17 13043
imp 13044 89
all 13045
imp 13046 89
imp 13047 89
imp 13042 13048
imp 13049 89
imp 13050 89
imp 1083 13051
imp 13052 89
imp 13053 89
imp 372 13054
imp 13055 89
imp 13056 89
all 13057
imp 13058 89
imp 13059 89
all 13060
imp 13061 89
= 400 1050
imp 13063 89
all 13064
imp 13065 89
+ 1055 112
= 17 13067
imp 13068 89
all 13069
imp 13070 89
imp 13071 89
imp 13066 13072
imp 13073 89
imp 13074 89
imp 1045 13075
imp 13076 89
imp 13077 89
imp 372 13078
imp 13079 89
imp 13080 89
all 13081
imp 13082 89
imp 13083 89
all 13084
imp 13085 89
= 457 1
imp 13086 13087
imp 12949 13088
imp 12997 104
imp 3011 13090
all 13091
spec 567 935 2805
spec 13092 240 13093
spec 13089 5 13094
mp 13062 13095 2805
mp 1112 13096 2805
refl 240
law 13098
subst 13038 240 5 13097 13099
* 70 935
= 13101 112
= 1 240
= 1023 1323
imp 13104 89
all 13105
imp 13106 89
+ 1328 494
= 17 13108
imp 13109 89
all 13110
imp 13111 89
imp 13112 89
imp 13107 13113
imp 13114 89
imp 13115 89
imp 1320 13116
imp 13117 89
imp 13118 89
imp 372 13119
imp 13120 89
imp 13121 89
all 13122
imp 13123 89
imp 13124 89
all 13125
imp 13126 89
= 5534 1516
imp 13128 89
all 13129
imp 13130 89
+ 1521 902
= 17 13132
imp 13133 89
all 13134
imp 13135 89
imp 13136 89
imp 13131 13137
imp 13138 89
imp 13139 89
imp 1513 13140
imp 13141 89
imp 13142 89
imp 372 13143
imp 13144 89
imp 13145 89
all 13146
imp 13147 89
imp 13148 89
all 13149
imp 13150 89
imp 8021 3930
imp 13151 13152
= 400 1087
imp 13154 89
all 13155
imp 13156 89
+ 1092 112
= 17 13158
imp 13159 89
all 13160
imp 13161 89
imp 13162 89
imp 13157 13163
imp 13164 89
imp 13165 89
imp 1083 13166
imp 13167 89
imp 13168 89
imp 372 13169
imp 13170 89
imp 13171 89
all 13172
imp 13173 89
imp 13174 89
all 13175
imp 13176 89
imp 13177 104
imp 1112 13178
all 13179
spec 567 494 2805
spec 13180 127 13181
spec 13153 1 13182
mp 13127 13183 2805
imp 800 396
all 13185
all 13186
* 261 5
s 13188
= 239 13189
imp 13190 89
all 13191
imp 13192 89
* 1 13189
+ 13194 127
= 17 13195
imp 13196 89
all 13197
imp 13198 89
imp 13199 89
imp 13193 13200
imp 13201 89
imp 13202 89
imp 13187 13203
imp 13204 89
imp 13205 89
imp 372 13206
imp 13207 89
imp 13208 89
all 13209
imp 13210 89
imp 13211 89
all 13212
imp 13213 89
+ 935 494
= 1035 13215
+ 1 127
+ 1 902
= 13217 13218
= 127 902
imp 13219 13220
= 10920 13
= 240 5
imp 13222 13223
all 13224
spec 46 112 2805
spec 13225 494 13226
spec 13221 935 13227
= 3442 1
+ 1036 902
= 1 13230
refl 13215
law 13232
subst 13231 13215 1036 2805 13233
subst 13229 1036 13215 13234 2805
mp 13216 13228 13235
subst 13214 112 494 13236 2805
mp 4007 13184 13237
refl 127
law 13239
subst 13103 127 1 13238 13240
subst 13102 1 127 13241 2805
subst 13037 5 240 13100 13242
subst 12924 17 457 13035 13243
intro 13244
mp 1148 2805 2805
intro 13246
intro 13247
mp 1150 2805 13248
intro 13249
dne 13250
mp 1148 13245 13251
intro 13252
intro 12025
intro 13254
mp 1150 2805 13255
intro 13256
dne 13257
mp 1146 13253 13258
intro 13259
mp 1151 2805 2805
intro 13261
intro 13262
mp 1153 2805 13263
intro 13264
dne 13265
mp 1151 13260 13266
intro 13267
mp 1112 2805 2805
intro 13269
intro 13270
mp 1153 2805 13271
intro 13272
dne 13273
mp 1112 13268 13274
intro 13275
mp 1154 2805 2805
intro 13277
intro 13278
mp 1156 2805 13279
intro 13280
dne 13281
mp 1154 13276 13282
intro 13283
mp 1075 2805 2805
intro 13285
intro 13286
mp 1156 2805 13287
intro 13288
dne 13289
mp 1075 13284 13290
intro 13291
mp 1157 2805 2805
intro 13293
intro 13294
mp 1159 2805 13295
intro 13296
dne 13297
mp 1157 13292 13298
intro 13299
mp 1037 2805 2805
intro 13301
intro 13302
mp 1159 2805 13303
intro 13304
dne 13305
mp 1037 13300 13306
intro 13307
mp 1160 13308 2805
mp 12922 2805 13309
intro 13310
gen 13311
mp 1162 2805 13312
intro 13313
dne 13314
mp 12920 2805 13315
intro 13316
gen 13317
mp 1165 2805 13318
intro 13319
dne 13320
mp 12918 2805 13321
intro 13322
gen 13323
mp 1168 2805 13324
intro 13325
dne 13326
mp 12917 2805 13327
intro 13328
gen 13329
mp 1171 12916 13330
intro 13331
dne 13332
intro 13333
intro 13334
intro 13335
intro 13336
intro 13337
gen 13338
gen 13339
gen 13340
gen 13341
gen 13342
gen 13343
gen 13344
mp 1263 12909 13345
intro 13346
imp 493 592
all 13348
imp 1020 13349
all 13350
imp 424 592
all 13352
ind 1020
spec 426 1 2805
mp 424 13355 2805
subst 4021 1 51 13356 4133
spec 432 0 2805
subst 592 51 1 13357 13358
intro 13359
gen 13360
mp 13353 13354 13361
= 169 1022
imp 13363 89
all 13364
imp 13365 89
imp 13366 396
all 13367
all 13368
* 2004 5
s 13370
= 400 13371
imp 13372 89
all 13373
imp 13374 89
* 1 13371
+ 13376 112
= 17 13377
imp 13378 89
all 13379
imp 13380 89
imp 13381 89
imp 13375 13382
imp 13383 89
imp 13384 89
imp 13369 13385
imp 13386 89
imp 13387 89
imp 372 13388
imp 13389 89
imp 13390 89
all 13391
imp 13392 89
imp 13393 89
all 13394
imp 13395 89
= 5 266
imp 13397 89
imp 1146 13398
imp 13399 89
imp 13400 89
all 13401
imp 13402 89
imp 13396 13403
spec 538 5 2805
spec 13404 1 13405
mp 493 13406 2805
subst 3933 5 529 2805 4017
= 428 261
imp 13409 89
all 13410
imp 13411 89
= 428 238
imp 13413 89
all 13414
imp 13415 89
= 428 246
imp 13417 89
all 13418
imp 13419 89
imp 592 13420
imp 13416 13421
spec 599 168 2805
spec 13422 1 13423
spec 432 17 2805
mp 13412 13424 13425
imp 1146 592
spec 13427 1 2805
mp 528 13428 2805
mp 592 13426 13429
subst 592 529 5 13408 13430
intro 13431
mp 530 2805 2805
intro 13433
intro 13434
mp 532 2805 13435
intro 13436
dne 13437
mp 530 13432 13438
intro 13439
mp 528 2805 2805
intro 13441
intro 13442
mp 532 2805 13443
intro 13444
dne 13445
mp 528 13440 13446
intro 13447
mp 533 13448 2805
mp 588 2805 13449
intro 13450
gen 13451
mp 535 13407 13452
intro 13453
dne 13454
intro 13455
gen 13456
intro 13457
gen 13458
mp 13351 13362 13459
mp 1021 13347 13460
intro 13461
imp 493 89
all 13463
imp 13464 89
imp 1017 13465
all 13466
imp 424 89
all 13468
imp 13469 89
ind 1017
spec 13468 51 2805
mp 584 13472 2805
intro 13473
mp 13470 13471 13474
imp 13396 89
all 13476
imp 13477 89
spec 13476 58 2805
* 241 112
s 13480
+ 13481 1
= 13482 13371
imp 13483 89
all 13484
imp 13485 89
+ 13376 13480
= 17 13487
imp 13488 89
all 13489
imp 13490 89
imp 13491 89
imp 13486 13492
imp 13493 89
imp 13494 89
imp 13369 13495
imp 13496 89
imp 13497 89
imp 372 13498
imp 13499 89
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
all 13504
imp 13505 89
imp 528 13506
spec 1013 5 2805
spec 13507 1 13508
mp 984 13509 2805
mp 1011 13479 13510
intro 13511
mp 13478 2805 13512
intro 13513
gen 13514
mp 1016 2805 13515
intro 13516
dne 13517
intro 13518
gen 13519
mp 13467 13475 13520
mp 1018 13462 13521
intro 13522
* 241 127
s 13524
+ 13525 1
= 13526 13371
imp 13527 89
all 13528
imp 13529 89
+ 13376 13524
= 17 13531
imp 13532 89
all 13533
imp 13534 89
imp 13535 89
imp 13530 13536
imp 13537 89
imp 13538 89
imp 13369 13539
imp 13540 89
imp 13541 89
imp 372 13542
imp 13543 89
imp 13544 89
all 13545
imp 13546 89
imp 13547 89
all 13548
imp 13549 89
= 169 1222
imp 13551 89
all 13552
imp 13553 89
imp 13554 396
all 13555
all 13556
* 458 240
s 13558
+ 13559 1
* 5100 5
s 13561
= 13560 13562
imp 13563 89
all 13564
imp 13565 89
* 1 13562
+ 13567 13558
= 17 13568
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
imp 13566 13573
imp 13574 89
imp 13575 89
imp 13557 13576
imp 13577 89
imp 13578 89
imp 372 13579
imp 13580 89
imp 13581 89
all 13582
imp 13583 89
imp 13584 89
all 13585
imp 13586 89
= 7 685
imp 13588 89
all 13589
imp 13590 89
* 1 685
+ 13592 5
= 457 13593
imp 13594 89
all 13595
imp 13596 89
imp 13597 89
imp 13591 13598
imp 13599 89
imp 13600 307
imp 13554 13601
all 13602
all 13603
imp 13604 89
imp 13575 13605
imp 13606 89
imp 13607 89
all 13608
imp 13609 89
imp 13610 89
all 13611
* 5460 5
s 13613
= 400 13614
imp 13615 89
all 13616
imp 13617 89
* 1 13614
+ 13619 112
= 17 13620
imp 13621 89
all 13622
imp 13623 89
imp 13624 89
imp 13618 13625
imp 13626 89
= 169 1187
imp 13628 89
all 13629
imp 13630 89
imp 815 307
imp 13631 13632
all 13633
all 13634
imp 13635 89
imp 13627 13636
imp 13637 89
imp 13638 89
all 13639
imp 13640 89
imp 13641 89
all 13642
imp 13643 89
* 261 17
= 935 904
imp 13646 89
all 13647
imp 13648 89
imp 13649 89
imp 901 13650
imp 13651 89
imp 13652 307
imp 895 13653
all 13654
all 13655
imp 13656 89
imp 891 13657
imp 13658 89
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
all 13663
imp 13664 89
all 13665
all 13666
spec 927 5 2805
spec 13667 1 13668
spec 925 261 13669
spec 13644 13645 13670
imp 13631 396
all 13672
all 13673
* 1022 457
s 13675
+ 13676 1
= 13677 13614
imp 13678 89
all 13679
imp 13680 89
+ 13619 13675
= 17 13682
imp 13683 89
all 13684
imp 13685 89
imp 13686 89
imp 13681 13687
imp 13688 89
imp 13689 89
imp 13674 13690
imp 13691 89
imp 13692 89
imp 372 13693
imp 13694 89
imp 13695 89
all 13696
imp 13697 89
imp 13698 89
all 13699
imp 13700 89
* 1222 494
s 13702
+ 13703 1
= 13704 5741
imp 13705 89
all 13706
imp 13707 89
+ 5746 13702
= 17 13709
imp 13710 89
all 13711
imp 13712 89
imp 13713 89
imp 13708 13714
imp 13715 89
imp 13716 89
imp 5739 13717
imp 13718 89
imp 13719 89
imp 372 13720
imp 13721 89
imp 13722 89
all 13723
imp 13724 89
imp 13725 89
all 13726
imp 13727 89
= 112 365
imp 13729 89
all 13730
imp 13731 89
imp 13732 89
imp 363 13733
imp 13734 89
= 240 300
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
imp 298 13740
imp 13741 89
= 240 388
imp 13743 89
all 13744
imp 13745 89
imp 13746 89
imp 386 13747
imp 13748 89
imp 13742 13749
imp 13631 13750
all 13751
all 13752
= 112 13682
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
imp 13681 13758
imp 13759 89
imp 13760 89
imp 13753 13761
imp 13762 89
imp 13763 89
imp 13735 13764
imp 13765 89
imp 13766 89
all 13767
imp 13768 89
spec 13726 5 2805
spec 13767 1 2805
s 8167
= 357 13772
imp 13773 89
all 13774
imp 13775 89
* 1 13772
+ 13777 51
= 127 13778
imp 13779 89
all 13780
imp 13781 89
imp 13782 89
imp 13776 13783
imp 13784 89
= 428 458
imp 13786 89
all 13787
imp 13788 89
= 428 1022
imp 13790 89
all 13791
imp 13792 89
* 51 127
s 13794
= 7 13795
imp 13796 89
all 13797
imp 13798 89
* 1 13795
+ 13800 5
= 240 13801
imp 13802 89
all 13803
imp 13804 89
imp 13805 89
imp 13799 13806
imp 13807 89
s 8164
= 7 13809
imp 13810 89
all 13811
imp 13812 89
* 1 13809
+ 13814 5
= 112 13815
imp 13816 89
all 13817
imp 13818 89
imp 13819 89
imp 13813 13820
imp 13821 89
imp 13808 13822
imp 13793 13823
spec 13603 0 2805
spec 13824 51 13825
spec 432 240 2805
mp 13789 13826 13827
mp 13785 13828 2805
mp 372 2805 13829
= 5 494
imp 13831 89
* 380 240
s 13833
= 379 13834
imp 13835 89
all 13836
imp 13837 89
* 1 13834
+ 13839 377
= 457 13840
imp 13841 89
all 13842
imp 13843 89
imp 13844 89
imp 13838 13845
imp 13846 89
= 5722 1222
imp 13848 89
all 13849
imp 13850 89
= 4700 1187
imp 13852 89
all 13853
imp 13854 89
* 4699 457
s 13856
= 7 13857
imp 13858 89
all 13859
imp 13860 89
* 1 13857
+ 13862 5
= 494 13863
imp 13864 89
all 13865
imp 13866 89
imp 13867 89
imp 13861 13868
imp 13869 89
* 4699 127
s 13871
= 7 13872
imp 13873 89
all 13874
imp 13875 89
* 1 13872
+ 13877 5
= 240 13878
imp 13879 89
all 13880
imp 13881 89
imp 13882 89
imp 13876 13883
imp 13884 89
imp 13870 13885
imp 13855 13886
imp 911 13600
imp 5736 13888
all 13889
spec 13890 6 2805
spec 13887 58 13891
= 4700 6
imp 13893 89
all 13894
imp 13895 89
imp 11439 13896
spec 175 6 2805
spec 13897 494 13898
mp 1116 13899 2805
mp 13851 13892 13900
= 400 935
imp 13902 89
all 13903
imp 13904 89
* 261 457
s 13906
= 7 13907
imp 13908 89
all 13909
imp 13910 89
* 1 13907
+ 13912 5
= 494 13913
imp 13914 89
all 13915
imp 13916 89
imp 13917 89
imp 13911 13918
imp 13919 89
+ 13189 1
= 13921 13857
imp 13922 89
all 13923
imp 13924 89
+ 13862 13188
= 494 13926
imp 13927 89
all 13928
imp 13929 89
imp 13930 89
imp 13925 13931
imp 13932 89
imp 13920 13933
imp 13905 13934
* 380 494
s 13936
= 379 13937
imp 13938 89
all 13939
imp 13940 89
* 1 13937
+ 13942 377
= 902 13943
imp 13944 89
all 13945
imp 13946 89
imp 13947 89
imp 13941 13948
imp 13949 89
imp 911 13950
imp 1218 13951
all 13952
spec 13953 5 2805
spec 13935 1 13954
mp 1116 13955 2805
all 13890
imp 2100 945
all 13958
all 13959
= 400 1187
imp 13961 89
all 13962
imp 13963 89
imp 348 13920
imp 13964 13965
imp 13960 13966
* 168 935
s 13968
= 7 13969
imp 13970 89
all 13971
imp 13972 89
* 1 13969
+ 13974 5
= 1036 13975
imp 13976 89
all 13977
imp 13978 89
imp 13979 89
imp 13973 13980
imp 13981 89
imp 13982 911
imp 1948 13983
all 13984
all 13985
imp 13600 911
imp 5736 13987
imp 13986 13988
all 13989
* 168 1036
s 13991
= 7 13992
imp 13993 89
all 13994
imp 13995 89
* 1 13992
+ 13997 5
= 1179 13998
imp 13999 89
all 14000
imp 14001 89
imp 14002 89
imp 13996 14003
imp 14004 89
imp 14005 944
imp 800 14006
all 14007
all 14008
imp 815 944
imp 952 14010
imp 14009 14011
all 14012
all 14013
* 168 1179
s 14015
= 7 14016
imp 14017 89
all 14018
imp 14019 89
* 1 14016
+ 14021 5
= 1084 14022
imp 14023 89
all 14024
imp 14025 89
imp 14026 89
imp 14020 14027
imp 14028 89
= 1036 808
imp 14030 89
all 14031
imp 14032 89
imp 14033 89
imp 806 14034
imp 14035 89
imp 14029 14036
imp 800 14037
all 14038
all 14039
= 902 856
imp 14041 89
all 14042
imp 14043 89
imp 14044 89
imp 854 14045
imp 14046 89
imp 14047 13982
imp 952 14048
imp 14040 14049
all 14050
all 14051
all 14052
* 168 1084
s 14054
= 7 14055
imp 14056 89
all 14057
imp 14058 89
* 1 14055
+ 14060 5
= 1047 14061
imp 14062 89
all 14063
imp 14064 89
imp 14065 89
imp 14059 14066
imp 14067 89
imp 14068 815
imp 800 14069
all 14070
all 14071
imp 959 14005
imp 952 14073
imp 14072 14074
all 14075
all 14076
all 14077
all 14078
= 1076 937
imp 14080 89
all 14081
imp 14082 89
imp 14083 89
imp 934 14084
imp 14085 89
imp 14086 815
imp 800 14087
all 14088
all 14089
= 1084 808
imp 14091 89
all 14092
imp 14093 89
imp 14094 89
imp 806 14095
imp 14096 89
imp 959 14097
imp 952 14098
imp 14090 14099
all 14100
all 14101
all 14102
all 14103
all 14104
spec 968 240 2805
spec 14105 127 14106
spec 14079 112 14107
spec 14053 17 14108
spec 14014 1022 14109
spec 13990 5 14110
spec 13967 1 14111
mp 13957 14112 2805
mp 13554 14113 2805
mp 307 14114 2805
mp 13600 13956 14115
mp 13847 13901 14116
intro 14117
= 25 902
imp 14119 89
all 14120
imp 14121 89
imp 2730 89
imp 14123 11439
imp 121 14124
spec 210 5 2805
spec 14125 494 14126
= 400 6
imp 14128 89
all 14129
imp 14130 89
imp 14131 121
spec 615 5 2805
spec 14132 494 14133
mp 13554 14134 2805
mp 14122 14127 14135
mp 13832 14136 2805
mp 1116 14118 14137
mp 395 2805 14138
intro 14139
* 6 17
s 14141
+ 14142 1
s 6
* 14144 127
s 14145
= 14143 14146
imp 14147 89
all 14148
imp 14149 89
* 1 14146
+ 14151 14141
= 240 14152
imp 14153 89
all 14154
imp 14155 89
imp 14156 89
imp 14150 14157
imp 14158 89
subst 3933 5 494 2805 4017
+ 1189 1
* 2104 127
s 14162
= 14161 14163
imp 14164 89
all 14165
imp 14166 89
* 1 14163
+ 14168 1188
= 240 14169
imp 14170 89
all 14171
imp 14172 89
imp 14173 89
imp 14167 14174
imp 14175 89
= 7 6982
imp 14177 89
all 14178
imp 14179 89
* 1 6982
+ 14181 5
= 127 14182
imp 14183 89
all 14184
imp 14185 89
imp 14186 89
imp 14180 14187
imp 14188 89
= 1023 6982
imp 14190 89
all 14191
imp 14192 89
+ 14181 494
= 127 14194
imp 14195 89
all 14196
imp 14197 89
imp 14198 89
imp 14193 14199
imp 14200 89
= 5534 7009
imp 14202 89
all 14203
imp 14204 89
* 1 7009
+ 14206 902
= 240 14207
imp 14208 89
all 14209
imp 14210 89
imp 14211 89
imp 14205 14212
imp 14213 89
= 7 7009
imp 14215 89
all 14216
imp 14217 89
+ 14206 5
= 240 14219
imp 14220 89
all 14221
imp 14222 89
imp 14223 89
imp 14218 14224
imp 14225 89
imp 14226 12998
imp 14214 14227
= 169 7036
imp 14229 89
all 14230
imp 14231 89
* 1 7036
+ 14233 17
= 457 14234
imp 14235 89
all 14236
imp 14237 89
imp 14238 89
imp 14232 14239
imp 14240 89
= 7 7036
imp 14242 89
all 14243
imp 14244 89
+ 14233 5
= 457 14246
imp 14247 89
all 14248
imp 14249 89
imp 14250 89
imp 14245 14251
imp 14252 89
imp 14253 104
imp 14241 14254
all 14255
= 169 13907
imp 14257 89
all 14258
imp 14259 89
+ 13912 17
= 494 14261
imp 14262 89
all 14263
imp 14264 89
imp 14265 89
imp 14260 14266
imp 14267 89
imp 13920 104
imp 14268 14269
all 14270
all 14271
= 902 329
imp 14273 89
all 14274
imp 14275 89
imp 14276 89
imp 327 14277
imp 14278 89
= 902 341
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
imp 340 14284
imp 14285 89
imp 14286 104
imp 14279 14287
all 14288
all 14289
all 14290
spec 354 112 2805
spec 14291 17 14292
spec 14272 494 14293
spec 14256 457 14294
spec 14228 1 14295
* 1222 240
s 14297
= 1023 14298
imp 14299 89
all 14300
imp 14301 89
* 1 14298
+ 14303 494
= 457 14304
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
imp 14302 14309
imp 14310 89
= 5534 1222
imp 14312 89
all 14313
imp 14314 89
= 6300 1187
imp 14316 89
all 14317
imp 14318 89
* 1187 457
s 14320
= 7 14321
imp 14322 89
all 14323
imp 14324 89
* 1 14321
+ 14326 5
= 494 14327
imp 14328 89
all 14329
imp 14330 89
imp 14331 89
imp 14325 14332
imp 14333 89
imp 14334 14226
imp 14319 14335
spec 13890 494 2805
spec 14336 457 14337
spec 92 1022 2805
mp 14315 14338 14339
mp 14311 14340 2805
mp 14201 14296 14341
= 169 729
imp 14343 89
all 14344
imp 14345 89
* 1 729
+ 14347 17
= 240 14348
imp 14349 89
all 14350
imp 14351 89
imp 14352 89
imp 14346 14353
imp 14354 89
subst 14355 5 494 2805 2805
mp 14189 14342 14356
subst 14176 457 1 14357 2805
subst 14159 494 5 14160 14358
mp 395 2805 14359
intro 14360
mp 13832 14140 14361
intro 14362
dne 14363
intro 14364
intro 14365
gen 14366
gen 14367
mp 13557 2805 14368
mp 13575 14369 2805
intro 14370
mp 13578 13830 14371
intro 14372
mp 13581 13771 14373
intro 14374
mp 13769 13770 14375
intro 14376
intro 14377
mp 13604 2805 2805
intro 14379
intro 14380
mp 13606 2805 14381
intro 14382
dne 14383
mp 13604 14378 14384
intro 14385
mp 13575 2805 2805
intro 14387
intro 14388
mp 13606 2805 14389
intro 14390
dne 14391
mp 13575 14386 14392
intro 14393
mp 13607 14394 2805
mp 13728 2805 14395
intro 14396
gen 14397
mp 13609 2805 14398
intro 14399
dne 14400
mp 13701 2805 14401
intro 14402
gen 14403
mp 13612 13671 14404
intro 14405
dne 14406
intro 14407
mp 891 2805 2805
intro 14409
intro 14410
mp 974 2805 14411
intro 14412
dne 14413
mp 891 14408 14414
intro 14415
mp 972 2805 2805
intro 14417
intro 14418
mp 974 2805 14419
intro 14420
dne 14421
mp 972 14416 14422
intro 14423
mp 975 2805 2805
intro 14425
intro 14426
mp 977 2805 14427
intro 14428
dne 14429
mp 975 14424 14430
intro 14431
mp 372 2805 2805
intro 14433
intro 14434
mp 977 2805 14435
intro 14436
dne 14437
mp 372 14432 14438
intro 14439
mp 978 14440 2805
mp 13587 2805 14441
intro 14442
gen 14443
mp 980 2805 14444
intro 14445
dne 14446
mp 13550 2805 14447
intro 14448
gen 14449
mp 983 2805 14450
intro 14451
dne 14452
intro 14453
gen 14454
gen 14455
mp 1014 13523 14456
intro 14457
* 261 494
s 14459
= 7 14460
imp 14461 89
all 14462
imp 14463 89
* 1 14460
+ 14465 5
= 902 14466
imp 14467 89
all 14468
imp 14469 89
imp 14470 89
imp 14464 14471
imp 14472 89
imp 14473 89
all 14474
imp 944 89
all 14476
imp 14477 89
= 1036 300
imp 14479 89
all 14480
imp 14481 89
imp 14482 89
imp 298 14483
imp 14484 89
imp 14485 89
all 14486
imp 14487 89
all 14488
spec 455 457 2805
spec 14489 240 14490
spec 14478 5 14491
= 169 14460
imp 14493 89
all 14494
imp 14495 89
+ 14465 17
= 902 14497
imp 14498 89
all 14499
imp 14500 89
imp 14501 89
imp 14496 14502
imp 14503 89
* 238 902
s 14505
= 7 14506
imp 14507 89
all 14508
imp 14509 89
* 1 14506
+ 14511 5
= 935 14512
imp 14513 89
all 14514
imp 14515 89
imp 14516 89
imp 14510 14517
imp 14518 89
= 169 688
imp 14520 89
all 14521
imp 14522 89
* 1 688
+ 14524 17
= 457 14525
imp 14526 89
all 14527
imp 14528 89
imp 14529 89
imp 14523 14530
imp 14531 89
= 7 688
imp 14533 89
all 14534
imp 14535 89
+ 14524 5
= 457 14537
imp 14538 89
all 14539
imp 14540 89
imp 14541 89
imp 14536 14542
imp 14543 89
* 238 457
s 14545
= 169 14546
imp 14547 89
all 14548
imp 14549 89
* 1 14546
+ 14551 17
= 494 14552
imp 14553 89
all 14554
imp 14555 89
imp 14556 89
imp 14550 14557
imp 14558 89
= 7 14546
imp 14560 89
all 14561
imp 14562 89
+ 14551 5
= 494 14564
imp 14565 89
all 14566
imp 14567 89
imp 14568 89
imp 14563 14569
imp 14570 89
imp 14571 104
imp 14559 14572
* 241 494
s 14574
= 169 14575
imp 14576 89
all 14577
imp 14578 89
* 1 14575
+ 14580 17
= 902 14581
imp 14582 89
all 14583
imp 14584 89
imp 14585 89
imp 14579 14586
imp 14587 89
= 7 14575
imp 14589 89
all 14590
imp 14591 89
+ 14580 5
= 902 14593
imp 14594 89
all 14595
imp 14596 89
imp 14597 89
imp 14592 14598
imp 14599 89
imp 14600 104
imp 14588 14601
all 14602
* 261 902
s 14604
= 169 14605
imp 14606 89
all 14607
imp 14608 89
* 1 14605
+ 14610 17
= 935 14611
imp 14612 89
all 14613
imp 14614 89
imp 14615 89
imp 14609 14616
imp 14617 89
= 7 14605
imp 14619 89
all 14620
imp 14621 89
+ 14610 5
= 935 14623
imp 14624 89
all 14625
imp 14626 89
imp 14627 89
imp 14622 14628
imp 14629 89
imp 14630 104
imp 14618 14631
all 14632
all 14633
= 1036 329
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
imp 327 14639
imp 14640 89
= 1036 341
imp 14642 89
all 14643
imp 14644 89
imp 14645 89
imp 340 14646
imp 14647 89
imp 14648 104
imp 14641 14649
all 14650
all 14651
all 14652
spec 354 240 2805
spec 14653 127 14654
spec 14634 17 14655
spec 14603 1 14656
spec 14573 5 14657
imp 14519 14571
imp 1942 14659
imp 895 13983
all 14661
spec 14662 17 2805
spec 14660 1 14663
mp 2094 14664 2805
mp 14473 14665 2805
mp 14544 14658 14666
mp 14532 14667 2805
subst 14519 1 5 14668 2805
mp 14504 2805 14669
intro 14670
gen 14671
mp 14475 14492 14672
intro 14673
dne 14674
intro 14675
intro 14676
intro 14677
gen 14678
gen 14679
gen 14680
gen 14681
gen 14682
gen 14683
gen 14684
mp 969 14458 14685
intro 14686
imp 672 631
imp 592 14688
all 14689
+ 240 17
+ 14691 1
= 14692 5
imp 14693 89
all 14694
imp 14695 89
imp 14696 89
imp 14690 14697
imp 14698 89
imp 14699 89
imp 592 14700
imp 14701 89
imp 14702 89
all 14703
+ 1312 1
= 14705 5
imp 14706 89
all 14707
imp 14708 89
imp 14709 89
imp 634 14710
imp 14711 89
imp 14712 89
imp 592 14713
imp 14714 89
imp 14715 89
all 14716
imp 14717 89
spec 644 113 2805
spec 14718 5 14719
imp 944 307
imp 498 14721
all 14722
all 14723
imp 14724 89
imp 551 14725
imp 14726 89
imp 14727 89
all 14728
imp 14729 89
imp 14730 89
all 14731
imp 14732 89
imp 911 863
imp 895 14734
all 14735
all 14736
imp 14737 89
all 14738
imp 4549 631
imp 592 14740
all 14741
imp 944 863
imp 498 14743
all 14744
all 14745
imp 14746 89
all 14747
imp 14748 89
imp 2568 14749
imp 14742 14750
imp 592 14751
imp 13982 863
imp 800 14753
all 14754
all 14755
imp 14756 89
all 14757
imp 14758 89
imp 2416 14759
imp 634 14760
imp 592 14761
all 14762
= 1179 808
imp 14764 89
all 14765
imp 14766 89
imp 14767 89
imp 806 14768
imp 14769 89
imp 14770 863
imp 800 14771
all 14772
all 14773
imp 14774 89
all 14775
imp 14776 89
imp 2973 14777
imp 634 14778
imp 592 14779
all 14780
all 14781
spec 876 127 2805
spec 14782 112 14783
spec 14763 17 14784
spec 14752 1 14785
mp 592 14786 2805
mp 14690 14787 2805
= 1709 14691
imp 14789 89
all 14790
imp 14791 89
= 1030 1312
imp 14793 89
all 14794
imp 14795 89
imp 14709 2568
imp 14796 14797
= 2412 17
imp 14799 89
all 14800
imp 14801 89
imp 108 2416
imp 14802 14803
all 14804
spec 125 127 2805
spec 14805 8314 14806
spec 14798 1 14807
= 8314 8314
spec 14790 5 2805
refl 8314
law 14811
mp 14809 14810 14812
intro 14813
mp 14792 14808 14814
mp 14696 14815 2805
mp 2507 14788 14816
imp 13982 307
imp 1116 14818
all 14819
all 14820
imp 14821 89
imp 11186 14822
imp 14823 89
imp 14824 89
all 14825
imp 14826 89
imp 14827 89
all 14828
imp 14829 89
= 239 13481
imp 14831 89
all 14832
imp 14833 89
* 1 13481
+ 14835 127
= 5 14836
imp 14837 89
all 14838
imp 14839 89
imp 14840 89
imp 14834 14841
imp 14842 89
= 127 13593
imp 14844 89
all 14845
imp 14846 89
imp 14847 89
imp 13591 14848
imp 14849 89
= 112 13593
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
imp 13591 14855
imp 14856 89
imp 14850 14857
imp 498 14858
all 14859
all 14860
imp 14861 89
imp 14843 14862
imp 14863 89
imp 14864 89
all 14865
imp 4549 720
imp 592 14867
all 14868
= 8 457
imp 14870 89
all 14871
imp 14872 89
imp 14873 786
imp 592 14874
all 14875
* 458 127
s 14877
= 169 14878
imp 14879 89
all 14880
imp 14881 89
* 1 14878
+ 14883 17
= 5 14884
imp 14885 89
all 14886
imp 14887 89
imp 14888 89
imp 14882 14889
imp 14890 89
= 240 808
imp 14892 89
all 14893
imp 14894 89
imp 14895 89
imp 806 14896
imp 14897 89
imp 14898 822
imp 1116 14899
all 14900
all 14901
imp 14902 89
imp 14891 14903
imp 14904 89
imp 14905 89
all 14906
imp 14907 89
imp 627 14908
imp 14876 14909
imp 782 14910
imp 627 676
imp 592 14912
all 14913
= 5 14525
imp 14915 89
all 14916
imp 14917 89
imp 14918 89
imp 14523 14919
imp 14920 89
= 457 904
imp 14922 89
all 14923
imp 14924 89
imp 14925 89
imp 901 14926
imp 14927 89
= 112 904
imp 14929 89
all 14930
imp 14931 89
imp 14932 89
imp 901 14933
imp 14934 89
imp 14928 14935
imp 800 14936
all 14937
all 14938
imp 14939 89
imp 14921 14940
imp 14941 89
imp 14942 89
all 14943
imp 14944 89
imp 672 14945
imp 14914 14946
imp 668 14947
all 14948
spec 838 1 2805
spec 837 5 14950
spec 14949 112 14951
spec 14911 17 14952
mp 588 14953 2805
mp 14869 14954 2805
= 14705 17
imp 14956 89
all 14957
imp 14958 89
= 113 1312
imp 14960 89
all 14961
imp 14962 89
= 128 6013
imp 14964 89
all 14965
imp 14966 89
+ 6013 1
= 14968 5
imp 14969 89
all 14970
imp 14971 89
imp 14972 848
imp 14967 14973
imp 108 2507
imp 3168 14975
all 14976
spec 125 17 2805
spec 14977 14691 14978
spec 14974 5 14979
+ 17 240
= 14981 14691
spec 14961 240 2805
= 113 4535
spec 15 17 2805
spec 14984 240 14985
mp 14982 14983 14986
intro 14987
mp 14963 14980 14988
mp 14959 14989 2805
mp 117 14955 14990
= 2663 1623
imp 14992 89
all 14993
imp 14994 89
+ 1628 457
= 17 14996
imp 14997 89
all 14998
imp 14999 89
imp 15000 89
imp 14995 15001
imp 15002 89
imp 14005 307
imp 1618 15004
all 15005
all 15006
imp 15007 89
imp 15003 15008
imp 15009 89
imp 15010 89
all 15011
imp 15012 89
imp 15013 89
all 15014
imp 15015 89
spec 15014 1 2805
imp 944 14857
imp 498 15018
all 15019
all 15020
imp 15021 89
imp 14843 15022
imp 15023 89
spec 14825 17 2805
mp 14843 2805 2805
= 240 13913
imp 15027 89
all 15028
imp 15029 89
imp 15030 89
imp 13911 15031
imp 15032 89
= 127 13913
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
imp 13911 15038
imp 15039 89
imp 15033 15040
imp 5598 15041
= 240 904
imp 15043 89
all 15044
imp 15045 89
imp 15046 89
imp 901 15047
imp 15048 89
imp 14928 15049
imp 1618 15050
all 15051
spec 15052 5 2805
spec 15042 1 15053
mp 498 15054 2805
* 261 935
s 15056
= 7 15057
imp 15058 89
all 15059
imp 15060 89
* 1 15057
+ 15062 5
= 1036 15063
imp 15064 89
all 15065
imp 15066 89
imp 15067 89
imp 15061 15068
imp 15069 89
imp 15070 15033
imp 5598 15071
imp 14005 14928
imp 1618 15073
all 15074
spec 15075 5 2805
spec 15072 1 15076
mp 498 15077 2805
mp 944 15078 2805
mp 14850 15055 15079
intro 15080
intro 15081
gen 15082
gen 15083
mp 15021 15026 15084
intro 15085
mp 15024 15025 15086
intro 15087
mp 14827 15017 15088
intro 15089
intro 15090
mp 14861 2805 2805
intro 15092
intro 15093
mp 14863 2805 15094
intro 15095
dne 15096
mp 14861 15091 15097
intro 15098
intro 15026
intro 15100
mp 14863 2805 15101
intro 15102
dne 15103
mp 14843 15099 15104
intro 15105
mp 14864 15106 2805
mp 15016 2805 15107
intro 15108
gen 15109
mp 14866 14991 15110
intro 15111
dne 15112
mp 14830 2805 15113
intro 15114
gen 15115
mp 14739 14817 15116
intro 15117
dne 15118
intro 15119
mp 14696 2805 2805
intro 15121
intro 15122
mp 14698 2805 15123
intro 15124
dne 15125
mp 14696 15120 15126
intro 15127
mp 14690 2805 2805
intro 15129
intro 15130
mp 14698 2805 15131
intro 15132
dne 15133
mp 14690 15128 15134
intro 15135
mp 14699 2805 2805
intro 15137
intro 15138
mp 14701 2805 15139
intro 15140
dne 15141
mp 14699 15136 15142
intro 15143
mp 592 2805 2805
intro 15145
intro 15146
mp 14701 2805 15147
intro 15148
dne 15149
mp 592 15144 15150
intro 15151
mp 14702 15152 2805
mp 14733 2805 15153
intro 15154
gen 15155
mp 14704 14720 15156
intro 15157
dne 15158
gen 15159
gen 15160
gen 15161
gen 15162
mp 928 14687 15163
intro 15164
imp 911 14857
imp 4408 15166
all 15167
all 15168
imp 15169 89
all 15170
imp 15171 89
imp 627 15172
all 15173
spec 15173 5 2805
spec 92 5 2805
mp 11684 15175 15176
intro 15177
= 169 238
imp 15179 89
all 15180
imp 15181 89
imp 15182 15166
all 15183
all 15184
imp 15185 89
all 15186
imp 15187 89
imp 727 15188
imp 15173 15189
all 15190
imp 376 864
all 15192
all 15193
imp 15194 89
all 15195
imp 15196 89
imp 11108 15197
ind 15173
= 0 300
imp 15200 89
all 15201
imp 15202 89
imp 15203 89
imp 298 15204
imp 15205 89
imp 13600 15206
imp 376 15207
all 15208
all 15209
spec 15195 0 2805
imp 97 11439
imp 11141 15212
spec 11444 0 11445
spec 15213 5 15214
mp 376 15215 2805
spec 97 5 2805
mp 11108 15216 15217
mp 11434 11435 15218
intro 15219
dne 15220
intro 15221
intro 15222
gen 15223
gen 15224
mp 15210 15211 15225
intro 15226
intro 15227
mp 15198 15199 15228
mp 627 2805 2805
= 169 241
imp 15231 89
all 15232
imp 15233 89
imp 944 822
imp 15234 15235
all 15236
all 15237
imp 15238 89
all 15239
imp 15240 89
imp 13920 89
all 15242
imp 911 89
all 15244
imp 15245 89
= 935 300
imp 15247 89
all 15248
imp 15249 89
imp 15250 89
imp 298 15251
imp 15252 89
imp 15253 89
all 15254
imp 15255 89
all 15256
spec 455 240 2805
spec 15257 127 15258
spec 15246 5 15259
imp 13982 14935
imp 462 15261
all 15262
all 15263
imp 15264 89
all 15265
imp 15266 89
* 238 240
s 15268
= 169 15269
imp 15270 89
all 15271
imp 15272 89
* 1 15269
+ 15274 17
= 5 15275
imp 15276 89
all 15277
imp 15278 89
imp 15279 89
imp 15273 15280
imp 15281 89
imp 15049 14935
imp 895 15283
all 15284
all 15285
imp 15286 89
imp 15282 15287
imp 15288 89
imp 15289 89
all 15290
= 428 240
imp 15292 89
all 15293
imp 15294 89
= 59 457
imp 15296 89
all 15297
imp 15298 89
imp 4549 15299
imp 592 15300
all 15301
* 241 457
s 15303
= 169 15304
imp 15305 89
all 15306
imp 15307 89
* 1 15304
+ 15309 17
= 5 15310
imp 15311 89
all 15312
imp 15313 89
imp 15314 89
imp 15308 15315
imp 15316 89
= 457 937
imp 15318 89
all 15319
imp 15320 89
imp 15321 89
imp 934 15322
imp 15323 89
= 112 937
imp 15325 89
all 15326
imp 15327 89
imp 15328 89
imp 934 15329
imp 15330 89
imp 15324 15331
imp 498 15332
all 15333
all 15334
imp 15335 89
imp 15317 15336
imp 15337 89
imp 15338 89
all 15339
imp 15340 89
imp 4549 15341
imp 15302 15342
imp 15295 15343
= 428 457
imp 15345 89
all 15346
imp 15347 89
= 59 494
imp 15349 89
all 15350
imp 15351 89
imp 627 15352
imp 592 15353
all 15354
= 5 14497
imp 15356 89
all 15357
imp 15358 89
imp 15359 89
imp 14496 15360
imp 15361 89
= 494 13975
imp 15363 89
all 15364
imp 15365 89
imp 15366 89
imp 13973 15367
imp 15368 89
= 112 13975
imp 15370 89
all 15371
imp 15372 89
imp 15373 89
imp 13973 15374
imp 15375 89
imp 15369 15376
imp 800 15377
all 15378
all 15379
imp 15380 89
imp 15362 15381
imp 15382 89
imp 15383 89
all 15384
imp 15385 89
imp 14873 15386
imp 15355 15387
imp 15348 15388
all 15389
= 902 808
imp 15391 89
all 15392
imp 15393 89
imp 15394 89
imp 806 15395
imp 15396 89
imp 15397 822
imp 800 15398
all 15399
all 15400
imp 15401 89
imp 796 15402
imp 15403 89
imp 15404 89
all 15405
imp 15406 89
imp 627 15407
imp 789 15408
imp 782 15409
all 15410
all 15411
spec 838 5 2805
spec 15412 112 15413
spec 15390 17 15414
spec 15344 1 15415
mp 668 15416 2805
= 8 494
imp 15418 89
all 15419
imp 15420 89
imp 15421 15299
imp 592 15422
spec 15423 1 2805
mp 592 15424 2805
imp 2507 108
imp 3163 15426
spec 125 1 2805
spec 124 112 15428
spec 15427 240 15429
mp 672 15430 2805
mp 5281 15431 2805
mp 14873 15425 15432
intro 15433
intro 15434
gen 15435
mp 679 15417 15436
= 2412 127
imp 15438 89
all 15439
imp 15440 89
imp 2973 108
imp 14122 15442
spec 124 457 15428
spec 15443 112 15444
* 238 494
s 15446
= 7 15447
imp 15448 89
all 15449
imp 15450 89
* 1 15447
+ 15452 5
= 902 15453
imp 15454 89
all 15455
imp 15456 89
imp 15457 89
imp 15451 15458
imp 15459 89
= 8 902
imp 15461 89
all 15462
imp 15463 89
imp 15460 15464
= 8 935
imp 15466 89
all 15467
imp 15468 89
imp 944 15469
all 15470
= 8 1036
imp 15472 89
all 15473
imp 15474 89
imp 14485 15475
all 15476
all 15477
spec 843 457 2805
spec 15478 240 15479
spec 15471 17 15480
spec 15465 1 15481
mp 13920 15482 2805
mp 15421 15445 15483
mp 15441 15484 2805
mp 672 15437 15485
imp 14005 15331
imp 13366 15487
all 15488
all 15489
imp 15490 89
all 15491
imp 15492 89
spec 15491 1 2805
= 5 240
imp 15495 89
= 457 14623
imp 15497 89
all 15498
imp 15499 89
imp 15500 89
imp 14622 15501
imp 15502 89
= 127 14623
imp 15504 89
all 15505
imp 15506 89
imp 15507 89
imp 14622 15508
imp 15509 89
imp 15503 15510
imp 3069 15511
= 240 13975
imp 15513 89
all 15514
imp 15515 89
imp 15516 89
imp 13973 15517
imp 15518 89
imp 15369 15519
imp 1116 15520
all 15521
spec 15522 5 2805
spec 15512 1 15523
mp 895 15524 2805
* 261 1036
s 15526
= 7 15527
imp 15528 89
all 15529
imp 15530 89
* 1 15527
+ 15532 5
= 1179 15533
imp 15534 89
all 15535
imp 15536 89
imp 15537 89
imp 15531 15538
imp 15539 89
imp 15540 15503
imp 3069 15541
imp 14029 15369
imp 1116 15543
all 15544
spec 15545 5 2805
spec 15542 1 15546
mp 895 15547 2805
mp 13982 15548 2805
mp 15049 15525 15549
intro 15550
spec 14125 240 14126
spec 14132 240 14133
mp 462 15553 2805
mp 5073 15552 15554
mp 15496 15555 2805
mp 895 15551 15556
mp 14935 2805 15557
intro 15558
* 6 902
s 15560
= 169 15561
imp 15562 89
all 15563
imp 15564 89
* 1 15561
+ 15566 17
= 127 15567
imp 15568 89
all 15569
imp 15570 89
imp 15571 89
imp 15565 15572
imp 15573 89
subst 3933 5 240 2805 4017
* 458 935
s 15576
= 7 15577
imp 15578 89
all 15579
imp 15580 89
* 1 15577
+ 15582 5
= 1036 15583
imp 15584 89
all 15585
imp 15586 89
imp 15587 89
imp 15581 15588
imp 15589 89
* 1022 902
s 15591
= 7 15592
imp 15593 89
all 15594
imp 15595 89
* 1 15592
+ 15597 5
= 127 15598
imp 15599 89
all 15600
imp 15601 89
imp 15602 89
imp 15596 15603
imp 15604 89
= 239 15577
imp 15606 89
all 15607
imp 15608 89
+ 15582 127
= 1036 15610
imp 15611 89
all 15612
imp 15613 89
imp 15614 89
imp 15609 15615
imp 15616 89
* 1022 1036
s 15618
= 1046 15619
imp 15620 89
all 15621
imp 15622 89
* 1 15619
+ 15624 240
= 1179 15625
imp 15626 89
all 15627
imp 15628 89
imp 15629 89
imp 15623 15630
imp 15631 89
= 7 15619
imp 15633 89
all 15634
imp 15635 89
+ 15624 5
= 1179 15637
imp 15638 89
all 15639
imp 15640 89
imp 15641 89
imp 15636 15642
imp 15643 89
imp 15644 12332
imp 15632 15645
* 1222 1179
s 15647
= 169 15648
imp 15649 89
all 15650
imp 15651 89
* 1 15648
+ 15653 17
= 1084 15654
imp 15655 89
all 15656
imp 15657 89
imp 15658 89
imp 15652 15659
imp 15660 89
= 7 15648
imp 15662 89
all 15663
imp 15664 89
+ 15653 5
= 1084 15666
imp 15667 89
all 15668
imp 15669 89
imp 15670 89
imp 15665 15671
imp 15672 89
imp 15673 104
imp 15661 15674
all 15675
* 261 1084
s 15677
= 169 15678
imp 15679 89
all 15680
imp 15681 89
* 1 15678
+ 15683 17
= 1047 15684
imp 15685 89
all 15686
imp 15687 89
imp 15688 89
imp 15682 15689
imp 15690 89
= 7 15678
imp 15692 89
all 15693
imp 15694 89
+ 15683 5
= 1047 15696
imp 15697 89
all 15698
imp 15699 89
imp 15700 89
imp 15695 15701
imp 15702 89
imp 15703 104
imp 15691 15704
all 15705
all 15706
= 1076 329
imp 15708 89
all 15709
imp 15710 89
imp 15711 89
imp 327 15712
imp 15713 89
= 1076 341
imp 15715 89
all 15716
imp 15717 89
imp 15718 89
imp 340 15719
imp 15720 89
imp 15721 104
imp 15714 15722
all 15723
all 15724
all 15725
spec 354 935 2805
spec 15726 902 15727
spec 15707 240 15728
spec 15676 112 15729
spec 15646 1 15730
mp 15617 15731 2805
mp 15590 15732 2805
subst 15605 112 1 15733 2805
intro 15734
* 6 1036
s 15736
= 169 15737
imp 15738 89
all 15739
imp 15740 89
* 1 15737
+ 15742 17
= 1179 15743
imp 15744 89
all 15745
imp 15746 89
imp 15747 89
imp 15741 15748
imp 15749 89
subst 13038 240 5 15575 13099
subst 15750 5 240 15751 2805
mp 15590 15735 15752
subst 15574 240 5 15575 15753
mp 14935 2805 15754
intro 15755
mp 15496 15559 15756
intro 15757
dne 15758
intro 15759
intro 15760
gen 15761
gen 15762
mp 15264 15494 15763
intro 15764
intro 15765
mp 15286 2805 2805
intro 15767
intro 15768
mp 15288 2805 15769
intro 15770
dne 15771
mp 15286 15766 15772
intro 15773
mp 15282 2805 2805
intro 15775
intro 15776
mp 15288 2805 15777
intro 15778
dne 15779
mp 15282 15774 15780
intro 15781
mp 15289 15782 2805
mp 15493 2805 15783
intro 15784
gen 15785
mp 15291 15486 15786
intro 15787
dne 15788
mp 15267 2805 15789
intro 15790
gen 15791
mp 15243 15260 15792
intro 15793
dne 15794
mp 15241 2805 15795
intro 15796
gen 15797
mp 15171 15230 15798
intro 15799
dne 15800
intro 15801
= 25 168
imp 15803 89
all 15804
imp 15805 89
imp 186 108
imp 15806 15807
spec 124 193 15428
spec 15808 17 15809
spec 102 1 2805
mp 102 15810 15811
mp 727 15812 2805
mp 627 15802 15813
intro 15814
intro 15815
gen 15816
mp 15191 15229 15817
mp 15174 15178 15818
intro 15819
intro 15820
intro 15821
gen 15822
gen 15823
gen 15824
gen 15825
mp 877 15165 15826
intro 15827
mp 304 2805 2805
intro 15829
intro 15830
mp 306 2805 15831
intro 15832
dne 15833
+ 5 299
= 15835 127
spec 3161 299 2805
* 5 323
+ 17 15838
= 15839 1
subst 13103 127 300 2805 13240
= 25 42
spec 15 5 2805
spec 15842 299 15843
subst 15840 300 127 15841 15844
mp 15836 15837 15845
intro 15846
mp 3163 2805 15847
intro 15848
gen 15849
mp 303 15834 15850
intro 15851
dne 15852
intro 15853
gen 15854
gen 15855
gen 15856
gen 15857
mp 844 15828 15858
intro 15859
* 6 240
s 15861
* 15862 1
* 15269 17
s 15864
= 15863 15865
imp 15866 89
all 15867
imp 15868 89
imp 2310 15869
all 15870
imp 15871 89
all 15872
imp 204 676
imp 592 15874
all 15875
* 6 457
s 15877
* 15878 1
* 13907 17
s 15880
= 15879 15881
imp 15882 89
all 15883
imp 15884 89
imp 727 15885
all 15886
imp 15887 89
all 15888
imp 15889 89
imp 15876 15890
imp 668 15891
spec 744 17 2805
spec 15892 5 15893
mp 782 15894 2805
mp 789 15895 2805
= 400 15269
imp 15897 89
all 15898
imp 15899 89
+ 15274 112
= 5 15901
imp 15902 89
all 15903
imp 15904 89
imp 15905 89
imp 15900 15906
imp 15907 89
imp 911 14935
imp 895 15909
all 15910
all 15911
imp 15912 89
imp 15908 15913
imp 15914 89
imp 15915 89
all 15916
imp 15917 89
* 323 5
s 15919
* 322 240
+ 15921 17
* 15920 15922
+ 240 15923
= 15924 329
imp 15925 89
all 15926
imp 15927 89
imp 15928 89
imp 327 15929
imp 15930 89
* 15304 112
s 15932
* 15303 494
+ 15934 127
* 15933 15935
+ 494 15936
= 15937 808
imp 15938 89
all 15939
imp 15940 89
imp 15941 89
imp 806 15942
imp 15943 89
imp 815 15944
imp 800 15945
all 15946
all 15947
imp 15948 89
imp 15931 15949
imp 15950 89
s 308
* 293 127
+ 15953 5
* 15952 15954
+ 127 15955
spec 15916 15956 2805
= 25 322
imp 15958 89
all 15959
imp 15960 89
imp 121 14131
spec 175 5 2805
spec 15962 293 15963
= 128 322
imp 15965 89
all 15966
imp 15967 89
imp 2507 121
imp 5250 15969
imp 108 848
imp 4413 15971
all 15972
spec 125 5 2805
spec 15973 112 15974
spec 15970 293 15975
mp 4946 15976 2805
+ 13794 1
= 15978 322
imp 15979 89
all 15980
imp 15981 89
= 128 13794
imp 15983 89
all 15984
imp 15985 89
* 51 240
= 1709 15987
imp 15988 89
all 15989
imp 15990 89
+ 15987 1
= 15992 5
imp 15993 89
all 15994
imp 15995 89
imp 15996 2507
imp 15991 15997
= 1030 17
imp 15999 89
all 16000
imp 16001 89
imp 108 2568
imp 16002 16003
all 16004
spec 125 112 2805
spec 16005 8167 16006
spec 15998 293 16007
= 112 8167
imp 12332 2507
spec 110 112 2805
spec 16010 8167 16011
= 1 13794
spec 56 112 2805
refl 8167
law 16015
subst 16013 8167 112 16014 16016
mp 16009 16012 16017
mp 15986 16008 16018
= 15992 246
imp 16020 89
all 16021
imp 16022 89
imp 2507 16023
imp 13416 16024
= 428 241
imp 16026 89
all 16027
imp 16028 89
+ 8164 1
= 16030 502
imp 16031 89
all 16032
imp 16033 89
imp 108 16034
imp 16029 16035
all 16036
= 16030 148
imp 16038 89
all 16039
imp 16040 89
imp 108 16041
imp 782 16042
all 16043
all 16044
spec 157 51 2805
spec 16045 168 16046
spec 16037 112 16047
spec 16025 112 16048
mp 13412 16049 13425
spec 92 112 2805
mp 6564 16050 16051
mp 15982 16019 16052
mp 15968 15977 16053
mp 15961 15964 16054
mp 327 2805 16055
* 1 15954
+ 16057 127
* 16058 294
+ 16059 5
= 15956 16060
spec 15926 16058 2805
s 759
* 16063 15922
+ 240 16064
* 1 15922
+ 16066 240
* 16067 323
+ 16068 17
= 16065 16069
* 15269 1
s 16071
* 15268 457
+ 16073 5
* 16072 16074
+ 457 16075
* 1 16074
+ 16077 457
* 16078 15269
+ 16079 5
= 16076 16080
all 16081
* 15304 1
s 16083
* 15303 17
+ 16085 5
* 16084 16086
+ 17 16087
* 1 16086
+ 16089 17
* 16090 15304
+ 16091 5
= 16088 16092
all 16093
all 16094
spec 757 293 2805
spec 16095 127 16096
spec 16082 5 16097
spec 16070 1 16098
mp 16061 16062 16099
intro 16100
mp 15928 16056 16101
intro 16102
mp 15931 2805 16103
* 802 1
= 16105 15936
imp 16106 89
all 16107
imp 16108 89
* 14460 1
= 16110 5
imp 16111 89
all 16112
imp 16113 89
+ 902 5
= 16115 14497
imp 16116 89
all 16117
imp 16118 89
imp 16119 89
imp 14496 16120
imp 16121 89
imp 16114 16122
imp 14504 16123
+ 16073 112
* 15865 16125
= 169 14506
imp 16127 89
all 16128
imp 16129 89
+ 14511 17
= 935 16131
imp 16132 89
all 16133
imp 16134 89
imp 16135 89
imp 16130 16136
imp 16137 89
* 14506 1
= 16139 5
imp 16140 89
all 16141
imp 16142 89
+ 935 5
= 16144 16131
imp 16145 89
all 16146
imp 16147 89
imp 16148 89
imp 16130 16149
imp 16150 89
imp 16143 16151
imp 16138 16152
all 16153
= 169 15057
imp 16155 89
all 16156
imp 16157 89
+ 15062 17
= 1036 16159
imp 16160 89
all 16161
imp 16162 89
imp 16163 89
imp 16158 16164
imp 16165 89
* 15057 1
= 16167 5
imp 16168 89
all 16169
imp 16170 89
+ 1036 5
= 16172 16159
imp 16173 89
all 16174
imp 16175 89
imp 16176 89
imp 16158 16177
imp 16178 89
imp 16171 16179
imp 16166 16180
all 16181
all 16182
= 1179 329
imp 16184 89
all 16185
imp 16186 89
imp 16187 89
imp 327 16188
imp 16189 89
+ 1179 5
= 16191 329
imp 16192 89
all 16193
imp 16194 89
imp 16195 89
imp 327 16196
imp 16197 89
imp 763 16198
imp 16190 16199
all 16200
all 16201
all 16202
spec 777 457 2805
spec 16203 240 16204
spec 16183 5 16205
spec 16154 1 16206
spec 16124 16126 16207
mp 815 16208 2805
= 16105 15933
imp 16210 89
all 16211
imp 16212 89
* 458 494
s 16214
* 16215 127
s 16216
= 16110 16217
imp 16218 89
all 16219
imp 16220 89
* 16217 5
= 16110 16222
imp 16223 89
all 16224
imp 16225 89
imp 16221 16226
= 16139 17
imp 16228 89
all 16229
imp 16230 89
= 16139 69
imp 16232 89
all 16233
imp 16234 89
imp 16231 16235
all 16236
spec 612 15862 2805
spec 16237 15865 16238
spec 16227 16125 16239
* 6 494
s 16241
* 16242 1
= 16243 16217
imp 16244 89
all 16245
imp 16246 89
imp 2563 16247
spec 16248 5 2805
mp 800 16249 2805
mp 16213 16240 16250
mp 16109 16209 16251
intro 16252
intro 16253
gen 16254
gen 16255
mp 15948 16104 16256
intro 16257
mp 15951 15957 16258
intro 16259
mp 15918 2805 16260
intro 16261
gen 16262
mp 15873 15896 16263
intro 16264
dne 16265
intro 16266
intro 16267
intro 16268
gen 16269
gen 16270
gen 16271
gen 16272
mp 839 15860 16273
intro 16274
mp 327 2805 2805
intro 16276
intro 16277
mp 335 2805 16278
intro 16279
dne 16280
mp 327 2805 16281
mp 333 2805 2805
intro 16283
intro 16284
mp 335 2805 16285
intro 16286
dne 16287
+ 457 17
= 16289 15901
imp 16290 89
all 16291
imp 16292 89
= 16071 17
imp 16294 89
all 16295
+ 15309 127
= 1505 16297
imp 16298 89
all 16299
imp 16300 89
* 8 15269
+ 16302 112
= 16289 16303
spec 16299 8 2805
* 18 15304
+ 16306 127
= 4535 16307
* 5 15269
+ 16309 112
subst 12925 457 16310 2805 13034
* 17 15304
+ 16312 127
+ 16313 1
= 16314 16307
* 15304 5
= 1 16316
refl 16071
law 16318
subst 16317 16071 17 2805 16319
subst 5859 17 16071 16320 5861
+ 16313 16316
= 16322 1
* 1 9228
+ 9746 112
+ 9229 16325
+ 5 16326
+ 9779 16327
+ 16324 16328
+ 1 16329
= 1 16307
= 16307 1
+ 9229 9746
+ 5 16333
+ 9779 16334
+ 16324 16335
+ 1 16336
+ 16337 112
+ 9250 8152
+ 17 16339
+ 9781 16340
+ 10512 16341
+ 5 16342
+ 16343 127
= 16344 1
+ 16336 112
+ 1 16346
+ 16342 127
+ 5 16348
= 16349 8
= 16348 1
+ 16335 112
+ 16324 16352
+ 16341 127
+ 10512 16354
+ 10512 1
= 16355 16356
= 16354 1
+ 16334 112
+ 9779 16359
+ 16340 127
+ 9781 16361
+ 9781 1
= 16362 16363
= 16361 1
+ 16333 112
+ 5 16366
+ 16339 127
+ 17 16368
= 16369 25
+ 16339 1
+ 8152 1
+ 9250 16372
= 16371 16373
+ 9387 5
+ 16375 1
+ 9387 8
= 16376 16377
all 16378
spec 23 9229 2805
spec 16379 9746 16380
spec 16374 112 16381
refl 16367
law 16383
subst 16370 16366 16326 16382 16384
+ 16340 1
+ 17 16371
= 16386 16387
+ 112 8
= 159 16389
all 16390
spec 23 5 2805
spec 16391 16333 16392
spec 16388 112 16393
subst 16365 16367 16327 16385 16394
refl 16360
law 16396
subst 16364 16359 16327 16395 16397
+ 16341 1
+ 9781 16386
= 16399 16400
+ 9927 5
+ 16402 1
+ 9927 8
= 16403 16404
all 16405
spec 23 9779 2805
spec 16406 16334 16407
spec 16401 112 16408
subst 16358 16360 16328 16398 16409
refl 16353
law 16411
subst 16357 16352 16328 16410 16412
+ 16342 1
+ 10512 16399
= 16414 16415
+ 10519 5
+ 16417 1
+ 10519 8
= 16418 16419
all 16420
spec 23 16324 2805
spec 16421 16335 16422
spec 16416 112 16423
subst 16351 16353 16329 16413 16424
refl 16347
law 16426
subst 16350 16346 16329 16425 16427
+ 16343 1
+ 5 16414
= 16429 16430
spec 23 1 2805
spec 22 16336 16432
spec 16431 112 16433
subst 16345 16347 16330 16428 16434
= 16307 13217
= 16306 1
+ 9228 240
+ 51 16438
* 13 16439
+ 5 17
+ 9220 457
+ 51 16442
* 16441 16443
= 16444 1
+ 16324 9779
+ 1 16446
+ 16447 16334
+ 10512 9781
+ 5 16449
+ 16450 16340
= 16451 1
+ 16446 16334
+ 1 16453
+ 16449 16340
+ 5 16455
= 16456 8
+ 16449 1
+ 10512 16363
= 16458 16459
spec 16421 9779 16422
spec 16460 16334 16461
refl 16454
law 16463
subst 16457 16453 16336 16462 16464
+ 16450 1
+ 5 16458
= 16466 16467
spec 22 16446 16432
spec 16468 16334 16469
subst 16452 16454 16337 16465 16470
* 1 16439
* 5 16439
+ 16472 16473
* 5 16443
* 17 16443
+ 16475 16476
= 16477 1
+ 16447 16473
+ 16450 16476
= 16480 16466
= 16476 1
* 5 16438
+ 11864 16483
* 17 51
* 17 16442
+ 16485 16486
= 16487 1
+ 5 16483
+ 17 16486
= 16490 25
+ 9220 1
* 17 16492
+ 9250 70
= 16493 16494
spec 10460 9228 10461
spec 16495 240 16496
refl 16489
law 16498
subst 16491 16483 16333 16497 16499
+ 1 16486
= 16487 16501
spec 53 5 2805
refl 16484
law 16504
subst 16502 11864 5 16503 16505
subst 16488 16489 16334 16500 16506
* 17 428
+ 16485 70
= 16508 16509
spec 10460 51 10461
spec 16510 16438 16511
subst 16482 16484 16334 16507 16512
refl 16479
law 16514
subst 16481 16473 16334 16513 16515
+ 1 16476
= 16477 16517
= 16475 1
* 1 16438
+ 52 16520
* 5 16442
+ 11864 16522
= 16523 1
+ 1 16520
+ 5 16522
= 16526 8
* 5 16492
+ 10512 59
= 16528 16529
spec 74 1 2805
spec 73 9228 16531
spec 16530 240 16532
refl 16525
law 16534
subst 16527 16520 16446 16533 16535
+ 1 16522
= 16523 16537
refl 16521
law 16539
subst 16538 52 1 11413 16540
subst 16524 16525 16447 16536 16541
* 5 428
+ 11864 59
= 16543 16544
spec 73 51 16531
spec 16545 16438 16546
subst 16519 16521 16447 16542 16547
refl 16474
law 16549
subst 16518 16472 16447 16548 16550
subst 16478 16479 16448 16516 16551
* 16441 1
+ 59 70
= 16553 16554
spec 80 1 2805
spec 79 5 16556
spec 16555 16439 16557
subst 16445 16474 16448 16552 16558
subst 16445 16448 16337 16471 16559
* 13 15269
* 16441 15304
= 16562 16553
= 15304 1
+ 16438 51
+ 16442 51
= 16566 1
+ 9228 2831
+ 9220 428
+ 51 16492
= 16569 16570
+ 9252 8
+ 9252 1
+ 5 16573
= 16572 16574
all 16575
spec 34 9228 2805
spec 16576 51 16577
spec 16571 240 16578
+ 9228 7964
+ 9220 7834
= 16581 16492
refl 16580
law 16583
subst 16582 7964 2831 7967 16584
+ 16442 1
+ 9220 1030
= 16586 16587
+ 9252 5
+ 16589 1
= 16590 16572
all 16591
spec 23 9228 2805
spec 16592 240 16593
spec 16588 51 16594
subst 16567 16580 16568 16585 16595
subst 16567 16568 16439 16579 16596
s 16438
= 1 16566
+ 16438 0
s 16600
+ 16442 0
s 16602
= 16603 193
add0 16438
law 16605
refl 16601
law 16607
subst 16604 16600 16438 16606 16608
addS 16438 0
law 16610
subst 16567 16601 16598 16609 16611
refl 16565
law 16613
subst 16599 16565 16598 16612 16614
= 15304 193
= 15303 1
* 2890 240
* 2831 457
= 16619 1
+ 240 9228
spec 7965 9228 7966
+ 15987 9228
* 51 457
+ 16624 9220
+ 1 9220
= 16625 16626
spec 56 240 2805
refl 16623
law 16629
subst 16627 15987 240 16628 16630
= 10467 10469
spec 8242 127 8243
spec 16632 240 16633
subst 16620 16623 16621 16631 16634
subst 16620 16621 16438 16622 16635
= 15303 8207
= 241 1
+ 127 51
spec 10921 51 10922
= 1 7964
= 7964 1
s 11754
= 7971 193
add0 127
law 16645
refl 16643
law 16647
subst 16644 11754 127 16646 16648
addS 127 0
law 16650
subst 16642 16643 238 16649 16651
refl 16639
law 16653
subst 16641 16639 238 16652 16654
subst 16638 16639 2890 16640 16655
refl 15268
law 16657
subst 16637 238 2890 16656 16658
subst 16617 16618 16438 16636 16659
refl 15269
law 16661
subst 16616 15268 16438 16660 16662
subst 16564 16598 16565 16615 16663
subst 16564 16565 16439 16597 16664
refl 16561
law 16666
subst 16563 15269 16439 16665 16667
= 16306 15309
spec 15842 1 15843
refl 16302
law 16671
subst 16669 8 13 16670 16672
subst 16437 16561 16440 16668 16673
subst 16437 16440 16337 16560 16674
refl 16303
law 16676
subst 16436 16302 16337 16675 16677
subst 16332 16338 16330 16435 16678
subst 16331 16303 16330 16679 16677
+ 16327 16447
+ 8152 127
+ 9250 16682
+ 17 16683
+ 16684 16450
= 16685 1
+ 9779 16326
+ 16324 16687
+ 1 16688
+ 5 16689
+ 9781 16683
+ 10512 16691
+ 5 16692
+ 17 16693
= 16694 1
+ 5 16688
+ 1 16696
+ 17 16692
+ 5 16698
= 16699 8
= 16698 1
+ 5 16687
+ 16324 16702
+ 17 16691
+ 10512 16704
= 16705 16356
+ 17 16363
+ 9781 25
= 16707 16708
+ 5 113
= 16389 16710
all 16711
spec 34 5 2805
spec 16712 9779 16713
spec 16709 16326 16714
refl 16703
law 16716
subst 16706 16702 16328 16715 16717
+ 17 16356
+ 10512 25
= 16719 16720
spec 16712 16324 16713
spec 16721 16687 16722
subst 16701 16703 16329 16718 16723
refl 16697
law 16725
subst 16700 16696 16329 16724 16726
spec 16712 1 16713
spec 32 16688 16728
subst 16695 16697 16330 16727 16729
+ 16326 16447
+ 5 16731
+ 16683 16450
+ 17 16733
= 16734 25
= 16733 1
+ 9779 16325
+ 16324 16737
+ 1 16738
+ 9229 16739
+ 9781 16682
+ 10512 16741
+ 5 16742
+ 9250 16743
= 16744 1
+ 9229 16738
+ 1 16746
+ 9250 16742
+ 5 16748
= 16749 8
= 16748 1
+ 9229 16737
+ 16324 16752
+ 9250 16741
+ 10512 16754
= 16755 16356
+ 9250 16363
+ 9250 1
+ 9781 16758
= 16757 16759
+ 9387 1
+ 5 16761
= 16377 16762
all 16763
spec 34 9229 2805
spec 16764 9779 16765
spec 16760 16325 16766
refl 16753
law 16768
subst 16756 16752 16687 16767 16769
+ 9250 16356
+ 10512 16758
= 16771 16772
spec 16764 16324 16765
spec 16773 16737 16774
subst 16751 16753 16688 16770 16775
refl 16747
law 16777
subst 16750 16746 16688 16776 16778
+ 9250 8
+ 5 16758
= 16780 16781
spec 16764 1 16765
spec 16782 16738 16783
subst 16745 16747 16689 16779 16784
+ 16325 16447
+ 9229 16786
+ 16682 16450
+ 9250 16788
= 16789 16758
= 16788 1
+ 9779 112
+ 16324 16792
+ 1 16793
+ 9746 16794
+ 9781 127
+ 10512 16796
+ 5 16797
+ 8152 16798
= 16799 1
+ 9746 16793
+ 1 16801
+ 8152 16797
+ 5 16803
= 16804 8
= 16803 1
+ 9746 16792
+ 16324 16807
+ 8152 16796
+ 10512 16809
= 16810 16356
+ 8152 16363
+ 9781 16372
= 16812 16813
+ 8272 8
+ 5 8288
= 16815 16816
all 16817
spec 34 9746 2805
spec 16818 9779 16819
spec 16814 112 16820
refl 16808
law 16822
subst 16811 16807 16737 16821 16823
+ 8152 16356
+ 10512 16372
= 16825 16826
spec 16818 16324 16819
spec 16827 16792 16828
subst 16806 16808 16738 16824 16829
refl 16802
law 16831
subst 16805 16801 16738 16830 16832
+ 8152 8
+ 5 16372
= 16834 16835
spec 16818 1 16819
spec 16836 16793 16837
subst 16800 16802 16739 16833 16838
+ 112 16447
+ 9746 16840
+ 127 16450
+ 8152 16842
= 16843 16372
= 16842 1
+ 112 16446
+ 1 16846
+ 127 16449
+ 5 16848
= 16849 8
= 16848 1
+ 112 9779
+ 16324 16852
+ 127 9781
+ 10512 16854
= 16855 16356
= 128 13217
spec 15 112 2805
spec 16857 9779 16858
refl 16853
law 16860
subst 16856 16852 16792 16859 16861
+ 127 16356
+ 10512 128
= 16863 16864
+ 240 8
+ 5 1709
= 16866 16867
all 16868
spec 34 112 2805
spec 16869 16324 16870
spec 16865 9779 16871
subst 16851 16853 16793 16862 16872
refl 16847
law 16874
subst 16850 16846 16793 16873 16875
+ 5 128
= 8316 16877
spec 16869 1 16870
spec 16878 16446 16879
subst 16845 16847 16794 16876 16880
refl 16841
law 16882
subst 16844 16840 16794 16881 16883
+ 16682 1
+ 8152 128
= 16885 16886
+ 8272 5
+ 16888 1
= 16889 16815
all 16890
spec 23 9746 2805
spec 16891 112 16892
spec 16887 16447 16893
subst 16791 16841 16795 16884 16894
subst 16791 16795 16739 16839 16895
refl 16787
law 16897
subst 16790 16786 16739 16896 16898
+ 16683 1
+ 9250 16885
= 16900 16901
spec 16379 16325 16380
spec 16902 16447 16903
subst 16736 16787 16740 16899 16904
subst 16736 16740 16689 16785 16905
refl 16732
law 16907
subst 16735 16731 16689 16906 16908
+ 16684 1
+ 17 16900
= 16910 16911
spec 16391 16326 16392
spec 16912 16447 16913
subst 16686 16732 16690 16909 16914
subst 16686 16690 16330 16730 16915
+ 16327 16071
+ 16684 16316
= 16918 16910
= 16316 1
* 16439 1
* 16443 5
= 16922 1
* 16438 1
+ 55 16924
* 16442 5
+ 358 16926
= 16927 1
+ 1 16924
+ 5 16926
= 16930 8
= 16926 1
* 9228 1
+ 16933 9788
* 9220 5
+ 16935 9790
= 16936 1
+ 16324 9788
+ 10512 9790
= 16939 16356
refl 16938
law 16941
subst 16940 9788 9779 9794 16942
= 16936 10476
= 16935 1
* 127 9779
* 240 9781
= 16947 1
* 9830 240
* 9746 1
* 5 9788
= 16950 16951
spec 85 127 9785
spec 16952 240 16953
* 4019 240
* 9711 457
= 16956 8207
= 9788 9779
spec 66 127 2805
spec 16958 1 16959
refl 16955
law 16961
subst 16957 4019 9830 16960 16962
= 1 16956
spec 10178 1 10179
spec 9714 240 16965
subst 16964 16955 16946 16966 16962
subst 16948 16955 16949 16963 16967
subst 16948 16949 16324 16954 16968
* 127 9788
* 240 9790
= 16971 9788
refl 16970
law 16973
subst 16972 9788 9779 9794 16974
spec 10686 1 10687
subst 16945 16970 16946 16975 16976
subst 16945 16946 16324 16969 16977
refl 16934
law 16979
subst 16944 16933 16324 16978 16980
subst 16937 16938 16446 16943 16981
* 16442 1
+ 10684 8206
= 16983 16984
* 16589 1
+ 10710 59
= 16986 16987
all 16988
spec 80 9228 2805
spec 16989 240 16990
spec 16985 1 16991
subst 16932 16934 16446 16982 16992
refl 16929
law 16994
subst 16931 16924 16446 16993 16995
+ 1 16926
= 16927 16997
refl 16925
law 16999
subst 16998 55 1 10478 17000
subst 16928 16929 16447 16996 17001
* 16443 1
+ 55 16983
= 17003 17004
spec 8242 16438 8243
spec 17005 1 17006
subst 16923 16925 16447 17002 17007
= 16316 64
subst 17009 15269 16439 16665 16319
subst 16920 16921 16447 17008 17010
refl 16917
law 17012
subst 16919 16071 16447 17011 17013
+ 1 16316
= 16322 17015
= 16313 1
= 16313 13217
= 16312 1
= 16312 70
refl 16309
law 17021
subst 17020 15269 16439 16665 17022
subst 17019 16473 16334 16513 17023
refl 16310
law 17025
subst 17018 16309 16334 17024 17026
subst 17017 16359 16327 16395 17027
+ 16310 16071
refl 17029
law 17030
subst 17016 16310 16327 17028 17031
subst 16323 16917 16681 17014 17032
subst 16323 16681 16330 16916 17033
subst 16323 16330 16303 16680 17034
subst 16315 16071 17 16321 17035
subst 16308 16310 457 16311 17036
mp 16304 16305 17037
intro 17038
mp 16301 2805 17039
intro 17040
gen 17041
mp 16296 2805 17042
intro 17043
dne 17044
mp 16293 2805 17045
intro 17046
gen 17047
mp 332 16288 17048
intro 17049
dne 17050
mp 768 16282 17051
intro 17052
intro 17053
intro 17054
gen 17055
gen 17056
gen 17057
gen 17058
gen 17059
mp 778 16275 17060
intro 17061
+ 3931 17
* 878 17063
+ 112 17064
= 17065 1
* 1 9989
* 112 112
* 17 17068
* 1 17069
+ 17 9989
+ 5 17071
+ 17070 17072
+ 17067 17073
+ 9216 17074
+ 64 17075
* 5 17063
+ 17077 112
* 17078 238
+ 17079 17
= 1 17080
= 17080 1
+ 17070 17071
+ 17067 17083
+ 9216 17084
+ 64 17085
+ 17086 5
* 112 127
* 5 17088
* 127 127
* 112 17090
* 5 17091
+ 112 17088
+ 17092 17093
+ 17089 17094
+ 9263 17095
+ 9926 17096
+ 17097 17
= 17098 1
+ 17085 5
+ 64 17100
+ 17096 17
+ 9926 17102
= 17103 10013
= 17102 1
+ 17084 5
+ 9216 17106
+ 17095 17
+ 9263 17108
= 17109 9292
= 17108 1
+ 17083 5
+ 17067 17112
+ 17094 17
+ 17089 17114
+ 17089 1
= 17115 17116
= 17114 1
+ 17071 5
+ 17070 17119
+ 17093 17
+ 17092 17121
+ 17092 1
= 17122 17123
= 17121 1
+ 5 9989
+ 17 17126
+ 112 25
+ 17 113
= 17128 17129
all 16878
spec 34 17 2805
spec 17131 5 17132
spec 17130 9989 17133
+ 17 9990
+ 17088 17
+ 112 17136
= 17137 113
+ 17088 1
+ 1 17088
= 17139 17140
spec 15 9989 2805
spec 17141 5 17142
refl 17135
law 17144
subst 17138 9990 17126 17143 17145
+ 17093 1
+ 112 17139
= 17147 17148
spec 8318 9989 8319
spec 17149 5 17150
subst 17125 17135 17127 17146 17151
subst 17125 17127 17072 17134 17152
refl 17120
law 17154
subst 17124 17119 17072 17153 17155
+ 17094 1
+ 17092 17147
= 17157 17158
* 240 240
* 127 17160
* 17 17161
+ 17162 5
+ 17163 1
+ 17162 8
= 17164 17165
all 17166
spec 23 17070 2805
spec 17167 17071 17168
spec 17159 5 17169
subst 17118 17120 17073 17156 17170
refl 17113
law 17172
subst 17117 17112 17073 17171 17173
+ 17095 1
+ 17089 17157
= 17175 17176
* 17 9228
+ 17178 5
+ 17179 1
+ 17178 8
= 17180 17181
all 17182
spec 23 17067 2805
spec 17183 17083 17184
spec 17177 5 17185
subst 17111 17113 17074 17174 17186
refl 17107
law 17188
subst 17110 17106 17074 17187 17189
+ 17096 1
+ 9263 17175
= 17191 17192
spec 9668 17084 9669
spec 17193 5 17194
subst 17105 17107 17075 17190 17195
refl 17101
law 17197
subst 17104 17100 17075 17196 17198
+ 17097 1
+ 9926 17191
= 17200 17201
spec 10941 17085 10942
spec 17202 5 17203
subst 17099 17101 17076 17199 17204
= 17080 42
= 17079 1
+ 17067 17
+ 64 17208
* 17209 2809
+ 17089 112
+ 9926 17211
* 17212 2890
= 17213 1
+ 64 9216
+ 17215 17084
+ 9926 9263
+ 17217 1
+ 9926 9292
= 17218 17219
spec 10941 9216 10942
spec 17220 17084 17221
* 64 2809
* 17208 2809
+ 17223 17224
* 9926 2890
* 17211 2890
+ 17226 17227
= 17228 1
+ 17215 17224
+ 17217 17227
= 17231 17218
= 17227 1
+ 17067 17070
+ 17234 17071
+ 17089 17092
+ 17236 1
+ 17089 17123
= 17237 17238
spec 17183 17070 17184
spec 17239 17071 17240
* 17067 2809
* 17 2809
+ 17242 17243
* 17089 2890
* 112 2890
+ 17245 17246
= 17247 1
+ 17234 17243
+ 17236 17246
= 17250 17237
= 17246 1
+ 16485 9989
* 112 51
+ 17254 17088
= 17255 17140
spec 53 17 2805
refl 17253
law 17258
subst 17256 16485 17 17257 17259
* 112 428
+ 17254 601
= 17261 17262
* 127 8
* 127 5
+ 17265 4019
= 17264 17266
all 17267
spec 74 17 2805
spec 17268 51 17269
spec 17263 112 17270
subst 17252 17253 17071 17260 17271
refl 17249
law 17273
subst 17251 17243 17071 17272 17274
+ 1 17246
= 17247 17276
= 17245 1
* 17067 51
* 17067 112
+ 17279 17280
* 17089 51
* 17089 127
+ 17282 17283
= 17284 1
+ 17067 17280
+ 17089 17283
= 17287 17116
= 17283 1
* 9989 112
* 1 17290
* 17088 127
* 5 17292
= 17293 59
* 17088 1
* 112 4019
= 17295 17296
* 17265 1
* 127 59
= 17298 17299
all 17300
spec 86 17 2805
spec 17301 112 17302
spec 17297 112 17303
refl 17291
law 17305
subst 17294 17290 17069 17304 17306
* 17089 1
* 5 17295
= 17308 17309
spec 85 9989 9785
spec 17310 112 17311
subst 17289 17291 17070 17307 17312
refl 17286
law 17314
subst 17288 17280 17070 17313 17315
+ 1 17283
= 17284 17317
spec 53 17067 2805
refl 17281
law 17320
subst 17318 17279 17067 17319 17321
subst 17285 17286 17234 17316 17322
* 17089 428
+ 17282 17308
= 17324 17325
* 17178 8
* 17178 5
* 17178 1
+ 17328 17329
= 17327 17330
all 17331
spec 74 17067 2805
spec 17332 51 17333
spec 17326 112 17334
subst 17278 17281 17234 17323 17335
refl 17244
law 17337
subst 17277 17242 17234 17336 17338
subst 17248 17249 17235 17275 17339
* 17211 1
+ 17308 601
= 17341 17342
* 17179 1
+ 17329 59
= 17344 17345
all 17346
spec 80 17067 2805
spec 17347 17 17348
spec 17343 2809 17349
subst 17233 17244 17235 17340 17350
subst 17233 17235 17084 17241 17351
refl 17230
law 17353
subst 17232 17224 17084 17352 17354
+ 1 17227
= 17228 17356
= 17226 1
* 64 51
+ 17359 9932
* 9926 51
+ 17361 9935
= 17362 1
+ 64 9932
+ 9926 9935
= 17365 10013
refl 17364
law 17367
subst 17366 9932 9216 9981 17368
+ 1 9935
= 17362 17370
spec 53 64 2805
refl 17360
law 17373
subst 17371 17359 64 17372 17374
subst 17363 17364 17215 17369 17375
* 9926 428
+ 17361 9977
= 17377 17378
spec 10901 51 10902
spec 17379 112 17380
subst 17358 17360 17215 17376 17381
refl 17225
law 17383
subst 17357 17223 17215 17382 17384
subst 17229 17230 17216 17355 17385
* 17212 1
+ 9977 17341
= 17387 17388
spec 9995 17208 9996
spec 17389 2809 17390
subst 17214 17225 17216 17386 17391
subst 17214 17216 17086 17222 17392
* 17209 261
* 17212 238
= 17395 17387
= 238 1
+ 112 51
spec 16857 51 16858
= 1 16639
= 16639 1
s 11721
= 16643 193
add0 112
law 17404
refl 17402
law 17406
subst 17403 11721 112 17405 17407
addS 112 0
law 17409
subst 17401 17402 261 17408 17410
refl 17398
law 17412
subst 17400 17398 261 17411 17413
subst 17397 17398 2809 17399 17414
refl 17394
law 17416
subst 17396 261 2809 17415 17417
* 1 238
= 17079 17419
= 17078 1
+ 64 17067
+ 17422 17
+ 9926 17089
+ 17424 1
+ 9926 17116
= 17425 17426
spec 10941 17067 10942
spec 17427 17 17428
= 17078 4535
= 17077 1
* 1 17126
* 5 25
+ 9926 59
= 17433 17434
spec 73 5 16531
spec 17435 9989 17436
= 17077 59
= 17063 1
= 17063 42
= 4019 9830
spec 66 112 2805
spec 17441 17 17442
refl 747
law 17444
subst 17440 657 9989 17443 17445
subst 17439 9990 17126 17143 17446
refl 750
law 17448
subst 17438 747 17126 17447 17449
subst 17431 17432 17422 17437 17450
refl 751
law 17452
subst 17430 750 17422 17451 17453
subst 17421 17423 17209 17429 17454
refl 752
law 17456
subst 17420 751 17209 17455 17457
subst 17207 17394 17210 17418 17458
subst 17207 17210 17086 17393 17459
refl 753
law 17461
subst 17206 752 17086 17460 17462
subst 17082 17087 17076 17205 17463
subst 17081 753 17076 17464 17462
+ 17070 17126
+ 17067 17466
+ 9216 17467
+ 64 17468
+ 17 17469
+ 17 17088
+ 17092 17471
+ 17089 17472
+ 9263 17473
+ 9926 17474
+ 112 17475
= 17476 1
+ 17 17468
+ 64 17478
+ 112 17474
+ 9926 17480
= 17481 10013
= 17480 1
+ 17 17467
+ 9216 17484
+ 112 17473
+ 9263 17486
= 17487 9292
= 17486 1
+ 17 17466
+ 17067 17490
+ 112 17472
+ 17089 17492
= 17493 17116
= 17492 1
+ 17070 17127
+ 112 17471
+ 17092 17497
= 17498 17123
refl 17496
law 17500
subst 17499 17127 17072 17134 17501
+ 112 17123
+ 17092 113
= 17503 17504
spec 17131 17070 17132
spec 17505 17126 17506
subst 17495 17496 17073 17502 17507
refl 17491
law 17509
subst 17494 17490 17073 17508 17510
+ 112 17116
+ 17089 113
= 17512 17513
spec 17131 17067 17132
spec 17514 17466 17515
subst 17489 17491 17074 17511 17516
refl 17485
law 17518
subst 17488 17484 17074 17517 17519
+ 112 9292
+ 9263 113
= 17521 17522
spec 17131 9216 17132
spec 17523 17467 17524
subst 17483 17485 17075 17520 17525
refl 17479
law 17527
subst 17482 17478 17075 17526 17528
+ 112 10013
+ 9926 113
= 17530 17531
spec 17131 64 17132
spec 17532 17468 17533
subst 17477 17479 17076 17529 17534
= 17065 113
= 17064 1
+ 1 8262
+ 51 17538
* 17539 17126
+ 5 9226
+ 51 17541
* 17542 17471
= 17543 1
+ 9216 17234
+ 64 17545
+ 17126 17546
+ 9263 17236
+ 9926 17548
+ 17471 17549
= 17550 1
+ 17070 9989
+ 17067 17552
+ 9216 17553
+ 64 17554
+ 5 17555
+ 17092 17088
+ 17089 17557
+ 9263 17558
+ 9926 17559
+ 17 17560
= 17561 1
+ 5 17554
+ 64 17563
+ 17 17559
+ 9926 17565
= 17566 10013
= 17565 1
+ 5 17553
+ 9216 17569
+ 17 17558
+ 9263 17571
= 17572 9292
= 17571 1
+ 5 17552
+ 17067 17575
+ 17 17557
+ 17089 17577
= 17578 17116
+ 17 17123
+ 17092 25
= 17580 17581
spec 16712 17070 16713
spec 17582 9989 17583
refl 17576
law 17585
subst 17579 17575 17466 17584 17586
+ 17 17116
+ 17089 25
= 17588 17589
spec 16712 17067 16713
spec 17590 17552 17591
subst 17574 17576 17467 17587 17592
refl 17570
law 17594
subst 17573 17569 17467 17593 17595
+ 17 9292
+ 9263 25
= 17597 17598
spec 16712 9216 16713
spec 17599 17553 17600
subst 17568 17570 17468 17596 17601
refl 17564
law 17603
subst 17567 17563 17468 17602 17604
+ 17 10013
+ 9926 25
= 17606 17607
spec 16712 64 16713
spec 17608 17554 17609
subst 17562 17564 17469 17605 17610
+ 9989 17546
+ 5 17612
+ 17088 17549
+ 17 17614
= 17615 25
= 17614 1
+ 9989 17545
+ 64 17618
+ 17088 17548
+ 9926 17620
= 17621 10013
= 17620 1
+ 9989 17234
+ 9216 17624
+ 17088 17236
+ 9263 17626
= 17627 9292
= 17626 1
+ 9989 17070
+ 17067 17630
+ 17088 17092
+ 17089 17632
= 17633 17116
spec 17141 17070 17142
refl 17631
law 17636
subst 17634 17630 17552 17635 17637
+ 17088 17116
+ 17089 17139
= 17639 17640
+ 9228 8
+ 9228 1
+ 5 17643
= 17642 17644
all 17645
spec 34 9989 2805
spec 17646 17067 17647
spec 17641 17070 17648
subst 17629 17631 17553 17638 17649
refl 17625
law 17651
subst 17628 17624 17553 17650 17652
+ 17088 9292
+ 9263 17139
= 17654 17655
spec 17646 9216 17647
spec 17656 17234 17657
subst 17623 17625 17554 17653 17658
refl 17619
law 17660
subst 17622 17618 17554 17659 17661
+ 17088 10013
+ 9926 17139
= 17663 17664
spec 17646 64 17647
spec 17665 17545 17666
subst 17617 17619 17555 17662 17667
refl 17613
law 17669
subst 17616 17612 17555 17668 17670
+ 17471 1
+ 17 17139
= 17672 17673
spec 16391 9989 16392
spec 17674 17546 17675
subst 17551 17613 17556 17671 17676
subst 17551 17556 17469 17611 17677
* 51 17126
* 17538 17126
+ 17679 17680
* 51 17471
* 17541 17471
+ 17682 17683
= 17684 1
+ 17126 17680
+ 17471 17683
= 17687 17672
= 17683 1
+ 9216 17070
+ 17422 17690
+ 9263 17092
+ 17424 17692
= 17693 1
+ 17067 17690
+ 64 17695
+ 17089 17692
+ 9926 17697
= 17698 10013
+ 17089 9292
+ 9263 17116
= 17700 17701
+ 17178 1
+ 5 17703
= 17181 17704
all 17705
spec 34 17067 2805
spec 17706 9216 17707
spec 17702 17070 17708
refl 17696
law 17710
subst 17699 17695 17545 17709 17711
spec 17427 17690 17428
subst 17694 17696 17546 17712 17713
* 8262 17126
+ 17432 17715
* 5 17471
* 9226 17471
+ 17717 17718
= 17719 1
+ 17422 17715
+ 17424 17718
= 17722 17425
= 17718 1
* 8262 5
* 8262 9989
+ 17725 17726
* 9226 17
* 9226 17088
+ 17728 17729
= 17730 1
+ 9216 17726
+ 9263 17729
= 17733 9292
= 17729 1
* 112 9989
* 1 17736
* 127 17088
* 5 17738
= 17739 59
= 17738 1
* 657 112
* 3931 127
= 17743 9830
refl 17742
law 17745
subst 17744 657 9989 17443 17746
= 1 17743
* 3931 1
* 127 601
= 17749 17750
spec 9715 17 9716
spec 17751 112 17752
subst 17748 17742 17736 17753 17746
subst 17741 17742 17290 17747 17754
subst 17741 17290 17069 17304 17755
refl 17737
law 17757
subst 17740 17736 17069 17756 17758
* 9226 1
* 5 4019
= 17760 17761
spec 85 112 9785
spec 17762 9989 17763
subst 17735 17737 17070 17759 17764
refl 17732
law 17766
subst 17734 17726 17070 17765 17767
+ 1 17729
= 17730 17769
= 17728 1
* 1 148
* 5 146
= 17773 59
spec 17441 5 17442
refl 17772
law 17776
subst 17774 148 9215 17775 17777
spec 17762 5 17763
subst 17771 17772 9216 17778 17779
refl 17727
law 17781
subst 17770 17725 9216 17780 17782
subst 17731 17732 17690 17768 17783
* 9226 25
+ 17728 17760
= 17785 17786
* 8151 8
* 8151 5
* 8151 1
+ 17789 17790
= 17788 17791
all 17792
spec 74 8262 2805
spec 17793 5 17794
spec 17787 9989 17795
subst 17724 17727 17690 17784 17796
refl 17721
law 17798
subst 17723 17715 17690 17797 17799
+ 1 17718
= 17719 17801
refl 17716
law 17803
subst 17802 17432 17422 17437 17804
subst 17720 17721 17691 17800 17805
* 17541 1
+ 59 17760
= 17807 17808
spec 79 8262 16556
spec 17809 17126 17810
subst 17689 17716 17691 17806 17811
subst 17689 17691 17546 17714 17812
refl 17686
law 17814
subst 17688 17680 17546 17813 17815
+ 1 17683
= 17684 17817
= 17682 1
* 51 9989
+ 358 17820
* 51 17088
+ 8164 17822
= 17823 1
+ 5 17820
+ 17 17822
= 17826 25
spec 56 9989 2805
refl 17825
law 17829
subst 17827 17820 9989 17828 17830
+ 1 17822
= 17823 17832
refl 17821
law 17834
subst 17833 358 5 10084 17835
subst 17824 17825 17126 17831 17836
* 51 25
+ 8164 55
= 17838 17839
spec 9907 5 9908
spec 17840 9989 17841
subst 17819 17821 17126 17837 17842
refl 17681
law 17844
subst 17818 17679 17126 17843 17845
subst 17685 17686 17547 17816 17846
* 17542 1
+ 55 17807
= 17848 17849
spec 8242 17538 8243
spec 17850 17126 17851
subst 17544 17681 17547 17847 17852
subst 17544 17547 17469 17678 17853
* 17539 747
* 17542 17063
= 17856 17848
refl 17855
law 17858
subst 17857 747 17126 17447 17859
* 1 17063
= 17064 17861
= 878 1
+ 17538 51
+ 17541 51
= 17865 1
+ 51 8262
+ 1 17867
+ 5 428
= 17869 7865
spec 34 1 2805
spec 33 51 17871
spec 17870 8262 17872
+ 8262 51
+ 1 17874
+ 9226 51
+ 5 17876
= 17877 8
+ 9226 1
+ 1 9226
= 17879 17880
spec 15 8262 2805
spec 17881 51 17882
refl 17875
law 17884
subst 17878 17874 17867 17883 17885
+ 17541 1
+ 5 17879
= 17887 17888
spec 22 8262 16432
spec 17889 51 17890
subst 17866 17875 17868 17886 17891
subst 17866 17868 17539 17873 17892
s 17538
= 1 17865
+ 17538 0
s 17896
+ 17541 0
s 17898
= 17899 193
add0 17538
law 17901
refl 17897
law 17903
subst 17900 17896 17538 17902 17904
addS 17538 0
law 17906
subst 17866 17897 17894 17905 17907
refl 17864
law 17909
subst 17895 17864 17894 17908 17910
= 878 193
= 246 1
* 2809 1
* 2890 5
= 17915 1
+ 55 601
+ 358 17265
= 17918 1
+ 1 601
+ 5 17265
= 17921 8
spec 17441 1 17442
refl 17920
law 17924
subst 17922 601 8262 17923 17925
+ 1 17265
= 17918 17927
refl 17917
law 17929
subst 17928 55 1 10478 17930
subst 17919 17920 17538 17926 17931
* 2890 1
+ 55 4019
= 17933 17934
spec 8242 112 8243
spec 17935 1 17936
subst 17916 17917 17538 17932 17937
= 246 64
refl 266
law 17940
subst 17939 261 2809 17415 17941
subst 17913 17914 17538 17938 17942
refl 746
law 17944
subst 17912 266 17538 17943 17945
subst 17863 17894 17864 17911 17946
subst 17863 17864 17539 17893 17947
refl 748
law 17949
subst 17862 746 17539 17948 17950
subst 17537 17855 17540 17860 17951
subst 17537 17540 17469 17854 17952
refl 749
law 17954
subst 17536 748 17469 17953 17955
subst 17066 17470 17076 17535 17956
subst 17066 17076 753 17465 17957
gen 17958
gen 17959
gen 17960
gen 17961
mp 758 17062 17962
intro 17963
imp 727 15869
all 17965
imp 17966 89
all 17967
imp 17968 89
imp 204 17969
all 17970
spec 17970 1 2805
spec 92 1 2805
mp 92 17972 17973
intro 17974
imp 278 15869
all 17976
imp 17977 89
all 17978
imp 17979 89
imp 234 17980
imp 17970 17981
all 17982
imp 1854 736
all 17984
imp 17985 89
all 17986
imp 17987 89
imp 97 17988
ind 17970
* 6 112
s 17991
* 17992 1
* 294 0
s 17994
= 17993 17995
imp 17996 89
all 17997
imp 17998 89
imp 1854 17999
all 18000
spec 17986 0 2805
spec 181 1 2805
imp 97 186
imp 376 18004
all 11441
spec 125 193 2805
spec 18006 0 18007
spec 18005 1 18008
mp 1854 18009 2805
mp 97 18010 4854
mp 180 18003 18011
intro 18012
dne 18013
intro 18014
gen 18015
mp 18001 18002 18016
intro 18017
intro 18018
mp 17989 17990 18019
spec 15808 5 15809
mp 102 18021 15811
mp 234 18022 2805
mp 204 2805 18023
* 15304 17
s 18025
= 15879 18026
imp 18027 89
all 18028
imp 18029 89
imp 6714 18030
all 18031
imp 18032 89
all 18033
imp 18034 89
* 688 5
= 18036 16072
imp 18037 89
all 18038
imp 18039 89
imp 18040 89
all 18041
* 802 5
= 18043 16084
imp 18044 89
all 18045
imp 18046 89
imp 18047 89
all 18048
imp 18049 89
imp 2310 18050
imp 6564 18051
imp 15302 18052
imp 15295 18053
imp 14873 15352
imp 592 18055
all 18056
* 897 5
s 16110
= 18058 18059
imp 18060 89
all 18061
imp 18062 89
imp 18063 89
all 18064
imp 18065 89
imp 234 18066
imp 3163 18067
imp 18057 18068
imp 15348 18069
all 18070
= 428 494
imp 18072 89
all 18073
imp 18074 89
= 59 902
imp 18076 89
all 18077
imp 18078 89
imp 672 18079
imp 592 18080
all 18081
* 930 5
* 14605 1
s 18084
= 18083 18085
imp 18086 89
all 18087
imp 18088 89
imp 18089 89
all 18090
imp 18091 89
imp 234 18092
imp 683 18093
imp 18082 18094
imp 18075 18095
all 18096
all 18097
spec 704 112 2805
spec 18098 17 18099
spec 18071 17 18100
spec 18054 5 18101
mp 668 18102 2805
mp 679 18103 2805
spec 92 17 2805
mp 6508 18104 18105
mp 952 18106 2805
= 7 241
imp 18108 89
all 18109
imp 18110 89
* 16215 17
s 18112
= 16243 18113
imp 18114 89
all 18115
imp 18116 89
imp 18111 18117
all 18118
imp 18119 89
all 18120
imp 18121 89
= 7 458
imp 18123 89
all 18124
imp 18125 89
* 15561 1
* 15592 17
s 18128
= 18127 18129
imp 18130 89
all 18131
imp 18132 89
imp 18126 18133
all 18134
imp 18135 89
all 18136
imp 18137 89
* 127 18113
+ 18139 17
* 16215 18140
s 18141
= 16243 18142
imp 18143 89
all 18144
imp 18145 89
imp 18111 18146
all 18147
* 17 16072
+ 18149 1
spec 18136 18150 2805
* 930 1
= 18152 5
imp 18153 89
all 18154
imp 18155 89
s 16316
* 15933 18157
* 112 18157
+ 18159 5
* 15304 18160
s 18161
= 1 18142
* 16215 1
s 18164
* 127 18165
+ 18166 1
* 16215 18167
s 18168
* 16217 18165
= 18169 18170
* 15592 1
s 18172
* 5 18173
+ 18174 1
* 15592 18175
s 18176
* 15592 5
s 18178
* 18179 18173
= 18177 18180
all 18181
spec 715 15304 2805
spec 18182 112 18183
spec 18171 5 18184
refl 18162
law 18186
subst 18163 18162 18158 18185 18187
imp 5238 89
* 16217 18113
= 16243 18190
imp 18191 89
all 18192
imp 18193 89
* 15592 240
s 18195
= 18152 18196
imp 18197 89
all 18198
imp 18199 89
* 18196 5
= 18152 18201
imp 18202 89
all 18203
imp 18204 89
imp 18200 18205
= 16167 17
imp 18207 89
all 18208
imp 18209 89
= 16167 69
imp 18211 89
all 18212
imp 18213 89
imp 18210 18214
all 18215
* 193 457
s 18217
spec 612 18218 2805
spec 18216 15933 18219
spec 18206 18157 18220
= 18127 18196
imp 18222 89
all 18223
imp 18224 89
imp 2563 18225
spec 18226 1 2805
spec 210 1 2805
spec 209 127 18228
spec 615 1 2805
spec 614 127 18230
mp 18111 18231 2805
mp 4549 18229 18232
mp 18189 18233 2805
mp 2502 18227 18234
mp 16247 18221 18235
mp 18194 2805 18236
intro 18237
* 15592 112
s 18239
* 18196 18240
= 18127 18241
imp 18242 89
all 18243
imp 18244 89
subst 4021 1 127 2805 4133
* 458 902
s 18247
* 18248 1
= 18249 5
imp 18250 89
all 18251
imp 18252 89
* 18157 15933
= 1 18190
* 16217 1
* 1 16217
= 18256 18257
spec 66 15933 2805
spec 18258 18157 18259
refl 18158
law 18261
subst 18255 18158 18254 18260 18262
* 14575 1
= 18264 18113
imp 18265 89
all 18266
imp 18267 89
= 18249 18240
imp 18269 89
all 18270
imp 18271 89
* 18240 5
= 18249 18273
imp 18274 89
all 18275
imp 18276 89
imp 18272 18277
* 1022 935
s 18279
* 18280 1
= 18281 17
imp 18282 89
all 18283
imp 18284 89
= 18281 69
imp 18286 89
all 18287
imp 18288 89
imp 18285 18289
all 18290
spec 612 14546 2805
spec 18291 18157 18292
spec 18278 15933 18293
* 14546 17
= 18295 18157
spec 18266 17 2805
mp 18296 18297 2805
intro 18298
mp 18268 18294 18299
subst 18253 18254 18158 18263 18300
subst 18245 127 1 18246 18301
mp 18194 2805 18302
intro 18303
mp 18189 18238 18304
intro 18305
dne 18306
subst 18156 18158 18162 18188 18307
intro 18308
gen 18309
mp 18148 18151 18310
intro 18311
mp 18138 2805 18312
intro 18313
gen 18314
mp 18039 2805 18315
intro 18316
dne 18317
mp 18122 2805 18318
intro 18319
gen 18320
mp 18042 18107 18321
intro 18322
dne 18323
mp 18035 2805 18324
intro 18325
gen 18326
mp 17968 18024 18327
intro 18328
dne 18329
intro 18330
intro 18331
gen 18332
mp 17983 18020 18333
mp 17971 17975 18334
intro 18335
intro 18336
gen 18337
gen 18338
mp 745 17964 18339
intro 18340
s 148
* 17 18342
+ 18343 5
* 112 18344
s 18345
= 18346 1
* 17 17
* 5 18348
* 1 18349
+ 10024 9926
+ 18350 18351
+ 51 18352
s 657
* 18354 18342
= 1 18355
= 18355 1
+ 51 9926
+ 51 10024
* 18358 18359
+ 51 9989
+ 51 9215
* 18361 18362
= 18363 1
+ 18350 9926
+ 18359 18365
* 5 17069
+ 18367 9989
+ 18362 18368
= 18369 1
+ 10024 18365
+ 51 18371
+ 9215 18368
+ 51 18373
= 18374 428
+ 18367 1
+ 9215 18376
+ 9215 1
+ 18367 18378
= 18377 18379
+ 9262 8
+ 9262 1
+ 5 18382
= 18381 18383
all 18384
spec 34 10024 2805
spec 18385 18350 18386
spec 18380 9926 18387
refl 18372
law 18389
subst 18375 18371 18352 18388 18390
+ 18362 1
+ 51 18378
= 18392 18393
spec 7867 10024 7868
spec 18394 18365 18395
subst 18370 18372 18353 18391 18396
* 51 18359
* 9926 18359
+ 18398 18399
* 51 18362
* 9989 18362
+ 18401 18402
= 18403 1
+ 18359 18399
+ 18362 18402
= 18406 18392
= 18402 1
+ 9926 18350
+ 9989 1
+ 1 9989
= 18410 18411
spec 15 9926 2805
spec 18412 18350 18413
* 9926 10024
+ 17361 18415
* 9989 51
* 9989 9215
+ 18417 18418
= 18419 1
+ 9926 18415
+ 9989 18418
= 18422 18410
= 18418 1
* 1 18348
* 5 18425
* 5 17068
* 17 18427
= 18428 1
* 64 18348
spec 9979 18348 9980
* 59 18348
* 69 17068
* 1 17068
= 18433 18434
refl 18432
law 18436
subst 18435 59 64 10027 18437
= 1 18433
spec 84 18348 10032
subst 18439 18432 18426 18440 18437
subst 18429 18432 18430 18438 18441
subst 18429 18430 18350 18431 18442
* 17 10024
* 5 18444
* 112 9215
* 17 18446
= 18447 70
= 18446 1
* 10024 17
* 9215 1
* 5 601
= 18451 18452
spec 85 17 9785
spec 18453 17 18454
* 70 17
* 148 112
= 18457 8262
spec 12363 1 12364
refl 18456
law 18460
subst 18458 70 10024 18459 18461
= 1 18457
spec 17301 1 17302
spec 9753 17 18464
subst 18463 18456 18444 18465 18461
subst 18449 18456 18450 18462 18466
subst 18449 18450 18425 18455 18467
refl 18445
law 18469
subst 18448 18444 18425 18468 18470
spec 12372 10024 12373
subst 18424 18445 18426 18471 18472
subst 18424 18426 18350 18443 18473
refl 18421
law 18475
subst 18423 18415 18350 18474 18476
+ 1 18418
= 18419 18478
spec 53 9926 2805
refl 18416
law 18481
subst 18479 17361 9926 18480 18482
subst 18420 18421 18409 18477 18483
* 9989 428
+ 18417 9992
= 18485 18486
* 17088 8
* 17088 5
+ 18489 17295
= 18488 18490
all 18491
spec 74 9926 2805
spec 18492 51 18493
spec 18487 10024 18494
subst 18408 18416 18409 18484 18495
subst 18408 18409 18365 18414 18496
refl 18405
law 18498
subst 18407 18399 18365 18497 18499
+ 1 18402
= 18403 18501
= 18401 1
* 51 51
* 51 10024
+ 18504 18505
* 51 9215
+ 18504 18507
= 18508 1
+ 51 18505
+ 51 18507
= 18511 428
spec 56 10024 2805
refl 18510
law 18514
subst 18512 18505 10024 18513 18515
+ 1 18507
= 18508 18517
spec 56 51 2805
refl 18506
law 18520
subst 18518 18504 51 18519 18521
subst 18509 18510 18359 18516 18522
* 51 428
+ 18504 55
= 18524 18525
spec 9907 51 9908
spec 18526 10024 18527
subst 18503 18506 18359 18523 18528
refl 18400
law 18530
subst 18502 18398 18359 18529 18531
subst 18404 18405 18366 18500 18532
* 18361 1
+ 55 9992
= 18534 18535
spec 8242 9926 8243
spec 18536 18359 18537
subst 18364 18400 18366 18533 18538
subst 18364 18366 18353 18397 18539
* 18358 706
* 18361 18342
= 18542 18534
= 18342 1
+ 10024 51
+ 1 9215
= 18378 18546
spec 15 10024 2805
spec 18547 51 18548
s 10024
+ 9215 51
= 1 18551
= 18551 1
+ 10024 0
s 18554
+ 9215 0
s 18556
= 18557 193
add0 10024
law 18559
refl 18555
law 18561
subst 18558 18554 10024 18560 18562
addS 10024 0
law 18564
subst 18553 18555 18550 18563 18565
refl 18545
law 18567
subst 18552 18545 18550 18566 18568
= 18342 193
refl 706
law 18571
subst 18570 70 10024 18459 18572
subst 18544 18550 18545 18569 18573
subst 18544 18545 18359 18549 18574
refl 18541
law 18576
subst 18543 706 18359 18575 18577
* 1 18342
= 18355 18579
= 18354 1
+ 9926 51
spec 18412 51 18413
s 9926
+ 9989 51
= 1 18585
= 18585 1
+ 9926 0
s 18588
+ 9989 0
s 18590
= 18591 193
add0 9926
law 18593
refl 18589
law 18595
subst 18592 18588 9926 18594 18596
addS 9926 0
law 18598
subst 18587 18589 18584 18597 18599
refl 18582
law 18601
subst 18586 18582 18584 18600 18602
= 18354 193
refl 711
law 18605
subst 18604 69 9926 12365 18606
subst 18581 18584 18582 18603 18607
subst 18581 18582 18358 18583 18608
refl 712
law 18610
subst 18580 711 18358 18609 18611
subst 18357 18541 18360 18578 18612
subst 18357 18360 18353 18540 18613
subst 18356 712 18353 18614 18611
+ 18352 51
+ 9215 9989
+ 18367 18617
+ 18618 51
= 18619 1
+ 51 18351
+ 18350 18621
+ 18367 428
+ 51 18376
= 18623 18624
* 17 17091
+ 18626 8
+ 18626 1
+ 5 18628
= 18627 18629
all 18630
spec 34 18350 2805
spec 18631 51 18632
spec 18625 18351 18633
+ 18351 51
+ 18350 18635
+ 18617 51
+ 18367 18637
= 18638 18376
= 18637 1
+ 10024 18358
+ 9215 428
= 18642 18393
spec 18385 51 18386
spec 18643 9926 18644
+ 10024 18582
+ 9215 18585
= 18647 18378
refl 18646
law 18649
subst 18648 18582 18358 18583 18650
+ 18617 1
+ 9215 18410
= 18652 18653
+ 9262 5
+ 18655 1
= 18656 18381
all 18657
spec 23 10024 2805
spec 18658 9926 18659
spec 18654 51 18660
subst 18640 18646 18641 18651 18661
subst 18640 18641 18621 18645 18662
refl 18636
law 18664
subst 18639 18635 18621 18663 18665
+ 18618 1
+ 18367 18652
= 18667 18668
+ 18626 5
+ 18670 1
= 18671 18627
all 18672
spec 23 18350 2805
spec 18673 18351 18674
spec 18669 51 18675
subst 18620 18636 18622 18666 18676
subst 18620 18622 18353 18634 18677
s 18352
= 1 18619
+ 18352 0
s 18681
+ 18618 0
s 18683
= 18684 193
add0 18352
law 18686
refl 18682
law 18688
subst 18685 18681 18352 18687 18689
addS 18352 0
law 18691
subst 18620 18682 18679 18690 18692
refl 18616
law 18694
subst 18680 18616 18679 18693 18695
= 18346 193
= 18345 1
* 1 9926
+ 18699 5
+ 1 18700
* 17 18701
* 5 9989
+ 18703 17
+ 5 18704
* 112 18705
= 18706 1
* 17 18700
+ 70 18708
* 112 18704
+ 148 18710
= 18711 1
+ 10024 18708
+ 9215 18710
= 18714 18378
= 18710 1
* 17 18699
+ 18717 69
* 112 18703
+ 18719 657
= 18720 1
+ 18350 69
+ 18367 657
= 18723 18376
refl 18722
law 18725
subst 18724 69 9926 12365 18726
+ 1 657
= 18720 18728
= 18719 1
* 17 9926
* 1 18731
* 5 17736
= 18733 59
= 17736 1
* 9926 17
spec 12372 17 12373
* 69 17
= 17742 8262
refl 18738
law 18740
subst 18739 69 9926 12365 18741
= 1 17742
* 657 1
* 112 70
= 18744 18745
spec 17301 5 17302
spec 18746 17 18747
subst 18743 18738 18731 18748 18741
subst 18735 18738 18736 18742 18749
subst 18735 18736 18349 18737 18750
refl 18732
law 18752
subst 18734 18731 18349 18751 18753
* 10024 9926
spec 18453 9926 18454
* 70 9926
* 148 9989
= 18758 17067
refl 18757
law 18760
subst 18759 70 10024 18459 18761
= 1 18758
spec 9753 9926 18464
subst 18763 18757 18717 18764 18761
subst 18730 18757 18755 18762 18765
subst 18730 18755 18732 18756 18766
subst 18730 18732 18350 18754 18767
refl 18718
law 18769
subst 18729 18717 18350 18768 18770
subst 18721 18722 18365 18727 18771
+ 18703 1
* 112 18773
+ 18719 601
= 18774 18775
spec 17268 18699 17269
spec 18776 5 18777
subst 18716 18718 18365 18772 18778
refl 18713
law 18780
subst 18715 18708 18365 18779 18781
+ 1 18710
= 18711 18783
refl 18709
law 18785
subst 18784 70 10024 18459 18786
subst 18712 18713 18371 18782 18787
spec 17268 1 17269
spec 10459 18700 18789
subst 18707 18709 18371 18788 18790
subst 18707 18371 18352 18388 18791
= 18345 601
= 18344 1
+ 18700 1
+ 18704 5
= 18796 1
+ 18699 13
+ 18703 8
+ 5 18773
= 18799 18800
* 17 17088
+ 18802 8
+ 18802 1
+ 5 18804
= 18803 18805
all 18806
spec 34 18699 2805
spec 18807 1 18808
spec 18801 5 18809
+ 18699 8
+ 18703 18
= 18812 18773
refl 18811
law 18814
subst 18813 8 13 16670 18815
+ 18704 1
+ 18703 25
= 18817 18818
+ 18802 5
+ 18820 1
= 18821 18803
all 18822
spec 23 18699 2805
spec 18823 5 18824
spec 18819 1 18825
subst 18797 18811 18798 18816 18826
subst 18797 18798 18701 18810 18827
= 18344 13
= 18343 1
* 5 18359
* 17 18362
= 18832 1
+ 5 18699
spec 15842 18699 15843
* 5 10024
+ 11864 18836
* 17 9215
+ 16485 18838
= 18839 1
+ 5 18836
+ 17 18838
= 18842 25
= 18838 1
* 64 17
spec 9979 17 9980
* 59 17
* 69 112
= 18848 8262
refl 18847
law 18850
subst 18849 59 64 10027 18851
= 1 18848
spec 84 17 10032
subst 18853 18847 18836 18854 18851
subst 18844 18847 18845 18852 18855
subst 18844 18845 18699 18846 18856
refl 18841
law 18858
subst 18843 18836 18699 18857 18859
+ 1 18838
= 18839 18861
refl 18837
law 18863
subst 18862 11864 5 16503 18864
subst 18840 18841 18834 18860 18865
spec 16510 10024 16511
subst 18833 18837 18834 18866 18867
subst 18833 18834 18700 18835 18868
= 18343 70
refl 707
law 18871
subst 18870 706 18359 18575 18872
subst 18830 18831 18700 18869 18873
refl 708
law 18875
subst 18829 707 18700 18874 18876
subst 18794 18795 18701 18828 18877
refl 709
law 18879
subst 18793 708 18701 18878 18880
subst 18698 18702 18352 18792 18881
refl 710
law 18883
subst 18697 709 18352 18882 18884
subst 18347 18679 18616 18696 18885
subst 18347 18616 18353 18678 18886
subst 18347 18353 712 18615 18887
gen 18888
gen 18889
gen 18890
mp 716 18341 18891
intro 18892
* 13907 5
* 14546 1
s 18895
= 18894 18896
imp 18897 89
all 18898
imp 18899 89
imp 18900 89
all 18901
imp 18902 89
= 58 240
imp 18904 89
all 18905
spec 15301 193 2805
spec 432 1 2805
mp 432 18907 18908
imp 848 186
imp 4408 18910
spec 18006 17 18007
spec 18911 112 18912
+ 193 5
= 18914 17
spec 725 5 2805
+ 6 17
= 18917 1
+ 51 13
+ 168 5
= 1 18920
= 18920 1
+ 2814 5
= 18923 1
+ 51 18
= 18925 428
refl 7865
law 18927
subst 18926 8 13 16670 18928
+ 2814 1
+ 51 25
= 18930 18931
spec 7867 5 7868
spec 18932 1 18933
subst 18924 7865 18919 18929 18934
= 18920 13
= 168 1
+ 5 51
spec 15842 51 15843
+ 17 51
= 1 18940
= 18940 1
s 11493
s 11713
= 18944 193
refl 18943
law 18946
subst 18945 11493 5 11859 18947
addS 5 0
law 18949
subst 18942 18943 6 18948 18950
refl 18938
law 18952
subst 18941 18938 6 18951 18953
subst 18937 18938 4458 18939 18954
refl 7
law 18956
subst 18936 6 4458 18955 18957
subst 18922 7864 18919 18935 18958
subst 18921 7 18919 18959 18957
+ 428 5
spec 7867 1 7868
spec 7866 5 18962
= 18917 42
= 6 1
+ 1 51
spec 15 1 2805
spec 14 51 18967
= 1 18938
= 18938 1
s 11485
= 18943 193
refl 18971
law 18973
subst 18972 11485 1 11500 18974
addS 1 0
law 18976
subst 18970 18971 193 18975 18977
refl 18966
law 18979
subst 18969 18966 193 18978 18980
subst 18965 18966 428 18968 18981
refl 18914
law 18983
subst 18964 193 428 18982 18984
subst 18918 18961 18919 18963 18985
subst 18918 18919 7 18960 18986
subst 18918 7 17 2805 18987
mp 18915 18916 18988
intro 18989
mp 727 18913 18990
mp 1311 18991 2805
mp 2310 18909 18992
* 15447 5
s 18264
= 18994 18995
imp 18996 89
all 18997
imp 18998 89
imp 18999 89
all 19000
imp 19001 89
* 13907 1
* 13906 13906
* 13906 19004
s 19005
= 19003 19006
imp 19007 89
all 19008
= 428 13906
imp 19010 89
all 19011
imp 19012 89
spec 655 684 2805
spec 13422 240 13423
mp 13412 19015 13425
mp 15348 19016 2805
mp 19013 19014 19017
* 241 902
s 19019
* 19020 5
s 18249
= 19021 19022
imp 19023 89
all 19024
imp 19025 89
imp 19026 89
all 19027
imp 19028 89
* 238 17
* 238 15446
* 19030 19031
+ 19032 5
* 15447 19033
= 19034 18995
imp 19035 89
all 19036
imp 19037 89
* 261 13906
* 13188 19039
+ 19040 1
spec 19027 19041 2805
* 13907 19041
* 14546 19040
s 19044
= 19043 19045
spec 19036 19040 2805
= 19034 1
* 13907 19040
+ 19049 19003
* 15447 19032
+ 19051 18994
= 19052 1
+ 19049 19006
* 15446 15446
* 15446 19055
s 19056
+ 19051 19057
= 19058 1
* 801 19040
s 19060
+ 19049 19061
* 14459 19032
s 19063
+ 19051 19064
= 19065 1
+ 13907 801
* 19067 19040
s 19068
+ 15447 14459
* 19070 19032
s 19071
* 1 19032
s 19073
= 19072 19074
= 1 14575
= 14575 1
+ 261 168
* 19078 457
s 19079
+ 238 261
* 19081 494
s 19082
= 19083 1
+ 13906 801
s 19085
= 1 19070
+ 15447 1
+ 15446 1
s 19089
= 19088 19090
spec 11 13906 2805
spec 19091 801 19092
refl 19067
law 19094
subst 19087 19067 19086 19093 19095
= 19083 193
* 19081 1
+ 249 266
= 19098 19099
+ 241 5
* 19101 1
+ 6976 59
= 19102 19103
all 19104
spec 80 261 2805
spec 19105 168 19106
spec 19100 457 19107
refl 19080
law 19109
subst 19097 19079 19085 19108 19110
subst 19084 19086 19067 19096 19111
s 8197
= 14575 19113
s 1907
= 1 19081
addS 261 17
law 19117
refl 19078
law 19119
subst 19116 19078 19115 19118 19120
= 241 193
+ 238 112
= 1 19123
refl 1907
law 19125
subst 19124 1907 127 2805 19126
refl 238
law 19128
subst 19122 127 1907 19127 19129
subst 16638 19115 19078 19121 19130
refl 14546
law 19132
subst 19114 238 19078 19131 19133
subst 19077 19080 19067 19112 19134
subst 19076 14546 19067 19135 19133
refl 19069
law 19137
subst 19075 19067 14546 19136 19138
+ 19049 19060
s 19140
+ 19051 19063
s 19142
= 19143 193
= 1 19071
* 19070 1
* 15447 1
* 14459 1
+ 19147 19148
= 19146 19149
+ 19020 5
* 19151 1
* 19020 1
+ 19153 59
= 19152 19154
all 19155
spec 80 13907 2805
spec 19156 801 19157
spec 19150 19040 19158
refl 19068
law 19160
subst 19145 19068 19140 19159 19161
refl 19141
law 19163
subst 19144 19140 19068 19162 19164
addS 19049 19060
law 19166
subst 19066 19141 19069 19165 19167
subst 19066 19069 19045 19139 19168
+ 19051 193
= 19058 19170
= 1 19063
= 19063 1
* 168 13188
* 457 19039
* 19174 19175
* 494 19031
* 1 19177
= 19178 19056
* 261 19030
= 1 19180
= 19180 1
* 261 377
* 238 13645
= 19184 249
refl 19183
law 19186
subst 19185 377 457 2805 19187
+ 18703 9215
+ 9926 19189
+ 5 19190
= 1 19184
= 19184 1
+ 5 9926
* 2809 19194
* 2890 17071
= 19196 1
+ 19194 19189
+ 17071 1
+ 17 18410
= 19199 19200
spec 16391 9926 16392
spec 19201 19189 19202
* 51 19194
* 112 19194
+ 19204 19205
* 51 17071
* 127 17071
+ 19207 19208
= 19209 1
+ 19194 19205
+ 17071 19208
= 19212 19199
= 19208 1
+ 9215 18703
+ 1 9262
= 18382 19216
spec 15 9215 2805
spec 19217 18703 19218
* 112 9926
+ 148 19220
* 127 9989
+ 146 19222
= 19223 1
+ 9215 19220
+ 9262 19222
= 19226 18382
= 19222 1
* 5 657
* 17 3931
= 19230 70
refl 19229
law 19232
subst 19231 657 9989 17443 19233
* 9215 17
* 9262 1
* 17 4019
= 19236 19237
spec 9754 112 9755
spec 19238 17 19239
* 148 17
* 146 112
= 19242 8262
refl 19241
law 19244
subst 19243 148 9215 17775 19245
= 1 19242
* 146 1
* 127 70
= 19248 19249
spec 9715 5 9716
spec 19250 17 19251
subst 19247 19241 19220 19252 19245
subst 19228 19241 19235 19246 19253
subst 19228 19235 19229 19240 19254
subst 19228 19229 18703 19234 19255
refl 19225
law 19257
subst 19227 19220 18703 19256 19258
+ 1 19222
= 19223 19260
refl 19221
law 19262
subst 19261 148 9215 17775 19263
subst 19224 19225 19215 19259 19264
* 127 25
+ 146 4019
= 19266 19267
* 240 8
+ 9711 9788
= 19269 19270
all 19271
spec 74 112 2805
spec 19272 5 19273
spec 19268 9926 19274
subst 19214 19221 19215 19265 19275
subst 19214 19215 19189 19219 19276
refl 19211
law 19278
subst 19213 19205 19189 19277 19279
+ 1 19208
= 19209 19281
= 19207 1
* 51 9926
+ 358 19284
+ 8164 17820
= 19286 1
+ 5 19284
+ 17 17820
= 19289 25
spec 56 9926 2805
refl 19288
law 19292
subst 19290 19284 9926 19291 19293
+ 1 17820
= 19286 19295
refl 19285
law 19297
subst 19296 358 5 10084 19298
subst 19287 19288 19194 19294 19299
spec 17840 9926 17841
subst 19283 19285 19194 19300 19301
refl 19206
law 19303
subst 19282 19204 19194 19302 19304
subst 19210 19211 19198 19280 19305
spec 17935 19194 17936
subst 19197 19206 19198 19306 19307
subst 19197 19198 19191 19203 19308
* 2809 377
* 2890 13645
= 19311 17933
= 13645 1
* 2814 5
* 2809 17
= 19315 1
+ 358 69
+ 8164 657
= 19318 1
+ 5 69
+ 17 657
= 19321 25
refl 19320
law 19323
subst 19322 69 9926 12365 19324
= 19318 18728
refl 19317
law 19327
subst 19326 358 5 10084 19328
subst 19319 19320 19194 19325 19329
= 17914 17917
spec 8242 17 8243
spec 19331 5 19332
subst 19316 19317 19194 19330 19333
= 13645 10024
= 261 1
spec 14984 51 14985
= 1 17398
= 17398 1
= 17402 193
add0 17
law 19341
refl 18944
law 19343
subst 19340 11713 17 19342 19344
addS 17 0
law 19346
subst 19339 18944 168 19345 19347
refl 18940
law 19349
subst 19338 18940 168 19348 19350
subst 19336 18940 2814 19337 19351
refl 377
law 19353
subst 19335 168 2814 19352 19354
subst 19313 19314 19194 19334 19355
refl 19310
law 19357
subst 19312 377 19194 19356 19358
* 1 13645
= 19184 19360
subst 19361 261 2809 17415 19187
subst 19193 19310 19195 19359 19362
subst 19193 19195 19191 19309 19363
subst 19192 19183 19191 19364 19187
+ 5 9215
* 2814 19366
+ 17 9262
* 2809 19368
= 19369 1
+ 9926 18703
+ 19366 19371
+ 9989 18802
+ 19368 19373
= 19374 1
+ 9215 19371
+ 5 19376
+ 9262 19373
+ 17 19378
= 19379 25
= 19378 1
+ 9926 19215
+ 9262 18802
+ 9989 19383
= 19384 18410
refl 19382
law 19386
subst 19385 19215 19189 19219 19387
+ 9262 18410
+ 9989 18382
= 19389 19390
+ 9217 8
+ 9217 1
+ 5 19393
= 19392 19394
all 19395
spec 34 9215 2805
spec 19396 9926 19397
spec 19391 18703 19398
subst 19381 19382 19190 19388 19399
refl 19377
law 19401
subst 19380 19376 19190 19400 19402
+ 19368 1
+ 17 18382
= 19404 19405
spec 16391 9215 16392
spec 19406 19371 19407
subst 19375 19377 19191 19403 19408
* 51 19366
* 17 19366
+ 19410 19411
* 51 19368
* 112 19368
+ 19413 19414
= 19415 1
+ 19366 19411
+ 19368 19414
= 19418 19404
= 19414 1
+ 69 18838
* 112 9262
+ 657 19422
= 19423 1
+ 9926 18838
+ 9989 19422
= 19426 18410
= 19422 1
* 9926 112
spec 12372 112 12373
* 657 127
= 19431 9830
refl 18848
law 19433
subst 19432 69 9926 12365 19434
= 1 19431
spec 18746 112 18747
subst 19436 18848 18838 19437 19434
subst 19428 18848 19429 19435 19438
subst 19428 19429 18703 19430 19439
refl 19425
law 19441
subst 19427 18838 18703 19440 19442
+ 1 19422
= 19423 19444
refl 19421
law 19446
subst 19445 69 9926 12365 19447
subst 19424 19425 19371 19443 19448
* 112 25
+ 657 601
= 19450 19451
spec 17268 5 17269
spec 19452 9215 19453
subst 19420 19421 19371 19449 19454
refl 19417
law 19456
subst 19419 19411 19371 19455 19457
+ 1 19414
= 19415 19459
= 19413 1
+ 358 18507
* 51 9262
+ 8164 19463
= 19464 1
+ 5 18507
+ 17 19463
= 19467 25
spec 56 9215 2805
refl 19466
law 19470
subst 19468 18507 9215 19469 19471
+ 1 19463
= 19464 19473
refl 19462
law 19475
subst 19474 358 5 10084 19476
subst 19465 19466 19366 19472 19477
spec 17840 9215 17841
subst 19461 19462 19366 19478 19479
refl 19412
law 19481
subst 19460 19410 19366 19480 19482
subst 19416 19417 19372 19458 19483
spec 19331 19366 19332
subst 19370 19412 19372 19484 19485
subst 19370 19372 19191 19409 19486
* 2814 13188
* 2809 19030
= 19489 17914
= 19030 1
* 2809 5
* 2890 17
= 19493 1
+ 358 148
+ 8164 146
= 19496 1
+ 5 148
+ 17 146
= 19499 25
refl 19498
law 19501
subst 19500 148 9215 17775 19502
+ 1 146
= 19496 19504
refl 19495
law 19506
subst 19505 358 5 10084 19507
subst 19497 19498 19366 19503 19508
spec 17935 5 17936
subst 19494 19495 19366 19509 19510
= 19030 10024
refl 13188
law 19513
subst 19512 261 2809 17415 19514
subst 19491 19492 19366 19511 19515
refl 19488
law 19517
subst 19490 13188 19366 19516 19518
* 1 19030
= 19180 19520
refl 19174
law 19522
subst 19521 168 2814 19352 19523
subst 19182 19488 19367 19519 19524
subst 19182 19367 19191 19487 19525
subst 19182 19191 19183 19365 19526
subst 19182 19183 13906 19188 19527
subst 19181 19174 13906 19528 19523
* 15446 1
= 19530 19056
= 1 19177
= 19177 1
* 457 261
* 19534 13906
* 494 238
* 19536 15446
* 1 15446
= 19537 19538
spec 8198 261 8199
refl 19535
law 19541
subst 19539 19534 13906 19540 19542
= 1 19537
* 19536 1
* 494 249
= 19545 19546
spec 10198 261 10199
spec 19547 13906 19548
subst 19544 19535 19175 19549 19542
subst 19533 19535 19004 19543 19550
refl 19175
law 19552
subst 19532 19175 19004 19551 19553
refl 19005
law 19555
subst 19531 19004 19175 19554 19556
subst 19179 13906 19174 19529 19557
* 19030 1
* 14459 19559
* 19180 8196
= 19560 19561
* 14505 59
* 246 10309
= 19563 19564
all 19565
* 8137 59
* 502 70
= 19567 19568
all 19569
all 19570
spec 663 168 2805
spec 19571 457 19572
spec 19566 13188 19573
spec 19562 19039 19574
subst 19173 19176 19005 19558 19575
refl 19060
law 19577
subst 19172 19060 19005 19576 19578
refl 19054
law 19580
subst 19171 19005 19060 19579 19581
subst 19059 19062 19045 19169 19582
+ 19051 1
= 19052 19584
refl 19050
law 19586
subst 19585 19003 19006 2805 19587
subst 19053 19054 19045 19583 19588
+ 19032 1
* 15447 19590
+ 19051 19147
= 19591 19592
* 19020 8
+ 19021 19153
= 19594 19595
all 19596
spec 74 13907 2805
spec 19597 19040 19598
spec 19593 1 19599
subst 19048 19050 19045 19589 19600
mp 19046 19047 19601
intro 19602
mp 19038 19042 19603
intro 19604
mp 19029 2805 19605
intro 19606
gen 19607
mp 19009 19018 19608
intro 19609
dne 19610
mp 19002 2805 19611
intro 19612
gen 19613
mp 18906 18993 19614
intro 19615
dne 19616
mp 18903 2805 19617
intro 19618
gen 19619
mp 233 2805 19620
intro 19621
dne 19622
intro 19623
intro 19624
intro 19625
intro 19626
gen 19627
gen 19628
gen 19629
gen 19630
mp 705 18893 19631
intro 19632
* 3931 69
= 19634 1
* 112 83
* 112 69
* 127 19637
= 19638 1
* 112 9978
* 146 148
= 1 19641
spec 19250 70 19251
refl 659
law 19644
subst 19642 659 19640 19643 19645
= 19638 4019
= 19637 1
* 17 148
= 1 19649
= 19649 1
= 19649 70
refl 9978
law 19653
subst 19652 70 10024 18459 19654
subst 19651 18836 18699 18857 19655
subst 19650 9978 18699 19656 19654
* 17 64
= 19220 1
* 1 69
= 19229 59
refl 19660
law 19662
subst 19661 69 9926 12365 19663
* 10024 5
spec 18453 5 18454
* 70 5
= 19241 10024
refl 19667
law 19669
subst 19668 70 10024 18459 19670
= 1 19241
spec 9753 5 18464
subst 19672 19667 19658 19673 19670
subst 19659 19667 19665 19671 19674
subst 19659 19665 19660 19666 19675
subst 19659 19660 18699 19664 19676
= 19637 601
refl 83
law 19679
subst 19678 59 64 10027 19680
subst 19648 19658 18699 19677 19681
subst 19648 18699 9978 19657 19682
refl 19636
law 19684
subst 19647 83 9978 19683 19685
subst 19639 19640 659 19646 19686
spec 17751 59 17752
subst 19635 19636 659 19687 19688
gen 19689
gen 19690
gen 19691
gen 19692
mp 664 19633 19693
intro 19694
spec 646 1 2805
mp 592 19696 2805
* 17 18348
s 19698
= 529 19699
imp 19700 89
all 19701
imp 19702 89
s 59
* 6 19704
= 19705 650
spec 19701 19704 2805
s 64
* 193 19708
* 1 1
* 1 19710
s 19711
= 19709 19712
subst 3933 5 193 2805 4017
* 6 5
s 19715
* 14144 19716
= 19717 1
+ 19710 19711
+ 19710 19719
+ 19710 19720
+ 1 19721
+ 1 19722
+ 1 19723
+ 51 19724
+ 51 19725
* 193 193
* 193 19727
s 19728
* 6 6
* 6 19730
s 19731
= 1 19732
= 19732 1
+ 19725 51
+ 648 649
+ 648 19736
+ 648 19737
+ 5 19738
+ 5 19739
+ 5 19740
+ 51 19741
+ 19742 51
= 19743 1
+ 19724 51
+ 51 19745
+ 19741 51
+ 51 19747
= 19748 428
= 19747 1
+ 51 19723
+ 1 19751
spec 17870 19723 17872
+ 19723 51
+ 1 19754
+ 19740 51
+ 5 19756
= 19757 8
= 19756 1
+ 51 19722
+ 1 19760
spec 17870 19722 17872
+ 19722 51
+ 1 19763
+ 19739 51
+ 5 19765
= 19766 8
= 19765 1
+ 51 19721
+ 1 19769
spec 17870 19721 17872
+ 19721 51
+ 1 19772
+ 19738 51
+ 5 19774
= 19775 8
= 19774 1
+ 51 19720
+ 19710 19778
+ 648 428
+ 648 1
+ 51 19781
= 19780 19782
+ 18348 8
+ 18348 1
+ 5 19785
= 19784 19786
all 19787
spec 34 19710 2805
spec 19788 51 19789
spec 19783 19720 19790
+ 19720 51
+ 19710 19792
+ 19737 51
+ 648 19794
= 19795 19781
= 19794 1
+ 51 19719
+ 19710 19798
spec 19783 19719 19790
+ 19719 51
+ 19710 19801
+ 19736 51
+ 648 19803
= 19804 19781
= 19803 1
+ 51 19711
+ 19710 19807
spec 19783 19711 19790
+ 19711 51
+ 19710 19810
+ 649 51
+ 648 19812
= 19813 19781
+ 649 1
+ 1 649
= 19815 19816
spec 15 19711 2805
spec 19817 51 19818
refl 19811
law 19820
subst 19814 19810 19807 19819 19821
+ 19736 1
+ 648 19815
= 19823 19824
+ 18348 5
+ 19826 1
= 19827 19784
all 19828
spec 23 19710 2805
spec 19829 19711 19830
spec 19825 51 19831
subst 19806 19811 19808 19822 19832
subst 19806 19808 19798 19809 19833
refl 19802
law 19835
subst 19805 19801 19798 19834 19836
+ 19737 1
+ 648 19823
= 19838 19839
spec 19829 19719 19830
spec 19840 51 19841
subst 19797 19802 19799 19837 19842
subst 19797 19799 19778 19800 19843
refl 19793
law 19845
subst 19796 19792 19778 19844 19846
+ 19738 1
+ 648 19838
= 19848 19849
spec 19829 19720 19830
spec 19850 51 19851
subst 19777 19793 19779 19847 19852
subst 19777 19779 19769 19791 19853
refl 19773
law 19855
subst 19776 19772 19769 19854 19856
+ 19739 1
+ 5 19848
= 19858 19859
spec 22 19721 16432
spec 19860 51 19861
subst 19768 19773 19770 19857 19862
subst 19768 19770 19760 19771 19863
refl 19764
law 19865
subst 19767 19763 19760 19864 19866
+ 19740 1
+ 5 19858
= 19868 19869
spec 22 19722 16432
spec 19870 51 19871
subst 19759 19764 19761 19867 19872
subst 19759 19761 19751 19762 19873
refl 19755
law 19875
subst 19758 19754 19751 19874 19876
+ 19741 1
+ 5 19868
= 19878 19879
spec 22 19723 16432
spec 19880 51 19881
subst 19750 19755 19752 19877 19882
subst 19750 19752 19725 19753 19883
refl 19746
law 19885
subst 19749 19745 19725 19884 19886
+ 19742 1
+ 51 19878
= 19888 19889
spec 7867 19724 7868
spec 19890 51 19891
subst 19744 19746 19726 19887 19892
s 19725
= 1 19743
+ 19725 0
s 19896
+ 19742 0
s 19898
= 19899 193
add0 19725
law 19901
refl 19897
law 19903
subst 19900 19896 19725 19902 19904
addS 19725 0
law 19906
subst 19744 19897 19894 19905 19907
refl 19735
law 19909
subst 19895 19735 19894 19908 19910
= 19732 193
= 19731 1
+ 1 19710
+ 1 19914
+ 51 19915
* 428 19916
+ 5 648
+ 5 19918
+ 51 19919
* 4458 19920
= 19921 1
+ 1 19720
+ 19916 19923
+ 5 19737
+ 19920 19925
= 19926 1
+ 19915 19923
+ 51 19928
+ 19919 19925
+ 51 19930
= 19931 428
= 19930 1
+ 19914 19923
+ 1 19934
+ 19918 19925
+ 5 19936
= 19937 8
= 19936 1
+ 19710 19923
+ 1 19940
+ 648 19925
+ 5 19942
= 19943 8
+ 648 8
+ 5 19781
= 19945 19946
spec 19788 1 19789
spec 19947 19720 19948
refl 19941
law 19950
subst 19944 19940 19722 19949 19951
+ 19918 1
= 19953 19946
spec 22 19710 16432
spec 19954 19923 19955
subst 19939 19941 19723 19952 19956
refl 19935
law 19958
subst 19938 19934 19723 19957 19959
+ 19919 1
+ 5 19953
= 19961 19962
spec 22 19914 16432
spec 19963 19923 19964
subst 19933 19935 19724 19960 19965
refl 19929
law 19967
subst 19932 19928 19724 19966 19968
+ 19920 1
+ 51 19961
= 19970 19971
spec 7867 19915 7868
spec 19972 19923 19973
subst 19927 19929 19725 19969 19974
* 51 19916
* 1 19916
+ 19976 19977
* 51 19920
* 5 19920
+ 19979 19980
= 19981 1
+ 19916 19977
+ 19920 19980
= 19984 19970
= 19980 1
* 1 19915
+ 52 19987
* 5 19919
+ 11864 19989
= 19990 1
+ 1 19987
+ 5 19989
= 19993 8
= 19989 1
* 1 19914
+ 19710 19996
* 5 19918
+ 648 19998
= 19999 19781
* 5 8
+ 648 59
= 20001 20002
spec 73 1 16531
spec 20003 19710 20004
refl 19997
law 20006
subst 20000 19996 19719 20005 20007
spec 20003 19914 20004
subst 19995 19997 19720 20008 20009
refl 19992
law 20011
subst 19994 19987 19720 20010 20012
+ 1 19989
= 19990 20014
refl 19988
law 20016
subst 20015 52 1 11413 20017
subst 19991 19992 19923 20013 20018
spec 16545 19915 16546
subst 19986 19988 19923 20019 20020
refl 19983
law 20022
subst 19985 19977 19923 20021 20023
+ 1 19980
= 19981 20025
= 19979 1
* 51 19915
+ 18504 20028
* 51 19919
+ 18504 20030
= 20031 1
+ 51 20028
+ 51 20030
= 20034 428
= 20030 1
* 51 19914
+ 55 20037
* 51 19918
+ 358 20039
= 20040 1
+ 1 20037
+ 5 20039
= 20043 8
= 20039 1
* 51 19710
+ 55 20046
* 51 648
+ 358 20048
= 20049 1
+ 1 20046
+ 5 20048
= 20052 8
spec 56 19710 2805
refl 20051
law 20055
subst 20053 20046 19710 20054 20056
+ 1 20048
= 20049 20058
refl 20047
law 20060
subst 20059 55 1 10478 20061
subst 20050 20051 19914 20057 20062
spec 9907 1 9908
spec 9906 19710 20064
subst 20045 20047 19914 20063 20065
refl 20042
law 20067
subst 20044 20037 19914 20066 20068
+ 1 20039
= 20040 20070
refl 20038
law 20072
subst 20071 55 1 10478 20073
subst 20041 20042 19915 20069 20074
spec 9906 19914 20064
subst 20036 20038 19915 20075 20076
refl 20033
law 20078
subst 20035 20028 19915 20077 20079
+ 1 20030
= 20031 20081
refl 20029
law 20083
subst 20082 18504 51 18519 20084
subst 20032 20033 19916 20080 20085
spec 18526 19915 18527
subst 20027 20029 19916 20086 20087
refl 19978
law 20089
subst 20026 19976 19916 20088 20090
subst 19982 19983 19924 20024 20091
spec 8242 1 8243
spec 8241 19916 20093
subst 19922 19978 19924 20092 20094
subst 19922 19924 19725 19975 20095
* 428 19727
* 4458 19730
= 20098 8239
= 19730 1
* 428 428
* 4458 4458
= 20102 1
+ 428 19914
spec 7866 19914 18962
* 1 428
+ 18524 20106
* 51 4458
* 5 4458
+ 20108 20109
= 20110 1
+ 428 20106
+ 4458 20109
= 20113 7864
= 20109 1
+ 52 19710
+ 11864 648
+ 1 648
= 20117 20118
refl 20116
law 20120
subst 20119 52 1 11413 20121
spec 16545 1 16546
subst 20115 20116 19914 20122 20123
refl 20112
law 20125
subst 20114 20106 19914 20124 20126
+ 1 20109
= 20110 20128
= 20108 1
+ 18504 358
= 20131 1
+ 51 55
+ 51 358
= 20134 428
refl 20133
law 20136
subst 20135 55 1 10478 20137
+ 1 358
= 20131 20139
refl 18525
law 20141
subst 20140 18504 51 18519 20142
subst 20132 20133 428 20138 20143
spec 18526 1 18527
subst 20130 18525 428 20144 20145
refl 20107
law 20147
subst 20129 18524 428 20146 20148
subst 20111 20112 20104 20127 20149
spec 8241 428 20093
subst 20103 20107 20104 20150 20151
subst 20103 20104 19916 20105 20152
* 428 193
* 4458 6
= 20155 8239
refl 20154
law 20157
subst 20156 193 428 18982 20158
* 1 6
= 19730 20160
refl 19727
law 20162
subst 20161 193 428 18982 20163
subst 20100 20154 20101 20159 20164
subst 20100 20101 19916 20153 20165
refl 20097
law 20167
subst 20099 19727 19916 20166 20168
* 1 19730
= 19731 20170
refl 19728
law 20172
subst 20171 193 428 18982 20173
subst 19913 20097 19917 20169 20174
subst 19913 19917 19725 20096 20175
refl 19729
law 20177
subst 19912 19728 19725 20176 20178
subst 19734 19894 19735 19911 20179
subst 19734 19735 19726 19893 20180
subst 19733 19729 19726 20181 20178
+ 51 428
+ 51 19914
* 20183 20184
+ 51 4458
+ 51 19918
* 20186 20187
= 20188 1
+ 1 19923
+ 51 20190
+ 20184 20191
+ 5 19925
+ 51 20193
+ 20187 20194
= 20195 1
+ 19914 20191
+ 51 20197
+ 19918 20194
+ 51 20199
= 20200 428
= 20199 1
+ 19710 20191
+ 1 20203
+ 648 20194
+ 5 20205
= 20206 8
= 20205 1
+ 19710 20190
+ 51 20209
+ 648 20193
+ 51 20211
= 20212 428
= 20211 1
spec 19947 19923 19948
subst 20214 19941 19723 19952 20215
refl 20210
law 20217
subst 20213 20209 19723 20216 20218
spec 19783 20190 19790
subst 20208 20210 19751 20219 20220
refl 20204
law 20222
subst 20207 20203 19751 20221 20223
spec 19954 20191 19955
subst 20202 20204 19752 20224 20225
subst 20202 19752 19725 19753 20226
refl 20198
law 20228
subst 20201 20197 19725 20227 20229
+ 20187 1
+ 51 19953
= 20231 20232
spec 7867 19914 7868
spec 20233 20191 20234
subst 20196 20198 19726 20230 20235
* 51 20184
* 428 20184
+ 20237 20238
* 51 20187
* 4458 20187
+ 20240 20241
= 20242 1
+ 20184 20238
+ 20187 20241
= 20245 20231
= 20241 1
+ 1 19719
+ 20184 20248
+ 5 19736
+ 20187 20250
= 20251 1
+ 19914 20248
+ 51 20253
+ 19918 20250
+ 51 20255
= 20256 428
= 20255 1
+ 19710 20248
+ 1 20259
+ 648 20250
+ 5 20261
= 20262 8
spec 19947 19719 19948
refl 20260
law 20265
subst 20263 20259 19923 20264 20266
spec 19954 20248 19955
subst 20258 20260 20190 20267 20268
refl 20254
law 20270
subst 20257 20253 20190 20269 20271
spec 20233 20248 20234
subst 20252 20254 20191 20272 20273
* 1 20184
+ 20237 20275
* 5 20187
+ 20240 20277
= 20278 1
+ 20184 20275
+ 20187 20277
= 20281 20231
= 20277 1
+ 52 19996
+ 11864 19998
= 20285 1
+ 1 19996
+ 5 19998
= 20288 8
refl 20287
law 20290
subst 20289 19996 19719 20005 20291
+ 1 19998
= 20285 20293
refl 20284
law 20295
subst 20294 52 1 11413 20296
subst 20286 20287 20248 20292 20297
spec 16545 19914 16546
subst 20283 20284 20248 20298 20299
refl 20280
law 20301
subst 20282 20275 20248 20300 20302
+ 1 20277
= 20278 20304
= 20240 1
+ 18504 20037
+ 18504 20039
= 20308 1
+ 51 20037
+ 51 20039
= 20311 428
refl 20310
law 20313
subst 20312 20037 19914 20066 20314
= 20308 20070
refl 20307
law 20317
subst 20316 18504 51 18519 20318
subst 20309 20310 20184 20315 20319
spec 18526 19914 18527
subst 20306 20307 20184 20320 20321
refl 20276
law 20323
subst 20305 20237 20184 20322 20324
subst 20279 20280 20249 20303 20325
spec 8241 20184 20093
subst 20247 20276 20249 20326 20327
subst 20247 20249 20191 20274 20328
refl 20244
law 20330
subst 20246 20238 20191 20329 20331
+ 1 20241
= 20242 20333
refl 20239
law 20335
subst 20334 20237 20184 20322 20336
subst 20243 20244 20192 20332 20337
* 20186 1
+ 55 8239
= 20339 20340
spec 8242 428 8243
spec 20341 20184 20342
subst 20189 20239 20192 20338 20343
subst 20189 20192 19726 20236 20344
* 193 1
s 20346
* 20183 20347
* 20186 19716
= 20349 20339
= 19716 1
+ 19914 51
+ 19918 51
= 20353 1
+ 51 19710
+ 1 20355
spec 17870 19710 17872
+ 19710 51
+ 1 20358
+ 648 51
+ 5 20360
= 20361 8
= 19781 20118
spec 15 19710 2805
spec 20363 51 20364
refl 20359
law 20366
subst 20362 20358 20355 20365 20367
spec 19954 51 19955
subst 20354 20359 20356 20368 20369
subst 20354 20356 20184 20357 20370
s 19914
= 1 20353
+ 19914 0
s 20374
+ 19918 0
s 20376
= 20377 193
add0 19914
law 20379
refl 20375
law 20381
subst 20378 20374 19914 20380 20382
addS 19914 0
law 20384
subst 20354 20375 20372 20383 20385
refl 20352
law 20387
subst 20373 20352 20372 20386 20388
= 19716 193
= 19715 1
* 428 1
* 4458 5
= 20393 1
+ 55 19710
+ 358 648
= 20396 20118
refl 20395
law 20398
subst 20397 55 1 10478 20399
spec 8241 1 20093
subst 20394 20395 19914 20400 20401
= 19715 64
refl 20346
law 20404
subst 20403 193 428 18982 20405
subst 20391 20392 19914 20402 20406
refl 20347
law 20408
subst 20390 20346 19914 20407 20409
subst 20351 20372 20352 20389 20410
subst 20351 20352 20184 20371 20411
refl 20348
law 20413
subst 20350 20347 20184 20412 20414
* 1 19716
= 19717 20416
s 193
= 14144 1
+ 428 51
+ 4458 51
= 20421 1
+ 51 18966
+ 51 18938
= 20424 428
refl 20423
law 20426
subst 20425 18966 428 18968 20427
spec 7866 51 18962
subst 20422 20423 20183 20428 20429
s 428
= 1 20421
+ 428 0
s 20433
+ 4458 0
s 20435
= 20436 193
add0 428
law 20438
refl 20434
law 20440
subst 20437 20433 428 20439 20441
addS 428 0
law 20443
subst 20422 20434 20431 20442 20444
refl 20420
law 20446
subst 20432 20420 20431 20445 20447
= 14144 193
refl 20418
law 20450
subst 20449 193 428 18982 20451
subst 20419 20431 20420 20448 20452
subst 20419 20420 20183 20430 20453
* 20418 20347
refl 20455
law 20456
subst 20417 20418 20183 20454 20457
subst 19718 20348 20185 20415 20458
subst 19718 20185 19726 20345 20459
subst 19718 19726 19729 20182 20460
subst 19713 193 5 19714 20461
mp 19706 19707 20462
intro 20463
mp 19703 2805 20464
intro 20465
gen 20466
mp 196 19697 20467
intro 20468
dne 20469
intro 20470
gen 20471
mp 656 19695 20472
intro 20473
spec 12281 1 12282
mp 592 20475 2805
mp 4848 20476 4890
intro 20477
mp 192 4902 20478
intro 20479
gen 20480
mp 647 20474 20481
intro 20482
imp 5797 631
imp 592 20484
all 20485
imp 20486 635
imp 20487 89
imp 20488 89
imp 592 20489
imp 20490 89
imp 20491 89
all 20492
imp 20493 89
imp 643 20494
all 20495
imp 4821 631
imp 592 20497
all 20498
imp 20499 200
imp 20500 89
imp 20501 89
imp 592 20502
imp 20503 89
imp 20504 89
all 20505
imp 20506 89
ind 643
= 59 168
imp 20509 89
all 20510
imp 20511 89
imp 4821 20512
imp 592 20513
all 20514
imp 102 89
imp 20515 20516
imp 20517 89
imp 20518 89
imp 432 20519
imp 20520 89
spec 20505 193 2805
mp 432 2805 18908
= 428 0
imp 20524 89
all 20525
imp 20526 89
spec 181 0 2805
imp 108 592
imp 588 20529
all 20530
spec 125 51 2805
spec 20531 1 20532
spec 20530 0 20533
mp 592 20534 2805
mp 4821 20535 2805
mp 20527 20528 20536
intro 20537
dne 20538
intro 20539
intro 20540
gen 20541
mp 20515 2805 20542
mp 102 20543 15811
intro 20544
mp 20518 20523 20545
intro 20546
mp 20521 20522 20547
intro 20548
mp 20507 20508 20549
= 8 238
imp 20551 89
all 20552
imp 20553 89
imp 20554 631
imp 592 20555
all 20556
imp 848 89
imp 20557 20558
imp 20559 89
imp 20560 89
imp 592 20561
imp 20562 89
imp 20563 89
all 20564
imp 20565 89
* 5 168
= 428 20567
imp 20568 89
all 20569
imp 20570 89
* 17 261
= 59 20572
imp 20573 89
all 20574
imp 20575 89
imp 5797 20576
imp 592 20577
all 20578
= 113 20567
imp 20580 89
all 20581
imp 20582 89
imp 20583 89
imp 20579 20584
imp 20585 89
imp 20586 89
imp 20571 20587
imp 20588 89
spec 20564 20160 2805
= 428 168
imp 20591 89
all 20592
imp 20593 89
spec 599 1 2805
spec 598 6 20595
mp 592 20596 2805
spec 432 5 2805
mp 20594 20597 20598
mp 20571 2805 20599
= 1 168
imp 20601 89
= 70 112
imp 20603 89
all 20604
imp 20605 89
= 70 148
imp 20607 89
all 20608
imp 20609 89
imp 20606 20610
spec 612 1 2805
spec 611 5 20612
spec 20611 168 20613
imp 672 720
imp 592 20615
spec 20616 1 2805
mp 592 20617 2805
spec 614 17 18230
spec 209 168 18228
mp 5797 20620 2805
mp 20602 20621 2805
mp 278 20619 20622
mp 627 20618 20623
mp 631 20614 20624
mp 20576 2805 20625
intro 20626
= 64 20567
spec 20574 5 2805
= 10024 20572
subst 4021 1 168 2805 4133
* 1 261
= 266 20632
spec 66 168 2805
spec 20633 5 20634
subst 20630 168 1 20631 20635
mp 20628 20629 20636
intro 20637
mp 20576 2805 20638
intro 20639
mp 20602 20627 20640
intro 20641
dne 20642
intro 20643
intro 20644
gen 20645
mp 20579 2805 20646
= 8 20567
imp 20648 89
all 20649
imp 20650 89
spec 14977 1 14978
spec 15972 20160 20652
mp 121 20653 2805
spec 622 1 2805
spec 621 6 20655
mp 20594 20656 20598
mp 20651 20654 20657
mp 20583 20647 20658
intro 20659
mp 20586 20600 20660
intro 20661
mp 20589 20590 20662
intro 20663
intro 20664
mp 121 2805 2805
intro 20666
intro 20667
mp 636 2805 20668
intro 20669
dne 20670
mp 121 20665 20671
intro 20672
mp 634 2805 2805
intro 20674
intro 20675
mp 636 2805 20676
intro 20677
dne 20678
mp 634 20673 20679
intro 20680
mp 637 2805 2805
intro 20682
intro 20683
mp 639 2805 20684
intro 20685
dne 20686
mp 637 20681 20687
intro 20688
mp 639 2805 15147
intro 20690
dne 20691
mp 592 20689 20692
intro 20693
mp 640 20694 2805
mp 20566 2805 20695
intro 20696
gen 20697
mp 642 2805 20698
intro 20699
dne 20700
intro 20701
gen 20702
mp 20496 20550 20703
gen 20704
mp 645 20483 20705
intro 20706
+ 16485 1
= 20708 69
imp 20709 89
all 20710
imp 20711 89
= 25 16485
imp 20713 89
all 20714
imp 20715 89
= 113 17254
imp 20717 89
all 20718
imp 20719 89
+ 17254 1
= 20721 5
imp 20722 89
all 20723
imp 20724 89
imp 20725 121
imp 20720 20726
spec 15973 11864 15974
spec 20727 59 20728
= 5 11864
imp 2730 121
spec 110 5 2805
spec 20731 11864 20732
= 1 16485
refl 11864
law 20735
subst 20734 11864 5 16503 20736
mp 20730 20733 20737
mp 20716 20729 20738
= 20721 148
imp 20740 89
all 20741
imp 20742 89
imp 592 20743
imp 6508 20744
= 147 17265
imp 20746 89
all 20747
imp 20748 89
imp 108 20749
imp 6564 20750
all 20751
+ 8184 1
= 20753 148
imp 20754 89
all 20755
imp 20756 89
imp 108 20757
imp 2619 20758
all 20759
all 20760
spec 157 5 2805
spec 20761 5 20762
spec 20752 51 20763
spec 20745 1 20764
mp 11684 20765 15176
mp 592 20766 2805
mp 20712 20739 20767
intro 20768
gen 20769
gen 20770
mp 623 20707 20771
intro 20772
+ 18940 1
= 20774 18938
imp 20775 89
all 20776
imp 20777 89
= 8315 18
imp 20779 89
all 20780
imp 20781 89
imp 20782 4413
all 20783
spec 166 5 2805
spec 20784 1 20785
spec 164 51 20786
= 169 18938
imp 20788 89
all 20789
imp 20790 89
= 20774 168
imp 20792 89
all 20793
imp 20794 89
+ 17398 1
= 20796 261
imp 20797 89
all 20798
imp 20799 89
= 20796 5
imp 20801 89
all 20802
imp 20803 89
imp 11439 20804
imp 20800 20805
+ 16639 1
= 20807 17
imp 20808 89
all 20809
imp 20810 89
= 20807 5
imp 20812 89
all 20813
imp 20814 89
imp 108 20815
imp 20811 20816
all 20817
spec 125 18938 2805
spec 20818 6 20819
spec 20806 18966 20820
= 18938 6
imp 18942 20804
spec 110 18938 2805
spec 20823 6 20824
refl 6
law 20826
subst 20601 6 4458 18955 20827
subst 18942 4458 6 20828 18939
mp 20822 20825 20829
mp 20795 20821 20830
= 7 18938
imp 20832 89
all 20833
imp 20834 89
= 400 168
imp 20836 89
all 20837
imp 20838 89
imp 186 11439
imp 20839 20840
spec 11444 193 11445
spec 20841 18966 20842
mp 173 20843 2805
= 193 18966
imp 18965 186
spec 110 193 2805
spec 20846 18966 20847
subst 18969 18966 428 18968 18980
subst 18965 428 18966 20849 18982
mp 20845 20848 20850
mp 20835 20844 20851
mp 20791 20831 20852
mp 20778 20787 20853
intro 20854
gen 20855
gen 20856
mp 616 20773 20857
intro 20858
= 4019 657
imp 20860 89
all 20861
imp 20862 89
* 112 64
= 20864 69
spec 20861 64 2805
* 127 9926
= 20867 1
* 601 5
* 17265 17
= 20870 10024
refl 20869
law 20872
subst 20871 601 17 2805 20873
= 1 20870
spec 9715 1 9716
spec 17300 5 20876
subst 20875 20869 20864 20877 20873
subst 20868 20869 69 20874 20878
mp 20865 20866 20879
intro 20880
mp 20863 2805 20881
intro 20882
gen 20883
mp 604 2805 20884
intro 20885
dne 20886
intro 20887
gen 20888
gen 20889
gen 20890
mp 613 20859 20891
intro 20892
+ 18504 1
= 20894 69
imp 20895 89
all 20896
imp 20897 89
= 428 18504
imp 20899 89
all 20900
imp 20901 89
= 20894 5
imp 20903 89
all 20904
imp 20905 89
imp 20906 592
imp 20902 20907
spec 20531 18504 20532
spec 20908 59 20909
= 51 18504
= 51 1
imp 20912 592
spec 110 51 2805
spec 20913 18504 20914
= 1 18504
refl 18504
law 20917
subst 20916 18504 51 18519 20918
mp 20911 20915 20919
mp 20902 20910 20920
= 20894 148
imp 20922 89
all 20923
imp 20924 89
imp 592 20925
imp 782 20926
= 16030 17265
imp 20928 89
all 20929
imp 20930 89
imp 108 20931
imp 668 20932
all 20933
spec 16045 5 16046
spec 20934 51 20935
spec 20927 1 20936
mp 588 20937 2805
mp 592 20938 2805
mp 20898 20921 20939
intro 20940
intro 20941
gen 20942
gen 20943
mp 600 20893 20944
intro 20945
= 51 365
imp 20947 89
all 20948
imp 20949 89
imp 20950 89
imp 363 20951
imp 20952 89
= 51 300
imp 20954 89
all 20955
imp 20956 89
imp 20957 89
imp 298 20958
imp 20959 89
= 51 388
imp 20961 89
all 20962
imp 20963 89
imp 20964 89
imp 386 20965
imp 20966 89
imp 20960 20967
imp 376 20968
all 20969
all 20970
imp 20953 89
imp 20971 20972
imp 20973 89
imp 20974 89
imp 20953 20975
imp 20976 89
imp 20977 89
all 20978
imp 20979 89
spec 582 51 2805
s 18504
= 357 20982
imp 20983 89
all 20984
imp 20985 89
* 1 20982
+ 20987 51
= 51 20988
imp 20989 89
all 20990
imp 20991 89
imp 20992 89
imp 20986 20993
imp 20994 89
* 168 51
s 20996
= 7 20997
imp 20998 89
all 20999
imp 21000 89
* 1 20997
+ 21002 5
= 51 21003
imp 21004 89
all 21005
imp 21006 89
imp 21007 89
imp 21001 21008
imp 21009 89
* 380 51
s 21011
= 379 21012
imp 21013 89
all 21014
imp 21015 89
* 1 21012
+ 21017 377
= 51 21018
imp 21019 89
all 21020
imp 21021 89
imp 21022 89
imp 21016 21023
imp 21024 89
imp 21010 21025
imp 376 21026
all 21027
all 21028
imp 20995 89
imp 21029 21030
imp 21031 89
imp 21032 89
imp 20995 21033
imp 21034 89
spec 20978 51 2805
+ 356 0
= 21037 20982
spec 20984 0 2805
= 21037 1
+ 51 51
= 1 20982
= 20982 1
= 1 21041
= 21041 1
+ 51 0
s 21046
= 21047 193
refl 21047
law 21049
subst 21048 21046 51 6722 21050
addS 51 0
law 21052
subst 21045 21047 356 21051 21053
refl 21041
law 21055
subst 21044 21041 356 21054 21056
= 20982 193
refl 20982
law 21059
subst 21058 18504 51 18519 21060
subst 21043 356 21041 21057 21061
subst 21042 20982 21041 21062 21060
+ 21041 0
add0 21041
law 21065
= 21037 11485
refl 21037
law 21068
subst 21067 356 21041 21057 21069
subst 21040 21064 21041 21066 21070
subst 21040 21041 20982 21063 21071
mp 21038 21039 21072
intro 21073
mp 20986 2805 21074
* 0 20982
+ 21076 51
= 51 21077
spec 20990 0 2805
= 1 21077
= 21077 1
+ 0 51
spec 3 51 2805
= 21077 18966
= 21076 1
* 0 21041
spec 49 21041 2805
= 21076 48
refl 21076
law 21089
subst 21088 20982 21041 21062 21090
subst 21085 21086 0 21087 21091
refl 21077
law 21093
subst 21084 21076 0 21092 21094
subst 21081 21082 51 21083 21095
subst 21080 21077 51 21096 21094
mp 21078 21079 21097
intro 21098
mp 20992 21075 21099
intro 21100
mp 20995 2805 21101
mp 21029 2805 15225
mp 20995 21103 21101
intro 21104
mp 21032 21102 21105
intro 21106
mp 21035 21036 21107
intro 21108
mp 20980 20981 21109
intro 21110
mp 584 20946 21111
intro 21112
imp 204 89
spec 236 1 2805
spec 235 5 21115
mp 21114 21116 2805
mp 186 2805 21117
intro 21118
dne 21119
intro 21120
gen 21121
gen 21122
mp 572 21113 21123
intro 21124
= 239 13371
imp 21126 89
all 21127
imp 21128 89
+ 13376 127
= 17 21130
imp 21131 89
all 21132
imp 21133 89
imp 21134 89
imp 21129 21135
imp 21136 89
imp 21137 89
imp 13369 21138
imp 21139 89
imp 21140 89
imp 372 21141
imp 21142 89
imp 21143 89
all 21144
imp 21145 89
imp 21146 89
all 21147
imp 21148 89
imp 13396 104
imp 21149 21150
all 21151
all 21152
imp 567 21153
all 21154
imp 424 104
imp 1881 21156
all 21157
all 21158
ind 567
spec 426 5 2805
mp 1881 21161 2805
subst 2730 51 1 13357 21162
intro 21163
intro 21164
gen 21165
gen 21166
mp 21159 21160 21167
= 17 266
imp 21169 89
imp 1146 21170
imp 21171 89
imp 21172 89
all 21173
= 400 13562
imp 21175 89
all 21176
imp 21177 89
+ 13567 112
= 17 21179
imp 21180 89
all 21181
imp 21182 89
imp 21183 89
imp 21178 21184
imp 21185 89
imp 21186 89
imp 13557 21187
imp 21188 89
imp 21189 89
imp 372 21190
imp 21191 89
imp 21192 89
all 21193
imp 21194 89
imp 21195 89
all 21196
imp 21197 89
= 5 249
imp 21199 89
imp 2801 21200
imp 21201 89
imp 21202 89
all 21203
imp 21204 89
imp 21198 21205
spec 538 17 2805
spec 21206 5 21207
mp 21149 21208 2805
= 17 249
imp 21210 89
imp 2801 21211
imp 21212 89
imp 21213 89
all 21214
= 239 13562
imp 21216 89
all 21217
imp 21218 89
+ 13567 127
= 17 21220
imp 21221 89
all 21222
imp 21223 89
imp 21224 89
imp 21219 21225
imp 21226 89
imp 21227 89
imp 13557 21228
imp 21229 89
imp 21230 89
imp 372 21231
imp 21232 89
imp 21233 89
all 21234
imp 21235 89
imp 21236 89
all 21237
imp 21238 89
imp 13627 89
imp 13674 21240
imp 21241 89
imp 21242 89
imp 372 21243
imp 21244 89
imp 21245 89
all 21246
imp 21247 89
imp 21248 89
all 21249
imp 21250 89
= 5 6976
imp 21252 89
imp 6884 21253
imp 21254 89
imp 21255 89
all 21256
imp 21257 89
imp 21251 21258
spec 538 112 2805
spec 21259 5 21260
mp 21239 21261 2805
= 8137 1
mp 21210 2805 2805
intro 21264
intro 21265
mp 21212 2805 21266
intro 21267
dne 21268
subst 5859 17 249 21269 5861
= 8137 6976
imp 6884 2730
imp 1817 21272
imp 3981 104
imp 1372 21274
all 21275
spec 21276 5 2805
spec 21273 1 21277
= 112 246
imp 21279 89
imp 1672 21280
intro 3353
intro 21282
mp 21281 2805 21283
intro 21284
dne 21285
mp 1672 21278 21286
mp 2801 2805 2805
intro 21288
intro 21289
mp 21212 2805 21290
intro 21291
dne 21292
mp 2801 21287 21293
refl 246
law 21295
subst 21271 5 1 21294 21296
subst 21263 249 17 21270 21297
mp 21279 2805 2805
intro 21299
intro 21300
mp 21281 2805 21301
intro 21302
dne 21303
subst 12332 246 17 21298 21304
mp 5836 2805 21305
intro 21306
gen 21307
mp 21215 21262 21308
intro 21309
dne 21310
mp 37 2805 21311
intro 21312
gen 21313
mp 21174 21209 21314
intro 21315
dne 21316
intro 21317
intro 21318
gen 21319
gen 21320
intro 21321
gen 21322
mp 21155 21168 21323
mp 568 21125 21324
intro 21325
imp 21174 89
= 112 249
imp 21328 89
imp 2801 21329
imp 21330 89
imp 21331 89
all 21332
imp 21333 89
s 8137
= 7 21335
imp 21336 89
all 21337
imp 21338 89
* 1 21335
+ 21340 5
= 112 21341
imp 21342 89
all 21343
imp 21344 89
imp 21345 89
imp 21339 21346
imp 21347 89
imp 21348 89
all 21349
imp 13742 89
all 21351
imp 21352 89
all 21353
spec 455 5 2805
spec 21354 1 21355
spec 453 112 21356
= 127 6976
imp 21358 89
imp 6884 21359
imp 21360 89
imp 21361 89
all 21362
imp 21363 89
spec 21362 1 2805
= 127 365
imp 21366 89
all 21367
imp 21368 89
imp 21369 89
imp 363 21370
imp 21371 89
= 457 300
imp 21373 89
all 21374
imp 21375 89
imp 21376 89
imp 298 21377
imp 21378 89
= 457 388
imp 21380 89
all 21381
imp 21382 89
imp 21383 89
imp 386 21384
imp 21385 89
imp 21379 21386
imp 1116 21387
all 21388
all 21389
= 169 1121
imp 21391 89
all 21392
imp 21393 89
+ 1126 17
= 127 21395
imp 21396 89
all 21397
imp 21398 89
imp 21399 89
imp 21394 21400
imp 21401 89
imp 21402 89
imp 21390 21403
imp 21404 89
imp 21405 89
imp 21372 21406
imp 21407 89
imp 21408 89
all 21409
imp 21410 89
spec 2799 17 2805
= 357 13809
imp 21413 89
all 21414
imp 21415 89
+ 13814 51
= 112 21417
imp 21418 89
all 21419
imp 21420 89
imp 21421 89
imp 21416 21422
imp 21423 89
* 380 127
s 21425
= 379 21426
imp 21427 89
all 21428
imp 21429 89
* 1 21426
+ 21431 377
= 240 21432
imp 21433 89
all 21434
imp 21435 89
imp 21436 89
imp 21430 21437
imp 21438 89
imp 959 21439
imp 498 21440
all 21441
all 21442
imp 21443 21349
imp 21444 89
imp 21445 89
imp 21424 21446
imp 21447 89
spec 21409 5 2805
mp 21424 2805 2805
* 4699 240
s 21451
= 13921 21452
imp 21453 89
all 21454
imp 21455 89
* 1 21452
+ 21457 13188
= 457 21458
imp 21459 89
all 21460
imp 21461 89
imp 21462 89
imp 21456 21463
imp 21464 89
imp 14544 21465
imp 5631 21466
* 380 457
s 21468
= 379 21469
imp 21470 89
all 21471
imp 21472 89
* 1 21469
+ 21474 377
= 494 21475
imp 21476 89
all 21477
imp 21478 89
imp 21479 89
imp 21473 21480
imp 21481 89
imp 815 21482
imp 13631 21483
all 21484
spec 21485 5 2805
spec 21467 1 21486
= 2412 1022
imp 21488 89
all 21489
imp 21490 89
imp 2973 11439
imp 5598 21492
spec 11444 457 11445
spec 21493 458 21494
mp 498 21495 2805
spec 102 457 2805
mp 21491 21496 21497
mp 13366 21487 21498
mp 959 21499 2805
intro 21500
intro 21501
gen 21502
gen 21503
mp 21443 2805 21504
mp 21348 21505 2805
intro 21506
mp 21445 21450 21507
intro 21508
mp 21448 21449 21509
intro 21510
mp 21411 21412 21511
intro 21512
mp 2801 2805 21513
+ 503 1
* 2004 17
s 21516
= 21515 21517
imp 21518 89
all 21519
imp 21520 89
* 1 21517
+ 21522 502
= 112 21523
imp 21524 89
all 21525
imp 21526 89
imp 21527 89
imp 21521 21528
imp 21529 89
= 239 21517
imp 21531 89
all 21532
imp 21533 89
+ 21522 127
= 112 21535
imp 21536 89
all 21537
imp 21538 89
imp 21539 89
imp 21534 21540
imp 21541 89
* 5100 112
s 21543
= 1046 21544
imp 21545 89
all 21546
imp 21547 89
* 1 21544
+ 21549 240
= 127 21550
imp 21551 89
all 21552
imp 21553 89
imp 21554 89
imp 21548 21555
imp 21556 89
= 7 21544
imp 21558 89
all 21559
imp 21560 89
+ 21549 5
= 127 21562
imp 21563 89
all 21564
imp 21565 89
imp 21566 89
imp 21561 21567
imp 21568 89
imp 21569 12332
imp 21557 21570
* 5460 127
s 21572
= 169 21573
imp 21574 89
all 21575
imp 21576 89
* 1 21573
+ 21578 17
= 240 21579
imp 21580 89
all 21581
imp 21582 89
imp 21583 89
imp 21577 21584
imp 21585 89
= 7 21573
imp 21587 89
all 21588
imp 21589 89
+ 21578 5
= 240 21591
imp 21592 89
all 21593
imp 21594 89
imp 21595 89
imp 21590 21596
imp 21597 89
imp 21598 104
imp 21586 21599
all 21600
imp 14544 104
imp 14532 21602
all 21603
all 21604
= 494 329
imp 21606 89
all 21607
imp 21608 89
imp 21609 89
imp 327 21610
imp 21611 89
= 494 341
imp 21613 89
all 21614
imp 21615 89
imp 21616 89
imp 340 21617
imp 21618 89
imp 21619 104
imp 21612 21620
all 21621
all 21622
all 21623
spec 354 17 2805
spec 21624 5 21625
spec 21605 238 21626
spec 21601 112 21627
spec 21571 249 21628
mp 21542 21629 2805
= 1046 241
imp 21631 89
all 21632
imp 21633 89
= 2663 458
imp 21635 89
all 21636
imp 21637 89
s 8140
= 7 21639
imp 21640 89
all 21641
imp 21642 89
* 1 21639
+ 21644 5
= 127 21645
imp 21646 89
all 21647
imp 21648 89
imp 21649 89
imp 21643 21650
imp 21651 89
+ 1121 1
= 21653 21544
imp 21654 89
all 21655
imp 21656 89
+ 21549 1120
= 127 21658
imp 21659 89
all 21660
imp 21661 89
imp 21662 89
imp 21657 21663
imp 21664 89
imp 21652 21665
imp 21638 21666
imp 13366 21440
all 21668
spec 21669 127 2805
spec 21667 1 21670
spec 92 238 2805
mp 21634 21671 21672
mp 21348 21673 2805
mp 21530 21630 21674
mp 21328 21514 21675
intro 21676
mp 21331 21365 21677
intro 21678
mp 21364 2805 21679
intro 21680
gen 21681
mp 21350 21357 21682
intro 21683
dne 21684
intro 21685
mp 481 2805 2805
intro 21687
intro 21688
mp 483 2805 21689
intro 21690
dne 21691
mp 481 21686 21692
intro 21693
mp 465 2805 2805
intro 21695
intro 21696
mp 483 2805 21697
intro 21698
dne 21699
mp 465 21694 21700
intro 21701
mp 484 2805 2805
intro 21703
intro 21704
mp 486 2805 21705
intro 21706
dne 21707
mp 484 21702 21708
intro 21709
mp 486 2805 14435
intro 21711
dne 21712
mp 372 21710 21713
intro 21714
mp 487 21715 2805
mp 21334 2805 21716
intro 21717
gen 21718
mp 489 2805 21719
intro 21720
dne 21721
mp 21327 2805 21722
intro 21723
gen 21724
mp 492 2805 21725
intro 21726
dne 21727
intro 21728
gen 21729
gen 21730
mp 539 21326 21731
intro 21732
imp 316 89
all 21734
+ 759 5
= 21736 17
imp 21737 89
all 21738
imp 21739 89
imp 21740 89
imp 340 21741
imp 21742 89
imp 21743 89
all 21744
imp 21745 89
* 193 5
spec 444 21747 2805
spec 21746 17 21748
imp 348 89
all 21750
imp 21751 89
spec 21750 1 2805
= 21736 240
imp 21754 89
all 21755
imp 21756 89
imp 21757 89
imp 340 21758
imp 21759 89
imp 21760 348
* 685 1
+ 21762 5
= 21763 457
imp 21764 89
all 21765
imp 21766 89
imp 21767 89
imp 13591 21768
imp 21769 89
imp 21770 13600
all 21771
= 309 494
imp 21773 89
all 21774
imp 21775 89
imp 21776 89
imp 298 21777
imp 21778 89
= 494 300
imp 21780 89
all 21781
imp 21782 89
imp 21783 89
imp 298 21784
imp 21785 89
imp 21779 21786
all 21787
all 21788
spec 449 112 2805
spec 21789 17 21790
spec 21772 5 21791
spec 21761 1 21792
mp 316 21793 2805
mp 307 21753 21794
intro 21795
mp 21752 2805 21796
intro 21797
gen 21798
mp 21735 21749 21799
intro 21800
dne 21801
gen 21802
gen 21803
gen 21804
mp 456 21733 21805
intro 21806
mp 298 2805 2805
intro 21808
intro 21809
mp 315 2805 21810
intro 21811
dne 21812
mp 298 2805 21813
mp 313 2805 2805
intro 21815
intro 21816
mp 315 2805 21817
intro 21818
dne 21819
spec 331 1 2805
+ 15919 17
= 21822 42
= 759 328
spec 66 294 2805
spec 21824 1 21825
refl 309
law 21827
subst 21823 308 299 21826 21828
= 1 21822
subst 21830 309 127 2805 21828
subst 3930 309 300 21829 21831
mp 301 21821 21832
intro 21833
mp 333 2805 21834
intro 21835
gen 21836
mp 312 21820 21837
intro 21838
dne 21839
mp 304 21814 21840
intro 21841
intro 21842
gen 21843
gen 21844
gen 21845
gen 21846
mp 450 21807 21847
intro 21848
= 279 168
imp 21850 89
all 21851
imp 21852 89
imp 21853 89
imp 278 21854
imp 21855 89
imp 21856 89
all 21857
imp 21858 89
imp 443 21859
all 21860
= 7 168
imp 21862 89
all 21863
imp 21864 89
+ 529 5
= 21866 0
imp 21867 89
all 21868
imp 21869 89
imp 21870 89
imp 21865 21871
imp 21872 89
imp 21873 89
all 21874
imp 21875 89
ind 443
+ 58 0
= 21878 0
imp 21879 89
all 21880
imp 21881 89
imp 21882 89
imp 432 21883
imp 21884 89
spec 21874 0 2805
* 193 0
+ 21887 0
= 21888 0
spec 21880 0 2805
* 6 0
+ 21891 0
= 21892 1
mul0 193
law 21894
add0 21887
law 21896
subst 21893 21887 0 21895 21897
mp 21889 21890 21898
intro 21899
mp 21882 20523 21900
intro 21901
mp 21885 21886 21902
intro 21903
mp 21876 21877 21904
+ 249 5
= 21906 261
imp 21907 89
all 21908
imp 21909 89
imp 21910 89
imp 6714 21911
imp 21912 89
imp 21913 89
all 21914
imp 21915 89
mp 437 2805 2805
intro 21917
intro 21918
mp 439 2805 21919
intro 21920
dne 21921
+ 6976 5
= 21923 238
imp 21924 89
all 21925
imp 21926 89
imp 21927 89
imp 18111 21928
imp 21929 89
imp 21930 89
all 21931
imp 21932 89
= 6 261
imp 21934 89
= 5722 238
imp 21936 89
all 21937
imp 21938 89
+ 249 168
= 21940 261
imp 21941 89
all 21942
imp 21943 89
imp 21944 89
imp 21939 21945
imp 21946 89
spec 21931 6 2805
imp 18937 89
imp 21949 5792
imp 11439 21950
spec 210 6 2805
spec 21951 261 21952
mp 15182 21953 2805
mp 21935 21954 2805
mp 21939 2805 21955
+ 266 6
= 21957 168
spec 21942 1 2805
+ 246 168
= 21960 1
s 279
+ 246 17
s 21963
= 21964 193
refl 21962
law 21966
subst 21965 279 17 2805 21967
addS 266 5
law 21969
subst 21961 21962 168 21968 21970
mp 21958 21959 21971
intro 21972
mp 21944 21956 21973
intro 21974
mp 21947 21948 21975
intro 21976
mp 21933 2805 21977
intro 21978
+ 249 0
= 21980 261
imp 21981 89
all 21982
imp 21983 89
imp 21984 89
imp 13416 21985
imp 21986 89
spec 21931 0 2805
spec 432 112 2805
mp 13416 2805 21989
* 261 193
+ 21991 0
= 21992 168
spec 21982 193 2805
* 238 6
+ 21995 0
= 21996 1
+ 266 261
+ 246 238
= 21999 1
+ 64 1
+ 64 168
= 22001 22002
= 1 238
subst 20601 6 261 2805 20827
refl 261
law 22006
subst 22004 261 6 22005 22007
+ 58 6
refl 22009
law 22010
subst 22003 6 261 22008 22011
subst 22000 21957 168 21971 22012
mulS 261 1
law 22014
add0 21991
law 22016
subst 21997 21991 21998 22015 22017
subst 21997 21998 168 22013 22018
mp 21993 21994 22019
intro 22020
mp 21984 21990 22021
intro 22022
mp 21987 21988 22023
intro 22024
mp 21933 2805 22025
intro 22026
mp 21935 21979 22027
intro 22028
dne 22029
mp 21933 2805 22030
intro 22031
gen 22032
mp 436 21922 22033
intro 22034
dne 22035
intro 22036
mp 278 2805 2805
intro 22038
intro 22039
mp 439 2805 22040
intro 22041
dne 22042
mp 278 22037 22043
mp 21916 2805 22044
intro 22045
gen 22046
mp 442 2805 22047
intro 22048
dne 22049
intro 22050
gen 22051
mp 21861 21905 22052
gen 22053
mp 445 21849 22054
intro 22055
imp 97 432
spec 175 0 2805
spec 22057 1 22058
mp 97 22059 4854
gen 22060
mp 433 22056 22061
intro 22062
= 5 51
= 17 51
= 239 13809
imp 22066 89
all 22067
imp 22068 89
+ 13814 127
= 112 22070
imp 22071 89
all 22072
imp 22073 89
imp 22074 89
imp 22069 22075
imp 22076 89
imp 13822 4244
imp 22077 22078
= 169 13772
imp 22080 89
all 22081
imp 22082 89
+ 13777 17
= 127 22084
imp 22085 89
all 22086
imp 22087 89
imp 22088 89
imp 22083 22089
imp 22090 89
= 7 13772
imp 22092 89
all 22093
imp 22094 89
+ 13777 5
= 127 22096
imp 22097 89
all 22098
imp 22099 89
imp 22100 89
imp 22095 22101
imp 22102 89
imp 22103 104
imp 22091 22104
all 22105
= 457 329
imp 22107 89
all 22108
imp 22109 89
imp 22110 89
imp 327 22111
imp 22112 89
= 457 341
imp 22114 89
all 22115
imp 22116 89
imp 22117 89
imp 340 22118
imp 22119 89
imp 22120 104
imp 22113 22121
all 22122
all 22123
all 22124
spec 354 5 2805
spec 22125 1 22126
spec 352 0 22127
spec 22106 17 22128
spec 22079 51 22129
mp 412 22130 2805
mp 372 22131 2805
intro 22132
mp 412 2805 2805
intro 22134
intro 22135
mp 414 2805 22136
intro 22137
dne 22138
mp 412 22133 22139
intro 22140
mp 399 2805 2805
intro 22142
intro 22143
mp 414 2805 22144
intro 22145
dne 22146
mp 399 22141 22147
intro 22148
mp 415 2805 2805
intro 22150
intro 22151
mp 417 2805 22152
intro 22153
dne 22154
mp 415 22149 22155
intro 22156
mp 417 2805 14435
intro 22158
dne 22159
mp 372 22157 22160
intro 22161
mp 418 22162 2805
mp 22065 2805 22163
intro 22164
gen 22165
mp 420 2805 22166
intro 22167
dne 22168
mp 22064 2805 22169
intro 22170
gen 22171
mp 423 2805 22172
intro 22173
dne 22174
intro 22175
gen 22176
mp 427 22063 22177
intro 22178
+ 759 17
= 22180 240
imp 22181 89
all 22182
imp 22183 89
imp 22184 89
imp 327 22185
imp 22186 89
+ 16071 112
= 22188 457
imp 22189 89
all 22190
imp 22191 89
imp 22192 89
imp 15900 22193
imp 22194 89
= 7 15269
imp 22196 89
all 22197
imp 22198 89
+ 16071 5
= 22200 457
imp 22201 89
all 22202
imp 22203 89
imp 22204 89
imp 22199 22205
imp 22206 89
imp 22207 2730
imp 22195 22208
+ 16083 17
= 22210 494
imp 22211 89
all 22212
imp 22213 89
imp 22214 89
imp 15308 22215
imp 22216 89
= 7 15304
imp 22218 89
all 22219
imp 22220 89
+ 16083 5
= 22222 494
imp 22223 89
all 22224
imp 22225 89
imp 22226 89
imp 22221 22227
imp 22228 89
imp 22229 104
imp 22217 22230
all 22231
= 267 902
imp 22233 89
all 22234
imp 22235 89
imp 22236 89
imp 265 22237
imp 22238 89
= 279 902
imp 22240 89
all 22241
imp 22242 89
imp 22243 89
imp 278 22244
imp 22245 89
imp 22246 104
imp 22239 22247
all 22248
all 22249
spec 291 127 2805
spec 22250 293 22251
spec 22232 5 22252
spec 22209 1 22253
+ 15274 5
= 457 22255
imp 22256 89
all 22257
imp 22258 89
imp 22259 89
imp 22199 22260
imp 22261 89
imp 22262 22207
+ 16105 5
= 22264 494
imp 22265 89
all 22266
imp 22267 89
imp 22268 89
imp 806 22269
imp 22270 89
imp 815 22271
all 22272
= 902 300
imp 22274 89
all 22275
imp 22276 89
imp 22277 89
imp 298 22278
imp 22279 89
= 309 902
imp 22281 89
all 22282
imp 22283 89
imp 22284 89
imp 298 22285
imp 22286 89
imp 22280 22287
all 22288
all 22289
spec 320 127 2805
spec 22290 112 22291
spec 22273 17 22292
spec 22263 5 22293
mp 336 22294 2805
mp 22187 22254 22295
spec 22263 1 22293
mp 348 22297 2805
mp 21760 22296 22298
intro 22299
intro 22300
gen 22301
gen 22302
gen 22303
gen 22304
gen 22305
mp 355 22179 22306
intro 22307
mp 306 2805 21810
intro 22309
dne 22310
mp 298 2805 22311
spec 22182 1 2805
= 21822 1
subst 22314 300 127 15841 21829
mp 310 22313 22315
intro 22316
mp 22184 2805 22317
intro 22318
gen 22319
mp 303 15834 22320
intro 22321
dne 22322
mp 313 22312 22323
intro 22324
intro 22325
gen 22326
gen 22327
gen 22328
gen 22329
mp 321 22308 22330
intro 22331
imp 251 89
all 22333
= 247 21963
= 13217 4535
imp 22336 12272
spec 13225 17 13226
spec 22337 246 22338
+ 8137 127
= 22340 1
+ 6976 112
+ 8137 112
= 22342 22343
imp 627 2730
imp 121 22345
spec 214 5 2805
spec 22346 1 22347
= 400 241
imp 22349 89
all 22350
imp 22351 89
+ 502 112
= 22353 457
+ 6976 127
= 22355 457
imp 22356 204
imp 22354 22357
imp 5339 22358
+ 1120 127
= 22360 494
+ 8959 240
= 22362 494
imp 22363 204
imp 22361 22364
imp 5470 22365
all 22366
= 2663 1222
imp 22368 89
all 22369
imp 22370 89
+ 1622 240
= 22372 902
+ 8397 17
= 22374 902
imp 22375 204
imp 22373 22376
imp 22371 22377
all 22378
all 22379
+ 1223 112
= 22381 935
* 1222 1
+ 22383 17
= 22384 935
imp 22385 204
imp 22382 22386
imp 6396 22387
all 22388
all 22389
all 22390
= 247 1036
= 250 1036
imp 22393 204
imp 22392 22394
imp 245 22395
all 22396
all 22397
all 22398
all 22399
spec 259 240 2805
spec 22400 127 22401
spec 22391 17 22402
spec 22380 112 22403
spec 22367 1 22404
spec 22359 5 22405
mp 22352 22406 2805
mp 251 22407 2805
mp 248 22408 2805
mp 108 22348 22409
= 22340 457
= 22342 457
imp 22412 627
imp 22411 22413
imp 6011 22414
+ 1120 240
= 22416 494
+ 8959 127
= 22418 494
imp 22419 204
imp 22417 22420
imp 6138 22421
all 22422
+ 1622 457
= 22424 902
imp 22425 22376
imp 6268 22426
all 22427
all 22428
spec 22391 112 22402
spec 22429 17 22430
spec 22423 5 22431
spec 22415 1 22432
mp 245 22433 2805
mp 248 22434 2805
mp 251 22435 2805
mp 204 22410 22436
subst 3933 5 1 22437 4017
subst 4021 1 5 22438 4133
refl 21963
law 22440
subst 22344 5 1 22439 22441
= 1 22353
refl 250
law 22444
subst 22443 250 240 2805 22445
subst 13087 250 21963 22442 22446
subst 22341 240 21963 22447 2805
mp 22335 22339 22448
mp 5836 2805 22449
intro 22450
gen 22451
mp 22334 2805 22452
intro 22453
dne 22454
mp 37 2805 22455
intro 22456
gen 22457
mp 270 2805 22458
intro 22459
dne 22460
intro 22461
mp 283 2805 2805
intro 22463
intro 22464
mp 285 2805 22465
intro 22466
dne 22467
mp 283 22462 22468
intro 22469
mp 285 2805 22040
intro 22471
dne 22472
mp 278 22470 22473
intro 22474
mp 286 22475 2805
intro 22476
mp 271 2805 2805
intro 22478
intro 22479
mp 273 2805 22480
intro 22481
dne 22482
mp 271 22477 22483
intro 22484
mp 265 2805 2805
intro 22486
intro 22487
mp 273 2805 22488
intro 22489
dne 22490
mp 265 22485 22491
intro 22492
mp 274 22493 2805
intro 22494
intro 22495
gen 22496
gen 22497
gen 22498
gen 22499
mp 292 22332 22500
intro 22501
s 22340
+ 22503 1
= 22504 22340
imp 22505 89
all 22506
imp 22507 89
spec 181 247 2805
+ 22353 1
= 22510 22340
imp 22511 89
all 22512
imp 22513 89
= 22504 22353
imp 22515 89
all 22516
imp 22517 89
+ 8140 240
s 22519
+ 22520 1
+ 8136 127
= 22521 22522
imp 22523 89
all 22524
imp 22525 89
+ 22522 1
= 22527 5
imp 22528 89
all 22529
imp 22530 89
= 22521 5
imp 22532 89
all 22533
imp 22534 89
imp 22531 22535
imp 22526 22536
* 1022 127
+ 22538 457
s 22539
+ 22540 1
= 22541 17
imp 22542 89
all 22543
imp 22544 89
= 22541 5
imp 22546 89
all 22547
imp 22548 89
imp 108 22549
imp 22545 22550
all 22551
s 247
spec 125 22553 2805
spec 22552 250 22554
spec 22537 247 22555
+ 8137 241
+ 22557 1
= 22558 22353
imp 22559 89
all 22560
imp 22561 89
= 22504 22557
imp 22563 89
all 22564
imp 22565 89
+ 8140 458
= 22521 22567
imp 22568 89
all 22569
imp 22570 89
+ 22567 1
= 22572 5
imp 22573 89
all 22574
imp 22575 89
imp 22576 22535
imp 22571 22577
spec 22552 21999 22554
spec 22578 250 22579
+ 8137 238
+ 22581 1
= 22582 22557
imp 22583 89
all 22584
imp 22585 89
= 22504 22581
imp 22587 89
all 22588
imp 22589 89
+ 8140 241
= 22521 22591
imp 22592 89
all 22593
imp 22594 89
+ 22591 1
= 22596 5
imp 22597 89
all 22598
imp 22599 89
imp 22600 22535
imp 22595 22601
+ 246 261
spec 22552 22603 22554
spec 22602 21999 22604
= 22553 22603
= 22503 1
imp 22607 22535
spec 110 22553 2805
spec 22608 22603 22609
= 1 22581
addS 246 112
law 22612
refl 22603
law 22614
subst 22611 22603 22553 22613 22615
mp 22606 22610 22616
mp 22590 22605 22617
+ 8137 1
= 22619 8137
imp 22620 89
all 22621
imp 22622 89
+ 8140 1
= 22624 8140
imp 22625 89
all 22626
imp 22627 89
+ 8140 5
= 22596 22629
imp 22630 89
all 22631
imp 22632 89
imp 5852 22633
imp 22628 22634
+ 22538 1
= 22636 22538
imp 22637 89
all 22638
imp 22639 89
+ 22538 17
+ 22641 1
+ 22538 5
= 22642 22643
imp 22644 89
all 22645
imp 22646 89
imp 108 22647
imp 22640 22648
all 22649
+ 14297 1
= 22651 112
imp 22652 89
all 22653
imp 22654 89
+ 14297 17
+ 22656 1
= 22657 135
imp 22658 89
all 22659
imp 22660 89
imp 108 22661
imp 22655 22662
all 22663
all 22664
spec 144 246 2805
spec 22665 246 22666
spec 22650 261 22667
spec 22635 238 22668
spec 92 246 2805
mp 22623 22669 22670
mp 245 22671 2805
mp 22586 22618 22672
mp 22566 22580 22673
+ 502 1
= 22675 22353
imp 22676 89
all 22677
imp 22678 89
= 22558 502
imp 22680 89
all 22681
imp 22682 89
= 22572 8136
imp 22684 89
all 22685
imp 22686 89
+ 8136 1
= 22688 5
imp 22689 89
all 22690
imp 22691 89
imp 22692 22576
imp 22687 22693
+ 22538 1022
+ 22695 1
= 22696 17
imp 22697 89
all 22698
imp 22699 89
= 22696 5
imp 22701 89
all 22702
imp 22703 89
imp 108 22704
imp 22700 22705
all 22706
spec 125 21999 2805
spec 22707 249 22708
spec 22694 250 22709
* 241 168
+ 22711 1
= 22712 502
imp 22713 89
all 22714
imp 22715 89
= 22558 22711
imp 22717 89
all 22718
imp 22719 89
* 458 261
= 22572 22721
imp 22722 89
all 22723
imp 22724 89
+ 22721 1
= 22726 5
imp 22727 89
all 22728
imp 22729 89
imp 22730 22576
imp 22725 22731
spec 22707 21995 22708
spec 22732 249 22733
= 21999 21995
= 22557 1
imp 22736 22576
spec 110 21999 2805
spec 22737 21995 22738
= 1 22711
mulS 238 5
law 22741
refl 21995
law 22743
subst 22740 21995 21999 22742 22744
mp 22735 22739 22745
mp 22720 22734 22746
= 22726 1120
imp 22748 89
all 22749
imp 22750 89
imp 11439 22751
imp 21638 22752
= 1023 1022
imp 22754 89
all 22755
imp 22756 89
+ 6979 1
= 22758 1622
imp 22759 89
all 22760
imp 22761 89
imp 108 22762
imp 22757 22763
all 22764
* 1222 17
+ 22766 1
= 22767 148
imp 22768 89
all 22769
imp 22770 89
imp 108 22771
imp 5538 22772
all 22773
all 22774
spec 157 238 2805
spec 22775 238 22776
spec 22765 6 22777
spec 22753 1 22778
mp 21634 22779 21672
mp 186 22780 2805
mp 22716 22747 22781
mp 22683 22710 22782
= 250 250
spec 22677 17 2805
mp 22784 22785 22445
intro 22786
mp 22679 22783 22787
mp 22562 22674 22788
mp 22518 22556 22789
= 250 247
= 22353 1
imp 22792 22531
spec 110 250 2805
spec 22793 247 22794
= 1 22340
refl 247
law 22797
subst 22796 247 240 2805 22798
subst 22792 240 247 22799 2805
mp 22791 22795 22800
mp 22514 22790 22801
mp 22508 22509 22802
intro 22803
mp 186 22804 21117
intro 22805
dne 22806
intro 22807
intro 22808
intro 22809
gen 22810
gen 22811
gen 22812
gen 22813
gen 22814
gen 22815
mp 260 22502 22816
intro 22817
imp 4021 89
spec 209 5 18228
mp 204 22820 11464
spec 20731 1 20732
subst 4021 1 5 2805 4133
mp 104 22822 22823
mp 108 2805 22824
intro 22825
mp 22819 22821 22826
intro 22827
gen 22828
gen 22829
mp 237 22818 22830
intro 22831
imp 117 89
= 221 220
* 112 193
= 220 22835
imp 22836 5838
imp 1311 22837
= 22835 221
imp 22839 4537
imp 4413 22840
all 22841
spec 226 5 2805
spec 22842 17 22843
spec 22838 1 22844
imp 20558 672
spec 206 17 2805
spec 22846 5 22847
mp 22833 22848 2805
mp 683 22845 22849
* 112 6
= 1 22851
refl 220
law 22853
subst 22852 220 221 2805 22854
mp 22834 22850 22855
subst 3933 5 17 22856 4017
mp 37 2805 22857
intro 22858
= 22835 220
imp 22860 5836
imp 132 22861
* 127 193
= 22863 221
= 127 5
imp 22864 22865
imp 3168 22866
all 22867
spec 226 17 2805
spec 22868 5 22869
spec 22862 1 22870
mp 117 22871 2805
mp 222 22872 2805
mp 37 2805 22873
intro 22874
mp 22833 22859 22875
intro 22876
dne 22877
intro 22878
gen 22879
gen 22880
gen 22881
mp 230 22832 22882
intro 22883
= 20160 0
= 127 128
= 1 11754
refl 11721
law 22888
subst 22887 11721 112 17405 22889
subst 22886 0 1 4890 22890
subst 12332 113 17 2805 22891
intro 22892
= 22001 0
= 10013 0
imp 22895 191
spec 218 64 2805
spec 22896 1 22897
+ 9926 5
= 22899 1
= 1 20567
mulS 1 5
law 22902
refl 20160
law 22904
subst 22901 20160 22001 22903 22905
subst 22900 20160 0 2805 22906
mp 22894 22898 22907
mp 191 22893 22908
intro 22909
+ 22851 20160
+ 22851 0
= 22911 22912
+ 1 20567
= 22914 11485
= 20567 0
imp 22915 22916
+ 1 20572
= 22918 13
= 20572 5
imp 22919 22920
all 22921
spec 46 20160 2805
spec 22922 0 22923
spec 22917 22851 22924
* 127 168
+ 22926 20567
= 22927 1
* 113 6
* 8314 168
= 22930 1
* 17 6
* 112 168
= 22933 1
+ 22926 0
= 1 22935
add0 22851
law 22937
refl 22912
law 22939
subst 22936 22912 22851 22938 22940
= 1 22926
refl 22851
law 22943
subst 22942 22851 22932 2805 22944
subst 22934 22851 22912 22941 22945
* 1 168
= 22930 22947
refl 22929
law 22949
subst 22948 113 17 2805 22950
subst 22931 22932 22912 22946 22951
+ 9215 112
+ 64 22953
+ 1 22954
= 1 22930
* 4535 4458
+ 5 127
* 22958 2814
= 22959 1
+ 1 64
+ 22961 22953
+ 19194 1
+ 5 10013
= 22963 22964
spec 22 64 16432
spec 22965 22953 22966
* 1 4458
* 112 4458
+ 22968 22969
* 5 2814
* 127 2814
+ 22971 22972
= 22973 1
+ 22961 22969
+ 19194 22972
= 22976 22963
= 22972 1
+ 112 9215
spec 16857 9215 16858
+ 17254 148
* 127 51
+ 22982 146
= 22983 1
+ 112 148
+ 127 146
= 22986 128
refl 22985
law 22988
subst 22987 148 9215 17775 22989
= 22983 19504
spec 53 112 2805
refl 22981
law 22993
subst 22991 17254 112 22992 22994
subst 22984 22985 22979 22990 22995
* 127 428
+ 22982 4019
= 22997 22998
spec 19272 51 19273
spec 22999 5 23000
subst 22978 22981 22979 22996 23001
subst 22978 22979 22953 22980 23002
refl 22975
law 23004
subst 22977 22969 22953 23003 23005
+ 1 22972
= 22973 23007
= 22971 1
+ 52 64
+ 11864 9926
+ 1 9926
= 23011 23012
refl 23010
law 23014
subst 23013 52 1 11413 23015
spec 16545 5 16546
subst 23009 23010 22961 23016 23017
refl 22970
law 23019
subst 23008 22968 22961 23018 23020
subst 22974 22975 22962 23006 23021
* 22958 1
+ 59 4019
= 23023 23024
spec 79 112 16556
spec 23025 4458 23026
subst 22960 22970 22962 23022 23027
subst 22960 22962 22955 22967 23028
* 4535 6
* 22958 168
= 23031 23023
refl 23030
law 23033
subst 23032 6 4458 18955 23034
spec 16857 1 16858
subst 22948 113 4535 23036 22950
subst 22931 23030 22957 23035 23037
subst 22931 22957 22955 23029 23038
subst 22956 22929 22955 23039 22950
+ 22953 22961
+ 9262 127
+ 23042 19194
= 23043 1
+ 64 112
+ 1 23045
+ 9215 23046
+ 9926 127
+ 5 23048
+ 9262 23049
= 23050 1
+ 9215 23045
+ 1 23052
+ 9262 23048
+ 5 23054
= 23055 8
+ 9262 10013
+ 9926 18382
= 23057 23058
spec 19396 64 19397
spec 23059 112 23060
refl 23053
law 23062
subst 23056 23052 22954 23061 23063
spec 19396 1 19397
spec 18384 23045 23065
subst 23051 23053 22955 23064 23066
+ 112 22961
+ 9215 23068
+ 127 19194
+ 9262 23070
= 23071 18382
= 23070 1
+ 112 64
+ 1 23074
+ 127 9926
+ 5 23076
= 23077 8
spec 16857 64 16858
refl 23075
law 23080
subst 23078 23074 23045 23079 23081
spec 16878 64 16879
subst 23073 23075 23046 23082 23083
refl 23069
law 23085
subst 23072 23068 23046 23084 23086
+ 23042 1
+ 9262 128
= 23088 23089
+ 9217 5
+ 23091 1
= 23092 19392
all 23093
spec 23 9215 2805
spec 23094 112 23095
spec 23090 22961 23096
subst 23044 23069 23047 23087 23097
subst 23044 23047 22955 23067 23098
+ 22953 20160
+ 23042 20567
= 23101 23088
= 20567 1
= 20567 59
subst 23104 6 4458 18955 22905
subst 23103 22968 22961 23018 23105
refl 23100
law 23107
subst 23102 20160 22961 23106 23108
= 22927 22914
= 22926 1
= 22926 4019
subst 23112 6 4458 18955 22944
subst 23111 22969 22953 23003 23113
refl 22911
law 23115
subst 23110 22851 22953 23114 23116
subst 22928 23100 23041 23109 23117
subst 22928 23041 22955 23099 23118
subst 22928 22955 22929 23040 23119
subst 22928 22929 22912 22952 23120
mp 22913 22925 23121
mp 22885 22910 23122
mp 5836 2805 23123
intro 23124
gen 23125
mp 116 2805 23126
intro 23127
dne 23128
intro 23129
intro 23130
gen 23131
gen 23132
gen 23133
mp 227 22884 23134
intro 23135
+ 5 193
= 23137 0
= 193 0
imp 23138 23139
imp 217 23140
all 23141
= 11485 0
imp 23143 1791
ind 217
mp 23144 23145 11429
= 9 0
nz 8
law 23148
s 18
= 23150 1
+ 17 6
= 1 23152
addS 5 1
law 23154
refl 23137
law 23156
subst 23153 23137 9 23155 23157
subst 23151 23137 0 2805 23158
mp 23147 23149 23159
intro 23160
dne 23161
intro 23162
intro 23163
gen 23164
mp 23142 23146 23165
gen 23166
mp 219 23136 23167
intro 23168
spec 14125 1 14126
mp 108 23170 2805
mp 187 23171 2805
mp 186 11447 23172
mp 204 23173 2805
mp 11434 11435 23174
intro 23175
dne 23176
intro 23177
intro 23178
gen 23179
gen 23180
mp 215 23169 23181
intro 23182
spec 1303 1 2805
= 5938 1
= 1 133
refl 135
law 23187
subst 23186 135 17 2805 23188
subst 5859 17 135 23189 5861
= 5938 128
+ 51 4535
+ 112 193
+ 127 6
= 1 23194
= 23194 1
+ 112 428
+ 127 4458
= 23198 1
+ 51 113
+ 51 8314
= 23201 428
refl 23200
law 23203
subst 23202 113 4535 23036 23204
+ 127 428
+ 51 128
= 23206 23207
spec 16869 51 16870
spec 23208 1 23209
subst 23199 23200 23192 23205 23210
= 23194 128
refl 23193
law 23213
subst 23212 193 428 18982 23214
subst 23196 23197 23192 23211 23215
subst 23195 23193 23192 23216 23214
+ 2890 5
= 23218 1
= 2896 23207
spec 7867 112 7868
spec 23220 1 23221
subst 23219 23200 23192 23205 23222
= 5938 13
refl 400
law 23225
subst 23224 261 2809 17415 23226
subst 23185 2817 23192 23223 23227
subst 23185 23192 23193 23217 23228
subst 23191 193 5 19714 23229
subst 23185 135 17 23190 23230
mp 1264 23184 23231
intro 23232
mp 1305 2805 23233
intro 23234
gen 23235
mp 196 4903 23236
intro 23237
dne 23238
mp 1267 2805 23239
intro 23240
= 112 113
= 1 11721
refl 11713
law 23244
subst 23243 11713 17 19342 23245
subst 23242 0 1 4890 23246
subst 4244 25 5 2805 23247
mp 37 2805 23248
intro 23249
dne 23250
mp 1267 2805 23251
intro 23252
mp 192 23241 23253
intro 23254
dne 23255
mp 1267 2805 23256
intro 23257
gen 23258
mp 107 2805 23259
intro 23260
dne 23261
intro 23262
intro 23263
gen 23264
gen 23265
mp 211 23183 23266
intro 23267
imp 569 5731
all 23269
imp 206 23270
all 23271
imp 97 89
imp 23273 4821
all 23274
ind 206
mp 97 2805 4854
intro 23277
dne 23278
intro 23279
gen 23280
mp 23275 23276 23281
spec 175 1 2805
spec 174 17 23283
spec 22846 1 2805
= 239 6
imp 23286 89
all 23287
imp 23288 89
imp 848 23289
spec 175 17 2805
spec 23290 1 23291
mp 121 23292 2805
subst 5844 193 5 19714 23293
mp 1267 2805 23294
intro 23295
mp 635 23285 23296
mp 627 23284 23297
subst 20554 193 5 19714 23298
mp 4709 2805 23299
intro 23300
gen 23301
mp 196 4903 23302
intro 23303
dne 23304
mp 5731 2805 23305
intro 23306
spec 97 6 2805
subst 5797 0 1 4890 23308
mp 5731 2805 23309
intro 23310
mp 192 23307 23311
intro 23312
dne 23313
intro 23314
gen 23315
intro 23316
gen 23317
mp 23272 23282 23318
mp 207 23268 23319
intro 23320
imp 23139 89
= 6 193
imp 23323 89
all 23324
imp 23325 89
imp 23322 23326
imp 198 23327
all 23328
imp 1791 89
= 0 193
imp 23331 89
all 23332
imp 23333 89
imp 23330 23334
ind 198
mp 1791 2805 4857
intro 23337
dne 23338
intro 23339
mp 23335 23336 23340
= 193 193
spec 23324 1 2805
refl 193
law 23344
mp 23342 23343 23345
intro 23346
intro 23347
intro 23348
gen 23349
mp 23329 23341 23350
mp 199 23321 23351
intro 23352
spec 110 1 2805
spec 109 5 23354
subst 3933 5 1 2805 4017
mp 4021 23355 23356
mp 204 11448 23357
mp 11434 11435 23358
intro 23359
intro 23360
gen 23361
gen 23362
mp 190 23353 23363
intro 23364
nz 1
law 23366
= 23137 11493
+ 1 6
= 23369 11485
= 6 0
imp 23370 23371
+ 1 168
= 23373 13
= 168 5
imp 23374 23375
all 23376
spec 46 193 2805
spec 23377 0 23378
spec 23372 5 23379
= 23152 1
= 1 11713
refl 11493
law 23383
subst 23382 11493 5 11859 23384
subst 18922 5 11493 23385 2805
+ 17 4458
= 23387 1
+ 17 428
= 23389 18931
spec 16712 51 16713
spec 23390 1 23391
subst 23388 7865 18919 18929 23392
= 23152 25
subst 23394 193 428 18982 23157
subst 23381 17869 18919 23393 23395
subst 23381 18919 7 18960 23396
subst 23381 7 11493 23386 23397
mp 23368 23380 23398
mp 23139 23367 23399
mp 89 2805 23400
intro 23401
gen 23402
mp 179 2805 23403
intro 23404
dne 23405
intro 23406
gen 23407
mp 182 23365 23408
intro 23409
spec 20837 1 2805
+ 261 5
= 23412 193
subst 4544 25 5 2805 4556
subst 3933 5 25 23414 4017
= 23412 1
+ 51 42
s 25
s 135
= 1 23419
= 23419 1
+ 42 51
+ 5 112
+ 23423 51
= 23424 1
+ 1 2814
spec 17870 17 17872
+ 1 18940
+ 5 17398
= 23429 8
refl 23428
law 23431
subst 23430 18940 2814 19337 23432
+ 23423 1
= 23434 16710
spec 22 17 16432
spec 23435 51 23436
subst 23425 23428 23426 23433 23437
subst 23425 23426 23417 23427 23438
s 42
= 1 23424
+ 42 0
s 23442
+ 23423 0
s 23444
= 23445 193
add0 42
law 23447
refl 23443
law 23449
subst 23446 23442 42 23448 23450
addS 42 0
law 23452
subst 23425 23443 23440 23451 23453
refl 23422
law 23455
subst 23441 23422 23440 23454 23456
= 23419 193
spec 14984 1 14985
refl 23418
law 23460
subst 23458 25 42 23459 23461
subst 23421 23440 23422 23457 23462
subst 23421 23422 23417 23439 23463
subst 23420 23418 23417 23464 23461
+ 2809 5
= 23466 1
+ 51 135
= 23468 428
refl 18931
law 23470
subst 23469 25 42 23459 23471
= 2817 23200
spec 7867 17 7868
spec 23473 1 23474
subst 23467 18931 23417 23472 23475
= 23412 13
refl 169
law 23478
subst 23477 168 2814 19352 23479
subst 23416 18930 23417 23476 23480
subst 23416 23417 23418 23465 23481
subst 23413 25 5 23415 23482
mp 170 23411 23483
intro 23484
mp 20839 2805 23485
intro 23486
gen 23487
mp 107 2805 23488
intro 23489
dne 23490
intro 23491
gen 23492
gen 23493
mp 176 23410 23494
intro 23495
spec 130 1 2805
+ 113 5
= 23498 18
= 8315 113
= 8314 112
imp 23500 23501
= 14692 8
= 14691 5
imp 23503 23504
all 23505
spec 40 113 2805
spec 23506 17 23507
spec 23502 5 23508
+ 8314 17
= 23510 1
+ 1 23423
+ 133 5
= 1 23513
= 23513 1
+ 17 127
+ 23516 5
= 23517 1
+ 5 4535
spec 32 112 16728
+ 17 8314
= 23521 25
refl 16710
law 23523
subst 23522 113 4535 23036 23524
+ 23516 1
+ 17 128
= 23526 23527
spec 16391 112 16392
spec 23528 1 23529
subst 23518 16710 23519 23525 23530
subst 23518 23519 23512 23520 23531
= 23513 13
spec 16857 5 16858
refl 159
law 23535
subst 23533 135 23423 23534 23536
subst 23515 23434 23512 23532 23537
subst 23514 159 23512 23538 23536
+ 4535 5
+ 22958 17
= 23541 1
+ 1 135
+ 5 133
= 23544 8
refl 23543
law 23546
subst 23545 135 23423 23534 23547
+ 22958 1
= 23549 16877
spec 22 112 16432
spec 23550 5 23551
subst 23542 23543 23512 23548 23552
= 23510 42
refl 23498
law 23555
subst 23554 113 4535 23036 23556
subst 23511 23540 23512 23553 23557
subst 23511 23512 159 23539 23558
subst 23511 159 18 2805 23559
mp 23499 23509 23560
mp 114 23497 23561
intro 23562
mp 132 2805 23563
intro 23564
gen 23565
mp 162 2805 23566
intro 23567
dne 23568
intro 23569
gen 23570
gen 23571
gen 23572
mp 167 23496 23573
intro 23574
+ 9719 1
= 23576 146
imp 23577 89
all 23578
imp 23579 89
+ 9721 1
= 23581 9719
imp 23582 89
all 23583
imp 23584 89
+ 9215 4019
+ 9719 23586
= 23587 146
spec 23583 23586 2805
+ 9262 64
+ 9721 23590
= 23591 8262
= 1 16289
refl 764
law 23594
subst 23593 764 127 2805 23595
subst 13103 127 764 23596 13240
* 16289 5
+ 9262 23598
+ 9721 23599
* 16289 1
= 23600 23601
= 1 8314
refl 113
law 23604
subst 23603 113 17 2805 23605
subst 5859 17 113 23606 5861
= 23600 1
+ 9215 9217
+ 9779 23609
+ 64 23610
* 764 113
* 16289 8314
= 1 23613
= 23613 1
+ 5 240
* 23616 4535
+ 17 457
* 23618 22958
= 23619 1
+ 64 9215
+ 9779 9217
+ 23621 23622
+ 9926 9262
+ 9781 9234
+ 23624 23625
= 23626 1
+ 9215 23622
+ 64 23628
+ 9262 23625
+ 9926 23630
= 23631 10013
+ 9262 16363
+ 9781 18382
= 23633 23634
spec 19396 9779 19397
spec 23635 9217 23636
refl 23629
law 23638
subst 23632 23628 23610 23637 23639
+ 23624 1
= 23641 23058
spec 10941 9215 10942
spec 23642 23622 23643
subst 23627 23629 23611 23640 23644
* 5 4535
* 240 4535
+ 23646 23647
* 17 22958
* 457 22958
+ 23649 23650
= 23651 1
+ 23621 23647
+ 23624 23650
= 23654 23641
= 23650 1
+ 9788 9719
+ 9790 9721
= 23658 1
+ 9779 9719
+ 9781 9721
= 23661 16363
refl 23660
law 23663
subst 23662 9719 9217 9724 23664
+ 1 9721
= 23658 23666
refl 23657
law 23668
subst 23667 9788 9779 9794 23669
subst 23659 23660 23622 23665 23670
* 457 8
+ 9790 8206
= 23672 23673
spec 9869 1 9870
spec 23674 112 23675
subst 23656 23657 23622 23671 23676
refl 23653
law 23678
subst 23655 23647 23622 23677 23679
+ 1 23650
= 23651 23681
= 23649 1
+ 59 9215
+ 69 9262
= 23685 19216
refl 23684
law 23687
subst 23686 59 64 10027 23688
spec 72 112 10462
subst 23683 23684 23621 23689 23690
refl 23648
law 23692
subst 23682 23646 23621 23691 23693
subst 23652 23653 23623 23680 23694
* 23618 1
+ 70 8206
= 23696 23697
spec 10061 240 10062
spec 23698 4535 23699
subst 23620 23648 23623 23695 23700
subst 23620 23623 23611 23645 23701
* 23616 113
* 23618 8314
= 23704 23696
refl 23703
law 23706
subst 23705 113 4535 23036 23707
* 1 8314
= 23613 23709
spec 7965 5 7966
refl 23612
law 23712
subst 23710 764 23616 23711 23713
subst 23615 23703 23617 23708 23714
subst 23615 23617 23611 23702 23715
subst 23614 23612 23611 23716 23713
+ 9779 9215
+ 64 23718
+ 9217 23719
+ 9781 9262
+ 9926 23721
+ 9234 23722
= 23723 1
+ 9217 23718
+ 64 23725
+ 9234 23721
+ 9926 23727
= 23728 10013
= 23727 1
+ 9217 9215
+ 9779 23731
+ 9234 9262
+ 9781 23733
= 23734 16363
+ 9234 1
+ 1 9234
= 23736 23737
spec 15 9217 2805
spec 23738 9215 23739
refl 23732
law 23741
subst 23735 23731 23609 23740 23742
+ 9234 16363
+ 9781 23736
= 23744 23745
+ 9256 8
+ 9256 1
+ 5 23748
= 23747 23749
all 23750
spec 34 9217 2805
spec 23751 9779 23752
spec 23746 9215 23753
subst 23730 23732 23610 23743 23754
refl 23726
law 23756
subst 23729 23725 23610 23755 23757
+ 9234 10013
+ 9926 23736
= 23759 23760
spec 23751 64 23752
spec 23761 23718 23762
subst 23724 23726 23611 23758 23763
* 764 1
+ 9215 23765
+ 9217 23766
+ 9234 23599
= 23768 23736
= 23599 1
+ 64 9779
+ 9215 23771
+ 9926 9781
+ 9262 23773
= 23774 1
+ 9215 9779
+ 64 23776
+ 9262 9781
+ 9926 23778
= 23779 10013
spec 19217 9779 19218
refl 23777
law 23782
subst 23780 23776 23718 23781 23783
spec 23059 9779 23060
subst 23775 23777 23719 23784 23785
= 23599 18382
= 23598 1
* 23616 1
* 23618 5
= 23790 1
+ 59 9788
+ 69 9790
= 23793 1
+ 64 9788
+ 9926 9790
= 23796 10013
refl 23795
law 23798
subst 23797 9788 9779 9794 23799
= 23793 10476
refl 23792
law 23802
subst 23801 59 64 10027 23803
subst 23794 23795 23771 23800 23804
spec 23698 1 23699
subst 23791 23792 23771 23805 23806
= 23598 64
refl 23765
law 23809
subst 23808 764 23616 23711 23810
subst 23788 23789 23771 23807 23811
refl 23766
law 23813
subst 23787 23765 23771 23812 23814
subst 23770 23772 23719 23786 23815
refl 23767
law 23817
subst 23769 23766 23719 23816 23818
+ 1 23599
= 23600 23820
+ 9719 23766
refl 23822
law 23823
subst 23821 9719 9217 9724 23824
subst 23608 23767 23720 23819 23825
subst 23608 23720 23611 23764 23826
subst 23608 23611 23612 23717 23827
subst 23602 113 17 23607 23828
subst 23592 764 127 23597 23829
mp 23588 23589 23830
intro 23831
mp 23585 2805 23832
intro 23833
gen 23834
mp 116 2805 23835
intro 23836
dne 23837
mp 23580 2805 23838
intro 23839
gen 23840
mp 131 2805 23841
intro 23842
dne 23843
intro 23844
intro 23845
gen 23846
gen 23847
gen 23848
gen 23849
mp 158 23575 23850
intro 23851
+ 1177 1
= 23853 133
imp 23854 89
all 23855
imp 23856 89
+ 5341 1
= 23858 1177
imp 23859 89
all 23860
imp 23861 89
+ 1177 8
= 23863 133
spec 23860 8 2805
+ 5341 18
= 23866 4535
+ 16289 1
= 23866 23868
= 23866 1
+ 112 240
+ 5 23871
+ 1 23872
+ 764 113
+ 16289 8314
= 1 23875
= 23875 1
+ 23616 4535
+ 23618 22958
= 23879 1
+ 1 23871
+ 5 23881
spec 32 23871 16728
+ 240 4535
+ 5 23884
+ 457 22958
+ 17 23886
= 23887 25
= 23886 1
+ 1 1177
+ 5 5341
= 23891 8
spec 7965 112 7966
refl 23890
law 23894
subst 23892 1177 23871 23893 23895
+ 457 8
+ 5 1030
= 23897 23898
spec 7830 1 7831
spec 23899 112 23900
subst 23889 23890 23881 23896 23901
refl 23885
law 23903
subst 23888 23884 23881 23902 23904
+ 23618 1
+ 17 1030
= 23906 23907
spec 16391 240 16392
spec 23908 4535 23909
subst 23880 23885 23882 23905 23910
subst 23880 23882 23873 23883 23911
+ 23616 113
+ 23618 8314
= 23914 23906
refl 23913
law 23916
subst 23915 113 4535 23036 23917
+ 1 8314
= 23875 23919
refl 23874
law 23921
subst 23920 764 23616 23711 23922
subst 23877 23913 23878 23918 23923
subst 23877 23878 23873 23912 23924
subst 23876 23874 23873 23925 23922
+ 23871 13
+ 127 457
+ 23928 16441
= 23929 1
+ 1 23616
+ 112 23931
+ 5 23618
+ 127 23933
= 23934 1
+ 112 23616
+ 1 23936
+ 127 23618
+ 5 23938
= 23939 8
+ 127 25
= 23941 23527
spec 16869 5 16870
spec 23942 240 23943
refl 23937
law 23945
subst 23940 23936 23872 23944 23946
spec 16878 23616 16879
subst 23935 23937 23873 23947 23948
+ 240 13
+ 112 23950
+ 457 16441
+ 127 23952
= 23953 128
= 23952 1
+ 1 764
+ 5 16289
= 23957 8
refl 23956
law 23959
subst 23958 764 23616 23711 23960
spec 23899 5 23900
subst 23955 23956 23931 23961 23962
refl 23951
law 23964
subst 23954 23950 23931 23963 23965
+ 23928 1
+ 127 1030
= 23967 23968
+ 764 1
= 23970 16866
all 23971
spec 23 112 2805
spec 23972 240 23973
spec 23969 13 23974
subst 23930 23951 23932 23966 23975
subst 23930 23932 23873 23949 23976
+ 23871 8
+ 23928 18
= 23979 23967
refl 23978
law 23981
subst 23980 8 13 16670 23982
+ 1 18
= 23866 23984
refl 23863
law 23986
subst 23985 1177 23871 23893 23987
subst 23870 23978 23927 23983 23988
subst 23870 23927 23873 23977 23989
subst 23870 23873 23874 23926 23990
subst 23869 113 17 23607 23991
subst 23867 764 127 23597 23992
mp 23864 23865 23993
intro 23994
mp 23862 2805 23995
intro 23996
gen 23997
mp 116 2805 23998
intro 23999
dne 24000
mp 23857 2805 24001
intro 24002
gen 24003
mp 131 2805 24004
intro 24005
dne 24006
intro 24007
intro 24008
gen 24009
gen 24010
gen 24011
gen 24012
mp 145 23852 24013
intro 24014
= 8316 17
spec 2617 8 2805
+ 240 18
= 24018 1
= 24018 13
= 1 14691
subst 24021 8314 112 2805 14812
subst 5238 112 8314 24022 5240
+ 1 22958
+ 14691 5
= 1 24025
= 24025 1
+ 14981 5
= 24028 1
+ 5 13217
spec 32 127 16728
+ 17 764
= 24032 25
spec 10921 1 10922
refl 16877
law 24035
subst 24033 128 13217 24034 24036
+ 14981 1
+ 17 1709
= 24038 24039
spec 16391 127 16392
spec 24040 1 24041
subst 24029 16877 24030 24037 24042
subst 24029 24030 24024 24031 24043
= 24025 13
spec 10921 5 10922
refl 8315
law 24047
subst 24045 8314 22958 24046 24048
subst 24027 23549 24024 24044 24049
subst 24026 8315 24024 24050 24048
+ 127 13
+ 240 16441
= 24053 1
+ 5 14691
= 24055 8
refl 23919
law 24057
subst 24056 8314 22958 24046 24058
all 23899
spec 34 127 2805
spec 24060 1 24061
spec 16868 5 24062
subst 24054 23919 24024 24059 24063
= 24018 1709
refl 8316
law 24066
subst 24065 8 13 16670 24067
subst 24019 24052 24024 24064 24068
subst 24019 24024 8315 24051 24069
subst 24020 8314 112 24023 24070
subst 24019 113 17 23607 24071
mp 24016 24017 24072
intro 24073
mp 2619 2805 24074
intro 24075
gen 24076
mp 116 2805 24077
intro 24078
dne 24079
mp 4413 2805 24080
intro 24081
gen 24082
mp 116 2805 24083
intro 24084
dne 24085
intro 24086
intro 24087
gen 24088
gen 24089
gen 24090
mp 126 24015 24091
intro 24092
spec 106 0 2805
= 11713 1
subst 24095 5 1 2805 11859
mp 11494 24094 24096
intro 24097
intro 24098
gen 24099
gen 24100
mp 111 24093 24101
intro 24102
= 18966 193
spec 100 51 2805
= 1 6
subst 24106 193 428 18982 23345
subst 18970 428 193 24107 18968
mp 24104 24105 24108
intro 24109
gen 24110
mp 103 24103 24111
intro 24112
spec 95 1 2805
spec 3 1 2805
mp 3 24114 24115
intro 24116
gen 24117
mp 98 24113 24118
intro 24119
= 11485 1
spec 90 0 2805
mp 24121 24122 11500
intro 24123
gen 24124
mp 93 24120 24125
intro 24126
* 69 193
* 17 221
= 24128 24129
imp 84 24130
all 24131
* 1 0
* 5 24133
= 1818 24134
ind 84
* 69 0
= 24137 1
* 5 0
* 17 0
= 24140 70
= 1 24139
mul0 1
law 24143
refl 24133
law 24145
subst 24142 24133 0 24144 24146
refl 24139
law 24148
subst 24141 0 24133 24147 24149
= 1 24140
mul0 5
law 24152
subst 24151 24139 0 24153 24149
subst 4848 24139 24134 24150 24154
mul0 59
law 24156
subst 24138 0 24134 24155 24157
mp 24135 24136 24158
* 657 6
= 24160 1
+ 82 69
* 657 5
+ 24163 657
= 24164 1
+ 83 69
+ 19637 657
= 24167 1
+ 59 5
* 17 24169
+ 69 17
* 112 24171
= 24172 601
= 1 22932
mulS 5 1
law 24175
refl 221
law 24177
subst 24174 221 24169 24176 24178
refl 24170
law 24180
subst 24173 24169 221 24179 24181
= 1 24172
+ 69 1
* 112 24184
+ 19637 601
= 24185 24186
spec 17268 59 17269
spec 24187 5 24188
subst 24183 24170 24166 24189 24181
subst 24168 24170 24129 24182 24190
= 24164 18728
refl 24162
law 24193
subst 24192 82 83 2805 24194
subst 24165 24166 24129 24191 24195
mulS 69 1
law 24197
subst 24161 24162 24129 24196 24198
intro 24199
gen 24200
mp 24132 24159 24201
gen 24202
gen 24203
mp 87 24127 24204
intro 24205
* 2230 5
= 24207 1
* 1 18
* 5 2230
= 24210 1
+ 10024 64
+ 9215 9926
= 24213 1
+ 70 64
+ 148 9926
+ 148 1
= 24216 24217
spec 66 1 2805
spec 65 5 24219
refl 24215
law 24221
subst 24218 64 59 24220 24222
= 24213 23012
spec 65 17 24219
refl 24212
law 24226
subst 24224 10024 70 24225 24227
subst 24214 24215 77 24223 24228
* 5 113
+ 9215 59
= 24230 24231
spec 73 17 16531
spec 24232 5 24233
subst 24211 24212 77 24229 24234
* 2230 1
* 1 2230
= 24236 24237
spec 66 18 2805
spec 24238 1 24239
subst 24208 24209 77 24235 24240
gen 24241
gen 24242
gen 24243
mp 81 24206 24244
intro 24245
* 17 23137
+ 69 220
= 24247 24248
imp 72 24249
all 24250
* 5 11485
+ 59 24139
= 24252 24253
ind 72
* 17 11493
= 24256 1
= 69 1
+ 59 0
+ 69 0
= 24260 24184
refl 24259
law 24262
subst 24261 0 24139 24154 24263
= 1 24260
add0 59
law 24266
subst 24265 24259 59 24267 24263
subst 24258 24259 24253 24264 24268
= 24256 70
refl 24252
law 24271
subst 24270 11485 1 11500 24272
subst 24257 59 24253 24269 24273
mp 24254 24255 24274
* 112 23152
= 24276 1
* 17 9
* 112 23150
= 24279 1
+ 68 17
* 112 18
+ 24282 112
= 24283 1
+ 71 17
+ 657 148
+ 24286 112
= 24287 1
+ 70 17
+ 69 24289
+ 148 112
+ 657 24291
+ 657 1
= 24292 24293
mulS 17 1
law 24295
subst 22852 220 24289 24296 22854
refl 24290
law 24298
subst 24294 24289 220 24297 24299
+ 24286 1
+ 657 24217
= 24301 24302
+ 3931 5
+ 24304 1
+ 3931 8
= 24305 24306
all 24307
spec 23 69 2805
spec 24308 70 24309
spec 24303 17 24310
subst 24288 24290 24248 24300 24311
= 24283 4535
refl 24281
law 24314
subst 24313 68 71 2805 24315
subst 24284 24285 24248 24312 24316
mulS 17 8
law 24318
subst 24280 24281 24248 24317 24319
= 24276 601
refl 24247
law 24322
subst 24321 23137 9 23155 24323
subst 24277 24278 24248 24320 24324
intro 24325
gen 24326
mp 24251 24275 24327
gen 24328
gen 24329
mp 75 24246 24330
intro 24331
= 221 21747
imp 65 24333
all 24334
= 24133 48
ind 65
= 24139 1
* 0 5
= 1 24339
spec 49 1 2805
refl 48
law 24342
subst 24340 48 0 24341 24343
subst 24338 0 48 24344 24144
mp 24336 24337 24345
= 22932 1
= 24171 1
+ 64 5
= 1 14141
spec 62 1 2805
spec 61 5 24351
refl 21747
law 24353
subst 24350 21747 24349 24352 24354
= 24171 42
refl 24169
law 24357
subst 24356 59 64 2805 24358
subst 24348 24349 21747 24355 24359
subst 24347 24169 21747 24360 24176
intro 24361
gen 24362
mp 24335 24346 24363
gen 24364
mp 67 24332 24365
intro 24366
* 6 193
+ 221 193
= 24368 24369
imp 61 24370
all 24371
+ 24133 0
= 21887 24373
ind 61
= 21891 1
+ 24139 0
= 1 24377
add0 24133
law 24379
refl 24373
law 24381
subst 24378 24373 24133 24380 24382
subst 4848 24133 24373 24383 24147
subst 24376 0 24373 24384 21895
mp 24374 24375 24385
* 168 6
= 24387 1
+ 377 168
= 24389 1
+ 60 6
+ 69 5
+ 24392 168
= 24393 1
+ 60 5
s 24395
+ 24392 17
s 24397
= 24398 1
+ 24169 1
s 24400
+ 24171 5
s 24402
= 24403 1
+ 24169 193
+ 24171 6
= 24406 23369
refl 24405
law 24408
subst 24407 24169 221 24179 24409
= 1 24406
addS 24169 1
law 24412
subst 24411 24405 24401 24413 24409
subst 24404 24405 24369 24410 24414
= 24398 193
+ 24392 1
+ 24184 5
= 24417 24418
+ 747 1
+ 24293 5
= 24420 24421
all 24422
spec 29 59 2805
spec 24423 1 24424
spec 24419 5 24425
refl 24396
law 24427
subst 24416 24395 24400 24426 24428
subst 24399 24401 24369 24415 24429
addS 60 5
law 24431
subst 24394 24396 24369 24430 24432
= 24389 23373
subst 24434 58 60 2805 22011
subst 24390 24391 24369 24433 24435
mulS 6 1
law 24437
subst 24388 22009 24369 24436 24438
intro 24439
gen 24440
mp 24372 24386 24441
gen 24442
mp 63 24367 24443
intro 24444
* 51 193
= 24446 193
imp 56 24447
all 24448
* 51 0
= 24450 0
ind 56
mul0 51
law 24453
mp 24451 24452 24454
* 51 6
= 24456 1
+ 55 51
+ 358 51
= 24459 1
+ 55 0
s 24461
+ 358 0
s 24463
= 24464 1
s 55
= 359 193
refl 24466
law 24468
subst 24467 55 1 2805 24469
= 24464 193
add0 55
law 24472
refl 24462
law 24474
subst 24471 24461 55 24473 24475
subst 24465 24466 193 24470 24476
addS 55 0
law 24478
subst 24460 24462 193 24477 24479
mulS 51 1
law 24481
subst 24457 24458 193 24480 24482
intro 24483
gen 24484
mp 24449 24455 24485
mp 57 24445 24486
intro 24487
= 11864 1
+ 24133 1
+ 24139 5
= 24491 1
= 24491 13
refl 24490
law 24494
subst 24493 24133 0 24144 24495
subst 24492 2 1 24115 24496
mulS 1 0
law 24498
subst 24489 24490 1 24497 24499
gen 24500
mp 54 24488 24501
intro 24502
* 0 193
= 24504 0
imp 49 24505
all 24506
* 0 0
= 24508 0
ind 49
mul0 0
law 24511
mp 24509 24510 24512
* 0 6
= 24514 1
+ 48 0
+ 24339 0
= 24517 1
add0 48
law 24519
subst 24518 48 0 2805 24520
mulS 0 1
law 24522
subst 24515 24516 0 24521 24523
intro 24524
gen 24525
mp 24507 24513 24526
mp 50 24503 24527
intro 24528
= 113 25
imp 24530 5836
= 128 8
imp 24532 22865
all 24533
spec 40 17 2805
spec 24534 5 24535
spec 24531 1 24536
= 23423 1
spec 14 5 18967
subst 24538 13 8 24539 2805
subst 3194 42 8 24540 23459
mp 36 24537 24541
intro 24542
gen 24543
gen 24544
gen 24545
mp 47 24529 24546
intro 24547
+ 17 193
= 24549 23137
imp 24550 37
imp 38 24551
all 24552
= 11493 11485
imp 24554 104
ind 38
subst 24095 11485 1 11500 2805
subst 2730 11493 1 24557 23385
intro 24558
mp 24555 24556 24559
= 23418 9
inj 25 8
law 24562
+ 112 6
= 24564 1
subst 24565 23137 9 23155 2805
= 1 24564
addS 17 1
law 24568
refl 24549
law 24570
subst 24567 24549 23418 24569 24571
subst 23421 24549 9 24566 24572
mp 24561 24563 24573
mp 36 2805 24574
intro 24575
intro 24576
gen 24577
mp 24553 24560 24578
gen 24579
gen 24580
mp 41 24548 24581
intro 24582
+ 112 18
= 24584 1
+ 2230 5
= 24586 1
+ 16441 1
+ 17 112
+ 24589 1
= 24590 17129
spec 16391 17 16392
spec 24591 1 24592
= 24586 13
spec 14984 5 14985
refl 19
law 24596
subst 24594 18 16441 24595 24597
subst 24587 24588 31 24593 24598
= 1 24586
= 4603 17128
spec 8318 5 8319
spec 24601 1 24602
subst 24600 19 20 24603 24597
subst 24585 19 31 24599 24604
gen 24605
gen 24606
gen 24607
mp 35 24583 24608
intro 24609
+ 17 13
+ 135 17
= 1 24612
spec 8318 1 8319
spec 16390 5 24614
refl 26
law 24616
subst 24613 26 24611 24615 24617
= 24584 113
refl 20
law 24620
subst 24619 8 13 16670 24621
subst 24585 24611 26 24618 24622
subst 24587 20 26 24623 24603
gen 24624
gen 24625
gen 24626
mp 30 24610 24627
intro 24628
+ 18 193
+ 17 23137
= 24630 24631
imp 21 24632
all 24633
+ 8 0
+ 5 11485
= 24635 24636
ind 21
+ 18 0
= 24639 1
= 1 11493
refl 11485
law 24642
subst 24641 11485 1 11500 24643
subst 4534 1 11485 24644 6726
add0 8
law 24646
subst 24640 8 24636 24645 24647
mp 24637 24638 24648
+ 2230 6
= 24650 1
s 19
s 24586
= 24653 1
s 20
s 24584
= 24656 1
+ 17 9
+ 112 23150
= 24659 113
refl 24658
law 24661
subst 24660 9 23137 23158 24662
= 1 24659
addS 17 8
law 24665
subst 24664 24658 24655 24666 24662
subst 24657 24658 24631 24663 24667
= 24653 193
refl 24652
law 24670
subst 24669 19 20 2805 24671
subst 24654 24655 24631 24668 24672
addS 18 1
law 24674
subst 24651 24652 24631 24673 24675
intro 24676
gen 24677
mp 24634 24649 24678
gen 24679
gen 24680
mp 24 24629 24681
intro 24682
= 23137 18914
imp 14 24684
all 24685
= 11485 2
ind 14
= 1 11133
refl 2
law 24690
subst 24689 2 1 24115 24691
subst 11494 1 2 24692 11500
mp 24687 24688 24693
s 13
= 1 18917
spec 11 1 2805
spec 10 5 24697
subst 24696 18914 24695 24698 18984
= 23150 193
refl 9
law 24701
subst 24700 8 13 2805 24702
subst 23151 24695 18914 24699 24703
subst 23381 9 18914 24704 23155
intro 24705
gen 24706
mp 24686 24694 24707
gen 24708
mp 16 24683 24709
intro 24710
+ 6 193
s 23137
= 24712 24713
imp 10 24714
all 24715
+ 193 0
= 24717 18971
ind 10
+ 6 0
= 24720 1
subst 23323 1 11485 24644 23345
add0 193
law 24723
subst 24721 193 18971 24722 24724
mp 24718 24719 24725
+ 168 6
= 24727 1
s 7
s 18920
= 24730 1
s 9
s 23150
= 24733 193
refl 24732
law 24735
subst 24734 9 23137 23158 24736
= 24730 193
refl 24729
law 24739
subst 24738 7 9 2805 24740
subst 24731 24732 24713 24737 24741
addS 6 1
law 24743
subst 24728 24729 24713 24742 24744
intro 24745
gen 24746
mp 24716 24726 24747
gen 24748
mp 12 24711 24749
intro 24750
+ 0 193
= 24752 193
imp 3 24753
all 24754
+ 0 0
= 24756 0
ind 3
mp 24757 24758 6800
+ 0 6
= 24760 1
s 2
s 11133
= 24763 193
refl 24762
law 24765
subst 24764 2 1 2805 24766
addS 0 1
law 24768
subst 24761 24762 193 24767 24769
intro 24770
gen 24771
mp 24755 24759 24772
mp 4 24751 24773"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 10
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 10 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 9 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = ((Nat.succ 0) + n0)) → False)) → False) → (((Nat.succ 0) + n5) = ((Nat.succ 0) + n0))) → ((((∀ n6 : Nat, (((((Nat.succ 0) + n0) + n6) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → (n4 = 0)) → ((((∀ n6 : Nat, (((n0 + n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n0 + n6) = n5) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n4) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n1 = (n3 * n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = n2)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n3)))))))) ∧ ((∃ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = ((Nat.succ 0) + n0))) → (((Nat.succ 0) + n5) = ((Nat.succ 0) + n0))) ∧ ((∃ n6 : Nat, ((((Nat.succ 0) + n0) + n6) = (Nat.succ 0))) → (n5 = 0))) ∧ (((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((n0 + n6) = n5)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n0 + n6) = n5) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n5)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n4) = n7))))))))))))) ∧ (n1 = (n3 * n4)))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (n1 = n2)))))) :=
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
