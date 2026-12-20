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
  peanis_table% "v n0
z
= 0 1
bot
imp 2 3
v n1
+ 0 0
= 5 6
imp 7 3
all 8
imp 9 3
s 1
s 11
+ 12 0
= 13 5
imp 14 3
all 15
imp 16 3
imp 10 17
imp 4 18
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
= 8 5
bot
imp 70 71
all 72
imp 73 71
all 74
= 2 5
imp 76 71
all 77
imp 78 71
all 79
= 5 1
= 25 5
imp 82 71
all 83
imp 84 71
imp 81 85
all 86
all 87
v n3
+ 89 1
= 90 17
imp 91 71
all 92
imp 93 71
= 90 5
imp 95 71
all 96
imp 97 71
imp 85 98
imp 94 99
all 100
all 101
all 102
v n4
+ 104 1
= 105 89
imp 106 71
all 107
imp 108 71
* 104 17
+ 110 1
* 89 5
= 111 112
imp 113 71
all 114
imp 115 71
imp 85 116
imp 109 117
all 118
all 119
all 120
all 121
= 1 0
imp 123 71
s 1
= 5 125
imp 126 71
all 127
imp 128 71
imp 124 129
all 130
imp 81 71
s 17
+ 133 1
= 134 5
imp 135 71
all 136
imp 137 71
imp 132 138
imp 85 139
all 140
all 141
+ 39 1
= 143 5
imp 144 71
all 145
imp 146 71
= 25 57
imp 148 71
all 149
imp 150 71
imp 147 151
all 152
all 153
= 58 5
imp 155 71
all 156
imp 157 71
imp 124 85
imp 158 159
all 160
all 161
+ 1 1
= 5 163
imp 164 71
all 165
imp 166 71
s 39
* 168 1
= 169 5
imp 170 71
all 171
imp 172 71
imp 167 173
imp 173 167
imp 175 71
imp 174 176
imp 177 71
all 178
+ 168 1
= 180 5
imp 181 71
all 182
imp 183 71
imp 124 184
imp 173 185
hyp
spec 161 168 187
spec 186 1 188
spec 178 1 187
mp 174 187 187
intro 191
intro 192
mp 177 190 193
intro 194
dne 195
mp 167 196 187
mp 173 189 197
mp 124 198 187
intro 199
intro 200
gen 201
intro 202
= 169 17
imp 204 71
all 205
imp 206 71
spec 205 1 187
* 168 5
= 209 1
= 1 17
refl 5
law 212
subst 211 5 163 187 213
+ 39 39
* 215 1
* 215 5
= 217 1
+ 43 43
* 39 5
+ 220 220
= 221 1
+ 1 43
+ 5 220
= 224 8
spec 44 1 187
refl 223
law 227
subst 225 43 1 226 228
+ 1 220
= 221 230
refl 219
law 232
subst 231 43 1 226 233
subst 222 223 163 229 234
= 216 219
+ 39 5
* 237 1
+ 43 47
= 238 239
all 240
spec 68 39 187
spec 241 39 242
spec 236 1 243
subst 218 219 163 235 244
= 209 52
= 1 215
= 215 1
+ 39 0
s 249
= 250 125
add0 39
law 252
refl 250
law 254
subst 251 249 39 253 255
addS 39 0
law 257
subst 248 250 168 256 258
refl 215
law 260
subst 247 215 168 259 261
refl 169
law 263
subst 246 168 215 262 264
subst 210 216 163 245 265
subst 210 163 5 214 266
mp 170 208 267
intro 268
mp 207 187 269
intro 270
gen 271
mp 166 187 272
intro 273
dne 274
intro 275
mp 174 187 276
= 17 163
imp 278 71
all 279
imp 280 71
spec 279 1 187
= 17 1
= 1 209
subst 284 169 5 187 264
subst 283 169 163 266 285
mp 164 282 286
intro 287
mp 281 187 288
intro 289
gen 290
mp 172 187 291
intro 292
dne 293
intro 294
mp 175 277 295
intro 296
gen 297
mp 179 203 298
intro 299
+ 112 1
= 301 17
imp 302 71
all 303
imp 304 71
= 90 112
imp 306 71
all 307
imp 308 71
= 105 110
imp 310 71
all 311
imp 312 71
= 111 5
imp 314 71
all 315
imp 316 71
= 105 5
imp 318 71
all 319
imp 320 71
imp 317 321
imp 313 322
v n5
+ 324 1
= 325 17
imp 326 71
all 327
imp 328 71
= 325 5
imp 330 71
all 331
imp 332 71
imp 85 333
imp 329 334
all 335
spec 102 17 187
spec 336 58 337
spec 323 5 338
* 104 5
= 105 340
imp 341 71
all 342
imp 343 71
imp 147 344
spec 153 17 187
spec 345 1 346
= 0 1
imp 348 71
imp 349 147
imp 79 350
spec 141 0 187
spec 351 1 352
spec 79 1 187
mp 79 353 354
refl 0
law 356
subst 123 0 1 187 357
mp 123 187 358
intro 359
mp 349 355 360
mp 147 347 361
mp 309 339 362
= 112 1
imp 364 317
spec 87 58 187
spec 365 5 366
mp 155 367 187
mp 305 363 368
intro 369
= 5 0
* 17 0
mul0 17
law 373
* 89 1
= 112 375
refl 58
law 377
subst 376 1 0 187 378
subst 364 372 0 374 379
= 1 112
subst 381 58 5 187 378
subst 283 58 0 380 382
mp 371 187 383
intro 384
mp 124 370 385
mp 94 187 386
intro 387
gen 388
mp 157 187 389
intro 390
dne 391
intro 392
intro 393
gen 394
gen 395
mp 162 300 396
intro 397
* 17 39
+ 399 1
= 400 57
imp 401 71
all 402
imp 403 71
= 25 399
imp 405 71
all 406
imp 407 71
* 89 39
= 90 409
imp 410 71
all 411
imp 412 71
+ 409 1
= 414 5
imp 415 71
all 416
imp 417 71
imp 418 98
imp 413 419
= 105 17
imp 421 71
all 422
imp 423 71
imp 85 321
imp 424 425
all 426
* 5 39
spec 102 5 187
spec 427 428 429
spec 420 47 430
= 5 428
imp 283 98
spec 87 5 187
spec 433 428 434
= 1 399
spec 41 5 187
refl 428
law 438
subst 436 428 5 437 439
mp 432 435 440
mp 408 431 441
= 25 17
imp 443 71
all 444
imp 445 71
= 90 89
imp 447 71
all 448
imp 449 71
= 414 112
imp 451 71
all 452
imp 453 71
imp 147 454
imp 450 455
= 105 104
imp 457 71
all 458
imp 459 71
= 111 340
imp 461 71
all 462
imp 463 71
imp 85 464
imp 460 465
all 466
= 325 89
imp 468 71
all 469
imp 470 71
* 324 17
+ 472 1
= 473 112
imp 474 71
all 475
imp 476 71
imp 85 477
imp 471 478
all 479
all 480
spec 121 5 187
spec 481 5 482
spec 467 39 483
spec 456 1 484
spec 74 5 187
mp 446 485 486
mp 147 487 187
mp 404 442 488
intro 489
gen 490
gen 491
mp 154 398 492
intro 493
s 89
+ 495 1
= 496 17
imp 497 71
all 498
imp 499 71
spec 130 1 187
mp 124 501 187
s 104
+ 503 1
= 504 89
imp 505 71
all 506
imp 507 71
spec 506 1 187
+ 503 5
= 510 1
+ 89 5
= 1 89
+ 104 17
= 1 514
refl 512
law 516
subst 515 512 17 187 517
refl 17
law 519
subst 513 17 512 518 520
= 510 105
subst 211 5 125 187 213
+ 1 89
+ 39 524
+ 89 125
+ 104 6
= 1 527
= 527 1
+ 89 143
+ 104 237
= 531 1
+ 39 90
+ 104 5
+ 39 534
= 535 143
+ 1 104
= 105 537
spec 15 89 187
spec 538 1 539
refl 533
law 541
subst 536 90 524 540 542
+ 104 143
+ 39 105
= 544 545
+ 324 8
+ 5 325
= 547 548
all 549
spec 34 89 187
spec 550 39 551
spec 546 1 552
subst 532 533 525 543 553
= 527 105
= 6 1
+ 1 39
spec 15 1 187
spec 14 39 558
+ 5 39
= 1 560
= 560 1
+ 1 0
s 563
+ 5 0
s 565
= 566 125
add0 1
law 568
refl 564
law 570
subst 567 563 1 569 571
addS 1 0
law 573
subst 562 564 125 572 574
refl 557
law 576
subst 561 557 125 575 577
subst 556 557 143 559 578
refl 526
law 580
subst 555 125 143 579 581
subst 529 530 525 554 582
subst 528 526 525 583 581
+ 39 89
+ 585 1
+ 39 104
+ 587 5
= 588 1
+ 587 1
= 590 545
+ 237 1
+ 39 8
= 592 593
all 594
spec 23 39 187
spec 595 89 596
spec 591 1 597
subst 589 533 525 543 598
= 510 13
= 503 1
+ 89 39
spec 538 39 539
+ 104 39
= 1 604
= 604 1
+ 89 0
s 607
+ 104 0
s 609
= 610 125
add0 89
law 612
refl 608
law 614
subst 611 607 89 613 615
addS 89 0
law 617
subst 606 608 495 616 618
refl 602
law 620
subst 605 602 495 619 621
subst 601 602 585 603 622
refl 496
law 624
subst 600 495 585 623 625
subst 511 586 525 599 626
subst 511 525 526 584 627
subst 522 125 5 523 628
subst 511 512 17 521 629
mp 497 509 630
intro 631
mp 508 187 632
intro 633
gen 634
mp 128 502 635
intro 636
dne 637
mp 500 187 638
intro 639
= 17 5
= 89 1
= 89 90
= 1 5
refl 1
law 645
subst 644 1 0 187 646
= 1 607
+ 17 0
add0 17
law 650
refl 649
law 652
subst 648 649 17 651 653
subst 643 0 1 647 654
subst 642 25 5 187 655
mp 641 187 656
intro 657
dne 658
mp 500 187 659
intro 660
mp 124 640 661
intro 662
dne 663
mp 500 187 664
intro 665
gen 666
mp 84 187 667
intro 668
dne 669
intro 670
intro 671
gen 672
gen 673
mp 142 494 674
intro 675
= 125 0
imp 677 71
= 6 125
imp 679 71
all 680
imp 681 71
imp 678 682
imp 130 683
all 684
= 0 0
imp 686 71
= 0 125
imp 688 71
all 689
imp 690 71
imp 687 691
ind 130
mp 686 187 357
intro 694
dne 695
intro 696
mp 692 693 697
= 125 125
spec 680 1 187
refl 125
law 701
mp 699 700 702
intro 703
intro 704
intro 705
gen 706
mp 685 698 707
mp 131 676 708
intro 709
* 324 89
+ 711 1
= 712 110
imp 713 71
all 714
imp 715 71
v n6
* 717 104
+ 718 1
= 719 711
imp 720 71
all 721
imp 722 71
* 5 89
* 104 1
+ 724 725
+ 711 726
= 727 110
spec 721 726 187
* 17 104
+ 730 52
+ 718 731
* 1 89
= 732 733
+ 324 5
= 1 324
+ 717 17
= 1 737
refl 735
law 739
subst 738 735 104 187 740
refl 104
law 742
subst 736 104 735 741 743
* 737 5
+ 730 745
+ 718 746
* 737 1
= 747 748
= 1 534
refl 90
law 751
subst 750 90 17 187 752
subst 513 17 90 753 520
= 747 1
* 1 324
* 89 324
+ 724 757
+ 756 758
+ 52 759
* 735 90
* 737 534
= 1 762
= 762 1
+ 5 324
* 765 524
+ 17 717
+ 5 104
* 767 768
= 769 1
+ 52 724
+ 756 757
+ 771 772
* 5 17
+ 774 730
* 5 717
* 104 717
+ 776 777
+ 775 778
= 779 1
+ 724 772
+ 52 781
+ 730 778
+ 774 783
+ 774 1
= 784 785
+ 776 1
+ 730 787
+ 730 1
+ 776 789
= 788 790
+ 757 8
+ 757 1
+ 5 793
= 792 794
all 795
spec 34 724 187
spec 796 756 797
spec 791 757 798
refl 782
law 800
subst 786 781 759 799 801
+ 775 1
+ 774 789
= 803 804
* 17 89
+ 806 5
+ 807 1
+ 806 8
= 808 809
all 810
spec 23 52 187
spec 811 724 812
spec 805 772 813
subst 780 782 760 802 814
* 5 524
* 324 524
+ 816 817
* 17 768
* 717 768
+ 819 820
= 821 1
+ 771 817
+ 775 820
= 824 803
= 820 1
* 324 1
+ 827 711
* 717 5
+ 829 718
= 830 1
+ 756 711
+ 776 718
= 833 787
* 717 1
* 1 717
= 835 836
spec 54 324 187
spec 837 89 838
refl 832
law 840
subst 834 711 757 839 841
+ 1 718
= 830 843
spec 837 1 838
refl 828
law 846
subst 844 827 756 845 847
subst 831 832 772 842 848
* 717 8
+ 829 835
= 850 851
v n7
* 853 8
* 853 5
* 853 1
+ 855 856
= 854 857
all 858
spec 62 324 187
spec 859 1 860
spec 852 89 861
subst 826 828 772 849 862
refl 823
law 864
subst 825 817 772 863 865
+ 1 820
= 821 867
= 819 1
+ 47 724
+ 57 730
+ 1 730
= 871 872
* 1 17
= 58 874
spec 54 5 187
spec 875 1 876
refl 870
law 878
subst 873 47 52 877 879
* 89 8
+ 112 375
= 881 882
all 883
spec 62 5 187
spec 884 1 885
spec 60 89 886
subst 869 870 771 880 887
refl 818
law 889
subst 868 816 771 888 890
subst 822 823 773 866 891
* 767 1
+ 58 835
= 893 894
* 512 1
+ 375 47
= 896 897
all 898
spec 68 5 187
spec 899 324 900
spec 895 524 901
subst 770 818 773 892 902
subst 770 773 760 815 903
* 765 90
* 767 534
= 906 893
refl 905
law 908
subst 907 90 524 540 909
* 1 534
= 762 911
+ 717 1
+ 1 717
= 913 914
spec 15 324 187
spec 915 5 916
refl 761
law 918
subst 912 735 765 917 919
subst 764 905 766 910 920
subst 764 766 760 904 921
subst 763 761 760 922 919
+ 756 724
+ 52 924
+ 757 925
+ 776 730
+ 774 927
+ 777 928
= 929 1
+ 757 924
+ 52 931
+ 777 927
+ 774 933
= 934 785
= 933 1
+ 757 724
+ 756 937
+ 777 730
+ 776 939
= 940 787
+ 777 1
+ 1 777
= 942 943
spec 15 757 187
spec 944 724 945
refl 938
law 947
subst 941 937 758 946 948
+ 777 787
+ 776 942
= 950 951
* 324 853
+ 953 8
+ 953 1
+ 5 955
= 954 956
all 957
spec 34 757 187
spec 958 756 959
spec 952 724 960
subst 936 938 759 949 961
refl 932
law 963
subst 935 931 759 962 964
+ 777 785
+ 774 942
= 966 967
spec 958 52 959
spec 968 924 969
subst 930 932 760 965 970
* 735 1
+ 724 972
+ 757 973
+ 777 746
= 975 942
= 746 1
+ 52 756
+ 724 978
+ 774 776
+ 730 980
= 981 1
+ 724 756
+ 52 983
+ 730 776
+ 774 985
= 986 785
= 789 872
spec 15 724 187
spec 988 756 989
refl 984
law 991
subst 987 983 924 990 992
+ 730 785
= 994 804
spec 796 52 797
spec 995 756 996
subst 982 984 925 993 997
= 746 789
= 745 1
* 765 1
* 767 5
= 1002 1
+ 47 827
+ 57 829
= 1005 1
+ 52 827
+ 774 829
= 1008 785
refl 1007
law 1010
subst 1009 827 756 845 1011
+ 1 829
= 1005 1013
refl 1004
law 1015
subst 1014 47 52 877 1016
subst 1006 1007 978 1012 1017
spec 895 1 901
subst 1003 1004 978 1018 1019
= 745 52
refl 972
law 1022
subst 1021 735 765 917 1023
subst 1000 1001 978 1020 1024
refl 973
law 1026
subst 999 972 978 1025 1027
subst 977 979 925 998 1028
refl 974
law 1030
subst 976 973 925 1029 1031
+ 1 746
= 747 1033
+ 711 973
refl 1035
law 1036
subst 1034 711 757 839 1037
subst 755 974 926 1032 1038
subst 755 926 760 971 1039
subst 755 760 761 923 1040
subst 749 90 17 754 1041
subst 734 735 104 744 1042
mp 728 729 1043
intro 1044
mp 723 187 1045
intro 1046
gen 1047
mp 93 187 1048
intro 1049
dne 1050
mp 716 187 1051
intro 1052
gen 1053
mp 108 187 1054
intro 1055
dne 1056
intro 1057
intro 1058
gen 1059
gen 1060
gen 1061
gen 1062
mp 122 710 1063
intro 1064
+ 104 8
= 1066 17
spec 469 8 187
+ 324 18
= 1069 1
= 1069 13
= 1 104
+ 324 17
= 1 1073
refl 534
law 1075
subst 1074 534 89 187 1076
refl 89
law 1078
subst 1072 89 534 1077 1079
+ 1 768
+ 534 1
+ 1073 5
= 1 1083
= 1083 1
+ 768 1
+ 17 324
+ 1087 5
= 1088 1
+ 5 537
+ 89 8
+ 5 90
= 1091 1092
all 1093
spec 34 5 187
spec 1094 1 1095
spec 32 104 1096
+ 5 105
+ 17 735
= 1099 25
+ 1 324
= 325 1101
spec 15 104 187
spec 1102 1 1103
refl 1098
law 1105
subst 1100 105 537 1104 1106
+ 1087 1
+ 17 325
= 1108 1109
+ 512 1
= 1111 1091
all 1112
spec 23 5 187
spec 1113 104 1114
spec 1110 1 1115
subst 1089 1098 1090 1107 1116
subst 1089 1090 1081 1097 1117
= 1083 13
spec 1102 5 1103
refl 1082
law 1121
subst 1119 534 768 1120 1122
subst 1085 1086 1081 1118 1123
subst 1084 1082 1081 1124 1122
+ 104 13
+ 5 17
+ 324 1127
= 1128 1
+ 1 534
+ 5 1073
= 1131 8
refl 1130
law 1133
subst 1132 534 768 1120 1134
+ 717 8
+ 5 913
= 1136 1137
all 1138
spec 34 104 187
spec 1139 1 1140
spec 549 5 1141
subst 1129 1130 1081 1135 1142
= 1069 325
+ 1 17
= 25 1145
spec 15 5 187
spec 1146 1 1147
refl 1066
law 1149
subst 1144 8 13 1148 1150
subst 1070 1126 1081 1143 1151
subst 1070 1081 1082 1125 1152
subst 1071 534 89 1080 1153
subst 1070 90 17 754 1154
mp 1067 1068 1155
intro 1156
mp 471 187 1157
intro 1158
gen 1159
mp 93 187 1160
intro 1161
dne 1162
mp 424 187 1163
intro 1164
gen 1165
mp 93 187 1166
intro 1167
dne 1168
intro 1169
intro 1170
gen 1171
gen 1172
gen 1173
mp 103 1065 1174
intro 1175
= 565 1
spec 83 0 187
= 649 1
add0 5
law 1180
subst 1179 5 1 187 1181
mp 1177 1178 1182
intro 1183
intro 1184
gen 1185
gen 1186
mp 88 1176 1187
intro 1188
spec 77 1 187
spec 3 1 187
mp 3 1190 1191
intro 1192
gen 1193
mp 80 1189 1194
intro 1195
= 563 1
spec 72 0 187
mp 1197 1198 569
intro 1199
gen 1200
mp 75 1196 1201
intro 1202
+ 89 17
* 1204 5
= 1205 1
* 1 18
* 5 1204
= 1208 1
+ 874 52
+ 724 774
= 1211 1
+ 58 52
+ 112 774
= 1214 301
spec 54 1 187
spec 53 5 1216
refl 1213
law 1218
subst 1215 52 47 1217 1219
+ 1 774
= 1211 1221
spec 53 17 1216
refl 1210
law 1224
subst 1222 874 58 1223 1225
subst 1212 1213 65 1220 1226
* 5 90
+ 724 47
= 1228 1229
spec 62 1 187
spec 61 17 1231
spec 1230 5 1232
subst 1209 1210 65 1227 1233
* 1204 1
* 1 1204
= 1235 1236
spec 54 18 187
spec 1237 1 1238
subst 1206 1207 65 1234 1239
gen 1240
gen 1241
gen 1242
mp 69 1203 1243
intro 1244
+ 5 125
* 17 1246
* 17 125
+ 57 1248
= 1247 1249
imp 60 1250
all 1251
* 5 563
* 5 0
+ 47 1254
= 1253 1255
ind 60
* 17 565
= 1258 1
= 57 1
+ 47 0
+ 57 0
+ 57 1
= 1262 1263
= 1 372
mul0 5
law 1266
refl 1254
law 1268
subst 1265 1254 0 1267 1269
refl 1261
law 1271
subst 1264 0 1254 1270 1272
= 1 1262
add0 47
law 1275
subst 1274 1261 47 1276 1272
subst 1260 1261 1255 1273 1277
= 1258 58
refl 1253
law 1280
subst 1279 563 1 569 1281
subst 1259 47 1255 1278 1282
mp 1256 1257 1283
+ 17 6
* 89 1285
= 1286 1
* 17 9
s 18
* 89 1289
= 1290 1
+ 56 17
* 89 18
+ 1293 89
= 1294 1
+ 59 17
* 89 17
+ 1297 112
+ 1298 89
= 1299 1
+ 58 17
+ 57 1301
+ 112 89
+ 1297 1303
+ 1297 1
= 1304 1305
* 89 6
= 1 1307
mulS 17 1
law 1309
refl 1248
law 1311
subst 1308 1248 1301 1310 1312
refl 1302
law 1314
subst 1306 1301 1248 1313 1315
+ 1298 1
+ 1297 301
= 1317 1318
* 104 89
+ 1320 5
+ 1321 1
+ 1320 8
= 1322 1323
all 1324
spec 23 57 187
spec 1325 58 1326
spec 1319 17 1327
subst 1300 1302 1249 1316 1328
= 1294 524
refl 1292
law 1331
subst 1330 56 59 187 1332
subst 1295 1296 1249 1329 1333
mulS 17 8
law 1335
subst 1291 1292 1249 1334 1336
= 1286 375
addS 5 1
law 1339
refl 1247
law 1341
subst 1338 1246 9 1340 1342
subst 1287 1288 1249 1337 1343
intro 1344
gen 1345
mp 1252 1284 1346
gen 1347
gen 1348
mp 63 1245 1349
intro 1350
* 5 125
* 125 5
= 1352 1353
imp 53 1354
all 1355
* 1 0
= 1357 36
ind 53
= 1254 1
* 0 5
= 1 1361
spec 37 1 187
refl 36
law 1364
subst 1362 36 0 1363 1365
mul0 1
law 1367
subst 1360 0 36 1366 1368
mp 1358 1359 1369
* 17 6
= 1371 1
+ 47 5
+ 57 17
= 1374 1
+ 52 5
* 6 17
= 1 1377
spec 50 1 187
spec 49 5 1379
refl 1353
law 1381
subst 1378 1353 1376 1380 1382
= 1374 1145
refl 1373
law 1385
subst 1384 47 52 187 1386
subst 1375 1376 1353 1383 1387
mulS 5 1
law 1389
subst 1372 1373 1353 1388 1390
intro 1391
gen 1392
mp 1356 1370 1393
gen 1394
mp 55 1351 1395
intro 1396
* 6 125
+ 1352 125
= 1398 1399
imp 49 1400
all 1401
* 125 0
+ 1357 0
= 1403 1404
ind 49
* 6 0
= 1407 1
+ 1254 0
= 1 1409
add0 1357
law 1411
refl 1404
law 1413
subst 1410 1404 1357 1412 1414
= 1 1254
refl 1357
law 1417
subst 1416 1357 0 1368 1418
subst 348 1357 1404 1415 1419
mul0 125
law 1421
subst 1408 0 1404 1420 1422
mp 1405 1406 1423
* 133 6
= 1425 1
+ 46 6
* 133 5
+ 1428 133
= 1429 1
+ 48 6
+ 57 5
+ 1432 133
= 1433 1
+ 48 5
s 1435
+ 1432 17
s 1437
= 1438 1
+ 1373 1
s 1440
+ 1374 5
s 1442
= 1443 1
+ 1373 125
+ 1374 6
+ 1 6
= 1446 1447
= 1 1371
refl 1352
law 1450
subst 1449 1352 1373 1390 1451
refl 1445
law 1453
subst 1448 1373 1352 1452 1454
= 1 1446
addS 1373 1
law 1457
subst 1456 1445 1441 1458 1454
subst 1444 1445 1399 1455 1459
= 1438 125
+ 1432 1
+ 1263 5
= 1462 1463
+ 1297 5
+ 1465 1
+ 1305 5
= 1466 1467
all 1468
spec 29 47 187
spec 1469 1 1470
spec 1464 5 1471
refl 1436
law 1473
subst 1461 1435 1440 1472 1474
subst 1439 1441 1399 1460 1475
addS 48 5
law 1477
subst 1434 1436 1399 1476 1478
+ 1 133
= 1429 1480
refl 1427
law 1482
subst 1481 46 48 187 1483
subst 1430 1431 1399 1479 1484
mulS 6 1
law 1486
subst 1426 1427 1399 1485 1487
intro 1488
gen 1489
mp 1402 1424 1490
gen 1491
mp 51 1397 1492
intro 1493
* 39 125
= 1495 125
imp 44 1496
all 1497
* 39 0
= 1499 0
ind 44
mul0 39
law 1502
mp 1500 1501 1503
* 39 6
= 1505 1
+ 43 39
+ 220 39
= 1508 1
+ 43 0
s 1510
+ 220 0
s 1512
= 1513 1
s 43
s 220
= 1516 125
refl 1515
law 1518
subst 1517 43 1 187 1519
= 1513 125
add0 43
law 1522
refl 1511
law 1524
subst 1521 1510 43 1523 1525
subst 1514 1515 125 1520 1526
addS 43 0
law 1528
subst 1509 1511 125 1527 1529
mulS 39 1
law 1531
subst 1506 1507 125 1530 1532
intro 1533
gen 1534
mp 1498 1504 1535
mp 45 1494 1536
intro 1537
= 428 1
+ 1357 1
+ 1254 5
= 1541 1
= 1541 13
refl 1540
law 1544
subst 1543 1357 0 1368 1545
subst 1542 2 1 1191 1546
mulS 1 0
law 1548
subst 1539 1540 1 1547 1549
gen 1550
mp 42 1538 1551
intro 1552
* 0 125
= 1554 0
imp 37 1555
all 1556
* 0 0
= 1558 0
ind 37
mul0 0
law 1561
mp 1559 1560 1562
* 0 6
= 1564 1
+ 36 0
+ 1361 0
= 1567 1
add0 36
law 1569
subst 1568 36 0 187 1570
mulS 0 1
law 1572
subst 1565 1566 0 1571 1573
intro 1574
gen 1575
mp 1557 1563 1576
mp 38 1553 1577
intro 1578
+ 89 18
= 1580 1
+ 1204 5
= 1582 1
+ 1127 1
+ 17 89
+ 1585 1
+ 17 90
= 1586 1587
spec 1113 17 1114
spec 1588 1 1589
= 1582 13
= 90 524
spec 15 17 187
spec 1592 5 1593
refl 19
law 1595
subst 1591 18 1127 1594 1596
subst 1583 1584 31 1590 1597
= 1 1582
+ 1204 1
+ 89 25
= 1600 1601
= 1082 1066
all 1603
spec 23 17 187
spec 1604 5 1605
spec 1602 1 1606
subst 1599 19 20 1607 1596
subst 1581 19 31 1598 1608
gen 1609
gen 1610
gen 1611
mp 35 1579 1612
intro 1613
+ 17 13
+ 512 17
= 1 1616
spec 1604 1 1605
spec 1112 5 1618
refl 26
law 1620
subst 1617 26 1615 1619 1621
= 1580 90
refl 20
law 1624
subst 1623 8 13 1148 1625
subst 1581 1615 26 1622 1626
subst 1583 20 26 1627 1607
gen 1628
gen 1629
gen 1630
mp 30 1614 1631
intro 1632
+ 18 125
+ 17 1246
= 1634 1635
imp 21 1636
all 1637
+ 8 0
+ 5 563
= 1639 1640
ind 21
+ 18 0
= 1643 1
= 18 25
= 1 565
refl 563
law 1647
subst 1646 563 1 569 1648
refl 8
law 1650
subst 1645 1 563 1649 1651
add0 8
law 1653
subst 1644 8 1640 1652 1654
mp 1641 1642 1655
+ 1204 6
= 1657 1
s 19
s 1582
= 1660 1
s 20
s 1580
= 1663 1
+ 17 9
+ 89 1289
= 1666 90
= 1 1285
refl 1246
law 1669
subst 1668 1246 9 1340 1670
refl 1665
law 1672
subst 1667 9 1246 1671 1673
= 1 1666
addS 17 8
law 1676
subst 1675 1665 1662 1677 1673
subst 1664 1665 1635 1674 1678
= 1660 125
refl 1659
law 1681
subst 1680 19 20 187 1682
subst 1661 1662 1635 1679 1683
addS 18 1
law 1685
subst 1658 1659 1635 1684 1686
intro 1687
gen 1688
mp 1638 1656 1689
gen 1690
gen 1691
mp 24 1633 1692
intro 1693
+ 125 5
= 1246 1695
imp 14 1696
all 1697
= 563 2
ind 14
+ 0 5
= 1 1701
refl 2
law 1703
subst 1702 2 1 1191 1704
subst 1177 1 2 1705 569
mp 1699 1700 1706
= 1285 1
= 1289 1
s 13
+ 6 17
= 1 1711
spec 11 1 187
spec 10 5 1713
refl 1695
law 1715
subst 1712 1695 1710 1714 1716
= 1289 125
refl 9
law 1719
subst 1718 8 13 187 1720
subst 1709 1710 1695 1717 1721
subst 1708 9 1695 1722 1340
intro 1723
gen 1724
mp 1698 1707 1725
gen 1726
mp 16 1694 1727
intro 1728
+ 6 125
s 1246
= 1730 1731
imp 10 1732
all 1733
+ 125 0
= 1735 564
ind 10
+ 6 0
= 1738 1
subst 679 1 563 1649 702
add0 125
law 1741
subst 1739 125 564 1740 1742
mp 1736 1737 1743
+ 133 6
= 1745 1
s 7
+ 133 5
s 1748
= 1749 1
s 9
s 1289
= 1752 125
refl 1751
law 1754
subst 1753 9 1246 1671 1755
= 1749 125
refl 1747
law 1758
subst 1757 7 9 187 1759
subst 1750 1751 1731 1756 1760
addS 6 1
law 1762
subst 1746 1747 1731 1761 1763
intro 1764
gen 1765
mp 1734 1744 1766
gen 1767
mp 12 1729 1768
intro 1769
+ 0 125
= 1771 125
imp 3 1772
all 1773
+ 0 0
= 1775 0
ind 3
add0 0
law 1778
mp 1776 1777 1779
+ 0 6
= 1781 1
s 2
s 1701
= 1784 125
refl 1783
law 1786
subst 1785 2 1 187 1787
addS 0 1
law 1789
subst 1782 1783 125 1788 1790
intro 1791
gen 1792
mp 1774 1780 1793
mp 4 1770 1794"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 1
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 1 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((n0 = 0) → False) → (((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False) → ((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((n0 = 0) → False) → ((∃ n1 : Nat, (n0 = (n1 + n1))) → (∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0))))) :=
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
