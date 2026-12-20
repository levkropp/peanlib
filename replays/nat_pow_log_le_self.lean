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
v n4
+ 5 0
s 1
= 6 7
imp 8 3
all 9
imp 10 3
v n1
= 12 1
imp 11 13
v n2
= 15 1
imp 16 13
s 7
+ 18 0
= 19 5
imp 20 3
all 21
imp 22 3
+ 7 0
v n3
= 24 25
imp 26 3
all 27
imp 28 3
* 7 12
s 30
= 19 31
imp 32 3
all 33
imp 34 3
* 0 31
+ 36 7
= 15 37
imp 38 3
all 39
imp 40 3
imp 41 3
imp 35 42
imp 43 3
s 15
+ 45 0
v n7
= 46 47
imp 48 3
all 49
imp 50 3
s 12
+ 52 0
* 45 25
s 54
= 53 55
imp 56 3
all 57
imp 58 3
* 0 55
+ 60 12
= 5 61
imp 62 3
all 63
imp 64 3
imp 65 3
imp 59 66
imp 67 3
v n9
* 12 69
s 70
+ 71 0
s 45
* 73 25
s 74
= 72 75
imp 76 3
all 77
imp 78 3
* 0 75
+ 80 70
= 5 81
imp 82 3
all 83
imp 84 3
imp 85 3
imp 79 86
imp 87 3
imp 68 88
imp 51 89
all 90
all 91
s 25
+ 93 0
v n5
s 95
* 96 12
s 97
= 94 98
imp 99 3
all 100
imp 101 3
* 0 98
+ 103 25
= 15 104
imp 105 3
all 106
imp 107 3
imp 108 3
imp 102 109
imp 110 3
imp 111 3
imp 92 112
imp 113 3
imp 114 3
imp 44 115
imp 116 3
imp 117 3
all 118
imp 119 3
imp 120 3
all 121
imp 122 3
+ 12 0
= 124 5
imp 125 3
all 126
imp 127 3
s 5
+ 129 0
* 12 95
= 130 131
imp 132 3
all 133
imp 134 3
imp 135 3
imp 128 136
imp 137 3
imp 138 3
imp 123 139
imp 140 3
imp 141 3
all 142
imp 143 3
imp 29 144
imp 23 145
imp 146 3
imp 17 147
imp 148 3
imp 149 3
imp 14 150
imp 151 3
v n6
= 46 153
imp 154 3
all 155
imp 156 3
v n8
* 12 158
s 159
+ 160 0
= 161 75
imp 162 3
all 163
imp 164 3
+ 80 159
= 5 166
imp 167 3
all 168
imp 169 3
imp 170 3
imp 165 171
imp 172 3
imp 68 173
imp 157 174
all 175
all 176
* 129 12
s 178
= 94 179
imp 180 3
all 181
imp 182 3
* 0 179
+ 184 25
= 15 185
imp 186 3
all 187
imp 188 3
imp 189 3
imp 183 190
imp 191 3
imp 192 3
imp 177 193
imp 194 3
imp 195 3
imp 44 196
imp 197 3
imp 198 3
all 199
imp 200 3
imp 201 3
all 202
imp 203 3
= 124 25
imp 205 3
all 206
imp 207 3
imp 204 208
imp 152 209
all 210
all 211
imp 4 212
all 213
all 214"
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
s 51
+ 216 1
= 217 112
imp 218 89
all 219
imp 220 89
+ 51 1
= 222 17
imp 223 89
all 224
imp 225 89
= 113 51
imp 227 89
all 228
imp 229 89
imp 230 191
= 5 0
imp 232 191
* 51 5
s 234
= 217 235
imp 236 89
all 237
imp 238 89
* 1 235
+ 240 51
= 17 241
imp 242 89
all 243
imp 244 89
imp 245 89
imp 239 246
imp 247 89
v n6
= 169 249
imp 250 89
all 251
imp 252 89
* 168 112
s 254
= 7 255
imp 256 89
all 257
imp 258 89
* 1 255
+ 260 5
= 127 261
imp 262 89
all 263
imp 264 89
imp 265 89
imp 259 266
imp 267 89
v n8
* 5 269
s 270
+ 271 1
s 168
* 273 112
s 274
= 272 275
imp 276 89
all 277
imp 278 89
* 1 275
+ 280 270
= 127 281
imp 282 89
all 283
imp 284 89
imp 285 89
imp 279 286
imp 287 89
imp 268 288
imp 253 289
all 290
all 291
s 112
+ 293 1
s 127
* 295 5
s 296
= 294 297
imp 298 89
all 299
imp 300 89
* 1 297
+ 302 112
= 17 303
imp 304 89
all 305
imp 306 89
imp 307 89
imp 301 308
imp 309 89
imp 310 89
imp 292 311
imp 312 89
imp 313 89
imp 248 314
imp 315 89
imp 316 89
all 317
imp 318 89
imp 319 89
all 320
imp 321 89
= 8 112
imp 323 89
all 324
imp 325 89
* 5 127
= 294 327
imp 328 89
all 329
imp 330 89
imp 331 89
imp 326 332
imp 333 89
imp 334 89
imp 322 335
imp 336 89
imp 337 89
all 338
imp 339 89
imp 226 340
imp 221 341
imp 342 89
imp 233 343
imp 344 89
imp 345 89
imp 231 346
imp 347 89
imp 348 340
imp 226 349
imp 221 350
all 351
all 352
all 353
= 222 5
imp 355 89
all 356
imp 357 89
= 25 69
imp 359 89
all 360
imp 361 89
imp 358 362
all 363
all 364
= 70 5
imp 366 89
all 367
imp 368 89
imp 192 108
imp 369 370
all 371
all 372
= 169 0
imp 374 89
all 375
imp 376 89
v n5
* 5 378
s 379
+ 380 1
= 381 275
imp 382 89
all 383
imp 384 89
+ 280 379
= 127 386
imp 387 89
all 388
imp 389 89
imp 390 89
imp 385 391
imp 392 89
imp 268 393
imp 377 394
all 395
all 396
imp 248 89
imp 397 398
imp 399 89
imp 400 89
imp 248 401
imp 402 89
imp 403 89
all 404
imp 405 89
imp 406 89
all 407
imp 408 89
all 409
= 222 6
imp 411 89
all 412
imp 413 89
all 414
= 222 69
imp 416 89
all 417
imp 418 89
imp 358 419
imp 226 420
all 421
all 422
* 112 1
= 424 17
imp 425 89
all 426
imp 427 89
= 424 69
imp 429 89
all 430
imp 431 89
imp 428 432
all 433
all 434
all 435
imp 173 108
all 437
all 438
= 59 17
imp 440 89
all 441
imp 442 89
imp 326 443
imp 358 444
all 445
imp 121 89
imp 446 447
imp 448 89
imp 449 89
imp 358 450
imp 451 89
imp 452 89
all 453
imp 454 89
all 455
all 456
= 7 293
imp 458 89
all 459
imp 460 89
* 293 1
+ 462 5
= 463 17
imp 464 89
all 465
imp 466 89
imp 467 89
imp 461 468
imp 469 89
imp 470 89
all 471
imp 472 89
all 473
all 474
* 255 1
+ 476 5
= 477 127
imp 478 89
all 479
imp 480 89
imp 481 89
imp 259 482
imp 483 89
imp 484 268
all 485
all 486
all 487
all 488
imp 268 89
all 490
imp 491 89
all 492
all 493
all 494
imp 358 197
all 496
* 5 5
* 5 498
s 499
= 58 500
imp 501 89
all 502
imp 503 89
imp 358 504
all 505
* 112 17
* 507 59
* 148 70
= 508 509
all 510
all 511
all 512
all 513
= 222 127
imp 515 89
all 516
imp 517 89
= 8 127
imp 519 89
all 520
imp 521 89
= 59 378
imp 523 89
all 524
imp 525 89
imp 522 526
imp 358 527
all 528
= 25 112
imp 530 89
all 531
imp 532 89
= 7 17
imp 534 89
all 535
imp 536 89
* 168 378
s 538
* 539 5
* 293 378
s 541
* 542 1
s 543
= 540 544
imp 545 89
all 546
imp 547 89
imp 548 89
all 549
imp 550 89
imp 537 551
imp 533 552
imp 529 553
imp 518 554
all 555
all 556
all 557
all 558
s 70
* 5 560
+ 561 1
* 17 562
s 563
s 69
* 565 560
= 564 566
all 567
all 568
all 569
= 59 112
imp 571 89
all 572
imp 573 89
imp 204 574
imp 358 575
all 576
= 7 112
imp 578 89
all 579
imp 580 89
* 6 127
s 582
* 583 1
* 293 127
s 585
* 586 17
s 587
= 584 588
imp 589 89
all 590
imp 591 89
imp 581 592
all 593
imp 594 89
all 595
imp 596 89
imp 577 597
imp 226 598
all 599
all 600
s 462
+ 507 5
* 602 603
+ 17 604
* 1 603
+ 606 17
* 607 293
+ 608 5
= 605 609
all 610
all 611
all 612
all 613
= 169 586
imp 615 89
all 616
imp 617 89
* 1 586
+ 619 17
= 378 620
imp 621 89
all 622
imp 623 89
imp 624 89
imp 618 625
imp 626 89
* 586 1
= 628 5
imp 629 89
all 630
imp 631 89
+ 378 5
= 633 620
imp 634 89
all 635
imp 636 89
imp 637 89
imp 618 638
imp 639 89
imp 632 640
imp 627 641
all 642
all 643
all 644
all 645
all 646
= 222 112
imp 648 89
all 649
imp 650 89
= 59 127
imp 652 89
all 653
imp 654 89
imp 326 655
imp 358 656
all 657
= 5 620
imp 659 89
all 660
imp 661 89
imp 662 89
imp 618 663
imp 664 89
= 169 378
imp 666 89
all 667
imp 668 89
* 168 249
s 670
= 7 671
imp 672 89
all 673
imp 674 89
v n7
* 1 671
+ 677 5
= 676 678
imp 679 89
all 680
imp 681 89
imp 682 89
imp 675 683
imp 684 89
= 112 678
imp 686 89
all 687
imp 688 89
imp 689 89
imp 675 690
imp 691 89
imp 685 692
imp 669 693
all 694
all 695
imp 696 89
imp 665 697
imp 698 89
imp 699 89
all 700
imp 701 89
imp 326 702
imp 658 703
imp 651 704
all 705
all 706
all 707
all 708
imp 268 522
all 710
all 711
all 712
all 713
imp 200 537
all 715
all 716
+ 295 1
s 378
= 718 719
imp 720 89
all 721
imp 722 89
+ 296 112
= 724 378
* 295 1
+ 726 17
= 727 378
imp 728 204
imp 725 729
imp 723 730
all 731
all 732
all 733
all 734
all 735
all 736
= 169 293
imp 738 89
all 739
imp 740 89
+ 462 17
= 742 127
imp 743 89
all 744
imp 745 89
imp 746 89
imp 741 747
imp 748 89
= 463 127
imp 750 89
all 751
imp 752 89
imp 753 89
imp 461 754
imp 755 89
imp 756 104
imp 749 757
all 758
all 759
all 760
all 761
imp 268 484
all 763
all 764
all 765
all 766
= 7 586
imp 768 89
all 769
imp 770 89
+ 619 5
= 378 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 771 777
imp 778 89
imp 779 104
imp 627 780
all 781
all 782
all 783
all 784
all 785
= 128 5
imp 787 89
all 788
imp 789 89
* 168 127
s 791
= 7 792
imp 793 89
all 794
imp 795 89
* 1 792
+ 797 5
= 112 798
imp 799 89
all 800
imp 801 89
imp 802 89
imp 796 803
imp 804 89
imp 685 805
imp 669 806
all 807
all 808
imp 809 89
all 810
imp 811 89
imp 790 812
imp 446 813
imp 358 814
all 815
all 816
all 817
all 818
* 168 676
s 820
= 7 821
imp 822 89
all 823
imp 824 89
* 1 821
+ 826 5
= 269 827
imp 828 89
all 829
imp 830 89
imp 831 89
imp 825 832
imp 833 89
imp 834 268
imp 253 835
all 836
all 837
imp 838 89
imp 310 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 844 89
all 845
imp 846 89
all 847
all 848
all 849
all 850
* 168 269
s 852
= 7 853
imp 854 89
all 855
imp 856 89
v n9
* 1 853
+ 859 5
= 858 860
imp 861 89
all 862
imp 863 89
imp 864 89
imp 857 865
imp 866 89
imp 867 685
imp 669 868
all 869
all 870
= 169 112
imp 872 89
all 873
imp 874 89
= 378 798
imp 876 89
all 877
imp 878 89
imp 879 89
imp 796 880
imp 881 89
imp 882 685
imp 875 883
imp 871 884
all 885
all 886
all 887
all 888
all 889
all 890
all 891
* 5 676
s 893
+ 894 1
= 895 275
imp 896 89
all 897
imp 898 89
+ 280 893
= 127 900
imp 901 89
all 902
imp 903 89
imp 904 89
imp 899 905
imp 906 89
imp 268 907
imp 253 908
all 909
all 910
imp 911 311
imp 912 89
imp 913 89
imp 248 914
imp 915 89
imp 916 89
all 917
imp 918 89
imp 919 89
all 920
imp 921 89
s 249
= 169 923
imp 924 89
all 925
imp 926 89
imp 927 908
all 928
all 929
* 112 378
s 931
+ 932 1
s 295
* 934 5
s 935
= 933 936
imp 937 89
all 938
imp 939 89
* 1 936
+ 941 931
= 17 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 940 947
imp 948 89
imp 949 89
imp 930 950
imp 951 89
imp 952 89
imp 248 953
imp 954 89
imp 955 89
all 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 922 961
all 962
all 963
all 964
imp 922 89
all 966
imp 967 89
all 968
all 969
* 5 249
s 971
+ 972 1
= 973 275
imp 974 89
all 975
imp 976 89
+ 280 971
= 127 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 984 89
imp 268 985
imp 377 986
all 987
all 988
= 294 235
imp 990 89
all 991
imp 992 89
+ 240 112
= 17 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 993 999
imp 1000 89
imp 1001 89
imp 989 1002
imp 1003 89
imp 1004 89
imp 248 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
= 1 51
imp 1013 1014
all 1015
all 1016
= 294 936
imp 1018 89
all 1019
imp 1020 89
+ 941 112
= 17 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
imp 1021 1027
imp 1028 89
imp 1029 89
imp 930 1030
imp 1031 89
imp 1032 89
imp 248 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
= 169 676
imp 1042 89
all 1043
imp 1044 89
imp 1045 289
all 1046
all 1047
* 719 5
s 1049
= 294 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 112
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1048 1064
imp 1065 89
imp 1066 89
imp 248 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
* 1 112
= 5 1076
imp 1077 89
imp 1075 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 1041 1083
all 1084
all 1085
all 1086
= 718 1050
imp 1088 89
all 1089
imp 1090 89
+ 1055 127
= 17 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 1099 89
imp 1048 1100
imp 1101 89
imp 1102 89
imp 248 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1075 104
imp 1111 1112
all 1113
all 1114
all 1115
all 1116
* 5 858
s 1118
+ 1119 1
= 1120 275
imp 1121 89
all 1122
imp 1123 89
+ 280 1118
= 127 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1124 1130
imp 1131 89
imp 268 1132
imp 253 1133
all 1134
all 1135
imp 1136 311
imp 1137 89
imp 1138 89
imp 248 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
+ 269 249
= 169 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 1133
all 1153
all 1154
* 378 112
s 1156
+ 1157 1
+ 249 127
s 1159
* 1160 5
s 1161
= 1158 1162
imp 1163 89
all 1164
imp 1165 89
* 1 1162
+ 1167 1156
= 17 1168
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
imp 1166 1173
imp 1174 89
imp 1175 89
imp 1155 1176
imp 1177 89
imp 1178 89
imp 248 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1147 1187
all 1188
all 1189
imp 922 1190
all 1191
all 1192
all 1193
= 169 269
imp 1195 89
all 1196
imp 1197 89
imp 1198 1133
all 1199
all 1200
* 923 5
s 1202
= 718 1203
imp 1204 89
all 1205
imp 1206 89
* 1 1203
+ 1208 127
= 17 1209
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
imp 1207 1214
imp 1215 89
imp 1216 89
imp 1201 1217
imp 1218 89
imp 1219 89
imp 248 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1045 1133
all 1229
all 1230
imp 1231 1064
imp 1232 89
imp 1233 89
imp 248 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 369
imp 1228 1243
imp 132 1244
all 1245
all 1246
all 1247
all 1248
all 1249
imp 922 358
all 1251
all 1252
imp 358 1253
all 1254
= 222 378
imp 1256 89
all 1257
imp 1258 89
imp 1242 108
imp 1228 1260
imp 132 1261
imp 1259 1262
all 1263
all 1264
all 1265
all 1266
all 1267
= 217 378
imp 1269 89
all 1270
imp 1271 89
+ 378 1
= 1273 51
imp 1274 89
all 1275
imp 1276 89
= 17 0
imp 1277 1278
= 112 0
imp 1280 1278
v n10
* 5 1282
s 1283
+ 1284 1
= 1285 275
imp 1286 89
all 1287
imp 1288 89
+ 280 1283
= 127 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 1289 1295
imp 1296 89
imp 268 1297
imp 1198 1298
all 1299
all 1300
= 294 1203
imp 1302 89
all 1303
imp 1304 89
+ 1208 112
= 17 1306
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
imp 1305 1311
imp 1312 89
imp 1313 89
imp 1301 1314
imp 1315 89
imp 1316 89
imp 248 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
= 8 378
imp 1326 89
all 1327
imp 1328 89
+ 719 1
= 1330 971
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
imp 1329 1335
imp 1336 89
imp 1337 89
imp 1325 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 518 1343
imp 1272 1344
imp 1345 89
imp 1281 1346
imp 1347 89
imp 1348 89
imp 1279 1349
imp 1350 89
imp 1147 522
imp 533 1352
imp 1351 1353
imp 518 1354
imp 1272 1355
all 1356
all 1357
all 1358
all 1359
all 1360
= 8 0
imp 1362 89
all 1363
imp 1364 89
imp 1365 191
all 1366
imp 348 191
imp 230 1368
all 1369
all 1370
all 1371
all 1355
all 1373
all 1374
all 1375
all 1376
= 25 17
imp 1378 89
all 1379
imp 1380 89
= 128 51
imp 1382 89
all 1383
imp 1384 89
imp 1385 232
imp 1278 232
= 217 127
imp 1388 89
all 1389
imp 1390 89
= 718 379
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
imp 522 1396
imp 1397 89
imp 1398 89
imp 1242 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
imp 651 1404
imp 1391 1405
imp 1406 89
imp 1387 1407
imp 1408 89
imp 1409 89
imp 1386 1410
imp 1411 89
= 113 112
imp 1413 89
all 1414
imp 1415 89
imp 1242 522
imp 1416 1417
imp 1351 1418
imp 518 1419
+ 249 1
= 1421 51
imp 1422 89
all 1423
imp 1424 89
imp 1425 1280
= 127 0
imp 1427 1280
= 217 249
imp 1429 89
all 1430
imp 1431 89
= 169 858
imp 1433 89
all 1434
imp 1435 89
v n11
* 5 1437
s 1438
+ 1439 1
= 1440 275
imp 1441 89
all 1442
imp 1443 89
+ 280 1438
= 127 1445
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
imp 1444 1450
imp 1451 89
imp 268 1452
imp 1436 1453
all 1454
all 1455
s 676
* 1457 5
s 1458
= 294 1459
imp 1460 89
all 1461
imp 1462 89
* 1 1459
+ 1464 112
= 17 1465
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
imp 1463 1470
imp 1471 89
imp 1472 89
imp 1456 1473
imp 1474 89
imp 1475 89
imp 248 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
= 8 249
imp 1485 89
all 1486
imp 1487 89
+ 923 1
= 1489 893
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
imp 1488 1494
imp 1495 89
imp 1496 89
imp 1484 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1259 1502
imp 1432 1503
imp 1504 89
imp 1428 1505
imp 1506 89
imp 1507 89
imp 1426 1508
imp 1509 89
= 25 127
imp 1511 89
all 1512
imp 1513 89
imp 253 1298
all 1515
all 1516
imp 1517 311
imp 1518 89
imp 1519 89
imp 248 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 1329
imp 1514 1529
imp 1510 1530
imp 1259 1531
all 1532
= 222 249
imp 1534 89
all 1535
imp 1536 89
+ 676 1
= 1538 51
imp 1539 89
all 1540
imp 1541 89
imp 1542 1278
= 378 0
imp 1544 1278
= 217 676
imp 1546 89
all 1547
imp 1548 89
v n12
* 5 1550
s 1551
+ 1552 1
= 1553 275
imp 1554 89
all 1555
imp 1556 89
+ 280 1551
= 127 1558
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
imp 1557 1563
imp 1564 89
imp 268 1565
imp 1198 1566
all 1567
all 1568
imp 1569 1314
imp 1570 89
imp 1571 89
imp 248 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
= 8 676
imp 1581 89
all 1582
imp 1583 89
+ 1457 1
= 1585 270
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
imp 1584 1590
imp 1591 89
imp 1592 89
imp 1580 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1537 1598
imp 1549 1599
imp 1600 89
imp 1545 1601
imp 1602 89
imp 1603 89
imp 1543 1604
imp 1605 89
imp 253 1453
all 1607
all 1608
imp 1609 311
imp 1610 89
imp 1611 89
imp 248 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
imp 1620 1488
imp 533 1621
imp 1606 1622
imp 1537 1623
all 1624
all 1625
+ 269 1
= 1627 51
imp 1628 89
all 1629
imp 1630 89
imp 1631 1278
= 217 269
imp 1633 89
all 1634
imp 1635 89
v n13
* 5 1637
s 1638
+ 1639 1
= 1640 275
imp 1641 89
all 1642
imp 1643 89
+ 280 1638
= 127 1645
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 1644 1650
imp 1651 89
imp 268 1652
imp 1198 1653
all 1654
all 1655
imp 1656 1314
imp 1657 89
imp 1658 89
imp 248 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
= 1330 1118
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1329 1672
imp 1673 89
imp 1674 89
imp 1667 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 518 1680
imp 1636 1681
imp 1682 89
imp 1281 1683
imp 1684 89
imp 1685 89
imp 1632 1686
imp 1687 89
imp 253 1566
all 1689
all 1690
imp 1691 311
imp 1692 89
imp 1693 89
imp 248 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 1702 522
imp 533 1703
imp 1688 1704
imp 518 1705
all 1706
all 1707
all 1708
hyp
spec 1376 112 1710
spec 1709 17 1711
spec 1626 5 1712
spec 1533 5 1713
spec 1420 1 1714
= 0 17
imp 1716 89
= 2 112
imp 1718 89
all 1719
imp 1720 89
= 0 1
imp 1722 89
imp 1723 358
imp 97 1724
spec 210 0 1710
spec 1725 17 1726
spec 97 17 1710
mp 1721 1727 1728
refl 0
law 1730
subst 191 0 17 1710 1731
mp 1278 1710 1732
intro 1733
mp 1717 1729 1734
mp 651 1715 1735
mp 1412 1736 1710
spec 92 5 1710
mp 1381 1737 1738
mp 322 1739 1710
intro 1740
intro 1741
gen 1742
gen 1743
intro 1744
gen 1745
gen 1746
intro 1747
imp 1277 89
= 113 127
imp 1750 89
all 1751
imp 1752 89
imp 1045 1298
all 1754
all 1755
imp 1756 1064
imp 1757 89
imp 1758 89
imp 248 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1767 1329
imp 1753 1768
imp 1510 1769
imp 1259 1770
imp 1432 1771
imp 1542 1427
imp 1544 1427
= 169 1282
imp 1775 89
all 1776
imp 1777 89
imp 1778 1566
all 1779
all 1780
s 269
* 1782 5
s 1783
= 294 1784
imp 1785 89
all 1786
imp 1787 89
* 1 1784
+ 1789 112
= 17 1790
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
imp 1788 1795
imp 1796 89
imp 1797 89
imp 1781 1798
imp 1799 89
imp 1800 89
imp 248 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 1593
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1537 1814
imp 1549 1815
imp 1816 89
imp 1774 1817
imp 1818 89
imp 1819 89
imp 1773 1820
imp 1821 89
= 25 378
imp 1823 89
all 1824
imp 1825 89
imp 1826 1621
imp 1822 1827
imp 1537 1828
imp 1549 1829
all 1830
= 222 676
imp 1832 89
all 1833
imp 1834 89
= 249 0
imp 1836 1278
= 8 269
imp 1838 89
all 1839
imp 1840 89
+ 1782 1
= 1842 1118
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 1841 1847
imp 1848 89
imp 1849 89
imp 1667 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1835 1855
imp 1636 1856
imp 1857 89
imp 1837 1858
imp 1859 89
imp 1860 89
imp 1632 1861
imp 1862 89
imp 1702 1584
imp 533 1864
imp 1863 1865
imp 1835 1866
imp 1636 1867
all 1868
all 1869
= 217 858
imp 1871 89
all 1872
imp 1873 89
+ 858 1
= 1875 51
imp 1876 89
all 1877
imp 1878 89
imp 1879 1278
v n14
* 5 1881
s 1882
+ 1883 1
= 1884 275
imp 1885 89
all 1886
imp 1887 89
+ 280 1882
= 127 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
imp 1888 1894
imp 1895 89
imp 268 1896
imp 1198 1897
all 1898
all 1899
imp 1900 1314
imp 1901 89
imp 1902 89
imp 248 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
= 1330 1283
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
imp 1329 1916
imp 1917 89
imp 1918 89
imp 1911 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 518 1924
imp 1874 1925
imp 1926 89
imp 1281 1927
imp 1928 89
imp 1929 89
imp 1880 1930
imp 1931 89
imp 253 1653
all 1933
all 1934
imp 1935 311
imp 1936 89
imp 1937 89
imp 248 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 1946 522
imp 533 1947
imp 1932 1948
imp 518 1949
imp 1874 1950
all 1951
all 1952
all 1953
spec 1360 127 1710
spec 1954 112 1955
spec 1870 17 1956
spec 1831 5 1957
spec 1772 1 1958
= 1421 5
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
= 7 249
imp 1965 89
all 1966
imp 1967 89
imp 1964 1968
spec 716 127 1710
spec 1969 51 1970
mp 1749 1971 1710
mp 1272 1959 1972
mp 518 1973 1710
mp 1351 1974 1710
mp 533 1975 1710
mp 1147 1976 1710
mp 522 1710 1977
intro 1978
= 1 5
imp 377 1133
all 1981
all 1982
imp 1983 1002
imp 1984 89
imp 1985 89
imp 248 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 377 1298
all 1995
all 1996
imp 1997 1002
imp 1998 89
imp 1999 89
imp 248 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 2008 1014
spec 1016 127 1710
spec 2009 1 2010
imp 669 1298
all 2012
all 2013
* 293 5
s 2015
= 718 2016
imp 2017 89
all 2018
imp 2019 89
* 1 2016
+ 2021 127
= 17 2022
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 2020 2027
imp 2028 89
imp 2029 89
imp 2014 2030
imp 2031 89
imp 2032 89
imp 248 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
= 25 0
imp 2042 89
all 2043
imp 2044 89
spec 1366 5 1710
imp 1425 191
imp 1427 191
imp 1620 1497
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 1259 2053
imp 1432 2054
imp 2055 89
imp 2048 2056
imp 2057 89
imp 2058 89
imp 2047 2059
imp 2060 89
imp 2061 191
imp 1425 2062
imp 1542 191
= 294 270
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
imp 326 2069
imp 2070 89
imp 2071 89
imp 1702 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 226 2077
imp 1549 2078
imp 2079 89
imp 233 2080
imp 2081 89
imp 2082 89
imp 2064 2083
imp 2084 89
imp 2085 191
imp 1542 2086
all 2087
spec 1371 127 1710
spec 2088 112 2089
spec 2063 17 2090
mp 1277 2091 1710
mp 1351 2092 1710
subst 121 17 0 2093 1710
mp 2045 2046 2094
subst 2041 5 0 2095 1710
mp 1994 2011 2096
refl 1
law 2098
subst 1980 1 51 2097 2099
subst 1329 51 1 2100 1710
mp 522 1710 2101
intro 2102
mp 1749 1979 2103
intro 2104
dne 2105
intro 2106
intro 2107
intro 2108
intro 2109
gen 2110
gen 2111
gen 2112
gen 2113
gen 2114
mp 1377 1748 2115
intro 2116
mp 231 1710 1710
intro 2118
intro 2119
mp 347 1710 2120
intro 2121
dne 2122
mp 230 2123 1710
intro 2124
intro 2125
gen 2126
gen 2127
gen 2128
mp 1372 2117 2129
intro 2130
spec 214 1 1710
spec 213 0 2132
mp 1365 2133 1710
spec 97 1 1710
mp 97 2134 2135
intro 2136
gen 2137
mp 1367 2131 2138
intro 2139
imp 2061 2053
imp 1259 2141
imp 1432 2142
imp 2085 2077
imp 226 2144
imp 1549 2145
all 2146
spec 353 127 1710
spec 2147 112 2148
spec 2143 17 2149
mp 1272 2150 1710
mp 518 2151 1710
mp 1351 2152 1710
= 128 17
imp 2154 89
all 2155
imp 2156 89
imp 108 790
imp 2157 2158
all 2159
spec 125 5 1710
spec 2160 1 2161
spec 123 127 2162
imp 1756 1100
imp 2164 89
imp 2165 89
imp 248 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
= 128 378
imp 2175 89
all 2176
imp 2177 89
imp 1198 1453
all 2179
all 2180
= 1330 1203
imp 2182 89
all 2183
imp 2184 89
+ 1208 378
= 17 2186
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
imp 2185 2191
imp 2192 89
imp 2193 89
imp 2181 2194
imp 2195 89
imp 2196 89
imp 248 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 1484 121
imp 2205 2206
imp 2178 2207
imp 1835 2208
= 222 269
imp 2210 89
all 2211
imp 2212 89
= 1273 249
imp 2214 89
all 2215
imp 2216 89
imp 1436 1566
all 2218
all 2219
= 718 1459
imp 2221 89
all 2222
imp 2223 89
+ 1464 127
= 17 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2224 2230
imp 2231 89
imp 2232 89
imp 2220 2233
imp 2234 89
imp 2235 89
imp 248 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 1809 108
imp 2244 2245
imp 2217 2246
imp 2213 2247
all 2248
= 222 858
imp 2250 89
all 2251
imp 2252 89
= 1421 112
imp 2254 89
all 2255
imp 2256 89
imp 1778 1653
all 2258
all 2259
= 718 1784
imp 2261 89
all 2262
imp 2263 89
+ 1789 127
= 17 2265
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
imp 2264 2270
imp 2271 89
imp 2272 89
imp 2260 2273
imp 2274 89
imp 2275 89
imp 248 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 1045 1653
all 2285
all 2286
imp 2287 1064
imp 2288 89
imp 2289 89
imp 248 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2298 108
imp 2284 2299
imp 2257 2300
imp 2253 2301
all 2302
all 2303
= 222 1282
imp 2305 89
all 2306
imp 2307 89
imp 1900 1217
imp 2309 89
imp 2310 89
imp 248 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 1045 1897
all 2320
all 2321
imp 2322 1064
imp 2323 89
imp 2324 89
imp 248 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2333 108
imp 2319 2334
imp 132 2335
imp 2308 2336
all 2337
all 2338
all 2339
spec 1267 378 1710
spec 2340 17 2341
spec 2304 112 2342
spec 2249 5 2343
spec 2209 1 2344
= 222 216
imp 2346 89
all 2347
imp 2348 89
= 217 5
imp 2350 89
all 2351
imp 2352 89
imp 2353 358
imp 2349 2354
imp 108 358
imp 226 2356
all 2357
spec 125 51 1710
spec 2358 216 2359
spec 2355 378 2360
spec 102 51 1710
mp 2349 2361 2362
mp 1432 2363 1710
mp 1537 2345 2364
mp 1753 2365 1710
mp 2174 2366 1710
mp 1325 2367 1710
mp 108 2163 2368
mp 1329 2369 1710
intro 2370
mp 1334 1710 1710
intro 2372
intro 2373
mp 1336 1710 2374
intro 2375
dne 2376
mp 1334 2371 2377
intro 2378
mp 1329 1710 1710
intro 2380
intro 2381
mp 1336 1710 2382
intro 2383
dne 2384
mp 1329 2379 2385
intro 2386
mp 1337 1710 1710
intro 2388
intro 2389
mp 1339 1710 2390
intro 2391
dne 2392
mp 1337 2387 2393
intro 2394
mp 1325 1710 1710
intro 2396
intro 2397
mp 1339 1710 2398
intro 2399
dne 2400
mp 1325 2395 2401
intro 2402
mp 1340 2403 1710
mp 1826 1710 2404
intro 2405
gen 2406
mp 1342 2153 2407
intro 2408
dne 2409
intro 2410
intro 2411
intro 2412
intro 2413
intro 2414
gen 2415
gen 2416
gen 2417
gen 2418
gen 2419
mp 1361 2140 2420
intro 2421
= 424 5
imp 2423 89
all 2424
imp 2425 89
imp 192 121
imp 2426 2427
spec 372 5 1710
spec 2428 1 2429
= 1273 127
imp 2431 89
all 2432
imp 2433 89
imp 1436 1298
all 2435
all 2436
= 1330 1459
imp 2438 89
all 2439
imp 2440 89
+ 1464 378
= 17 2442
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 2441 2447
imp 2448 89
imp 2449 89
imp 2437 2450
imp 2451 89
imp 2452 89
imp 248 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 1325 2426
imp 2461 2462
imp 2434 2463
= 1421 378
imp 2465 89
all 2466
imp 2467 89
imp 1778 1453
all 2469
all 2470
imp 2471 2273
imp 2472 89
imp 2473 89
imp 248 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 1484 369
imp 2482 2483
imp 2468 2484
all 2485
= 1538 112
imp 2487 89
all 2488
imp 2489 89
= 169 1437
imp 2491 89
all 2492
imp 2493 89
imp 2494 1566
all 2495
all 2496
s 858
* 2498 5
s 2499
= 718 2500
imp 2501 89
all 2502
imp 2503 89
* 1 2500
+ 2505 127
= 17 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
imp 2504 2511
imp 2512 89
imp 2513 89
imp 2497 2514
imp 2515 89
imp 2516 89
imp 248 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 1045 1566
all 2526
all 2527
imp 2528 1064
imp 2529 89
imp 2530 89
imp 248 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 369
imp 2525 2540
imp 2490 2541
all 2542
all 2543
imp 1656 1217
imp 2545 89
imp 2546 89
imp 248 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2298 369
imp 2555 2556
imp 132 2557
all 2558
all 2559
all 2560
spec 1249 127 1710
spec 2561 112 2562
spec 2544 17 2563
spec 2486 5 2564
spec 2464 1 2565
mp 132 2566 1710
mp 1228 2567 1710
mp 1242 2568 1710
mp 369 2430 2569
imp 358 1723
spec 189 0 1710
spec 2571 1 2572
imp 1325 358
imp 1620 358
all 2575
spec 1254 127 1710
mp 1259 2577 1710
spec 2576 17 2578
spec 2574 1 2579
mp 1242 2580 1710
mp 358 2573 2581
subst 1980 1 0 1710 2099
mp 1722 2582 2583
intro 2584
mp 192 2570 2585
intro 2586
intro 2587
intro 2588
intro 2589
gen 2590
gen 2591
gen 2592
gen 2593
gen 2594
mp 1268 2422 2595
intro 2596
imp 1041 358
all 2598
imp 1252 2599
all 2600
imp 1013 358
all 2602
ind 1252
imp 377 908
all 2605
all 2606
imp 2607 1002
imp 2608 89
imp 2609 89
imp 248 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2618 1014
spec 1016 5 1710
spec 2619 1 2620
mp 1013 2621 1710
subst 1980 1 51 2622 2099
spec 92 51 1710
subst 358 51 1 2623 2624
intro 2625
gen 2626
mp 2603 2604 2627
= 169 1457
imp 2629 89
all 2630
imp 2631 89
imp 2632 289
all 2633
all 2634
s 719
* 2636 5
s 2637
= 294 2638
imp 2639 89
all 2640
imp 2641 89
* 1 2638
+ 2643 112
= 17 2644
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
imp 2642 2649
imp 2650 89
imp 2651 89
imp 2635 2652
imp 2653 89
imp 2654 89
imp 248 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 1201 1314
imp 2664 89
imp 2665 89
imp 248 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
* 1 127
= 5 2675
imp 2676 89
imp 2674 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2663 2682
imp 927 1133
all 2684
all 2685
imp 2686 1030
imp 2687 89
imp 2688 89
imp 248 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
* 1 378
= 5 2698
imp 2699 89
imp 1767 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2697 2705
all 2706
spec 1086 17 1710
spec 2707 5 2708
spec 2683 1 2709
mp 1041 2710 1710
= 1 17
mp 1077 1710 1710
intro 2713
intro 2714
mp 1079 1710 2715
intro 2716
dne 2717
refl 5
law 2719
subst 2712 5 1076 2718 2720
spec 422 1 1710
spec 421 112 2722
imp 2674 358
spec 2724 1 1710
mp 1075 1710 1710
intro 2726
intro 2727
mp 1079 1710 2728
intro 2729
dne 2730
mp 1075 2725 2731
mp 358 2723 2732
mp 518 2733 1710
subst 358 1076 5 2721 2734
mp 226 1710 2735
intro 2736
gen 2737
mp 1082 2711 2738
intro 2739
dne 2740
intro 2741
gen 2742
intro 2743
gen 2744
mp 2601 2628 2745
intro 2746
gen 2747
mp 1255 2597 2748
intro 2749
imp 1620 89
all 2751
imp 1702 89
all 2753
imp 2754 89
spec 969 378 1710
spec 2755 1 2756
* 127 1
= 2758 112
imp 2759 89
all 2760
imp 2761 89
* 378 1
= 2763 5
imp 2764 89
all 2765
imp 2766 89
imp 1456 2450
imp 2768 89
imp 2769 89
imp 248 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
* 249 112
s 2779
+ 2780 1
= 2781 1459
imp 2782 89
all 2783
imp 2784 89
+ 1464 2779
= 17 2786
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
imp 2785 2791
imp 2792 89
imp 2793 89
imp 1456 2794
imp 2795 89
imp 2796 89
imp 248 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
* 676 127
s 2806
+ 2807 1
= 2808 1784
imp 2809 89
all 2810
imp 2811 89
+ 1789 2806
= 17 2813
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
imp 2812 2818
imp 2819 89
imp 2820 89
imp 1781 2821
imp 2822 89
imp 2823 89
imp 248 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
* 127 5
= 2833 1
imp 1809 2834
imp 2832 2835
imp 2494 1653
all 2837
all 2838
imp 2839 2514
imp 2840 89
imp 2841 89
imp 248 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
= 294 2500
imp 2851 89
all 2852
imp 2853 89
+ 2505 112
= 17 2855
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
imp 2854 2860
imp 2861 89
imp 2862 89
imp 2839 2863
imp 2864 89
imp 2865 89
imp 248 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2874 104
imp 2850 2875
all 2876
imp 2322 1100
imp 2878 89
imp 2879 89
imp 248 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
imp 2333 104
imp 2888 2889
all 2890
all 2891
spec 1116 249 1710
spec 2892 127 2893
spec 2877 424 2894
spec 2836 17 2895
imp 669 1566
all 2897
all 2898
= 2808 2016
imp 2900 89
all 2901
imp 2902 89
+ 2021 2806
= 17 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
imp 2903 2909
imp 2910 89
imp 2911 89
imp 2899 2912
imp 2913 89
imp 2914 89
imp 248 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
+ 1437 676
= 169 2924
imp 2925 89
all 2926
imp 2927 89
imp 2928 1566
all 2929
all 2930
* 676 112
s 2932
+ 2933 1
+ 858 378
s 2935
* 2936 5
s 2937
= 2934 2938
imp 2939 89
all 2940
imp 2941 89
* 1 2938
+ 2943 2932
= 17 2944
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
imp 2942 2949
imp 2950 89
imp 2951 89
imp 2931 2952
imp 2953 89
imp 2954 89
imp 248 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2539 2963
+ 1550 249
= 169 2965
imp 2966 89
all 2967
imp 2968 89
imp 2969 1653
all 2970
all 2971
* 269 112
s 2973
+ 2974 1
+ 1282 127
s 2976
* 2977 5
s 2978
= 2975 2979
imp 2980 89
all 2981
imp 2982 89
* 1 2979
+ 2984 2973
= 17 2985
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
imp 2983 2990
imp 2991 89
imp 2992 89
imp 2972 2993
imp 2994 89
imp 2995 89
imp 248 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 1946 3004
all 3005
= 1489 1784
imp 3007 89
all 3008
imp 3009 89
+ 1789 249
= 17 3011
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
imp 3010 3016
imp 3017 89
imp 3018 89
imp 2471 3019
imp 3020 89
imp 3021 89
imp 248 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 2497 2863
imp 3031 89
imp 3032 89
imp 248 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 253 1897
all 3042
all 3043
imp 3044 311
imp 3045 89
imp 3046 89
imp 248 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
+ 1637 249
= 169 3056
imp 3057 89
all 3058
imp 3059 89
imp 3060 1897
all 3061
all 3062
+ 1437 127
s 3064
* 3065 5
s 3066
= 1158 3067
imp 3068 89
all 3069
imp 3070 89
* 1 3067
+ 3072 1156
= 17 3073
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
imp 3071 3078
imp 3079 89
imp 3080 89
imp 3063 3081
imp 3082 89
imp 3083 89
imp 248 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3055 3092
all 3093
all 3094
imp 3041 3095
v n15
* 5 3097
s 3098
+ 3099 1
= 3100 275
imp 3101 89
all 3102
imp 3103 89
+ 280 3098
= 127 3105
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
imp 3104 3110
imp 3111 89
imp 268 3112
imp 253 3113
all 3114
all 3115
imp 3116 311
imp 3117 89
imp 3118 89
imp 248 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 1152 3113
all 3128
all 3129
imp 3130 1176
imp 3131 89
imp 3132 89
imp 248 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3127 3141
all 3142
all 3143
imp 1946 3144
all 3145
spec 1193 249 1710
spec 3146 378 3147
spec 3096 112 3148
mp 3030 3149 1710
spec 3006 5 3150
spec 2964 1 3151
mp 1620 3152 1710
subst 2923 633 127 1710 3153
mp 2805 2896 3154
mp 2778 3155 1710
= 424 424
= 2758 2833
imp 3158 89
spec 3159 1 1710
refl 424
law 3161
mp 3157 3160 3162
intro 3163
subst 2767 424 17 3156 3164
mp 2762 1710 3165
intro 3166
gen 3167
mp 2752 2757 3168
intro 3169
dne 3170
mp 428 1710 3171
intro 3172
gen 3173
mp 131 1710 3174
intro 3175
dne 3176
intro 3177
intro 3178
intro 3179
gen 3180
gen 3181
gen 3182
gen 3183
gen 3184
mp 1250 2750 3185
intro 3186
+ 269 923
= 169 3188
imp 3189 89
all 3190
imp 3191 89
imp 3192 1133
all 3193
all 3194
+ 249 295
s 3196
* 3197 5
s 3198
= 1158 3199
imp 3200 89
all 3201
imp 3202 89
* 1 3199
+ 3204 1156
= 17 3205
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3203 3210
imp 3211 89
imp 3212 89
imp 3195 3213
imp 3214 89
imp 3215 89
imp 248 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 2697 3224
all 3225
imp 1189 3226
all 3227
imp 377 289
all 3229
all 3230
imp 3231 1002
imp 3232 89
imp 3233 89
imp 248 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
+ 676 0
= 169 3243
imp 3244 89
all 3245
imp 3246 89
imp 3247 289
all 3248
all 3249
* 127 112
s 3251
+ 3252 1
+ 378 0
s 3254
* 3255 5
s 3256
= 3253 3257
imp 3258 89
all 3259
imp 3260 89
* 1 3257
+ 3262 3251
= 17 3263
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
imp 3261 3268
imp 3269 89
imp 3270 89
imp 3250 3271
imp 3272 89
imp 3273 89
imp 248 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3242 3282
all 3283
ind 1189
+ 269 0
= 169 3286
imp 3287 89
all 3288
imp 3289 89
imp 3290 1133
all 3291
all 3292
+ 249 0
s 3294
* 3295 5
s 3296
= 294 3297
imp 3298 89
all 3299
imp 3300 89
* 1 3297
+ 3302 112
= 17 3303
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
imp 3301 3308
imp 3309 89
imp 3310 89
imp 3293 3311
imp 3312 89
imp 3313 89
imp 248 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
= 1 69
= 70 17
imp 1994 1014
spec 1016 112 1710
spec 3325 1 3326
mp 3242 3327 1710
subst 1980 1 51 3328 2099
spec 53 5 1710
subst 3324 51 1 3329 3330
refl 59
law 3332
subst 3323 59 5 3331 3333
imp 669 1133
all 3335
all 3336
= 1330 2016
imp 3338 89
all 3339
imp 3340 89
+ 2021 378
= 17 3342
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 3341 3347
imp 3348 89
imp 3349 89
imp 3337 3350
imp 3351 89
imp 3352 89
imp 248 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
+ 17 0
+ 112 0
= 1 3363
add0 17
law 3365
refl 3362
law 3367
subst 3364 3362 17 3366 3368
subst 3361 17 3362 3369 1710
subst 3322 5 59 3334 3370
intro 3371
gen 3372
mp 3284 3285 3373
imp 2632 1298
all 3375
all 3376
imp 3377 2652
imp 3378 89
imp 3379 89
imp 248 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
imp 2181 1314
imp 3389 89
imp 3390 89
imp 248 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
* 1 249
= 5 3400
imp 3401 89
imp 3399 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 3388 3407
imp 927 1453
all 3409
all 3410
imp 3411 1030
imp 3412 89
imp 3413 89
imp 248 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
* 1 676
= 5 3423
imp 3424 89
imp 2539 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3422 3430
all 3431
spec 1086 127 1710
spec 3432 5 3433
spec 3408 1 3434
mp 2697 3435 1710
+ 858 1457
= 169 3437
imp 3438 89
all 3439
imp 3440 89
imp 3441 1298
all 3442
all 3443
* 249 127
s 3445
+ 3446 1
+ 676 719
s 3448
* 3449 5
s 3450
= 3447 3451
imp 3452 89
all 3453
imp 3454 89
* 1 3451
+ 3456 3445
= 17 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 3455 3462
imp 3463 89
imp 3464 89
imp 3444 3465
imp 3466 89
imp 3467 89
imp 248 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
+ 1282 1782
= 169 3477
imp 3478 89
all 3479
imp 3480 89
imp 3481 1453
all 3482
all 3483
s 3188
* 3485 5
s 3486
= 294 3487
imp 3488 89
all 3489
imp 3490 89
* 1 3487
+ 3492 112
= 17 3493
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
imp 3491 3498
imp 3499 89
imp 3500 89
imp 3484 3501
imp 3502 89
imp 3503 89
imp 248 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
* 424 378
* 2833 249
= 3514 1
* 112 2698
* 127 971
= 3517 2758
subst 2712 5 2698 1710 2720
refl 3516
law 3520
subst 3518 2698 5 3519 3521
* 1 931
= 1 3517
= 3517 1
* 1076 378
* 327 1
* 5 2758
= 3527 3528
spec 86 1 1710
spec 85 112 3530
spec 3529 378 3531
= 3514 3400
= 2758 2675
spec 66 112 1710
spec 3534 1 3535
refl 3513
law 3537
subst 3533 424 1076 3536 3538
= 1 3514
* 2833 1
* 127 59
= 3541 3542
* 378 5
* 3544 1
* 378 59
= 3545 3546
all 3547
spec 86 112 1710
spec 3548 1 3549
spec 3543 378 3550
subst 3540 3513 3516 3551 3538
subst 3525 3513 3526 3539 3552
subst 3525 3526 3523 3532 3553
subst 3524 3516 3523 3554 3521
subst 3515 3526 3523 3532 3539
subst 3515 3523 3516 3555 3556
subst 3515 3516 148 3522 3557
imp 669 1453
all 3559
all 3560
* 2806 858
s 3562
+ 3563 1
= 3564 2016
imp 3565 89
all 3566
imp 3567 89
+ 2021 3562
= 17 3569
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
imp 3568 3574
imp 3575 89
imp 3576 89
imp 3561 3577
imp 3578 89
imp 3579 89
imp 248 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
s 133
+ 127 168
+ 378 112
s 3591
= 3592 1
+ 17 127
+ 51 3594
+ 378 293
= 1 3596
= 3596 1
+ 51 17
+ 127 3599
+ 51 112
+ 378 3601
= 3602 1
+ 51 133
+ 51 3591
= 3605 222
+ 1 378
= 1273 3607
spec 15 127 1710
spec 3608 17 3609
refl 3604
law 3611
subst 3606 133 3594 3610 3612
+ 378 222
+ 51 1273
= 3614 3615
+ 249 8
+ 5 1421
= 3617 3618
all 3619
spec 34 127 1710
spec 3620 51 3621
spec 3616 17 3622
subst 3603 3604 3595 3613 3623
= 3596 1273
= 293 1
+ 17 51
+ 1 112
= 113 3628
spec 15 17 1710
spec 3629 51 3630
+ 112 51
= 1 3632
= 3632 1
s 3362
s 3363
= 3636 193
refl 3635
law 3638
subst 3637 3362 17 3366 3639
addS 17 0
law 3641
subst 3634 3635 168 3640 3642
refl 3627
law 3644
subst 3633 3627 168 3643 3645
subst 3626 3627 3599 3631 3646
refl 3590
law 3648
subst 3625 168 3599 3647 3649
subst 3598 3600 3595 3624 3650
subst 3597 3590 3595 3651 3649
+ 3594 51
+ 112 378
+ 3654 51
= 3655 1
+ 51 127
+ 17 3657
+ 112 222
+ 51 113
= 3659 3660
+ 127 8
+ 5 128
= 3662 3663
all 3664
spec 34 17 1710
spec 3665 51 3666
spec 3661 127 3667
+ 127 51
+ 17 3669
+ 378 51
+ 112 3671
= 3672 113
spec 3608 51 3609
refl 3670
law 3675
subst 3673 3669 3657 3674 3676
+ 3654 1
+ 112 1273
= 3678 3679
+ 127 5
+ 3681 1
= 3682 3662
all 3683
spec 23 17 1710
spec 3684 127 3685
spec 3680 51 3686
subst 3656 3670 3658 3677 3687
subst 3656 3658 3595 3668 3688
s 3594
= 1 3655
+ 3594 0
s 3692
+ 3654 0
s 3694
= 3695 193
add0 3594
law 3697
refl 3693
law 3699
subst 3696 3692 3594 3698 3700
addS 3594 0
law 3702
subst 3656 3693 3690 3701 3703
refl 3653
law 3705
subst 3691 3653 3690 3704 3706
= 3592 193
refl 3589
law 3709
subst 3708 133 3594 3610 3710
subst 3593 3690 3653 3707 3711
subst 3593 3653 3595 3689 3712
subst 3593 3595 3590 3652 3713
+ 858 676
= 169 3715
imp 3716 89
all 3717
imp 3718 89
imp 3719 1298
all 3720
all 3721
+ 676 378
s 3723
* 3724 5
s 3725
= 2781 3726
imp 3727 89
all 3728
imp 3729 89
* 1 3726
+ 3731 2779
= 17 3732
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 3730 3737
imp 3738 89
imp 3739 89
imp 3722 3740
imp 3741 89
imp 3742 89
imp 248 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
+ 1282 269
= 169 3752
imp 3753 89
all 3754
imp 3755 89
imp 3756 1453
all 3757
all 3758
s 1148
* 3760 5
s 3761
= 294 3762
imp 3763 89
all 3764
imp 3765 89
* 1 3762
+ 3767 112
= 17 3768
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
imp 3766 3773
imp 3774 89
imp 3775 89
imp 3759 3776
imp 3777 89
imp 3778 89
imp 248 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
s 3752
= 169 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 1453
all 3793
all 3794
* 112 858
s 3796
+ 3797 1
s 3760
* 3799 5
s 3800
= 3798 3801
imp 3802 89
all 3803
imp 3804 89
* 1 3801
+ 3806 3796
= 17 3807
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
imp 3805 3812
imp 3813 89
imp 3814 89
imp 3795 3815
imp 3816 89
imp 3817 89
imp 248 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3787 3826
imp 927 1566
all 3828
all 3829
* 112 1282
s 3831
+ 3832 1
= 3833 936
imp 3834 89
all 3835
imp 3836 89
+ 941 3831
= 17 3838
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
imp 3837 3843
imp 3844 89
imp 3845 89
imp 3830 3846
imp 3847 89
imp 3848 89
imp 248 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 1702 3857
all 3858
spec 964 378 1710
spec 3859 133 3860
spec 3827 424 3861
= 2934 3762
imp 3863 89
all 3864
imp 3865 89
+ 3767 2932
= 17 3867
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
imp 3866 3872
imp 3873 89
imp 3874 89
imp 3759 3875
imp 3876 89
imp 3877 89
imp 248 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3399 3886
spec 3887 1 1710
mp 1767 3888 1710
mp 3751 3862 3889
subst 3588 3589 3590 3714 3890
subst 3512 3513 148 3558 3891
intro 3892
mp 2699 1710 1710
intro 3894
intro 3895
mp 2701 1710 3896
intro 3897
dne 3898
mp 2699 3893 3899
intro 3900
mp 1767 1710 1710
intro 3902
intro 3903
mp 2701 1710 3904
intro 3905
dne 3906
mp 1767 3901 3907
intro 3908
mp 2702 3909 1710
mp 3476 1710 3910
intro 3911
gen 3912
mp 2704 3436 3913
intro 3914
dne 3915
intro 3916
gen 3917
intro 3918
gen 3919
mp 3228 3374 3920
intro 3921
gen 3922
gen 3923
gen 3924
mp 1194 3187 3925
intro 3926
= 718 2638
imp 3928 89
all 3929
imp 3930 89
+ 2643 127
= 17 3932
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
imp 3931 3937
imp 3938 89
imp 3939 89
imp 2635 3940
imp 3941 89
imp 3942 89
imp 248 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 2663 104
imp 3951 3952
all 3953
all 3954
imp 1115 3955
all 3956
= 718 235
imp 3958 89
all 3959
imp 3960 89
+ 240 127
= 17 3962
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
imp 3961 3967
imp 3968 89
imp 3969 89
imp 2607 3970
imp 3971 89
imp 3972 89
imp 248 3973
imp 3974 89
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 2618 104
imp 3981 3982
all 3983
all 3984
ind 1115
= 17 1
imp 3242 1014
spec 1016 17 1710
spec 3988 1 3989
mp 2618 3990 1710
subst 1980 1 51 3991 2099
spec 3988 5 3989
mp 3981 3993 1710
subst 3987 51 1 3992 3994
intro 3995
intro 3996
gen 3997
gen 3998
mp 3985 3986 3999
= 17 2675
imp 4001 89
imp 2674 4002
imp 4003 89
imp 4004 89
all 4005
= 169 1782
imp 4007 89
all 4008
imp 4009 89
imp 4010 1133
all 4011
all 4012
s 923
* 4014 5
s 4015
= 294 4016
imp 4017 89
all 4018
imp 4019 89
* 1 4016
+ 4021 112
= 17 4022
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
imp 4020 4027
imp 4028 89
imp 4029 89
imp 4013 4030
imp 4031 89
imp 4032 89
imp 248 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 2437 1473
imp 4042 89
imp 4043 89
imp 248 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 4052 2700
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4041 4057
imp 927 1298
all 4059
all 4060
imp 4061 1030
imp 4062 89
imp 4063 89
imp 248 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 1045 1453
all 4073
all 4074
imp 4075 1064
imp 4076 89
imp 4077 89
imp 248 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 3402
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 4072 4091
all 4092
spec 1086 112 1710
spec 4093 17 4094
spec 4058 5 4095
mp 3951 4096 1710
= 17 2698
imp 4098 89
imp 4052 4099
imp 4100 89
imp 4101 89
all 4102
= 718 4016
imp 4104 89
all 4105
imp 4106 89
+ 4021 127
= 17 4108
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
imp 4107 4113
imp 4114 89
imp 4115 89
imp 4013 4116
imp 4117 89
imp 4118 89
imp 248 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
= 169 2498
imp 4128 89
all 4129
imp 4130 89
imp 4131 1298
all 4132
all 4133
s 1457
* 4135 5
s 4136
= 294 4137
imp 4138 89
all 4139
imp 4140 89
* 1 4137
+ 4142 112
= 17 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 4141 4148
imp 4149 89
imp 4150 89
imp 4134 4151
imp 4152 89
imp 4153 89
imp 248 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 2471 1798
imp 4163 89
imp 4164 89
imp 248 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 3402
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4162 4178
spec 3432 112 3433
spec 4179 5 4180
mp 4127 4181 1710
= 112 17
= 127 1
* 17 249
= 4185 1
= 1 112
mp 4098 1710 1710
intro 4188
intro 4189
mp 4100 1710 4190
intro 4191
dne 4192
refl 17
law 4194
subst 4187 17 2698 4193 4195
= 4185 3400
imp 2437 2233
imp 4198 89
imp 4199 89
imp 248 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
= 1330 1784
imp 4209 89
all 4210
imp 4211 89
+ 1789 378
= 17 4213
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 4212 4218
imp 4219 89
imp 4220 89
imp 2471 4221
imp 4222 89
imp 4223 89
imp 248 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4173 3987
imp 4232 4233
imp 3041 104
imp 2525 4235
all 4236
spec 4237 5 1710
spec 4234 1 4238
= 112 379
imp 4240 89
imp 4208 4241
mp 4208 1710 1710
intro 4243
intro 4244
mp 4242 1710 4245
intro 4246
dne 4247
mp 4208 4239 4248
mp 4052 1710 1710
intro 4250
intro 4251
mp 4100 1710 4252
intro 4253
dne 4254
mp 4052 4249 4255
refl 379
law 4257
subst 4197 5 1 4256 4258
subst 4186 2698 17 4196 4259
mp 4240 1710 1710
intro 4261
intro 4262
mp 4242 1710 4263
intro 4264
dne 4265
subst 4184 379 17 4260 4266
mp 4183 1710 4267
intro 4268
gen 4269
mp 4103 4182 4270
intro 4271
dne 4272
mp 37 1710 4273
intro 4274
gen 4275
mp 4006 4097 4276
intro 4277
dne 4278
intro 4279
intro 4280
gen 4281
gen 4282
intro 4283
gen 4284
mp 3957 4000 4285
gen 4286
mp 1117 3927 4287
intro 4288
imp 4006 89
= 112 2698
imp 4291 89
imp 4052 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
* 719 17
s 4298
= 7 4299
imp 4300 89
all 4301
imp 4302 89
* 1 4299
+ 4304 5
= 112 4305
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
imp 4303 4310
imp 4311 89
imp 4312 89
all 4313
= 378 261
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
imp 259 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
all 4324
spec 494 5 1710
spec 4325 1 4326
spec 492 112 4327
= 127 3400
imp 4329 89
imp 4173 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
spec 4333 1 1710
= 127 241
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
imp 239 4341
imp 4342 89
= 249 261
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
imp 259 4348
imp 4349 89
= 249 1125
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 1124 4355
imp 4356 89
imp 4350 4357
imp 1198 4358
all 4359
all 4360
= 169 1203
imp 4362 89
all 4363
imp 4364 89
+ 1208 17
= 127 4366
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
imp 4365 4371
imp 4372 89
imp 4373 89
imp 4361 4374
imp 4375 89
imp 4376 89
imp 4343 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
spec 4050 17 1710
* 51 17
s 4384
= 217 4385
imp 4386 89
all 4387
imp 4388 89
* 1 4385
+ 4390 51
= 112 4391
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
imp 4389 4396
imp 4397 89
* 273 127
s 4399
= 272 4400
imp 4401 89
all 4402
imp 4403 89
* 1 4400
+ 4405 270
= 378 4406
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
imp 4404 4411
imp 4412 89
imp 882 4413
imp 1045 4414
all 4415
all 4416
imp 4417 4313
imp 4418 89
imp 4419 89
imp 4398 4420
imp 4421 89
spec 4380 5 1710
mp 4398 1710 1710
= 294 1782
imp 4425 89
all 4426
imp 4427 89
= 7 542
imp 4429 89
all 4430
imp 4431 89
* 1 542
+ 4433 5
= 249 4434
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
imp 4432 4439
imp 4440 89
s 293
* 4442 378
s 4443
= 1120 4444
imp 4445 89
all 4446
imp 4447 89
* 1 4444
+ 4449 1118
= 249 4450
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
imp 4448 4455
imp 4456 89
imp 4441 4457
imp 4428 4458
* 273 249
s 4460
= 1285 4461
imp 4462 89
all 4463
imp 4464 89
* 1 4461
+ 4466 1283
= 676 4467
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
imp 4465 4472
imp 4473 89
imp 685 4474
imp 4131 4475
all 4476
spec 4477 5 1710
spec 4459 1 4478
= 1538 1457
imp 4480 89
all 4481
imp 4482 89
= 294 269
imp 4484 89
all 4485
imp 4486 89
= 1627 5
imp 4488 89
all 4489
imp 4490 89
= 294 5
imp 4492 89
all 4493
imp 4494 89
imp 4491 4495
imp 4487 4496
= 718 17
imp 4498 89
all 4499
imp 4500 89
= 718 5
imp 4502 89
all 4503
imp 4504 89
imp 108 4505
imp 4501 4506
all 4507
spec 125 6 1710
spec 4508 249 4509
spec 4497 923 4510
mp 1045 4511 1710
spec 102 249 1710
mp 4483 4512 4513
mp 2632 4479 4514
mp 882 4515 1710
intro 4516
intro 4517
gen 4518
gen 4519
mp 4417 1710 4520
mp 4312 4521 1710
intro 4522
mp 4419 4424 4523
intro 4524
mp 4422 4423 4525
intro 4526
mp 4382 4383 4527
intro 4528
mp 4052 1710 4529
* 2636 17
s 4531
= 973 4532
imp 4533 89
all 4534
imp 4535 89
* 1 4532
+ 4537 971
= 112 4538
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
imp 4536 4543
imp 4544 89
= 718 4532
imp 4546 89
all 4547
imp 4548 89
+ 4537 127
= 112 4550
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
imp 4549 4555
imp 4556 89
* 4014 112
s 4558
= 1330 4559
imp 4560 89
all 4561
imp 4562 89
* 1 4559
+ 4564 378
= 127 4565
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
imp 4563 4570
imp 4571 89
= 7 4559
imp 4573 89
all 4574
imp 4575 89
+ 4564 5
= 127 4577
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
imp 4576 4582
imp 4583 89
imp 4584 4184
imp 4572 4585
* 4135 127
s 4587
= 169 4588
imp 4589 89
all 4590
imp 4591 89
* 1 4588
+ 4593 17
= 378 4594
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
imp 4592 4599
imp 4600 89
= 7 4588
imp 4602 89
all 4603
imp 4604 89
+ 4593 5
= 378 4606
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
imp 4605 4611
imp 4612 89
imp 4613 104
imp 4601 4614
all 4615
= 169 542
imp 4617 89
all 4618
imp 4619 89
+ 4433 17
= 249 4621
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
imp 4620 4626
imp 4627 89
imp 4441 104
imp 4628 4629
all 4630
all 4631
= 676 620
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
imp 618 4637
imp 4638 89
= 676 772
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
imp 771 4644
imp 4645 89
imp 4646 104
imp 4639 4647
all 4648
all 4649
all 4650
spec 785 17 1710
spec 4651 5 4652
spec 4632 295 4653
spec 4616 112 4654
spec 4586 2698 4655
mp 4557 4656 1710
= 1330 719
imp 4658 89
all 4659
imp 4660 89
= 1489 923
imp 4662 89
all 4663
imp 4664 89
* 923 112
s 4666
= 7 4667
imp 4668 89
all 4669
imp 4670 89
* 1 4667
+ 4672 5
= 127 4673
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
imp 4671 4678
imp 4679 89
= 895 4559
imp 4681 89
all 4682
imp 4683 89
+ 4564 893
= 127 4685
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
imp 4684 4690
imp 4691 89
imp 4680 4692
imp 4665 4693
imp 2632 4414
all 4695
spec 4696 127 1710
spec 4694 1 4697
spec 92 295 1710
mp 4661 4698 4699
mp 4312 4700 1710
mp 4545 4657 4701
mp 4291 4530 4702
intro 4703
mp 4294 4336 4704
intro 4705
mp 4335 1710 4706
intro 4707
gen 4708
mp 4314 4328 4709
intro 4710
dne 4711
intro 4712
mp 1029 1710 1710
intro 4714
intro 4715
mp 1031 1710 4716
intro 4717
dne 4718
mp 1029 4713 4719
intro 4720
mp 930 1710 1710
intro 4722
intro 4723
mp 1031 1710 4724
intro 4725
dne 4726
mp 930 4721 4727
intro 4728
mp 1032 1710 1710
intro 4730
intro 4731
mp 1034 1710 4732
intro 4733
dne 4734
mp 1032 4729 4735
intro 4736
mp 248 1710 1710
intro 4738
intro 4739
mp 1034 1710 4740
intro 4741
dne 4742
mp 248 4737 4743
intro 4744
mp 1035 4745 1710
mp 4297 1710 4746
intro 4747
gen 4748
mp 1037 1710 4749
intro 4750
dne 4751
mp 4290 1710 4752
intro 4753
gen 4754
mp 1040 1710 4755
intro 4756
dne 4757
intro 4758
gen 4759
gen 4760
gen 4761
mp 1087 4289 4762
intro 4763
= 5 51
= 17 51
= 718 4385
imp 4767 89
all 4768
imp 4769 89
+ 4390 127
= 112 4771
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
imp 4770 4776
imp 4777 89
= 7 4385
imp 4779 89
all 4780
imp 4781 89
+ 4390 5
= 112 4783
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
imp 4782 4788
imp 4789 89
= 112 1
imp 4790 4791
imp 4778 4792
* 51 112
s 4794
= 169 4795
imp 4796 89
all 4797
imp 4798 89
* 1 4795
+ 4800 17
= 127 4801
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 4799 4806
imp 4807 89
= 7 4795
imp 4809 89
all 4810
imp 4811 89
+ 4800 5
= 127 4813
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
imp 4812 4818
imp 4819 89
imp 4820 104
imp 4808 4821
all 4822
= 249 620
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
imp 618 4828
imp 4829 89
= 249 772
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
imp 771 4835
imp 4836 89
imp 4837 104
imp 4830 4838
all 4839
all 4840
all 4841
spec 785 5 1710
spec 4842 1 4843
spec 783 0 4844
spec 4823 17 4845
spec 4793 51 4846
mp 1001 4847 1710
mp 248 4848 1710
intro 4849
mp 1001 1710 1710
intro 4851
intro 4852
mp 1003 1710 4853
intro 4854
dne 4855
mp 1001 4850 4856
intro 4857
mp 989 1710 1710
intro 4859
intro 4860
mp 1003 1710 4861
intro 4862
dne 4863
mp 989 4858 4864
intro 4865
mp 1004 1710 1710
intro 4867
intro 4868
mp 1006 1710 4869
intro 4870
dne 4871
mp 1004 4866 4872
intro 4873
mp 1006 1710 4740
intro 4875
dne 4876
mp 248 4874 4877
intro 4878
mp 1007 4879 1710
mp 4766 1710 4880
intro 4881
gen 4882
mp 1009 1710 4883
intro 4884
dne 4885
mp 4765 1710 4886
intro 4887
gen 4888
mp 1012 1710 4889
intro 4890
dne 4891
intro 4892
gen 4893
gen 4894
mp 1017 4764 4895
intro 4896
imp 1041 89
all 4898
imp 4899 89
imp 968 4900
all 4901
imp 1013 89
all 4903
imp 4904 89
ind 968
spec 4903 51 1710
spec 409 1 1710
mp 409 4907 4908
intro 4909
mp 4905 4906 4910
imp 2663 89
all 4912
imp 4913 89
* 1 17
spec 4912 4915 1710
* 112 249
s 4917
+ 4918 1
= 4919 2638
imp 4920 89
all 4921
imp 4922 89
+ 2643 4917
= 17 4924
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
imp 4923 4929
imp 4930 89
imp 4931 89
imp 2635 4932
imp 4933 89
imp 4934 89
imp 248 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 1075 4943
* 112 676
s 4945
+ 4946 1
= 4947 936
imp 4948 89
all 4949
imp 4950 89
+ 941 4945
= 17 4952
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
imp 4951 4957
imp 4958 89
imp 4959 89
imp 2686 4960
imp 4961 89
imp 4962 89
imp 248 4963
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 1147 4971
all 4972
spec 964 17 1710
spec 4973 5 4974
spec 4944 1 4975
mp 922 4976 1710
mp 961 4916 4977
intro 4978
mp 4914 1710 4979
intro 4980
gen 4981
mp 967 1710 4982
intro 4983
dne 4984
intro 4985
gen 4986
mp 4902 4911 4987
gen 4988
mp 970 4897 4989
intro 4990
* 127 249
s 4992
+ 4993 1
= 4994 2638
imp 4995 89
all 4996
imp 4997 89
+ 2643 4992
= 17 4999
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
imp 4998 5004
imp 5005 89
imp 5006 89
imp 2635 5007
imp 5008 89
imp 5009 89
imp 248 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
* 378 676
s 5019
+ 5020 1
= 5021 4016
imp 5022 89
all 5023
imp 5024 89
+ 4021 5019
= 17 5026
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
imp 5025 5031
imp 5032 89
imp 5033 89
imp 4013 5034
imp 5035 89
imp 5036 89
imp 248 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
= 7 539
imp 5046 89
all 5047
imp 5048 89
* 1 539
+ 5050 5
= 249 5051
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
imp 5049 5056
imp 5057 89
imp 5058 268
imp 4010 5059
all 5060
all 5061
imp 5062 89
imp 5033 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
all 5069
imp 685 268
imp 4131 5071
all 5072
all 5073
imp 5074 89
imp 4150 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
* 17 127
= 858 827
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
imp 825 5089
imp 5090 89
imp 5091 268
imp 253 5092
all 5093
all 5094
imp 5095 89
imp 310 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
all 5104
all 5105
spec 850 5 1710
spec 5106 1 5107
spec 848 293 5108
spec 5083 5084 5109
* 249 269
s 5111
+ 5112 1
= 5113 4137
imp 5114 89
all 5115
imp 5116 89
+ 4142 5111
= 17 5118
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
imp 5117 5123
imp 5124 89
imp 5125 89
imp 4134 5126
imp 5127 89
imp 5128 89
imp 248 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
s 1282
= 169 5138
imp 5139 89
all 5140
imp 5141 89
imp 5142 1453
all 5143
all 5144
* 676 858
s 5146
+ 5147 1
s 1782
* 5149 5
s 5150
= 5148 5151
imp 5152 89
all 5153
imp 5154 89
* 1 5151
+ 5156 5146
= 17 5157
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
imp 5155 5162
imp 5163 89
imp 5164 89
imp 5145 5165
imp 5166 89
imp 5167 89
imp 248 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
= 112 241
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
imp 239 5181
imp 5182 89
= 378 1290
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
imp 1289 5188
imp 5189 89
imp 4321 5190
imp 4131 5191
all 5192
all 5193
= 112 5118
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
imp 5117 5199
imp 5200 89
imp 5201 89
imp 5194 5202
imp 5203 89
imp 5204 89
imp 5183 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
spec 5174 5 1710
spec 5208 1 1710
= 217 4795
imp 5213 89
all 5214
imp 5215 89
+ 4800 51
= 127 5217
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
imp 5216 5222
imp 5223 89
= 222 923
imp 5225 89
all 5226
imp 5227 89
= 222 1457
imp 5229 89
all 5230
imp 5231 89
* 51 127
s 5233
= 7 5234
imp 5235 89
all 5236
imp 5237 89
* 1 5234
+ 5239 5
= 378 5240
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
imp 5238 5245
imp 5246 89
imp 5247 4790
imp 5232 5248
spec 5061 0 1710
spec 5249 51 5250
spec 414 378 1710
mp 5228 5251 5252
mp 5224 5253 1710
mp 248 1710 5254
= 5 676
imp 5256 89
* 273 378
s 5258
= 1120 5259
imp 5260 89
all 5261
imp 5262 89
* 1 5259
+ 5264 1118
= 249 5265
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
imp 5263 5270
imp 5271 89
+ 273 1
= 5273 1782
imp 5274 89
all 5275
imp 5276 89
+ 4442 1
= 5278 2498
imp 5279 89
all 5280
imp 5281 89
* 4442 249
s 5283
= 7 5284
imp 5285 89
all 5286
imp 5287 89
* 1 5284
+ 5289 5
= 676 5290
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
imp 5288 5295
imp 5296 89
* 4442 127
s 5298
= 7 5299
imp 5300 89
all 5301
imp 5302 89
* 1 5299
+ 5304 5
= 378 5305
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
imp 5303 5310
imp 5311 89
imp 5297 5312
imp 5282 5313
* 1 269
imp 834 5058
imp 5142 5316
all 5317
spec 5318 6 1710
spec 5314 5315 5319
= 5278 6
imp 5321 89
all 5322
imp 5323 89
imp 4495 5324
spec 175 6 1710
spec 5325 676 5326
mp 1198 5327 1710
mp 5277 5320 5328
= 294 858
imp 5330 89
all 5331
imp 5332 89
* 293 249
s 5334
= 7 5335
imp 5336 89
all 5337
imp 5338 89
* 1 5335
+ 5340 5
= 676 5341
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 5339 5346
imp 5347 89
= 1285 5284
imp 5349 89
all 5350
imp 5351 89
+ 5289 1283
= 676 5353
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 5352 5358
imp 5359 89
imp 5348 5360
imp 5333 5361
* 273 676
s 5363
= 1440 5364
imp 5365 89
all 5366
imp 5367 89
* 1 5364
+ 5369 1438
= 269 5370
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 5368 5375
imp 5376 89
imp 834 5377
imp 1778 5378
all 5379
spec 5380 5 1710
spec 5362 1 5381
mp 1198 5382 1710
all 5318
s 1437
= 169 5385
imp 5386 89
all 5387
imp 5388 89
imp 5389 868
all 5390
all 5391
= 294 2498
imp 5393 89
all 5394
imp 5395 89
imp 779 5348
imp 5396 5397
imp 5392 5398
s 1550
= 169 5400
imp 5401 89
all 5402
imp 5403 89
* 168 858
s 5405
= 7 5406
imp 5407 89
all 5408
imp 5409 89
* 1 5406
+ 5411 5
= 1282 5412
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
imp 5410 5417
imp 5418 89
imp 5419 834
imp 5404 5420
all 5421
all 5422
imp 5058 834
imp 5142 5424
imp 5423 5425
all 5426
* 168 1282
s 5428
= 7 5429
imp 5430 89
all 5431
imp 5432 89
* 1 5429
+ 5434 5
= 1437 5435
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
imp 5433 5440
imp 5441 89
imp 5442 867
imp 669 5443
all 5444
all 5445
imp 685 867
imp 875 5447
imp 5446 5448
all 5449
all 5450
* 168 1437
s 5452
= 7 5453
imp 5454 89
all 5455
imp 5456 89
* 1 5453
+ 5458 5
= 1550 5459
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
imp 5457 5464
imp 5465 89
= 1282 678
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
imp 675 5471
imp 5472 89
imp 5466 5473
imp 669 5474
all 5475
all 5476
= 269 798
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
imp 796 5482
imp 5483 89
imp 5484 5419
imp 875 5485
imp 5477 5486
all 5487
all 5488
all 5489
* 168 1550
s 5491
= 7 5492
imp 5493 89
all 5494
imp 5495 89
* 1 5492
+ 5497 5
= 1637 5498
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
imp 5496 5503
imp 5504 89
imp 5505 685
imp 669 5506
all 5507
all 5508
imp 882 5442
imp 875 5510
imp 5509 5511
all 5512
all 5513
all 5514
all 5515
= 1881 860
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
imp 857 5521
imp 5522 89
imp 5523 685
imp 669 5524
all 5525
all 5526
= 1550 678
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
imp 675 5532
imp 5533 89
imp 882 5534
imp 875 5535
imp 5527 5536
all 5537
all 5538
all 5539
all 5540
all 5541
spec 891 378 1710
spec 5542 127 5543
spec 5516 112 5544
spec 5490 17 5545
spec 5451 1457 5546
spec 5427 5 5547
spec 5399 1 5548
mp 5384 5549 1710
mp 4010 5550 1710
mp 268 5551 1710
mp 5058 5383 5552
mp 5272 5329 5553
intro 5554
= 25 269
imp 5556 89
all 5557
imp 5558 89
imp 3987 89
imp 5560 4495
imp 121 5561
spec 210 5 1710
spec 5562 676 5563
= 294 6
imp 5565 89
all 5566
imp 5567 89
imp 5568 121
spec 438 5 1710
spec 5569 676 5570
mp 4010 5571 1710
mp 5559 5564 5572
mp 5257 5573 1710
mp 1198 5555 5574
mp 1132 1710 5575
intro 5576
* 17 1282
s 5578
+ 5579 1
s 6
* 5581 127
s 5582
= 5580 5583
imp 5584 89
all 5585
imp 5586 89
* 1 5583
+ 5588 5578
= 378 5589
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
imp 5587 5594
imp 5595 89
subst 2712 5 676 1710 2720
s 2498
* 5598 127
s 5599
= 1285 5600
imp 5601 89
all 5602
imp 5603 89
* 1 5600
+ 5605 1283
= 378 5606
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
imp 5604 5611
imp 5612 89
* 1782 112
s 5614
= 7 5615
imp 5616 89
all 5617
imp 5618 89
* 1 5615
+ 5620 5
= 127 5621
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
imp 5619 5626
imp 5627 89
= 1585 5615
imp 5629 89
all 5630
imp 5631 89
+ 5620 676
= 127 5633
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
imp 5632 5638
imp 5639 89
* 2498 127
s 5641
= 1842 5642
imp 5643 89
all 5644
imp 5645 89
* 1 5642
+ 5647 269
= 378 5648
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
imp 5646 5653
imp 5654 89
= 7 5642
imp 5656 89
all 5657
imp 5658 89
+ 5647 5
= 378 5660
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
imp 5659 5665
imp 5666 89
= 676 1
imp 5667 5668
imp 5655 5669
* 5138 378
s 5671
= 169 5672
imp 5673 89
all 5674
imp 5675 89
* 1 5672
+ 5677 17
= 249 5678
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
imp 5676 5683
imp 5684 89
= 7 5672
imp 5686 89
all 5687
imp 5688 89
+ 5677 5
= 249 5690
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 5689 5695
imp 5696 89
imp 5697 104
imp 5685 5698
all 5699
= 169 5335
imp 5701 89
all 5702
imp 5703 89
+ 5340 17
= 676 5705
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
imp 5704 5710
imp 5711 89
imp 5348 104
imp 5712 5713
all 5714
all 5715
= 269 620
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
imp 618 5721
imp 5722 89
= 269 772
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
imp 771 5728
imp 5729 89
imp 5730 104
imp 5723 5731
all 5732
all 5733
all 5734
spec 785 112 1710
spec 5735 17 5736
spec 5716 676 5737
spec 5700 249 5738
spec 5670 1 5739
* 1782 378
s 5741
= 1585 5742
imp 5743 89
all 5744
imp 5745 89
* 1 5742
+ 5747 676
= 249 5748
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
imp 5746 5753
imp 5754 89
= 1842 1782
imp 5756 89
all 5757
imp 5758 89
+ 2498 1
= 5760 2498
imp 5761 89
all 5762
imp 5763 89
* 2498 249
s 5765
= 7 5766
imp 5767 89
all 5768
imp 5769 89
* 1 5766
+ 5771 5
= 676 5772
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
imp 5770 5777
imp 5778 89
imp 5779 5667
imp 5764 5780
spec 5318 676 1710
spec 5781 249 5782
spec 92 1457 1710
mp 5759 5783 5784
mp 5755 5785 1710
mp 5640 5740 5786
= 169 583
imp 5788 89
all 5789
imp 5790 89
* 1 583
+ 5792 17
= 378 5793
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
imp 5791 5798
imp 5799 89
subst 5800 5 676 1710 1710
mp 5628 5787 5801
subst 5613 249 1 5802 1710
subst 5596 676 5 5597 5803
mp 1132 1710 5804
intro 5805
mp 5257 5577 5806
intro 5807
dne 5808
intro 5809
intro 5810
gen 5811
gen 5812
mp 4013 1710 5813
mp 5033 5814 1710
intro 5815
mp 5036 5255 5816
intro 5817
mp 5039 5212 5818
intro 5819
mp 5210 5211 5820
intro 5821
intro 5822
mp 5062 1710 1710
intro 5824
intro 5825
mp 5064 1710 5826
intro 5827
dne 5828
mp 5062 5823 5829
intro 5830
mp 5033 1710 1710
intro 5832
intro 5833
mp 5064 1710 5834
intro 5835
dne 5836
mp 5033 5831 5837
intro 5838
mp 5065 5839 1710
mp 5176 1710 5840
intro 5841
gen 5842
mp 5067 1710 5843
intro 5844
dne 5845
mp 5137 1710 5846
intro 5847
gen 5848
mp 5070 5110 5849
intro 5850
dne 5851
intro 5852
mp 310 1710 1710
intro 5854
intro 5855
mp 912 1710 5856
intro 5857
dne 5858
mp 310 5853 5859
intro 5860
mp 911 1710 1710
intro 5862
intro 5863
mp 912 1710 5864
intro 5865
dne 5866
mp 911 5861 5867
intro 5868
mp 913 1710 1710
intro 5870
intro 5871
mp 915 1710 5872
intro 5873
dne 5874
mp 913 5869 5875
intro 5876
mp 915 1710 4740
intro 5878
dne 5879
mp 248 5877 5880
intro 5881
mp 916 5882 1710
mp 5045 1710 5883
intro 5884
gen 5885
mp 918 1710 5886
intro 5887
dne 5888
mp 5018 1710 5889
intro 5890
gen 5891
mp 921 1710 5892
intro 5893
dne 5894
intro 5895
gen 5896
gen 5897
gen 5898
mp 965 4991 5899
intro 5900
* 293 676
s 5902
= 7 5903
imp 5904 89
all 5905
imp 5906 89
* 1 5903
+ 5908 5
= 269 5909
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
imp 5907 5914
imp 5915 89
imp 5916 89
all 5917
imp 867 89
all 5919
imp 5920 89
= 1282 261
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
imp 259 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
all 5931
spec 494 249 1710
spec 5932 378 5933
spec 5921 5 5934
= 169 5903
imp 5936 89
all 5937
imp 5938 89
+ 5908 17
= 269 5940
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
imp 5939 5945
imp 5946 89
* 295 269
s 5948
= 7 5949
imp 5950 89
all 5951
imp 5952 89
* 1 5949
+ 5954 5
= 858 5955
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 5953 5960
imp 5961 89
* 295 249
s 5963
= 169 5964
imp 5965 89
all 5966
imp 5967 89
* 1 5964
+ 5969 17
= 676 5970
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
imp 5968 5975
imp 5976 89
= 7 5964
imp 5978 89
all 5979
imp 5980 89
+ 5969 5
= 676 5982
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 5981 5987
imp 5988 89
imp 5989 104
imp 5977 5990
* 719 676
s 5992
= 169 5993
imp 5994 89
all 5995
imp 5996 89
* 1 5993
+ 5998 17
= 269 5999
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
imp 5997 6004
imp 6005 89
= 7 5993
imp 6007 89
all 6008
imp 6009 89
+ 5998 5
= 269 6011
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
imp 6010 6016
imp 6017 89
imp 6018 104
imp 6006 6019
all 6020
* 293 269
s 6022
= 169 6023
imp 6024 89
all 6025
imp 6026 89
* 1 6023
+ 6028 17
= 858 6029
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 6027 6034
imp 6035 89
= 7 6023
imp 6037 89
all 6038
imp 6039 89
+ 6028 5
= 858 6041
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
imp 6040 6046
imp 6047 89
imp 6048 104
imp 6036 6049
all 6050
all 6051
= 1282 620
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
imp 618 6057
imp 6058 89
= 1282 772
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
imp 771 6064
imp 6065 89
imp 6066 104
imp 6059 6067
all 6068
all 6069
all 6070
spec 785 378 1710
spec 6071 127 6072
spec 6052 17 6073
spec 6021 1 6074
spec 5991 5 6075
= 294 127
imp 6077 89
all 6078
imp 6079 89
= 718 378
imp 6081 89
all 6082
imp 6083 89
imp 5962 5989
imp 6084 6085
imp 253 5420
all 6087
spec 6088 17 1710
spec 6086 1 6089
mp 6080 6090 1710
mp 5916 6091 1710
mp 4441 6076 6092
mp 4628 6093 1710
subst 5962 1 5 6094 1710
mp 5947 1710 6095
intro 6096
gen 6097
mp 5918 5935 6098
intro 6099
dne 6100
intro 6101
intro 6102
intro 6103
gen 6104
gen 6105
gen 6106
gen 6107
gen 6108
gen 6109
gen 6110
mp 892 5901 6111
intro 6112
imp 522 443
imp 358 6114
all 6115
+ 378 17
+ 6117 1
= 6118 5
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
imp 6116 6123
imp 6124 89
imp 6125 89
imp 358 6126
imp 6127 89
imp 6128 89
all 6129
+ 249 112
+ 6131 1
= 6132 5
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
imp 446 6137
imp 6138 89
imp 6139 89
imp 358 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
spec 456 113 1710
spec 6145 5 6146
imp 867 268
imp 1045 6148
all 6149
all 6150
imp 6151 89
imp 1099 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 834 805
imp 253 6161
all 6162
all 6163
imp 6164 89
all 6165
= 1273 5
imp 6167 89
all 6168
imp 6169 89
imp 1329 443
imp 358 6171
all 6172
imp 867 805
imp 1045 6174
all 6175
all 6176
imp 6177 89
all 6178
imp 6179 89
imp 1963 6180
imp 6173 6181
imp 358 6182
= 1538 5
imp 6184 89
all 6185
imp 6186 89
imp 5419 805
imp 669 6188
all 6189
all 6190
imp 6191 89
all 6192
imp 6193 89
imp 6187 6194
imp 446 6195
imp 358 6196
all 6197
= 1437 678
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
imp 675 6203
imp 6204 89
imp 6205 805
imp 669 6206
all 6207
all 6208
imp 6209 89
all 6210
imp 6211 89
imp 4491 6212
imp 446 6213
imp 358 6214
all 6215
all 6216
spec 818 127 1710
spec 6217 112 6218
spec 6198 17 6219
spec 6183 1 6220
mp 358 6221 1710
mp 6116 6222 1710
= 1273 6117
imp 6224 89
all 6225
imp 6226 89
= 1421 6131
imp 6228 89
all 6229
imp 6230 89
imp 6136 1963
imp 6231 6232
= 1538 17
imp 6234 89
all 6235
imp 6236 89
imp 108 6187
imp 6237 6238
all 6239
spec 125 127 1710
spec 6240 3681 6241
spec 6233 1 6242
= 3681 3681
spec 6225 5 1710
refl 3681
law 6246
mp 6244 6245 6247
intro 6248
mp 6227 6243 6249
mp 6122 6250 1710
mp 6170 6223 6251
imp 5419 268
imp 1198 6253
all 6254
all 6255
imp 6256 89
imp 2193 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
* 719 112
s 6266
= 718 6267
imp 6268 89
all 6269
imp 6270 89
* 1 6267
+ 6272 127
= 5 6273
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
imp 6271 6278
imp 6279 89
= 127 5051
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
imp 5049 6285
imp 6286 89
= 112 5051
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
imp 5049 6292
imp 6293 89
imp 6287 6294
imp 1045 6295
all 6296
all 6297
imp 6298 89
imp 6280 6299
imp 6300 89
imp 6301 89
all 6302
imp 1329 574
imp 358 6304
all 6305
imp 1488 655
imp 358 6307
all 6308
* 923 127
s 6310
= 169 6311
imp 6312 89
all 6313
imp 6314 89
* 1 6311
+ 6316 17
= 5 6317
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
imp 6315 6322
imp 6323 89
= 378 678
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
imp 675 6329
imp 6330 89
imp 6331 692
imp 1198 6332
all 6333
all 6334
imp 6335 89
imp 6324 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
imp 326 6341
imp 6309 6342
imp 651 6343
imp 326 526
imp 358 6345
all 6346
= 5 4621
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 4620 6352
imp 6353 89
= 249 827
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
imp 825 6359
imp 6360 89
= 112 827
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
imp 825 6366
imp 6367 89
imp 6361 6368
imp 669 6369
all 6370
all 6371
imp 6372 89
imp 6354 6373
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
imp 522 6378
imp 6347 6379
imp 518 6380
all 6381
spec 708 1 1710
spec 707 5 6383
spec 6382 112 6384
spec 6344 17 6385
mp 226 6386 1710
mp 6306 6387 1710
= 6132 17
imp 6389 89
all 6390
imp 6391 89
= 113 6131
imp 6393 89
all 6394
imp 6395 89
+ 676 127
= 128 6397
imp 6398 89
all 6399
imp 6400 89
+ 6397 1
= 6402 5
imp 6403 89
all 6404
imp 6405 89
imp 6406 790
imp 6401 6407
= 1273 17
imp 6409 89
all 6410
imp 6411 89
imp 108 6170
imp 6412 6413
all 6414
spec 125 17 1710
spec 6415 6117 6416
spec 6408 5 6417
+ 17 378
= 6419 6117
spec 6394 378 1710
spec 3629 378 3630
mp 6420 6421 6422
intro 6423
mp 6396 6418 6424
mp 6392 6425 1710
mp 117 6388 6426
= 1489 1459
imp 6428 89
all 6429
imp 6430 89
+ 1464 249
= 17 6432
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
imp 6431 6437
imp 6438 89
imp 5442 268
imp 1436 6440
all 6441
all 6442
imp 6443 89
imp 6439 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
spec 6450 1 1710
imp 867 6294
imp 1045 6454
all 6455
all 6456
imp 6457 89
imp 6280 6458
imp 6459 89
spec 6260 17 1710
mp 6280 1710 1710
= 378 5341
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
imp 5339 6467
imp 6468 89
= 127 5341
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
imp 5339 6474
imp 6475 89
imp 6469 6476
imp 4487 6477
= 378 827
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
imp 825 6483
imp 6484 89
imp 6361 6485
imp 1436 6486
all 6487
spec 6488 5 1710
spec 6478 1 6489
mp 1045 6490 1710
* 293 858
s 6492
= 7 6493
imp 6494 89
all 6495
imp 6496 89
* 1 6493
+ 6498 5
= 1282 6499
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
imp 6497 6504
imp 6505 89
imp 6506 6469
imp 4487 6507
imp 5442 6361
imp 1436 6509
all 6510
spec 6511 5 1710
spec 6508 1 6512
mp 1045 6513 1710
mp 867 6514 1710
mp 6287 6491 6515
intro 6516
intro 6517
gen 6518
gen 6519
mp 6457 6462 6520
intro 6521
mp 6460 6461 6522
intro 6523
mp 6262 6453 6524
intro 6525
intro 6526
mp 6298 1710 1710
intro 6528
intro 6529
mp 6300 1710 6530
intro 6531
dne 6532
mp 6298 6527 6533
intro 6534
intro 6462
intro 6536
mp 6300 1710 6537
intro 6538
dne 6539
mp 6280 6535 6540
intro 6541
mp 6301 6542 1710
mp 6452 1710 6543
intro 6544
gen 6545
mp 6303 6427 6546
intro 6547
dne 6548
mp 6265 1710 6549
intro 6550
gen 6551
mp 6166 6252 6552
intro 6553
dne 6554
intro 6555
mp 6122 1710 1710
intro 6557
intro 6558
mp 6124 1710 6559
intro 6560
dne 6561
mp 6122 6556 6562
intro 6563
mp 6116 1710 1710
intro 6565
intro 6566
mp 6124 1710 6567
intro 6568
dne 6569
mp 6116 6564 6570
intro 6571
mp 6125 1710 1710
intro 6573
intro 6574
mp 6127 1710 6575
intro 6576
dne 6577
mp 6125 6572 6578
intro 6579
mp 358 1710 1710
intro 6581
intro 6582
mp 6127 1710 6583
intro 6584
dne 6585
mp 358 6580 6586
intro 6587
mp 6128 6588 1710
mp 6160 1710 6589
intro 6590
gen 6591
mp 6130 6147 6592
intro 6593
dne 6594
gen 6595
gen 6596
gen 6597
gen 6598
mp 851 6113 6599
intro 6600
= 169 127
imp 6602 89
all 6603
imp 6604 89
imp 834 6294
imp 6605 6606
all 6607
all 6608
imp 6609 89
all 6610
imp 6611 89
imp 326 6612
all 6613
spec 6613 5 1710
mp 1381 6615 1738
intro 6616
= 169 295
imp 6618 89
all 6619
imp 6620 89
imp 6621 6606
all 6622
all 6623
imp 6624 89
all 6625
imp 6626 89
imp 581 6627
imp 6613 6628
all 6629
= 2 17
imp 6631 89
all 6632
imp 6633 89
imp 377 806
all 6635
all 6636
imp 6637 89
all 6638
imp 6639 89
imp 6634 6640
ind 6613
= 0 261
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
imp 259 6647
imp 6648 89
imp 5058 6649
imp 377 6650
all 6651
all 6652
spec 6638 0 1710
= 169 17
imp 6655 89
all 6656
imp 6657 89
spec 181 5 1710
= 294 0
imp 6660 89
all 6661
imp 6662 89
imp 97 4495
imp 6663 6664
spec 4508 0 4509
spec 6665 5 6666
mp 377 6667 1710
spec 97 5 1710
mp 6634 6668 6669
mp 6658 6659 6670
intro 6671
dne 6672
intro 6673
intro 6674
gen 6675
gen 6676
mp 6653 6654 6677
intro 6678
intro 6679
mp 6641 6642 6680
mp 326 1710 1710
= 169 719
imp 6683 89
all 6684
imp 6685 89
imp 867 692
imp 6686 6687
all 6688
all 6689
imp 6690 89
all 6691
imp 6692 89
imp 5348 89
all 6694
imp 834 89
all 6696
imp 6697 89
= 858 261
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
imp 259 6703
imp 6704 89
imp 6705 89
all 6706
imp 6707 89
all 6708
spec 494 378 1710
spec 6709 127 6710
spec 6698 5 6711
imp 5419 6368
imp 927 6713
all 6714
all 6715
imp 6716 89
all 6717
imp 6718 89
* 295 378
s 6720
= 169 6721
imp 6722 89
all 6723
imp 6724 89
* 1 6721
+ 6726 17
= 5 6727
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
imp 6725 6732
imp 6733 89
imp 6485 6368
imp 253 6735
all 6736
all 6737
imp 6738 89
imp 6734 6739
imp 6740 89
imp 6741 89
all 6742
= 59 249
imp 6744 89
all 6745
imp 6746 89
imp 1329 6747
imp 358 6748
all 6749
* 719 249
s 6751
= 169 6752
imp 6753 89
all 6754
imp 6755 89
* 1 6752
+ 6757 17
= 5 6758
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
imp 6756 6763
imp 6764 89
= 249 860
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
imp 857 6770
imp 6771 89
= 112 860
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
imp 857 6777
imp 6778 89
imp 6772 6779
imp 1045 6780
all 6781
all 6782
imp 6783 89
imp 6765 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 1329 6789
imp 6750 6790
imp 1259 6791
= 59 676
imp 6793 89
all 6794
imp 6795 89
imp 326 6796
imp 358 6797
all 6798
= 5 5940
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
imp 5939 6804
imp 6805 89
= 676 5412
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
imp 5410 6811
imp 6812 89
= 112 5412
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
imp 5410 6818
imp 6819 89
imp 6813 6820
imp 669 6821
all 6822
all 6823
imp 6824 89
imp 6806 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
imp 1488 6830
imp 6799 6831
imp 1537 6832
all 6833
= 269 678
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
imp 675 6839
imp 6840 89
imp 6841 692
imp 669 6842
all 6843
all 6844
imp 6845 89
imp 665 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
imp 326 6851
imp 658 6852
imp 651 6853
all 6854
all 6855
spec 708 5 1710
spec 6856 112 6857
spec 6834 17 6858
spec 6792 1 6859
mp 518 6860 1710
imp 1584 6747
imp 358 6862
spec 6863 1 1710
mp 358 6864 1710
= 128 249
imp 6866 89
all 6867
imp 6868 89
imp 6170 108
imp 1826 6870
spec 125 1 1710
spec 124 112 6872
spec 6871 378 6873
mp 522 6874 1710
mp 6869 6875 1710
mp 1488 6865 6876
intro 6877
intro 6878
gen 6879
mp 529 6861 6880
= 1538 127
imp 6882 89
all 6883
imp 6884 89
imp 4491 108
imp 5559 6886
spec 124 249 6872
spec 6887 112 6888
* 295 676
s 6890
= 7 6891
imp 6892 89
all 6893
imp 6894 89
* 1 6891
+ 6896 5
= 269 6897
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
imp 6895 6902
imp 6903 89
imp 6904 1841
= 8 858
imp 6906 89
all 6907
imp 6908 89
imp 867 6909
all 6910
= 8 1282
imp 6912 89
all 6913
imp 6914 89
imp 5928 6915
all 6916
all 6917
spec 713 249 1710
spec 6918 378 6919
spec 6911 17 6920
spec 6905 1 6921
mp 5348 6922 1710
mp 1584 6889 6923
mp 6885 6924 1710
mp 522 6881 6925
imp 5442 6779
imp 2632 6927
all 6928
all 6929
imp 6930 89
all 6931
imp 6932 89
spec 6931 1 1710
= 5 378
imp 6935 89
= 294 676
imp 6937 89
all 6938
imp 6939 89
= 249 6041
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
imp 6040 6945
imp 6946 89
= 127 6041
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
imp 6040 6952
imp 6953 89
imp 6947 6954
imp 6940 6955
= 378 5412
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
imp 5410 6961
imp 6962 89
imp 6813 6963
imp 1198 6964
all 6965
spec 6966 5 1710
spec 6956 1 6967
mp 253 6968 1710
* 293 1282
s 6970
= 7 6971
imp 6972 89
all 6973
imp 6974 89
* 1 6971
+ 6976 5
= 1437 6977
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
imp 6975 6982
imp 6983 89
imp 6984 6947
imp 6940 6985
imp 5466 6813
imp 1198 6987
all 6988
spec 6989 5 1710
spec 6986 1 6990
mp 253 6991 1710
mp 5419 6992 1710
mp 6485 6969 6993
intro 6994
= 25 249
imp 6996 89
all 6997
imp 6998 89
spec 5562 378 5563
spec 5569 378 5570
mp 927 7001 1710
mp 6999 7000 7002
mp 6936 7003 1710
mp 253 6995 7004
mp 6368 1710 7005
intro 7006
* 6 269
s 7008
= 169 7009
imp 7010 89
all 7011
imp 7012 89
* 1 7009
+ 7014 17
= 127 7015
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
imp 7013 7020
imp 7021 89
subst 2712 5 378 1710 2720
* 923 858
s 7024
= 7 7025
imp 7026 89
all 7027
imp 7028 89
* 1 7025
+ 7030 5
= 1282 7031
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
imp 7029 7036
imp 7037 89
* 1457 269
s 7039
= 7 7040
imp 7041 89
all 7042
imp 7043 89
* 1 7040
+ 7045 5
= 127 7046
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
imp 7044 7051
imp 7052 89
= 718 7025
imp 7054 89
all 7055
imp 7056 89
+ 7030 127
= 1282 7058
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
imp 7057 7063
imp 7064 89
* 1457 1282
s 7066
= 1330 7067
imp 7068 89
all 7069
imp 7070 89
* 1 7067
+ 7072 378
= 1437 7073
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
imp 7071 7078
imp 7079 89
= 7 7067
imp 7081 89
all 7082
imp 7083 89
+ 7072 5
= 1437 7085
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
imp 7084 7090
imp 7091 89
imp 7092 4184
imp 7080 7093
* 1782 1437
s 7095
= 169 7096
imp 7097 89
all 7098
imp 7099 89
* 1 7096
+ 7101 17
= 1550 7102
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
imp 7100 7107
imp 7108 89
= 7 7096
imp 7110 89
all 7111
imp 7112 89
+ 7101 5
= 1550 7114
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
imp 7113 7119
imp 7120 89
imp 7121 104
imp 7109 7122
all 7123
* 293 1550
s 7125
= 169 7126
imp 7127 89
all 7128
imp 7129 89
* 1 7126
+ 7131 17
= 1637 7132
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
imp 7130 7137
imp 7138 89
= 7 7126
imp 7140 89
all 7141
imp 7142 89
+ 7131 5
= 1637 7144
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
imp 7143 7149
imp 7150 89
imp 7151 104
imp 7139 7152
all 7153
all 7154
= 1881 620
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
imp 618 7160
imp 7161 89
= 1881 772
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
imp 771 7167
imp 7168 89
imp 7169 104
imp 7162 7170
all 7171
all 7172
all 7173
spec 785 858 1710
spec 7174 269 7175
spec 7155 378 7176
spec 7124 112 7177
spec 7094 1 7178
mp 7065 7179 1710
mp 7038 7180 1710
subst 7053 112 1 7181 1710
intro 7182
* 6 1282
s 7184
= 169 7185
imp 7186 89
all 7187
imp 7188 89
* 1 7185
+ 7190 17
= 1437 7191
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
imp 7189 7196
imp 7197 89
= 1 249
refl 378
law 7200
subst 7199 378 5 7023 7201
subst 7198 5 378 7202 1710
mp 7038 7183 7203
subst 7022 378 5 7023 7204
mp 6368 1710 7205
intro 7206
mp 6936 7007 7207
intro 7208
dne 7209
intro 7210
intro 7211
gen 7212
gen 7213
mp 6716 6934 7214
intro 7215
intro 7216
mp 6738 1710 1710
intro 7218
intro 7219
mp 6740 1710 7220
intro 7221
dne 7222
mp 6738 7217 7223
intro 7224
mp 6734 1710 1710
intro 7226
intro 7227
mp 6740 1710 7228
intro 7229
dne 7230
mp 6734 7225 7231
intro 7232
mp 6741 7233 1710
mp 6933 1710 7234
intro 7235
gen 7236
mp 6743 6926 7237
intro 7238
dne 7239
mp 6719 1710 7240
intro 7241
gen 7242
mp 6695 6712 7243
intro 7244
dne 7245
mp 6693 1710 7246
intro 7247
gen 7248
mp 6611 6682 7249
intro 7250
dne 7251
intro 7252
= 25 168
imp 7254 89
all 7255
imp 7256 89
imp 186 108
imp 7257 7258
spec 124 193 6872
spec 7259 17 7260
spec 102 1 1710
mp 102 7261 7262
mp 581 7263 1710
mp 326 7253 7264
intro 7265
intro 7266
gen 7267
mp 6630 6681 7268
mp 6614 6617 7269
intro 7270
intro 7271
intro 7272
gen 7273
gen 7274
gen 7275
gen 7276
mp 819 6601 7277
intro 7278
+ 628 5
= 7280 378
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
imp 771 7285
imp 7286 89
+ 628 17
= 7288 378
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
imp 618 7293
imp 7294 89
= 294 6721
imp 7296 89
all 7297
imp 7298 89
* 6721 1
+ 7300 112
= 7301 249
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
imp 7299 7306
imp 7307 89
= 7 6721
imp 7309 89
all 7310
imp 7311 89
+ 7300 5
= 7313 249
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
imp 7312 7318
imp 7319 89
imp 7320 3987
imp 7308 7321
* 6752 1
+ 7323 17
= 7324 676
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
imp 6756 7329
imp 7330 89
= 7 6752
imp 7332 89
all 7333
imp 7334 89
+ 7323 5
= 7336 676
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
imp 7335 7341
imp 7342 89
imp 7343 104
imp 7331 7344
all 7345
= 742 269
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
imp 741 7351
imp 7352 89
= 463 269
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
imp 461 7358
imp 7359 89
imp 7360 104
imp 7353 7361
all 7362
all 7363
spec 761 127 1710
spec 7364 254 7365
spec 7346 5 7366
spec 7322 1 7367
+ 6726 5
= 249 7369
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
imp 7312 7374
imp 7375 89
imp 7376 7320
* 671 1
+ 7378 5
= 7379 676
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
imp 675 7384
imp 7385 89
imp 685 7386
all 7387
= 269 261
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
imp 259 7393
imp 7394 89
= 477 269
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
imp 259 7400
imp 7401 89
imp 7395 7402
all 7403
all 7404
spec 766 127 1710
spec 7405 112 7406
spec 7388 17 7407
spec 7377 5 7408
mp 627 7409 1710
mp 7295 7368 7410
spec 7377 1 7408
mp 779 7412 1710
mp 7287 7411 7413
intro 7414
intro 7415
gen 7416
gen 7417
gen 7418
gen 7419
gen 7420
mp 786 7279 7421
intro 7422
mp 259 1710 1710
intro 7424
intro 7425
mp 267 1710 7426
intro 7427
dne 7428
mp 259 1710 7429
mp 265 1710 1710
intro 7431
intro 7432
mp 267 1710 7433
intro 7434
dne 7435
spec 7290 1 1710
* 586 5
+ 7438 17
= 7439 1
= 1 378
refl 127
law 7442
subst 7441 127 261 1710 7443
= 7439 42
= 628 619
spec 66 255 1710
spec 7446 1 7447
refl 477
law 7449
subst 7445 476 260 7448 7450
subst 7440 261 127 7444 7451
mp 478 7437 7452
intro 7453
mp 7292 1710 7454
intro 7455
gen 7456
mp 264 7436 7457
intro 7458
dne 7459
mp 481 7430 7460
intro 7461
intro 7462
gen 7463
gen 7464
gen 7465
gen 7466
mp 767 7423 7467
intro 7468
imp 728 89
all 7470
+ 296 17
= 724 7472
+ 1 127
= 7474 3628
= 127 112
imp 7475 7476
= 3607 13
= 378 5
imp 7478 7479
all 7480
spec 46 112 1710
spec 7481 17 7482
spec 7477 296 7483
+ 4298 127
= 7485 1
= 249 1
* 719 1
+ 7488 112
+ 4298 112
= 7489 7490
imp 326 3987
imp 121 7492
spec 214 5 1710
spec 7493 1 7494
= 294 719
imp 7496 89
all 7497
imp 7498 89
= 718 923
imp 7500 89
all 7501
imp 7502 89
+ 1049 112
= 7504 249
+ 7488 127
= 7506 249
imp 7507 204
imp 7505 7508
imp 7503 7509
= 1330 1457
imp 7511 89
all 7512
imp 7513 89
+ 1202 127
= 7515 676
* 923 1
+ 7517 378
= 7518 676
imp 7519 204
imp 7516 7520
imp 7514 7521
all 7522
= 1489 1782
imp 7524 89
all 7525
imp 7526 89
+ 1458 378
= 7528 269
* 1457 1
+ 7530 17
= 7531 269
imp 7532 204
imp 7529 7533
imp 7527 7534
all 7535
all 7536
= 718 2498
imp 7538 89
all 7539
imp 7540 89
+ 1783 112
= 7542 858
* 1782 1
+ 7544 17
= 7545 858
imp 7546 204
imp 7543 7547
imp 7541 7548
all 7549
all 7550
all 7551
= 724 1282
= 727 1282
imp 7554 204
imp 7553 7555
imp 723 7556
all 7557
all 7558
all 7559
all 7560
spec 736 378 1710
spec 7561 127 7562
spec 7552 17 7563
spec 7537 112 7564
spec 7523 1 7565
spec 7510 5 7566
mp 7499 7567 1710
mp 728 7568 1710
mp 725 7569 1710
mp 108 7495 7570
= 1330 923
imp 7572 89
all 7573
imp 7574 89
= 7485 249
= 7489 249
imp 7577 326
imp 7576 7578
imp 7575 7579
= 1489 1457
imp 7581 89
all 7582
imp 7583 89
+ 1202 378
= 7585 676
+ 7517 127
= 7587 676
imp 7588 204
imp 7586 7589
imp 7584 7590
all 7591
= 1585 1782
imp 7593 89
all 7594
imp 7595 89
+ 1458 249
= 7597 269
imp 7598 7533
imp 7596 7599
all 7600
all 7601
spec 7552 112 7563
spec 7602 17 7603
spec 7592 5 7604
spec 7580 1 7605
mp 723 7606 1710
mp 725 7607 1710
mp 728 7608 1710
mp 204 7571 7609
subst 2712 5 1 7610 2720
subst 1980 1 5 7611 2099
refl 7472
law 7613
subst 7491 5 1 7612 7614
= 1 7504
refl 727
law 7617
subst 7616 727 378 1710 7618
subst 7487 727 7472 7615 7619
subst 7486 378 7472 7620 1710
mp 7473 7484 7621
mp 4183 1710 7622
intro 7623
gen 7624
mp 7471 1710 7625
intro 7626
dne 7627
mp 37 1710 7628
intro 7629
gen 7630
mp 745 1710 7631
intro 7632
dne 7633
intro 7634
mp 753 1710 1710
intro 7636
intro 7637
mp 755 1710 7638
intro 7639
dne 7640
mp 753 7635 7641
intro 7642
mp 461 1710 1710
intro 7644
intro 7645
mp 755 1710 7646
intro 7647
dne 7648
mp 461 7643 7649
intro 7650
mp 756 7651 1710
intro 7652
mp 746 1710 1710
intro 7654
intro 7655
mp 748 1710 7656
intro 7657
dne 7658
mp 746 7653 7659
intro 7660
mp 741 1710 1710
intro 7662
intro 7663
mp 748 1710 7664
intro 7665
dne 7666
mp 741 7661 7667
intro 7668
mp 749 7669 1710
intro 7670
intro 7671
gen 7672
gen 7673
gen 7674
gen 7675
mp 762 7469 7676
intro 7677
s 7485
+ 7679 1
= 7680 7485
imp 7681 89
all 7682
imp 7683 89
spec 181 724 1710
+ 7504 1
= 7686 7485
imp 7687 89
all 7688
imp 7689 89
= 7680 7504
imp 7691 89
all 7692
imp 7693 89
+ 4666 378
s 7695
+ 7696 1
* 923 17
+ 7698 127
= 7697 7699
imp 7700 89
all 7701
imp 7702 89
+ 7699 1
= 7704 5
imp 7705 89
all 7706
imp 7707 89
= 7697 5
imp 7709 89
all 7710
imp 7711 89
imp 7708 7712
imp 7703 7713
* 1457 127
+ 7715 249
s 7716
+ 7717 1
= 7718 17
imp 7719 89
all 7720
imp 7721 89
= 7718 5
imp 7723 89
all 7724
imp 7725 89
imp 108 7726
imp 7722 7727
all 7728
s 724
spec 125 7730 1710
spec 7729 727 7731
spec 7714 724 7732
+ 4298 719
+ 7734 1
= 7735 7504
imp 7736 89
all 7737
imp 7738 89
= 7680 7734
imp 7740 89
all 7741
imp 7742 89
+ 4666 923
= 7697 7744
imp 7745 89
all 7746
imp 7747 89
+ 7744 1
= 7749 5
imp 7750 89
all 7751
imp 7752 89
imp 7753 7712
imp 7748 7754
+ 296 295
spec 7729 7756 7731
spec 7755 727 7757
+ 4298 295
+ 7759 1
= 7760 7734
imp 7761 89
all 7762
imp 7763 89
= 7680 7759
imp 7765 89
all 7766
imp 7767 89
+ 4666 719
= 7697 7769
imp 7770 89
all 7771
imp 7772 89
+ 7769 1
= 7774 5
imp 7775 89
all 7776
imp 7777 89
imp 7778 7712
imp 7773 7779
+ 296 293
spec 7729 7781 7731
spec 7780 7756 7782
= 7730 7781
= 7679 1
imp 7785 7712
spec 110 7730 1710
spec 7786 7781 7787
= 1 7759
addS 296 112
law 7790
refl 7781
law 7792
subst 7789 7781 7730 7791 7793
mp 7784 7788 7794
mp 7768 7783 7795
+ 4298 1
= 7797 4298
imp 7798 89
all 7799
imp 7800 89
+ 4666 1
= 7802 4666
imp 7803 89
all 7804
imp 7805 89
= 1330 5
imp 7807 89
all 7808
imp 7809 89
+ 4666 5
= 7774 7811
imp 7812 89
all 7813
imp 7814 89
imp 7810 7815
imp 7806 7816
+ 7715 1
= 7818 7715
imp 7819 89
all 7820
imp 7821 89
+ 7715 17
+ 7823 1
+ 7715 5
= 7824 7825
imp 7826 89
all 7827
imp 7828 89
imp 108 7829
imp 7822 7830
all 7831
+ 5741 1
= 7833 112
imp 7834 89
all 7835
imp 7836 89
+ 5741 17
+ 7838 1
= 7839 135
imp 7840 89
all 7841
imp 7842 89
imp 108 7843
imp 7837 7844
all 7845
all 7846
spec 144 296 1710
spec 7847 296 7848
spec 7832 293 7849
spec 7817 295 7850
spec 92 296 1710
mp 7801 7851 7852
mp 723 7853 1710
mp 7764 7796 7854
mp 7743 7758 7855
+ 1049 1
= 7857 7504
imp 7858 89
all 7859
imp 7860 89
= 7735 1049
imp 7862 89
all 7863
imp 7864 89
= 7749 7698
imp 7866 89
all 7867
imp 7868 89
+ 7698 1
= 7870 5
imp 7871 89
all 7872
imp 7873 89
imp 7874 7753
imp 7869 7875
+ 7715 1457
+ 7877 1
= 7878 17
imp 7879 89
all 7880
imp 7881 89
= 7878 5
imp 7883 89
all 7884
imp 7885 89
imp 108 7886
imp 7882 7887
all 7888
spec 125 7756 1710
spec 7889 726 7890
spec 7876 727 7891
* 719 168
+ 7893 1
= 7894 1049
imp 7895 89
all 7896
imp 7897 89
= 7735 7893
imp 7899 89
all 7900
imp 7901 89
* 923 293
= 7749 7903
imp 7904 89
all 7905
imp 7906 89
+ 7903 1
= 7908 5
imp 7909 89
all 7910
imp 7911 89
imp 7912 7753
imp 7907 7913
* 295 6
spec 7889 7915 7890
spec 7914 726 7916
= 7756 7915
= 7734 1
imp 7919 7753
spec 110 7756 1710
spec 7920 7915 7921
= 1 7893
mulS 295 5
law 7924
refl 7915
law 7926
subst 7923 7915 7756 7925 7927
mp 7918 7922 7928
mp 7902 7917 7929
= 7908 1202
imp 7931 89
all 7932
imp 7933 89
imp 4495 7934
imp 4665 7935
= 1585 1457
imp 7937 89
all 7938
imp 7939 89
* 1457 17
+ 7941 1
= 7942 1458
imp 7943 89
all 7944
imp 7945 89
imp 108 7946
imp 7940 7947
all 7948
= 1842 112
imp 7950 89
all 7951
imp 7952 89
* 1782 17
+ 7954 1
= 7955 148
imp 7956 89
all 7957
imp 7958 89
imp 108 7959
imp 7953 7960
all 7961
all 7962
spec 157 295 1710
spec 7963 295 7964
spec 7949 6 7965
spec 7936 1 7966
mp 4661 7967 4699
mp 186 7968 1710
mp 7898 7930 7969
mp 7865 7892 7970
= 727 727
spec 7859 17 1710
mp 7972 7973 7618
intro 7974
mp 7861 7971 7975
mp 7739 7856 7976
mp 7694 7733 7977
= 727 724
= 7504 1
imp 7980 7708
spec 110 727 1710
spec 7981 724 7982
= 1 7485
refl 724
law 7985
subst 7984 724 378 1710 7986
subst 7980 378 724 7987 1710
mp 7979 7983 7988
mp 7690 7978 7989
mp 7684 7685 7990
intro 7991
imp 204 89
spec 716 1 1710
spec 715 5 7994
mp 7993 7995 1710
mp 186 7992 7996
intro 7997
dne 7998
intro 7999
intro 8000
intro 8001
gen 8002
gen 8003
gen 8004
gen 8005
gen 8006
gen 8007
mp 737 7678 8008
intro 8009
imp 1980 89
spec 210 1 1710
spec 209 5 8012
imp 447 326
spec 206 5 1710
spec 8014 1 8015
mp 200 8016 1710
mp 204 8013 8017
imp 3987 121
spec 110 5 1710
spec 8019 1 8020
subst 1980 1 5 1710 2099
mp 104 8021 8022
mp 108 1710 8023
intro 8024
mp 8011 8018 8025
intro 8026
gen 8027
gen 8028
mp 717 8010 8029
intro 8030
+ 5 260
= 8032 127
spec 1824 260 1710
* 5 586
+ 17 8035
= 8036 1
= 25 42
spec 15 5 1710
spec 8038 260 8039
subst 8037 261 127 7444 8040
mp 8033 8034 8041
intro 8042
mp 1826 1710 8043
intro 8044
gen 8045
mp 264 7436 8046
intro 8047
dne 8048
intro 8049
gen 8050
gen 8051
gen 8052
gen 8053
mp 714 8031 8054
intro 8055
= 7 127
imp 8057 89
all 8058
imp 8059 89
* 6 378
s 8061
* 8062 1
* 6721 17
s 8064
= 8063 8065
imp 8066 89
all 8067
imp 8068 89
imp 8060 8069
all 8070
imp 8071 89
all 8072
imp 204 526
imp 358 8074
all 8075
* 6 249
s 8077
* 8078 1
* 5335 17
s 8080
= 8079 8081
imp 8082 89
all 8083
imp 8084 89
imp 581 8085
all 8086
imp 8087 89
all 8088
imp 8089 89
imp 8076 8090
imp 518 8091
spec 600 17 1710
spec 8092 5 8093
mp 651 8094 1710
mp 658 8095 1710
+ 6726 112
= 5 8097
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
imp 7299 8102
imp 8103 89
imp 834 6368
imp 253 8105
all 8106
all 8107
imp 8108 89
imp 8104 8109
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
s 7438
* 585 378
+ 8116 17
* 8115 8117
+ 378 8118
= 8119 620
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
imp 618 8124
imp 8125 89
* 6752 112
s 8127
* 6751 676
+ 8129 127
* 8128 8130
+ 676 8131
= 8132 678
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
imp 675 8137
imp 8138 89
imp 685 8139
imp 669 8140
all 8141
all 8142
imp 8143 89
imp 8126 8144
imp 8145 89
s 476
* 254 127
+ 8148 5
* 8147 8149
+ 127 8150
spec 8112 8151 1710
= 25 585
imp 8153 89
all 8154
imp 8155 89
imp 121 5568
spec 175 5 1710
spec 8157 254 8158
= 128 585
imp 8160 89
all 8161
imp 8162 89
= 113 378
imp 8164 89
all 8165
imp 8166 89
imp 6170 121
imp 8167 8168
spec 2160 112 2161
spec 8169 254 8170
mp 1514 8171 1710
+ 5233 1
= 8173 585
imp 8174 89
all 8175
imp 8176 89
= 128 5233
imp 8178 89
all 8179
imp 8180 89
* 51 378
= 1273 8182
imp 8183 89
all 8184
imp 8185 89
+ 8182 1
= 8187 5
imp 8188 89
all 8189
imp 8190 89
imp 8191 6170
imp 8186 8192
= 1421 17
imp 8194 89
all 8195
imp 8196 89
imp 108 1963
imp 8197 8198
all 8199
spec 125 112 1710
spec 8200 4794 8201
spec 8193 254 8202
= 112 4794
imp 4184 6170
spec 110 112 1710
spec 8205 4794 8206
= 1 5233
spec 56 112 1710
refl 4794
law 8210
subst 8208 4794 112 8209 8211
mp 8204 8207 8212
mp 8181 8203 8213
= 128 127
imp 8215 89
all 8216
imp 8217 89
= 222 293
imp 8219 89
all 8220
imp 8221 89
= 222 295
imp 8223 89
all 8224
imp 8225 89
= 8187 296
imp 8227 89
all 8228
imp 8229 89
imp 6170 8230
imp 8226 8231
= 222 719
imp 8233 89
all 8234
imp 8235 89
+ 4384 1
= 8237 1049
imp 8238 89
all 8239
imp 8240 89
imp 108 8241
imp 8236 8242
all 8243
= 8237 148
imp 8245 89
all 8246
imp 8247 89
imp 108 8248
imp 651 8249
all 8250
all 8251
spec 157 51 1710
spec 8252 168 8253
spec 8244 112 8254
spec 8232 112 8255
spec 414 17 1710
mp 8222 8256 8257
spec 92 112 1710
mp 8218 8258 8259
mp 8177 8214 8260
mp 8163 8172 8261
mp 8156 8159 8262
mp 618 1710 8263
* 1 8149
+ 8265 127
* 8266 255
+ 8267 5
= 8151 8268
spec 8121 8266 1710
s 628
* 8271 8117
+ 378 8272
* 1 8117
+ 8274 378
* 8275 586
+ 8276 17
= 8273 8277
s 7300
* 6720 249
+ 8280 5
* 8279 8281
+ 249 8282
* 1 8281
+ 8284 249
* 8285 6721
+ 8286 5
= 8283 8287
all 8288
s 7323
* 6751 17
+ 8291 5
* 8290 8292
+ 17 8293
* 1 8292
+ 8295 17
* 8296 6752
+ 8297 5
= 8294 8298
all 8299
all 8300
spec 613 254 1710
spec 8301 127 8302
spec 8289 5 8303
spec 8278 1 8304
mp 8269 8270 8305
intro 8306
mp 8123 8264 8307
intro 8308
mp 8126 1710 8309
= 7378 8131
imp 8311 89
all 8312
imp 8313 89
* 5903 1
= 8315 5
imp 8316 89
all 8317
imp 8318 89
+ 269 5
= 8320 5940
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
imp 5939 8325
imp 8326 89
imp 8319 8327
imp 5947 8328
+ 8280 112
* 8065 8330
= 169 5949
imp 8332 89
all 8333
imp 8334 89
+ 5954 17
= 858 8336
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
imp 8335 8341
imp 8342 89
* 5949 1
= 8344 5
imp 8345 89
all 8346
imp 8347 89
+ 858 5
= 8349 8336
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
imp 8335 8354
imp 8355 89
imp 8348 8356
imp 8343 8357
all 8358
= 169 6493
imp 8360 89
all 8361
imp 8362 89
+ 6498 17
= 1282 8364
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
imp 8363 8369
imp 8370 89
* 6493 1
= 8372 5
imp 8373 89
all 8374
imp 8375 89
+ 1282 5
= 8377 8364
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
imp 8363 8382
imp 8383 89
imp 8376 8384
imp 8371 8385
all 8386
all 8387
= 1437 620
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
imp 618 8393
imp 8394 89
+ 1437 5
= 8396 620
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
imp 618 8401
imp 8402 89
imp 632 8403
imp 8395 8404
all 8405
all 8406
all 8407
spec 646 249 1710
spec 8408 378 8409
spec 8388 5 8410
spec 8359 1 8411
spec 8329 8331 8412
mp 685 8413 1710
= 7378 8128
imp 8415 89
all 8416
imp 8417 89
* 923 676
s 8419
* 8420 127
s 8421
= 8315 8422
imp 8423 89
all 8424
imp 8425 89
* 8422 5
= 8315 8427
imp 8428 89
all 8429
imp 8430 89
imp 8426 8431
= 8344 17
imp 8433 89
all 8434
imp 8435 89
= 8344 69
imp 8437 89
all 8438
imp 8439 89
imp 8436 8440
all 8441
spec 435 8062 1710
spec 8442 8065 8443
spec 8432 8330 8444
* 6 676
s 8446
* 8447 1
= 8448 8422
imp 8449 89
all 8450
imp 8451 89
imp 1968 8452
spec 8453 5 1710
mp 669 8454 1710
mp 8418 8445 8455
mp 8314 8414 8456
intro 8457
intro 8458
gen 8459
gen 8460
mp 8143 8310 8461
intro 8462
mp 8146 8152 8463
intro 8464
mp 8114 1710 8465
intro 8466
gen 8467
mp 8073 8096 8468
intro 8469
dne 8470
intro 8471
intro 8472
intro 8473
gen 8474
gen 8475
gen 8476
gen 8477
mp 709 8056 8478
intro 8479
mp 618 1710 1710
intro 8481
intro 8482
mp 626 1710 8483
intro 8484
dne 8485
mp 618 1710 8486
mp 624 1710 1710
intro 8488
intro 8489
mp 626 1710 8490
intro 8491
dne 8492
+ 249 17
= 8494 8097
imp 8495 89
all 8496
imp 8497 89
= 7300 17
imp 8499 89
all 8500
+ 676 112
+ 6757 127
= 8502 8503
imp 8504 89
all 8505
imp 8506 89
* 8 6721
+ 8508 112
= 8494 8509
spec 8505 8 1710
* 18 6752
+ 8512 127
= 3628 8513
* 5 6721
+ 8515 112
= 1 676
refl 249
law 8518
subst 8517 249 8516 1710 8519
* 17 6752
+ 8521 127
+ 8522 1
= 8523 8513
* 6752 5
= 1 8525
refl 7300
law 8527
subst 8526 7300 17 1710 8528
subst 4187 17 7300 8529 4195
+ 8522 8525
= 8531 1
* 127 378
* 1 8533
* 5 8533
+ 379 112
+ 8535 8536
+ 5 8537
+ 2698 8538
+ 8534 8539
+ 1 8540
= 1 8513
= 8513 1
+ 8535 379
+ 5 8544
+ 2698 8545
+ 8534 8546
+ 1 8547
+ 8548 112
* 378 249
* 5 8550
* 17 8550
+ 8552 4185
+ 17 8553
+ 971 8554
+ 8551 8555
+ 5 8556
+ 8557 127
= 8558 1
+ 8547 112
+ 1 8560
+ 8556 127
+ 5 8562
= 8563 8
= 8562 1
+ 8546 112
+ 8534 8566
+ 8555 127
+ 8551 8568
+ 8551 1
= 8569 8570
= 8568 1
+ 8545 112
+ 2698 8573
+ 8554 127
+ 971 8575
+ 971 1
= 8576 8577
= 8575 1
+ 8544 112
+ 5 8580
+ 8553 127
+ 17 8582
= 8583 25
+ 8553 1
+ 4185 1
+ 8552 8586
= 8585 8587
* 249 676
* 112 8589
+ 8590 5
+ 8591 1
+ 8590 8
= 8592 8593
all 8594
spec 23 8535 1710
spec 8595 379 8596
spec 8588 112 8597
refl 8581
law 8599
subst 8584 8580 8537 8598 8600
+ 8554 1
+ 17 8585
= 8602 8603
+ 112 8
= 159 8605
all 8606
spec 23 5 1710
spec 8607 8544 8608
spec 8604 112 8609
subst 8579 8581 8538 8601 8610
refl 8574
law 8612
subst 8578 8573 8538 8611 8613
+ 8555 1
+ 971 8602
= 8615 8616
* 17 676
+ 8618 5
+ 8619 1
+ 8618 8
= 8620 8621
all 8622
spec 23 2698 1710
spec 8623 8545 8624
spec 8617 112 8625
subst 8572 8574 8539 8614 8626
refl 8567
law 8628
subst 8571 8566 8539 8627 8629
+ 8556 1
+ 8551 8615
= 8631 8632
* 17 8589
+ 8634 5
+ 8635 1
+ 8634 8
= 8636 8637
all 8638
spec 23 8534 1710
spec 8639 8546 8640
spec 8633 112 8641
subst 8565 8567 8540 8630 8642
refl 8561
law 8644
subst 8564 8560 8540 8643 8645
+ 8557 1
+ 5 8631
= 8647 8648
spec 23 1 1710
spec 22 8547 8650
spec 8649 112 8651
subst 8559 8561 8541 8646 8652
= 8513 7474
= 8512 1
+ 8533 378
+ 51 8656
* 13 8657
+ 5 17
+ 8550 249
+ 51 8660
* 8659 8661
= 8662 1
+ 8534 2698
+ 1 8664
+ 8665 8545
+ 8551 971
+ 5 8667
+ 8668 8554
= 8669 1
+ 8664 8545
+ 1 8671
+ 8667 8554
+ 5 8673
= 8674 8
+ 8667 1
+ 8551 8577
= 8676 8677
spec 8639 2698 8640
spec 8678 8545 8679
refl 8672
law 8681
subst 8675 8671 8547 8680 8682
+ 8668 1
+ 5 8676
= 8684 8685
spec 22 8664 8650
spec 8686 8545 8687
subst 8670 8672 8548 8683 8688
* 1 8657
* 5 8657
+ 8690 8691
* 5 8661
* 17 8661
+ 8693 8694
= 8695 1
+ 8665 8691
+ 8668 8694
= 8698 8684
= 8694 1
* 5 51
* 5 8656
+ 8701 8702
* 17 51
* 17 8660
+ 8704 8705
= 8706 1
+ 5 8702
+ 17 8705
= 8709 25
+ 8550 1
* 17 8711
+ 8552 70
= 8712 8713
* 112 8
+ 148 424
= 8715 8716
all 8717
spec 74 5 1710
spec 8718 8533 8719
spec 8714 378 8720
refl 8708
law 8722
subst 8710 8702 8544 8721 8723
+ 1 8705
= 8706 8725
refl 8703
law 8727
subst 8726 8701 5 3330 8728
subst 8707 8708 8545 8724 8729
* 17 222
+ 8704 70
= 8731 8732
spec 8718 51 8719
spec 8733 8656 8734
subst 8700 8703 8545 8730 8735
refl 8697
law 8737
subst 8699 8691 8545 8736 8738
+ 1 8694
= 8695 8740
= 8693 1
* 1 8656
+ 52 8743
* 5 8660
+ 8701 8745
= 8746 1
+ 1 8743
+ 5 8745
= 8749 8
* 5 8711
+ 8551 59
= 8751 8752
spec 74 1 1710
spec 73 8533 8754
spec 8753 378 8755
refl 8748
law 8757
subst 8750 8743 8664 8756 8758
+ 1 8745
= 8746 8760
spec 53 1 1710
refl 8744
law 8763
subst 8761 52 1 8762 8764
subst 8747 8748 8665 8759 8765
* 5 222
+ 8701 59
= 8767 8768
spec 73 51 8754
spec 8769 8656 8770
subst 8742 8744 8665 8766 8771
refl 8692
law 8773
subst 8741 8690 8665 8772 8774
subst 8696 8697 8666 8739 8775
* 8659 1
+ 59 70
= 8777 8778
spec 80 1 1710
spec 79 5 8780
spec 8779 8657 8781
subst 8663 8692 8666 8776 8782
subst 8663 8666 8548 8689 8783
* 13 6721
* 8659 6752
= 8786 8777
= 6752 1
+ 8656 51
+ 8660 51
= 8790 1
+ 51 378
+ 8533 8792
+ 8550 222
+ 51 8711
= 8794 8795
+ 8589 8
+ 8589 1
+ 5 8798
= 8797 8799
all 8800
spec 34 8533 1710
spec 8801 51 8802
spec 8796 378 8803
+ 8533 3671
+ 249 51
+ 8550 8806
= 8807 8711
+ 1 249
= 1421 8809
spec 15 378 1710
spec 8810 51 8811
refl 8805
law 8813
subst 8808 3671 8792 8812 8814
+ 8660 1
+ 8550 1421
= 8816 8817
+ 8589 5
+ 8819 1
= 8820 8797
all 8821
spec 23 8533 1710
spec 8822 378 8823
spec 8818 51 8824
subst 8791 8805 8793 8815 8825
subst 8791 8793 8657 8804 8826
s 8656
= 1 8790
+ 8656 0
s 8830
+ 8660 0
s 8832
= 8833 193
add0 8656
law 8835
refl 8831
law 8837
subst 8834 8830 8656 8836 8838
addS 8656 0
law 8840
subst 8791 8831 8828 8839 8841
refl 8789
law 8843
subst 8829 8789 8828 8842 8844
= 6752 193
= 6751 1
* 3657 378
* 8792 249
= 8849 1
+ 378 8533
spec 8810 8533 8811
+ 8182 8533
* 51 249
+ 8854 8550
+ 1 8550
= 8855 8856
spec 56 378 1710
refl 8853
law 8859
subst 8857 8182 378 8858 8860
* 8792 1
+ 55 2763
= 8862 8863
+ 51 5
* 8865 1
+ 55 59
= 8866 8867
all 8868
spec 80 51 1710
spec 8869 127 8870
spec 8864 378 8871
subst 8850 8853 8851 8861 8872
subst 8850 8851 8656 8852 8873
= 6751 3400
= 719 1
= 1 3671
= 3671 1
+ 127 0
s 8879
= 3255 193
add0 127
law 8882
refl 8880
law 8884
subst 8881 8879 127 8883 8885
addS 127 0
law 8887
subst 8878 8880 295 8886 8888
refl 3669
law 8890
subst 8877 3669 295 8889 8891
subst 8876 3669 3657 3674 8892
refl 6720
law 8894
subst 8875 295 3657 8893 8895
subst 8847 8848 8656 8874 8896
refl 6721
law 8898
subst 8846 6720 8656 8897 8899
subst 8788 8828 8789 8845 8900
subst 8788 8789 8657 8827 8901
refl 8785
law 8903
subst 8787 6721 8657 8902 8904
= 8512 6757
spec 8038 1 8039
refl 8508
law 8908
subst 8906 8 13 8907 8909
subst 8655 8785 8658 8905 8910
subst 8655 8658 8548 8784 8911
refl 8509
law 8913
subst 8654 8508 8548 8912 8914
subst 8543 8549 8541 8653 8915
subst 8542 8509 8541 8916 8914
+ 8538 8665
+ 4185 127
+ 8552 8919
+ 17 8920
+ 8921 8668
= 8922 1
+ 2698 8537
+ 8534 8924
+ 1 8925
+ 5 8926
+ 971 8920
+ 8551 8928
+ 5 8929
+ 17 8930
= 8931 1
+ 5 8925
+ 1 8933
+ 17 8929
+ 5 8935
= 8936 8
= 8935 1
+ 5 8924
+ 8534 8939
+ 17 8928
+ 8551 8941
= 8942 8570
+ 17 8577
+ 971 25
= 8944 8945
+ 5 113
= 8605 8947
all 8948
spec 34 5 1710
spec 8949 2698 8950
spec 8946 8537 8951
refl 8940
law 8953
subst 8943 8939 8539 8952 8954
+ 17 8570
+ 8551 25
= 8956 8957
spec 8949 8534 8950
spec 8958 8924 8959
subst 8938 8940 8540 8955 8960
refl 8934
law 8962
subst 8937 8933 8540 8961 8963
spec 8949 1 8950
spec 32 8925 8965
subst 8932 8934 8541 8964 8966
+ 8537 8665
+ 5 8968
+ 8920 8668
+ 17 8970
= 8971 25
= 8970 1
+ 2698 8536
+ 8534 8974
+ 1 8975
+ 8535 8976
+ 971 8919
+ 8551 8978
+ 5 8979
+ 8552 8980
= 8981 1
+ 8535 8975
+ 1 8983
+ 8552 8979
+ 5 8985
= 8986 8
= 8985 1
+ 8535 8974
+ 8534 8989
+ 8552 8978
+ 8551 8991
= 8992 8570
+ 8552 8577
+ 8552 1
+ 971 8995
= 8994 8996
+ 8590 1
+ 5 8998
= 8593 8999
all 9000
spec 34 8535 1710
spec 9001 2698 9002
spec 8997 8536 9003
refl 8990
law 9005
subst 8993 8989 8924 9004 9006
+ 8552 8570
+ 8551 8995
= 9008 9009
spec 9001 8534 9002
spec 9010 8974 9011
subst 8988 8990 8925 9007 9012
refl 8984
law 9014
subst 8987 8983 8925 9013 9015
+ 8552 8
+ 5 8995
= 9017 9018
spec 9001 1 9002
spec 9019 8975 9020
subst 8982 8984 8926 9016 9021
+ 8536 8665
+ 8535 9023
+ 8919 8668
+ 8552 9025
= 9026 8995
= 9025 1
+ 2698 112
+ 8534 9029
+ 1 9030
+ 379 9031
+ 971 127
+ 8551 9033
+ 5 9034
+ 4185 9035
= 9036 1
+ 379 9030
+ 1 9038
+ 4185 9034
+ 5 9040
= 9041 8
= 9040 1
+ 379 9029
+ 8534 9044
+ 4185 9033
+ 8551 9046
= 9047 8570
+ 4185 8577
+ 971 8586
= 9049 9050
+ 4945 8
+ 4945 1
+ 5 9053
= 9052 9054
all 9055
spec 34 379 1710
spec 9056 2698 9057
spec 9051 112 9058
refl 9045
law 9060
subst 9048 9044 8974 9059 9061
+ 4185 8570
+ 8551 8586
= 9063 9064
spec 9056 8534 9057
spec 9065 9029 9066
subst 9043 9045 8975 9062 9067
refl 9039
law 9069
subst 9042 9038 8975 9068 9070
+ 4185 8
+ 5 8586
= 9072 9073
spec 9056 1 9057
spec 9074 9030 9075
subst 9037 9039 8976 9071 9076
+ 112 8665
+ 379 9078
+ 127 8668
+ 4185 9080
= 9081 8586
= 9080 1
+ 112 8664
+ 1 9084
+ 127 8667
+ 5 9086
= 9087 8
= 9086 1
+ 112 2698
+ 8534 9090
+ 127 971
+ 8551 9092
= 9093 8570
= 128 7474
spec 15 112 1710
spec 9095 2698 9096
refl 9091
law 9098
subst 9094 9090 9029 9097 9099
+ 127 8570
+ 8551 128
= 9101 9102
+ 378 8
+ 5 1273
= 9104 9105
all 9106
spec 34 112 1710
spec 9107 8534 9108
spec 9103 2698 9109
subst 9089 9091 9030 9100 9110
refl 9085
law 9112
subst 9088 9084 9030 9111 9113
spec 9107 1 9108
spec 3664 8664 9115
subst 9083 9085 9031 9114 9116
refl 9079
law 9118
subst 9082 9078 9031 9117 9119
+ 8919 1
+ 4185 128
= 9121 9122
+ 4945 5
+ 9124 1
= 9125 9052
all 9126
spec 23 379 1710
spec 9127 112 9128
spec 9123 8665 9129
subst 9028 9079 9032 9120 9130
subst 9028 9032 8976 9077 9131
refl 9024
law 9133
subst 9027 9023 8976 9132 9134
+ 8920 1
+ 8552 9121
= 9136 9137
spec 8595 8536 8596
spec 9138 8665 9139
subst 8973 9024 8977 9135 9140
subst 8973 8977 8926 9022 9141
refl 8969
law 9143
subst 8972 8968 8926 9142 9144
+ 8921 1
+ 17 9136
= 9146 9147
spec 8607 8537 8608
spec 9148 8665 9149
subst 8923 8969 8927 9145 9150
subst 8923 8927 8541 8967 9151
+ 8538 7300
+ 8921 8525
= 9154 9146
= 8525 1
* 8657 1
* 8661 5
= 9158 1
* 8656 1
+ 55 9160
* 8660 5
+ 234 9162
= 9163 1
+ 1 9160
+ 5 9162
= 9166 8
= 9162 1
* 8533 1
+ 9169 2763
* 8550 5
* 249 5
+ 9171 9172
= 9173 1
+ 8534 2763
+ 8551 9172
= 9176 8570
* 249 1
= 9178 3400
spec 66 378 1710
spec 9179 1 9180
refl 9175
law 9182
subst 9177 2763 2698 9181 9183
+ 1 9172
= 9173 9185
= 9171 1
* 127 2698
* 378 971
= 9189 1
* 2675 378
* 379 1
* 5 2763
= 9192 9193
spec 85 127 3530
spec 9194 378 9195
* 2758 378
* 3544 249
= 9198 3400
= 2763 2698
spec 66 127 1710
spec 9200 1 9201
refl 9197
law 9203
subst 9199 2758 2675 9202 9204
= 1 9198
* 9172 1
* 249 59
= 9207 9208
all 9209
spec 86 127 1710
spec 9210 1 9211
spec 3547 378 9212
subst 9206 9197 9188 9213 9204
subst 9190 9197 9191 9205 9214
subst 9190 9191 8534 9196 9215
* 127 2763
* 378 9172
= 9218 2763
refl 9217
law 9220
subst 9219 2763 2698 9181 9221
* 8550 1
* 378 9178
= 9223 9224
spec 9210 378 9211
spec 9225 1 9226
subst 9187 9217 9188 9222 9227
subst 9187 9188 8534 9216 9228
refl 9170
law 9230
subst 9186 9169 8534 9229 9231
subst 9174 9175 8664 9184 9232
* 8660 1
+ 9223 9178
= 9234 9235
* 8819 1
* 8589 1
+ 9238 59
= 9237 9239
all 9240
spec 80 8533 1710
spec 9241 378 9242
spec 9236 1 9243
subst 9168 9170 8664 9233 9244
refl 9165
law 9246
subst 9167 9160 8664 9245 9247
+ 1 9162
= 9163 9249
spec 56 1 1710
refl 9161
law 9252
subst 9250 55 1 9251 9253
subst 9164 9165 8665 9248 9254
* 8661 1
+ 55 9234
= 9256 9257
spec 8869 8656 8870
spec 9258 1 9259
subst 9159 9161 8665 9255 9260
= 8525 64
subst 9262 6721 8657 8902 8528
subst 9156 9157 8665 9261 9263
refl 9153
law 9265
subst 9155 7300 8665 9264 9266
+ 1 8525
= 8531 9268
= 8522 1
= 8522 7474
= 8521 1
= 8521 70
refl 8515
law 9274
subst 9273 6721 8657 8902 9275
subst 9272 8691 8545 8736 9276
refl 8516
law 9278
subst 9271 8515 8545 9277 9279
subst 9270 8573 8538 8611 9280
+ 8516 7300
refl 9282
law 9283
subst 9269 8516 8538 9281 9284
subst 8532 9153 8918 9267 9285
subst 8532 8918 8541 9152 9286
subst 8532 8541 8509 8917 9287
subst 8524 7300 17 8530 9288
subst 8514 8516 249 8520 9289
mp 8510 8511 9290
intro 9291
mp 8507 1710 9292
intro 9293
gen 9294
mp 8501 1710 9295
intro 9296
dne 9297
mp 8498 1710 9298
intro 9299
gen 9300
mp 623 8493 9301
intro 9302
dne 9303
mp 637 8487 9304
intro 9305
intro 9306
intro 9307
gen 9308
gen 9309
gen 9310
gen 9311
gen 9312
mp 647 8480 9313
intro 9314
+ 3251 17
* 297 9316
+ 112 9317
= 9318 1
* 5 112
* 1 9320
* 17 112
* 1 9322
* 112 112
* 17 9324
* 1 9325
+ 17 9322
+ 5 9327
+ 9326 9328
+ 9323 9329
+ 9321 9330
+ 64 9331
* 5 9316
+ 9333 112
* 9334 295
+ 9335 17
= 1 9336
= 9336 1
+ 9326 9327
+ 9323 9339
+ 9321 9340
+ 64 9341
+ 9342 5
* 5 17
* 5 5084
* 112 127
* 5 9346
* 127 127
* 112 9348
* 5 9349
+ 112 9346
+ 9350 9351
+ 9347 9352
+ 9345 9353
+ 9344 9354
+ 9355 17
= 9356 1
+ 9341 5
+ 64 9358
+ 9354 17
+ 9344 9360
+ 9344 1
= 9361 9362
= 9360 1
+ 9340 5
+ 9321 9365
+ 9353 17
+ 9345 9367
+ 9345 1
= 9368 9369
= 9367 1
+ 9339 5
+ 9323 9372
+ 9352 17
+ 9347 9374
+ 9347 1
= 9375 9376
= 9374 1
+ 9327 5
+ 9326 9379
+ 9351 17
+ 9350 9381
+ 9350 1
= 9382 9383
= 9381 1
+ 5 9322
+ 17 9386
+ 112 25
+ 17 113
= 9388 9389
spec 3665 5 3666
spec 9390 9322 9391
+ 9322 5
+ 17 9393
+ 9346 17
+ 112 9395
= 9396 113
+ 9346 1
+ 1 9346
= 9398 9399
spec 15 9322 1710
spec 9400 5 9401
refl 9394
law 9403
subst 9397 9393 9386 9402 9404
+ 9351 1
+ 112 9398
= 9406 9407
spec 3684 9322 3685
spec 9408 5 9409
subst 9385 9394 9387 9405 9410
subst 9385 9387 9328 9392 9411
refl 9380
law 9413
subst 9384 9379 9328 9412 9414
+ 9352 1
+ 9350 9406
= 9416 9417
* 378 378
* 127 9419
* 17 9420
+ 9421 5
+ 9422 1
+ 9421 8
= 9423 9424
all 9425
spec 23 9326 1710
spec 9426 9327 9427
spec 9418 5 9428
subst 9378 9380 9329 9415 9429
refl 9373
law 9431
subst 9377 9372 9329 9430 9432
+ 9353 1
+ 9347 9416
= 9434 9435
* 17 8533
+ 9437 5
+ 9438 1
+ 9437 8
= 9439 9440
all 9441
spec 23 9323 1710
spec 9442 9339 9443
spec 9436 5 9444
subst 9371 9373 9330 9433 9445
refl 9366
law 9447
subst 9370 9365 9330 9446 9448
+ 9354 1
+ 9345 9434
= 9450 9451
* 17 931
+ 9453 5
+ 9454 1
+ 9453 8
= 9455 9456
all 9457
spec 23 9321 1710
spec 9458 9340 9459
spec 9452 5 9460
subst 9364 9366 9331 9449 9461
refl 9359
law 9463
subst 9363 9358 9331 9462 9464
+ 9355 1
+ 9344 9450
= 9466 9467
+ 9393 1
+ 9322 8
= 9469 9470
all 9471
spec 23 64 1710
spec 9472 9341 9473
spec 9468 5 9474
subst 9357 9359 9332 9465 9475
= 9336 42
= 9335 1
+ 9323 17
+ 64 9479
* 9480 3601
+ 9347 112
+ 9344 9482
* 9483 3657
= 9484 1
+ 64 9321
+ 9486 9340
+ 9344 9345
+ 9488 1
+ 9344 9369
= 9489 9490
spec 9472 9321 9473
spec 9491 9340 9492
* 64 3601
* 9479 3601
+ 9494 9495
* 9344 3657
* 9482 3657
+ 9497 9498
= 9499 1
+ 9486 9495
+ 9488 9498
= 9502 9489
= 9498 1
+ 9323 9326
+ 9505 9327
+ 9347 9350
+ 9507 1
+ 9347 9383
= 9508 9509
spec 9442 9326 9443
spec 9510 9327 9511
* 9323 3601
* 17 3601
+ 9513 9514
* 9347 3657
* 112 3657
+ 9516 9517
= 9518 1
+ 9505 9514
+ 9507 9517
= 9521 9508
= 9517 1
+ 8704 9322
* 112 51
+ 9525 9346
= 9526 9399
spec 53 17 1710
refl 9524
law 9529
subst 9527 8704 17 9528 9530
* 112 222
+ 9525 424
= 9532 9533
* 127 8
+ 2833 2758
= 9535 9536
all 9537
spec 74 17 1710
spec 9538 51 9539
spec 9534 112 9540
subst 9523 9524 9327 9531 9541
refl 9520
law 9543
subst 9522 9514 9327 9542 9544
+ 1 9517
= 9518 9546
= 9516 1
* 9323 51
* 9323 112
+ 9549 9550
* 9347 51
* 9347 127
+ 9552 9553
= 9554 1
+ 9323 9550
+ 9347 9553
= 9557 9376
= 9553 1
* 9322 112
* 1 9560
* 9346 127
* 5 9562
= 9563 59
* 9346 1
* 112 2758
= 9565 9566
all 3543
spec 86 17 1710
spec 9568 112 9569
spec 9567 112 9570
refl 9561
law 9572
subst 9564 9560 9325 9571 9573
* 9347 1
* 5 9565
= 9575 9576
spec 85 9322 3530
spec 9577 112 9578
subst 9559 9561 9326 9574 9579
refl 9556
law 9581
subst 9558 9550 9326 9580 9582
+ 1 9553
= 9554 9584
spec 53 9323 1710
refl 9551
law 9587
subst 9585 9549 9323 9586 9588
subst 9555 9556 9505 9583 9589
* 9347 222
+ 9552 9575
= 9591 9592
* 9437 8
* 9437 5
* 9437 1
+ 9595 9596
= 9594 9597
all 9598
spec 74 9323 1710
spec 9599 51 9600
spec 9593 112 9601
subst 9548 9551 9505 9590 9602
refl 9515
law 9604
subst 9547 9513 9505 9603 9605
subst 9519 9520 9506 9545 9606
* 9482 1
+ 9575 424
= 9608 9609
* 9438 1
+ 9596 59
= 9611 9612
all 9613
spec 80 9323 1710
spec 9614 17 9615
spec 9610 3601 9616
subst 9504 9515 9506 9607 9617
subst 9504 9506 9340 9512 9618
refl 9501
law 9620
subst 9503 9495 9340 9619 9621
+ 1 9498
= 9499 9623
= 9497 1
* 64 51
* 64 112
+ 9626 9627
* 9344 51
* 9344 127
+ 9629 9630
= 9631 1
+ 64 9627
+ 9344 9630
= 9634 9362
* 9344 1
* 5 70
= 9636 9637
spec 85 5 3530
spec 9638 112 9639
refl 9633
law 9641
subst 9635 9627 9321 9640 9642
+ 1 9630
= 9631 9644
spec 53 64 1710
refl 9628
law 9647
subst 9645 9626 64 9646 9648
subst 9632 9633 9486 9643 9649
* 9344 222
+ 9629 9636
= 9651 9652
* 9322 8
* 9322 5
* 9322 1
+ 9655 9656
= 9654 9657
all 9658
spec 74 64 1710
spec 9659 51 9660
spec 9653 112 9661
subst 9625 9628 9486 9650 9662
refl 9496
law 9664
subst 9624 9494 9486 9663 9665
subst 9500 9501 9487 9622 9666
* 9483 1
+ 9636 9608
= 9668 9669
* 9393 1
+ 9656 59
= 9671 9672
all 9673
spec 80 64 1710
spec 9674 9479 9675
spec 9670 3601 9676
subst 9485 9496 9487 9667 9677
subst 9485 9487 9342 9493 9678
* 9480 293
* 9483 295
= 9681 9668
= 295 1
spec 9095 51 9096
= 1 3669
= 3669 1
= 8880 193
add0 112
law 9688
refl 3636
law 9690
subst 9687 3363 112 9689 9691
addS 112 0
law 9693
subst 9686 3636 293 9692 9694
refl 3632
law 9696
subst 9685 3632 293 9695 9697
subst 9683 3632 3601 9684 9698
refl 9680
law 9700
subst 9682 293 3601 9699 9701
* 1 295
= 9335 9703
= 9334 1
+ 64 9323
+ 9706 17
+ 9344 9347
+ 9708 1
+ 9344 9376
= 9709 9710
spec 9472 9323 9473
spec 9711 17 9712
= 9334 3628
= 9333 1
* 1 9386
* 5 25
+ 9344 59
= 9717 9718
spec 73 5 8754
spec 9719 9322 9720
= 9333 59
= 9316 1
= 9316 42
spec 3534 17 3535
refl 603
law 9726
subst 9724 507 9322 9725 9727
subst 9723 9393 9386 9402 9728
refl 606
law 9730
subst 9722 603 9386 9729 9731
subst 9715 9716 9706 9721 9732
refl 607
law 9734
subst 9714 606 9706 9733 9735
subst 9705 9707 9480 9713 9736
refl 608
law 9738
subst 9704 607 9480 9737 9739
subst 9478 9680 9481 9702 9740
subst 9478 9481 9342 9679 9741
refl 609
law 9743
subst 9477 608 9342 9742 9744
subst 9338 9343 9332 9476 9745
subst 9337 609 9332 9746 9744
+ 9326 9386
+ 9323 9748
+ 9321 9749
+ 64 9750
+ 17 9751
+ 17 9346
+ 9350 9753
+ 9347 9754
+ 9345 9755
+ 9344 9756
+ 112 9757
= 9758 1
+ 17 9750
+ 64 9760
+ 112 9756
+ 9344 9762
= 9763 9362
= 9762 1
+ 17 9749
+ 9321 9766
+ 112 9755
+ 9345 9768
= 9769 9369
= 9768 1
+ 17 9748
+ 9323 9772
+ 112 9754
+ 9347 9774
= 9775 9376
= 9774 1
+ 9326 9387
+ 112 9753
+ 9350 9779
= 9780 9383
refl 9778
law 9782
subst 9781 9387 9328 9392 9783
+ 112 9383
+ 9350 113
= 9785 9786
spec 3665 9326 3666
spec 9787 9386 9788
subst 9777 9778 9329 9784 9789
refl 9773
law 9791
subst 9776 9772 9329 9790 9792
+ 112 9376
+ 9347 113
= 9794 9795
spec 3665 9323 3666
spec 9796 9748 9797
subst 9771 9773 9330 9793 9798
refl 9767
law 9800
subst 9770 9766 9330 9799 9801
+ 112 9369
+ 9345 113
= 9803 9804
spec 3665 9321 3666
spec 9805 9749 9806
subst 9765 9767 9331 9802 9807
refl 9761
law 9809
subst 9764 9760 9331 9808 9810
+ 112 9362
+ 9344 113
= 9812 9813
spec 3665 64 3666
spec 9814 9750 9815
subst 9759 9761 9332 9811 9816
= 9318 113
= 9317 1
+ 1 1076
+ 51 9820
* 9821 9386
+ 5 327
+ 51 9823
* 9824 9753
= 9825 1
+ 9321 9505
+ 64 9827
+ 9386 9828
+ 9345 9507
+ 9344 9830
+ 9753 9831
= 9832 1
+ 9326 9322
+ 9323 9834
+ 9321 9835
+ 64 9836
+ 5 9837
+ 9350 9346
+ 9347 9839
+ 9345 9840
+ 9344 9841
+ 17 9842
= 9843 1
+ 5 9836
+ 64 9845
+ 17 9841
+ 9344 9847
= 9848 9362
= 9847 1
+ 5 9835
+ 9321 9851
+ 17 9840
+ 9345 9853
= 9854 9369
= 9853 1
+ 5 9834
+ 9323 9857
+ 17 9839
+ 9347 9859
= 9860 9376
+ 17 9383
+ 9350 25
= 9862 9863
spec 8949 9326 8950
spec 9864 9322 9865
refl 9858
law 9867
subst 9861 9857 9748 9866 9868
+ 17 9376
+ 9347 25
= 9870 9871
spec 8949 9323 8950
spec 9872 9834 9873
subst 9856 9858 9749 9869 9874
refl 9852
law 9876
subst 9855 9851 9749 9875 9877
+ 17 9369
+ 9345 25
= 9879 9880
spec 8949 9321 8950
spec 9881 9835 9882
subst 9850 9852 9750 9878 9883
refl 9846
law 9885
subst 9849 9845 9750 9884 9886
+ 17 9362
+ 9344 25
= 9888 9889
spec 8949 64 8950
spec 9890 9836 9891
subst 9844 9846 9751 9887 9892
+ 9322 9828
+ 5 9894
+ 9346 9831
+ 17 9896
= 9897 25
= 9896 1
+ 9322 9827
+ 64 9900
+ 9346 9830
+ 9344 9902
= 9903 9362
= 9902 1
+ 9322 9505
+ 9321 9906
+ 9346 9507
+ 9345 9908
= 9909 9369
= 9908 1
+ 9322 9326
+ 9323 9912
+ 9346 9350
+ 9347 9914
= 9915 9376
spec 9400 9326 9401
refl 9913
law 9918
subst 9916 9912 9834 9917 9919
+ 9346 9376
+ 9347 9398
= 9921 9922
+ 8533 8
+ 8533 1
+ 5 9925
= 9924 9926
all 9927
spec 34 9322 1710
spec 9928 9323 9929
spec 9923 9326 9930
subst 9911 9913 9835 9920 9931
refl 9907
law 9933
subst 9910 9906 9835 9932 9934
+ 9346 9369
+ 9345 9398
= 9936 9937
spec 9928 9321 9929
spec 9938 9505 9939
subst 9905 9907 9836 9935 9940
refl 9901
law 9942
subst 9904 9900 9836 9941 9943
+ 9346 9362
+ 9344 9398
= 9945 9946
spec 9928 64 9929
spec 9947 9827 9948
subst 9899 9901 9837 9944 9949
refl 9895
law 9951
subst 9898 9894 9837 9950 9952
+ 9753 1
+ 17 9398
= 9954 9955
spec 8607 9322 8608
spec 9956 9828 9957
subst 9833 9895 9838 9953 9958
subst 9833 9838 9751 9893 9959
* 51 9386
* 9820 9386
+ 9961 9962
* 51 9753
* 9823 9753
+ 9964 9965
= 9966 1
+ 9386 9962
+ 9753 9965
= 9969 9954
= 9965 1
+ 9321 9326
+ 9706 9972
+ 9345 9350
+ 9708 9974
= 9975 1
+ 9323 9972
+ 64 9977
+ 9347 9974
+ 9344 9979
= 9980 9362
+ 9347 9369
+ 9345 9376
= 9982 9983
+ 9437 1
+ 5 9985
= 9440 9986
all 9987
spec 34 9323 1710
spec 9988 9321 9989
spec 9984 9326 9990
refl 9978
law 9992
subst 9981 9977 9827 9991 9993
spec 9711 9972 9712
subst 9976 9978 9828 9994 9995
* 1076 9386
+ 9716 9997
* 5 9753
* 327 9753
+ 9999 10000
= 10001 1
+ 9706 9997
+ 9708 10000
= 10004 9709
= 10000 1
* 1076 5
* 1076 9322
+ 10007 10008
* 327 17
* 327 9346
+ 10010 10011
= 10012 1
+ 9321 10008
+ 9345 10011
= 10015 9369
= 10011 1
* 112 9322
* 1 10018
* 127 9346
* 5 10020
= 10021 59
= 10020 1
* 507 112
* 3251 127
= 10025 2675
refl 10024
law 10027
subst 10026 507 9322 9725 10028
= 1 10025
* 3251 1
* 127 424
= 10031 10032
spec 3548 17 3549
spec 10033 112 10034
subst 10030 10024 10018 10035 10028
subst 10023 10024 9560 10029 10036
subst 10023 9560 9325 9571 10037
refl 10019
law 10039
subst 10022 10018 9325 10038 10040
spec 3529 9322 3531
subst 10017 10019 9326 10041 10042
refl 10014
law 10044
subst 10016 10008 9326 10043 10045
+ 1 10011
= 10012 10047
= 10010 1
* 1 148
* 5 146
= 10051 59
spec 3534 5 3535
refl 10050
law 10054
subst 10052 148 9320 10053 10055
spec 3529 5 3531
subst 10049 10050 9321 10056 10057
refl 10009
law 10059
subst 10048 10007 9321 10058 10060
subst 10013 10014 9972 10046 10061
* 327 25
+ 10010 3527
= 10063 10064
* 17 378
* 10066 8
* 10066 5
* 10066 1
+ 10068 10069
= 10067 10070
all 10071
spec 74 1076 1710
spec 10072 5 10073
spec 10065 9322 10074
subst 10006 10009 9972 10062 10075
refl 10003
law 10077
subst 10005 9997 9972 10076 10078
+ 1 10000
= 10001 10080
refl 9998
law 10082
subst 10081 9716 9706 9721 10083
subst 10002 10003 9973 10079 10084
* 9823 1
+ 59 3527
= 10086 10087
spec 79 1076 8780
spec 10088 9386 10089
subst 9971 9998 9973 10085 10090
subst 9971 9973 9828 9996 10091
refl 9968
law 10093
subst 9970 9962 9828 10092 10094
+ 1 9965
= 9966 10096
= 9964 1
* 51 9322
+ 234 10099
* 51 9346
+ 4384 10101
= 10102 1
+ 5 10099
+ 17 10101
= 10105 25
spec 56 9322 1710
refl 10104
law 10108
subst 10106 10099 9322 10107 10109
+ 1 10101
= 10102 10111
spec 56 5 1710
refl 10100
law 10114
subst 10112 234 5 10113 10115
subst 10103 10104 9386 10110 10116
* 51 25
+ 4384 55
= 10118 10119
* 51 8
+ 234 55
= 10121 10122
all 10123
spec 74 51 1710
spec 10124 5 10125
spec 10120 9322 10126
subst 10098 10100 9386 10117 10127
refl 9963
law 10129
subst 10097 9961 9386 10128 10130
subst 9967 9968 9829 10095 10131
* 9824 1
+ 55 10086
= 10133 10134
spec 8869 9820 8870
spec 10135 9386 10136
subst 9826 9963 9829 10132 10137
subst 9826 9829 9751 9960 10138
* 9821 603
* 9824 9316
= 10141 10133
refl 10140
law 10143
subst 10142 603 9386 9729 10144
* 1 9316
= 9317 10146
= 297 1
+ 9820 51
+ 9823 51
= 10150 1
+ 51 1076
+ 1 10152
+ 5 222
+ 51 8
= 10154 10155
spec 34 1 1710
spec 33 51 10157
spec 10156 1076 10158
+ 1076 51
+ 1 10160
+ 327 51
+ 5 10162
= 10163 8
+ 327 1
+ 1 327
= 10165 10166
spec 15 1076 1710
spec 10167 51 10168
refl 10161
law 10170
subst 10164 10160 10152 10169 10171
+ 9823 1
+ 5 10165
= 10173 10174
spec 22 1076 8650
spec 10175 51 10176
subst 10151 10161 10153 10172 10177
subst 10151 10153 9821 10159 10178
s 9820
= 1 10150
+ 9820 0
s 10182
+ 9823 0
s 10184
= 10185 193
add0 9820
law 10187
refl 10183
law 10189
subst 10186 10182 9820 10188 10190
addS 9820 0
law 10192
subst 10151 10183 10180 10191 10193
refl 10149
law 10195
subst 10181 10149 10180 10194 10196
= 297 193
= 296 1
* 3601 1
* 3657 5
= 10201 1
+ 55 424
+ 234 2833
= 10204 1
+ 1 424
+ 5 2833
= 10207 8
refl 10206
law 10209
subst 10208 424 1076 3536 10210
+ 1 2833
= 10204 10212
refl 10203
law 10214
subst 10213 55 1 9251 10215
subst 10205 10206 9820 10211 10216
* 3657 1
+ 55 2758
= 10218 10219
spec 8869 112 8870
spec 10220 1 10221
subst 10202 10203 9820 10217 10222
= 296 64
refl 462
law 10225
subst 10224 293 3601 9699 10226
subst 10199 10200 9820 10223 10227
refl 602
law 10229
subst 10198 462 9820 10228 10230
subst 10148 10180 10149 10197 10231
subst 10148 10149 9821 10179 10232
refl 604
law 10234
subst 10147 602 9821 10233 10235
subst 9819 10140 9822 10145 10236
subst 9819 9822 9751 10139 10237
refl 605
law 10239
subst 9818 604 9751 10238 10240
subst 9319 9752 9332 9817 10241
subst 9319 9332 609 9747 10242
gen 10243
gen 10244
gen 10245
gen 10246
mp 614 9315 10247
intro 10248
imp 581 8069
all 10250
imp 10251 89
all 10252
imp 10253 89
imp 204 10254
all 10255
spec 10255 1 1710
spec 92 1 1710
mp 92 10257 10258
intro 10259
imp 461 8069
all 10261
imp 10262 89
all 10263
imp 10264 89
imp 537 10265
imp 10255 10266
all 10267
= 7 0
imp 10269 89
all 10270
imp 10271 89
imp 10272 592
all 10273
imp 10274 89
all 10275
imp 10276 89
imp 97 10277
ind 10255
* 6 112
s 10280
* 10281 1
* 255 0
s 10283
= 10282 10284
imp 10285 89
all 10286
imp 10287 89
imp 10272 10288
all 10289
spec 10275 0 1710
spec 181 1 1710
imp 97 186
imp 377 10293
= 294 17
imp 10295 89
all 10296
imp 10297 89
imp 108 4495
imp 10298 10299
all 10300
spec 125 193 1710
spec 10301 0 10302
spec 10294 1 10303
mp 10272 10304 1710
mp 97 10305 2135
mp 180 10292 10306
intro 10307
dne 10308
intro 10309
gen 10310
mp 10290 10291 10311
intro 10312
intro 10313
mp 10278 10279 10314
spec 7259 5 7260
mp 102 10316 7262
mp 537 10317 1710
mp 204 1710 10318
= 7 295
imp 10320 89
all 10321
imp 10322 89
* 6752 17
s 10324
= 8079 10325
imp 10326 89
all 10327
imp 10328 89
imp 10323 10329
all 10330
imp 10331 89
all 10332
imp 10333 89
* 542 5
= 10335 8279
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
all 10340
* 671 5
= 10342 8290
imp 10343 89
all 10344
imp 10345 89
imp 10346 89
all 10347
imp 10348 89
imp 8060 10349
imp 8218 10350
imp 6750 10351
imp 1259 10352
imp 1488 6796
imp 358 10354
all 10355
* 821 5
s 8315
= 10357 10358
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
imp 537 10365
imp 1826 10366
imp 10356 10367
imp 1537 10368
all 10369
= 59 269
imp 10371 89
all 10372
imp 10373 89
imp 522 10374
imp 358 10375
all 10376
* 853 5
* 6023 1
s 10379
= 10378 10380
imp 10381 89
all 10382
imp 10383 89
imp 10384 89
all 10385
imp 10386 89
imp 537 10387
imp 533 10388
imp 10377 10389
imp 1835 10390
all 10391
all 10392
spec 558 112 1710
spec 10393 17 10394
spec 10370 17 10395
spec 10353 5 10396
mp 518 10397 1710
mp 529 10398 1710
spec 92 17 1710
mp 1416 10399 10400
mp 875 10401 1710
= 7 719
imp 10403 89
all 10404
imp 10405 89
* 8420 17
s 10407
= 8448 10408
imp 10409 89
all 10410
imp 10411 89
imp 10406 10412
all 10413
imp 10414 89
all 10415
imp 10416 89
= 7 923
imp 10418 89
all 10419
imp 10420 89
* 7009 1
* 7040 17
s 10423
= 10422 10424
imp 10425 89
all 10426
imp 10427 89
imp 10421 10428
all 10429
imp 10430 89
all 10431
imp 10432 89
* 127 10408
+ 10434 17
* 8420 10435
s 10436
= 8448 10437
imp 10438 89
all 10439
imp 10440 89
imp 10406 10441
all 10442
* 17 8279
+ 10444 1
spec 10431 10445 1710
* 853 1
= 10447 5
imp 10448 89
all 10449
imp 10450 89
s 8525
* 8128 10452
* 112 10452
+ 10454 5
* 6752 10455
s 10456
= 1 10437
* 8420 1
s 10459
* 127 10460
+ 10461 1
* 8420 10462
s 10463
* 8422 10460
= 10464 10465
* 7040 1
s 10467
* 5 10468
+ 10469 1
* 7040 10470
s 10471
* 7040 5
s 10473
* 10474 10468
= 10472 10475
all 10476
spec 569 6752 1710
spec 10477 112 10478
spec 10466 5 10479
refl 10457
law 10481
subst 10458 10457 10453 10480 10482
= 1 127
imp 10484 89
* 8422 10408
= 8448 10486
imp 10487 89
all 10488
imp 10489 89
* 7040 378
s 10491
= 10447 10492
imp 10493 89
all 10494
imp 10495 89
* 10492 5
= 10447 10497
imp 10498 89
all 10499
imp 10500 89
imp 10496 10501
= 8372 17
imp 10503 89
all 10504
imp 10505 89
= 8372 69
imp 10507 89
all 10508
imp 10509 89
imp 10506 10510
all 10511
* 193 249
s 10513
spec 435 10514 1710
spec 10512 8128 10515
spec 10502 10452 10516
= 7 378
imp 10518 89
all 10519
imp 10520 89
= 10422 10492
imp 10522 89
all 10523
imp 10524 89
imp 1968 10525
spec 10526 1 1710
spec 209 127 8012
spec 438 1 1710
spec 437 127 10529
mp 10406 10530 1710
mp 1329 10528 10531
mp 10485 10532 1710
mp 10521 10527 10533
mp 8452 10517 10534
mp 10490 1710 10535
intro 10536
* 7040 112
s 10538
* 10492 10539
= 10422 10540
imp 10541 89
all 10542
imp 10543 89
subst 1980 1 127 1710 2099
* 923 269
s 10546
* 10547 1
= 10548 5
imp 10549 89
all 10550
imp 10551 89
* 10452 8128
= 1 10486
* 8422 1
* 1 8422
= 10555 10556
spec 66 8128 1710
spec 10557 10452 10558
refl 10453
law 10560
subst 10554 10453 10553 10559 10561
* 5993 1
= 10563 10408
imp 10564 89
all 10565
imp 10566 89
= 10548 10539
imp 10568 89
all 10569
imp 10570 89
* 10539 5
= 10548 10572
imp 10573 89
all 10574
imp 10575 89
imp 10571 10576
* 1457 858
s 10578
* 10579 1
= 10580 17
imp 10581 89
all 10582
imp 10583 89
= 10580 69
imp 10585 89
all 10586
imp 10587 89
imp 10584 10588
all 10589
spec 435 5964 1710
spec 10590 10452 10591
spec 10577 8128 10592
* 5964 17
= 10594 10452
spec 10565 17 1710
mp 10595 10596 1710
intro 10597
mp 10567 10593 10598
subst 10552 10553 10453 10562 10599
subst 10544 127 1 10545 10600
mp 10490 1710 10601
intro 10602
mp 10485 10537 10603
intro 10604
dne 10605
subst 10451 10453 10457 10483 10606
intro 10607
gen 10608
mp 10443 10446 10609
intro 10610
mp 10433 1710 10611
intro 10612
gen 10613
mp 10338 1710 10614
intro 10615
dne 10616
mp 10417 1710 10617
intro 10618
gen 10619
mp 10341 10402 10620
intro 10621
dne 10622
mp 10334 1710 10623
intro 10624
gen 10625
mp 10253 10319 10626
intro 10627
dne 10628
intro 10629
intro 10630
gen 10631
mp 10268 10315 10632
mp 10256 10260 10633
intro 10634
intro 10635
gen 10636
gen 10637
mp 601 10249 10638
intro 10639
s 148
* 17 10641
+ 10642 5
* 112 10643
s 10644
= 10645 1
* 17 17
* 5 10647
* 1 10648
+ 4915 9344
+ 10649 10650
+ 51 10651
s 507
* 10653 10641
= 1 10654
= 10654 1
+ 51 9344
+ 51 4915
* 10657 10658
+ 51 9322
+ 51 9320
* 10660 10661
= 10662 1
+ 10649 9344
+ 10658 10664
* 5 9325
+ 10666 9322
+ 10661 10667
= 10668 1
+ 4915 10664
+ 51 10670
+ 9320 10667
+ 51 10672
= 10673 222
+ 10666 1
+ 9320 10675
+ 9320 1
+ 10666 10677
= 10676 10678
+ 5084 8
+ 5084 1
+ 5 10681
= 10680 10682
all 10683
spec 34 4915 1710
spec 10684 10649 10685
spec 10679 9344 10686
refl 10671
law 10688
subst 10674 10670 10651 10687 10689
+ 10661 1
+ 51 10677
= 10691 10692
+ 8865 1
= 10694 10155
all 10695
spec 23 51 1710
spec 10696 4915 10697
spec 10693 10664 10698
subst 10669 10671 10652 10690 10699
* 51 10658
* 9344 10658
+ 10701 10702
* 51 10661
* 9322 10661
+ 10704 10705
= 10706 1
+ 10658 10702
+ 10661 10705
= 10709 10691
= 10705 1
+ 9344 10649
+ 9322 1
+ 1 9322
= 10713 10714
spec 15 9344 1710
spec 10715 10649 10716
* 9344 4915
+ 9629 10718
* 9322 51
* 9322 9320
+ 10720 10721
= 10722 1
+ 9344 10718
+ 9322 10721
= 10725 10713
= 10721 1
* 1 10647
* 5 10728
* 5 9324
* 17 10730
= 10731 1
* 64 10647
spec 9638 10647 9639
* 59 10647
* 69 9324
* 1 9324
= 10736 10737
= 70 4915
spec 66 5 1710
spec 10739 1 10740
refl 10735
law 10742
subst 10738 59 64 10741 10743
= 1 10736
* 148 1
* 112 59
= 10746 10747
all 10748
spec 86 5 1710
spec 10749 1 10750
spec 84 10647 10751
subst 10745 10735 10729 10752 10743
subst 10732 10735 10733 10744 10753
subst 10732 10733 10649 10734 10754
* 17 4915
* 5 10756
* 112 9320
* 17 10758
= 10759 70
= 10758 1
* 4915 17
* 9320 1
* 5 424
= 10763 10764
spec 85 17 3530
spec 10765 17 10766
* 70 17
* 148 112
= 10769 1076
= 424 1076
spec 66 17 1710
spec 10771 1 10772
refl 10768
law 10774
subst 10770 70 4915 10773 10775
= 1 10769
spec 9568 1 9569
spec 10748 17 10778
subst 10777 10768 10756 10779 10775
subst 10761 10768 10762 10776 10780
subst 10761 10762 10728 10767 10781
refl 10757
law 10783
subst 10760 10756 10728 10782 10784
* 17 424
= 9656 10786
spec 10749 17 10750
spec 10787 4915 10788
subst 10727 10757 10729 10785 10789
subst 10727 10729 10649 10755 10790
refl 10724
law 10792
subst 10726 10718 10649 10791 10793
+ 1 10721
= 10722 10795
spec 53 9344 1710
refl 10719
law 10798
subst 10796 9629 9344 10797 10799
subst 10723 10724 10712 10794 10800
* 9322 222
+ 10720 9656
= 10802 10803
* 9346 8
* 9346 5
+ 10806 9565
= 10805 10807
all 10808
spec 74 9344 1710
spec 10809 51 10810
spec 10804 4915 10811
subst 10711 10719 10712 10801 10812
subst 10711 10712 10664 10717 10813
refl 10708
law 10815
subst 10710 10702 10664 10814 10816
+ 1 10705
= 10706 10818
= 10704 1
* 51 51
* 51 4915
+ 10821 10822
* 51 9320
+ 10821 10824
= 10825 1
+ 51 10822
+ 51 10824
= 10828 222
spec 56 4915 1710
refl 10827
law 10831
subst 10829 10822 4915 10830 10832
+ 1 10824
= 10825 10834
spec 56 51 1710
refl 10823
law 10837
subst 10835 10821 51 10836 10838
subst 10826 10827 10658 10833 10839
* 51 222
+ 10821 55
= 10841 10842
spec 10124 51 10125
spec 10843 4915 10844
subst 10820 10823 10658 10840 10845
refl 10703
law 10847
subst 10819 10701 10658 10846 10848
subst 10707 10708 10665 10817 10849
* 10660 1
+ 55 9656
= 10851 10852
spec 8869 9344 8870
spec 10853 10658 10854
subst 10663 10703 10665 10850 10855
subst 10663 10665 10652 10700 10856
* 10657 560
* 10660 10641
= 10859 10851
= 10641 1
+ 4915 51
+ 1 9320
= 10677 10863
spec 15 4915 1710
spec 10864 51 10865
s 4915
+ 9320 51
= 1 10868
= 10868 1
+ 4915 0
s 10871
+ 9320 0
s 10873
= 10874 193
add0 4915
law 10876
refl 10872
law 10878
subst 10875 10871 4915 10877 10879
addS 4915 0
law 10881
subst 10870 10872 10867 10880 10882
refl 10862
law 10884
subst 10869 10862 10867 10883 10885
= 10641 193
refl 560
law 10888
subst 10887 70 4915 10773 10889
subst 10861 10867 10862 10886 10890
subst 10861 10862 10658 10866 10891
refl 10858
law 10893
subst 10860 560 10658 10892 10894
* 1 10641
= 10654 10896
= 10653 1
+ 9344 51
spec 10715 51 10716
s 9344
+ 9322 51
= 1 10902
= 10902 1
+ 9344 0
s 10905
+ 9322 0
s 10907
= 10908 193
add0 9344
law 10910
refl 10906
law 10912
subst 10909 10905 9344 10911 10913
addS 9344 0
law 10915
subst 10904 10906 10901 10914 10916
refl 10899
law 10918
subst 10903 10899 10901 10917 10919
= 10653 193
spec 10771 5 10772
refl 565
law 10923
subst 10921 69 9344 10922 10924
subst 10898 10901 10899 10920 10925
subst 10898 10899 10657 10900 10926
refl 566
law 10928
subst 10897 565 10657 10927 10929
subst 10656 10858 10659 10895 10930
subst 10656 10659 10652 10857 10931
subst 10655 566 10652 10932 10929
+ 10651 51
+ 9320 9322
+ 10666 10935
+ 10936 51
= 10937 1
+ 51 10650
+ 10649 10939
+ 10666 222
+ 51 10675
= 10941 10942
* 17 9349
+ 10944 8
+ 10944 1
+ 5 10946
= 10945 10947
all 10948
spec 34 10649 1710
spec 10949 51 10950
spec 10943 10650 10951
+ 10650 51
+ 10649 10953
+ 10935 51
+ 10666 10955
= 10956 10675
= 10955 1
+ 4915 10657
+ 9320 222
= 10960 10692
spec 10684 51 10685
spec 10961 9344 10962
+ 4915 10899
+ 9320 10902
= 10965 10677
refl 10964
law 10967
subst 10966 10899 10657 10900 10968
+ 10935 1
+ 9320 10713
= 10970 10971
+ 5084 5
+ 10973 1
= 10974 10680
all 10975
spec 23 4915 1710
spec 10976 9344 10977
spec 10972 51 10978
subst 10958 10964 10959 10969 10979
subst 10958 10959 10939 10963 10980
refl 10954
law 10982
subst 10957 10953 10939 10981 10983
+ 10936 1
+ 10666 10970
= 10985 10986
+ 10944 5
+ 10988 1
= 10989 10945
all 10990
spec 23 10649 1710
spec 10991 10650 10992
spec 10987 51 10993
subst 10938 10954 10940 10984 10994
subst 10938 10940 10652 10952 10995
s 10651
= 1 10937
+ 10651 0
s 10999
+ 10936 0
s 11001
= 11002 193
add0 10651
law 11004
refl 11000
law 11006
subst 11003 10999 10651 11005 11007
addS 10651 0
law 11009
subst 10938 11000 10997 11008 11010
refl 10934
law 11012
subst 10998 10934 10997 11011 11013
= 10645 193
= 10644 1
* 1 9344
+ 11017 5
+ 1 11018
* 17 11019
* 5 9322
+ 11021 17
+ 5 11022
* 112 11023
= 11024 1
* 17 11018
+ 70 11026
* 112 11022
+ 148 11028
= 11029 1
+ 4915 11026
+ 9320 11028
= 11032 10677
= 11028 1
* 17 11017
+ 11035 69
* 112 11021
+ 11037 507
= 11038 1
+ 10649 69
+ 10666 507
= 11041 10675
refl 11040
law 11043
subst 11042 69 9344 10922 11044
+ 1 507
= 11038 11046
= 11037 1
* 17 9344
* 1 11049
* 5 10018
= 11051 59
= 10018 1
* 9344 17
spec 10787 17 10788
* 69 17
= 10024 1076
refl 11056
law 11058
subst 11057 69 9344 10922 11059
= 1 10024
* 507 1
* 112 70
= 11062 11063
spec 9568 5 9569
spec 11064 17 11065
subst 11061 11056 11049 11066 11059
subst 11053 11056 11054 11060 11067
subst 11053 11054 10648 11055 11068
refl 11050
law 11070
subst 11052 11049 10648 11069 11071
* 4915 9344
spec 10765 9344 10766
* 70 9344
* 148 9322
= 11076 9323
refl 11075
law 11078
subst 11077 70 4915 10773 11079
= 1 11076
spec 10748 9344 10778
subst 11081 11075 11035 11082 11079
subst 11048 11075 11073 11080 11083
subst 11048 11073 11050 11074 11084
subst 11048 11050 10649 11072 11085
refl 11036
law 11087
subst 11047 11035 10649 11086 11088
subst 11039 11040 10664 11045 11089
+ 11021 1
* 112 11091
+ 11037 424
= 11092 11093
spec 9538 11017 9539
spec 11094 5 11095
subst 11034 11036 10664 11090 11096
refl 11031
law 11098
subst 11033 11026 10664 11097 11099
+ 1 11028
= 11029 11101
refl 11027
law 11103
subst 11102 70 4915 10773 11104
subst 11030 11031 10670 11100 11105
spec 9538 1 9539
spec 8717 11018 11107
subst 11025 11027 10670 11106 11108
subst 11025 10670 10651 10687 11109
= 10644 424
= 10643 1
+ 11018 1
+ 11022 5
= 11114 1
+ 11017 13
+ 11021 8
+ 5 11091
= 11117 11118
* 17 9346
+ 11120 8
+ 11120 1
+ 5 11122
= 11121 11123
all 11124
spec 34 11017 1710
spec 11125 1 11126
spec 11119 5 11127
+ 11017 8
+ 11021 18
= 11130 11091
refl 11129
law 11132
subst 11131 8 13 8907 11133
+ 11022 1
+ 11021 25
= 11135 11136
+ 11120 5
+ 11138 1
= 11139 11121
all 11140
spec 23 11017 1710
spec 11141 5 11142
spec 11137 1 11143
subst 11115 11129 11116 11134 11144
subst 11115 11116 11019 11128 11145
= 10643 13
= 10642 1
* 5 10658
* 17 10661
= 11150 1
+ 5 11017
spec 8038 11017 8039
* 5 4915
+ 8701 11154
* 17 9320
+ 8704 11156
= 11157 1
+ 5 11154
+ 17 11156
= 11160 25
= 11156 1
* 64 17
spec 9638 17 9639
* 59 17
* 69 112
= 11166 1076
refl 11165
law 11168
subst 11167 59 64 10741 11169
= 1 11166
spec 84 17 10751
subst 11171 11165 11154 11172 11169
subst 11162 11165 11163 11170 11173
subst 11162 11163 11017 11164 11174
refl 11159
law 11176
subst 11161 11154 11017 11175 11177
+ 1 11156
= 11157 11179
refl 11155
law 11181
subst 11180 8701 5 3330 11182
subst 11158 11159 11152 11178 11183
spec 8733 4915 8734
subst 11151 11155 11152 11184 11185
subst 11151 11152 11018 11153 11186
= 10642 70
refl 561
law 11189
subst 11188 560 10658 10892 11190
subst 11148 11149 11018 11187 11191
refl 562
law 11193
subst 11147 561 11018 11192 11194
subst 11112 11113 11019 11146 11195
refl 563
law 11197
subst 11111 562 11019 11196 11198
subst 11016 11020 10651 11110 11199
refl 564
law 11201
subst 11015 563 10651 11200 11202
subst 10646 10997 10934 11014 11203
subst 10646 10934 10652 10996 11204
subst 10646 10652 566 10933 11205
gen 11206
gen 11207
gen 11208
mp 570 10640 11209
intro 11210
* 5335 5
* 5964 1
s 11213
= 11212 11214
imp 11215 89
all 11216
imp 11217 89
imp 11218 89
all 11219
imp 11220 89
= 58 378
imp 11222 89
all 11223
spec 6749 193 1710
spec 414 1 1710
mp 414 11225 11226
imp 790 186
imp 6605 11228
spec 10301 17 10302
spec 11229 112 11230
+ 193 5
= 11232 17
spec 579 5 1710
+ 6 17
= 11235 1
+ 51 13
+ 168 5
= 1 11238
= 11238 1
+ 3599 5
= 11241 1
+ 51 18
= 11243 222
refl 10155
law 11245
subst 11244 8 13 8907 11246
+ 3599 1
+ 51 25
= 11248 11249
spec 10696 5 10697
spec 11250 1 11251
subst 11242 10155 11237 11247 11252
= 11238 13
= 168 1
+ 5 51
spec 8038 51 8039
= 1 3627
= 3627 1
+ 5 0
s 11260
= 3635 193
add0 5
law 11263
refl 11261
law 11265
subst 11262 11260 5 11264 11266
addS 5 0
law 11268
subst 11259 11261 6 11267 11269
refl 11256
law 11271
subst 11258 11256 6 11270 11272
subst 11255 11256 8865 11257 11273
refl 7
law 11275
subst 11254 6 8865 11274 11276
subst 11240 10694 11237 11253 11277
subst 11239 7 11237 11278 11276
+ 222 5
spec 10696 1 10697
spec 10695 5 11281
= 11235 42
= 6 1
+ 1 51
spec 15 1 1710
spec 14 51 11286
= 1 11256
= 11256 1
+ 1 0
s 11290
= 11261 193
add0 1
law 11293
refl 11291
law 11295
subst 11292 11290 1 11294 11296
addS 1 0
law 11298
subst 11289 11291 193 11297 11299
refl 11285
law 11301
subst 11288 11285 193 11300 11302
subst 11284 11285 222 11287 11303
refl 11232
law 11305
subst 11283 193 222 11304 11306
subst 11236 11280 11237 11282 11307
subst 11236 11237 7 11279 11308
subst 11236 7 17 1710 11309
mp 11233 11234 11310
intro 11311
mp 581 11231 11312
mp 1753 11313 1710
mp 8060 11227 11314
* 6891 5
s 10563
= 11316 11317
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
* 5335 1
* 5334 5334
* 5334 11326
s 11327
= 11325 11328
imp 11329 89
all 11330
= 222 5334
imp 11332 89
all 11333
imp 11334 89
spec 505 538 1710
= 222 296
imp 11337 89
all 11338
imp 11339 89
imp 358 11340
imp 8226 11341
spec 422 168 1710
spec 11342 378 11343
mp 8222 11344 8257
mp 1537 11345 1710
mp 11335 11336 11346
* 719 269
s 11348
* 11349 5
s 10548
= 11350 11351
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
* 295 17
* 295 6890
* 11359 11360
+ 11361 5
* 6891 11362
= 11363 11317
imp 11364 89
all 11365
imp 11366 89
* 293 5334
* 2015 11368
+ 11369 1
spec 11356 11370 1710
* 5335 11370
* 5964 11369
s 11373
= 11372 11374
spec 11365 11369 1710
= 11363 1
* 5335 11369
+ 11378 11325
* 6891 11361
+ 11380 11316
= 11381 1
+ 11378 11328
* 6890 6890
* 6890 11384
s 11385
+ 11380 11386
= 11387 1
* 670 11369
s 11389
+ 11378 11390
* 5902 11361
s 11392
+ 11380 11393
= 11394 1
+ 5335 670
* 11396 11369
s 11397
+ 6891 5902
* 11399 11361
s 11400
* 1 11361
s 11402
= 11401 11403
= 1 5993
= 5993 1
+ 293 168
* 11407 249
s 11408
+ 295 293
* 11410 676
s 11411
= 11412 1
+ 5334 670
s 11414
= 1 11399
+ 6891 1
+ 6890 1
s 11418
= 11417 11419
spec 11 5334 1710
spec 11420 670 11421
refl 11396
law 11423
subst 11416 11396 11415 11422 11424
= 11412 193
* 11410 1
+ 726 462
= 11427 11428
+ 719 5
* 11430 1
+ 7488 59
= 11431 11432
all 11433
spec 80 293 1710
spec 11434 168 11435
spec 11429 249 11436
refl 11409
law 11438
subst 11426 11408 11414 11437 11439
subst 11413 11415 11396 11425 11440
s 3423
= 5993 11442
+ 293 17
s 11444
= 1 11410
addS 293 17
law 11447
refl 11407
law 11449
subst 11446 11407 11445 11448 11450
= 719 193
+ 295 112
= 1 11453
refl 11444
law 11455
subst 11454 11444 127 1710 11456
refl 295
law 11458
subst 11452 127 11444 11457 11459
subst 8876 11445 11407 11451 11460
refl 5964
law 11462
subst 11443 295 11407 11461 11463
subst 11406 11409 11396 11441 11464
subst 11405 5964 11396 11465 11463
refl 11398
law 11467
subst 11404 11396 5964 11466 11468
+ 11378 11389
s 11470
+ 11380 11392
s 11472
= 11473 193
= 1 11400
* 11399 1
* 6891 1
* 5902 1
+ 11477 11478
= 11476 11479
+ 11349 5
* 11481 1
* 11349 1
+ 11483 59
= 11482 11484
all 11485
spec 80 5335 1710
spec 11486 670 11487
spec 11480 11369 11488
refl 11397
law 11490
subst 11475 11397 11470 11489 11491
refl 11471
law 11493
subst 11474 11470 11397 11492 11494
addS 11378 11389
law 11496
subst 11395 11471 11398 11495 11497
subst 11395 11398 11374 11469 11498
+ 11380 193
= 11387 11500
= 1 11392
= 11392 1
* 168 2015
* 249 11368
* 11504 11505
* 676 11360
* 1 11507
= 11508 11385
* 293 11359
= 1 11510
= 11510 1
* 168 5
* 293 11513
* 293 17
* 295 11515
= 11516 726
refl 11514
law 11518
subst 11517 11513 249 1710 11519
+ 11021 9320
+ 9344 11521
+ 5 11522
= 1 11516
= 11516 1
+ 5 9344
* 3601 11526
* 3657 9327
= 11528 1
+ 11526 11521
+ 9327 1
+ 17 10713
= 11531 11532
spec 8607 9344 8608
spec 11533 11521 11534
* 51 11526
* 112 11526
+ 11536 11537
* 51 9327
* 127 9327
+ 11539 11540
= 11541 1
+ 11526 11537
+ 9327 11540
= 11544 11531
= 11540 1
+ 9320 11021
+ 1 5084
= 10681 11548
spec 15 9320 1710
spec 11549 11021 11550
* 112 9344
+ 148 11552
* 127 9322
+ 146 11554
= 11555 1
+ 9320 11552
+ 5084 11554
= 11558 10681
= 11554 1
* 5 507
* 17 3251
= 11562 70
refl 11561
law 11564
subst 11563 507 9322 9725 11565
* 9320 17
* 5084 1
* 17 2758
= 11568 11569
spec 10749 112 10750
spec 11570 17 11571
* 148 17
* 146 112
= 11574 1076
refl 11573
law 11576
subst 11575 148 9320 10053 11577
= 1 11574
* 146 1
* 127 70
= 11580 11581
spec 3548 5 3549
spec 11582 17 11583
subst 11579 11573 11552 11584 11577
subst 11560 11573 11567 11578 11585
subst 11560 11567 11561 11572 11586
subst 11560 11561 11021 11566 11587
refl 11557
law 11589
subst 11559 11552 11021 11588 11590
+ 1 11554
= 11555 11592
refl 11553
law 11594
subst 11593 148 9320 10053 11595
subst 11556 11557 11547 11591 11596
* 127 25
+ 146 2758
= 11598 11599
* 378 8
+ 3544 2763
= 11601 11602
all 11603
spec 74 112 1710
spec 11604 5 11605
spec 11600 9344 11606
subst 11546 11553 11547 11597 11607
subst 11546 11547 11521 11551 11608
refl 11543
law 11610
subst 11545 11537 11521 11609 11611
+ 1 11540
= 11541 11613
= 11539 1
* 51 9344
+ 234 11616
+ 4384 10099
= 11618 1
+ 5 11616
+ 17 10099
= 11621 25
spec 56 9344 1710
refl 11620
law 11624
subst 11622 11616 9344 11623 11625
+ 1 10099
= 11618 11627
refl 11617
law 11629
subst 11628 234 5 10113 11630
subst 11619 11620 11526 11626 11631
spec 10120 9344 10126
subst 11615 11617 11526 11632 11633
refl 11538
law 11635
subst 11614 11536 11526 11634 11636
subst 11542 11543 11530 11612 11637
spec 10220 11526 10221
subst 11529 11538 11530 11638 11639
subst 11529 11530 11523 11535 11640
* 3601 11513
* 3657 11515
= 11643 10218
= 11515 1
* 3599 5
* 3601 17
= 11647 1
+ 234 69
+ 4384 507
= 11650 1
+ 5 69
+ 17 507
= 11653 25
refl 11652
law 11655
subst 11654 69 9344 10922 11656
= 11650 11046
refl 11649
law 11659
subst 11658 234 5 10113 11660
subst 11651 11652 11526 11657 11661
= 10200 10203
spec 8869 17 8870
spec 11663 5 11664
subst 11648 11649 11526 11662 11665
= 11515 4915
refl 11513
law 11668
subst 11667 168 3599 3647 11669
subst 11645 11646 11526 11666 11670
refl 11642
law 11672
subst 11644 11513 11526 11671 11673
* 1 11515
= 11516 11675
subst 11676 293 3601 9699 11519
subst 11525 11642 11527 11674 11677
subst 11525 11527 11523 11641 11678
subst 11524 11514 11523 11679 11519
+ 5 9320
* 3599 11681
+ 17 5084
* 3601 11683
= 11684 1
+ 9344 11021
+ 11681 11686
+ 9322 11120
+ 11683 11688
= 11689 1
+ 9320 11686
+ 5 11691
+ 5084 11688
+ 17 11693
= 11694 25
= 11693 1
+ 9344 11547
+ 5084 11120
+ 9322 11698
= 11699 10713
refl 11697
law 11701
subst 11700 11547 11521 11551 11702
+ 5084 10713
+ 9322 10681
= 11704 11705
+ 931 8
+ 931 1
+ 5 11708
= 11707 11709
all 11710
spec 34 9320 1710
spec 11711 9344 11712
spec 11706 11021 11713
subst 11696 11697 11522 11703 11714
refl 11692
law 11716
subst 11695 11691 11522 11715 11717
+ 11683 1
+ 17 10681
= 11719 11720
spec 8607 9320 8608
spec 11721 11686 11722
subst 11690 11692 11523 11718 11723
* 51 11681
* 17 11681
+ 11725 11726
* 51 11683
* 112 11683
+ 11728 11729
= 11730 1
+ 11681 11726
+ 11683 11729
= 11733 11719
= 11729 1
+ 69 11156
* 112 5084
+ 507 11737
= 11738 1
+ 9344 11156
+ 9322 11737
= 11741 10713
= 11737 1
* 9344 112
spec 10787 112 10788
* 507 127
= 11746 2675
refl 11166
law 11748
subst 11747 69 9344 10922 11749
= 1 11746
spec 11064 112 11065
subst 11751 11166 11156 11752 11749
subst 11743 11166 11744 11750 11753
subst 11743 11744 11021 11745 11754
refl 11740
law 11756
subst 11742 11156 11021 11755 11757
+ 1 11737
= 11738 11759
refl 11736
law 11761
subst 11760 69 9344 10922 11762
subst 11739 11740 11686 11758 11763
* 112 25
+ 507 424
= 11765 11766
spec 9538 5 9539
spec 11767 9320 11768
subst 11735 11736 11686 11764 11769
refl 11732
law 11771
subst 11734 11726 11686 11770 11772
+ 1 11729
= 11730 11774
= 11728 1
+ 234 10824
* 51 5084
+ 4384 11778
= 11779 1
+ 5 10824
+ 17 11778
= 11782 25
spec 56 9320 1710
refl 11781
law 11785
subst 11783 10824 9320 11784 11786
+ 1 11778
= 11779 11788
refl 11777
law 11790
subst 11789 234 5 10113 11791
subst 11780 11781 11681 11787 11792
spec 10120 9320 10126
subst 11776 11777 11681 11793 11794
refl 11727
law 11796
subst 11775 11725 11681 11795 11797
subst 11731 11732 11687 11773 11798
spec 11663 11681 11664
subst 11685 11727 11687 11799 11800
subst 11685 11687 11523 11724 11801
* 3599 2015
* 3601 11359
= 11804 10200
= 11359 1
* 3601 5
* 3657 17
= 11808 1
+ 234 148
+ 4384 146
= 11811 1
+ 5 148
+ 17 146
= 11814 25
refl 11813
law 11816
subst 11815 148 9320 10053 11817
+ 1 146
= 11811 11819
refl 11810
law 11821
subst 11820 234 5 10113 11822
subst 11812 11813 11681 11818 11823
spec 10220 5 10221
subst 11809 11810 11681 11824 11825
= 11359 4915
refl 2015
law 11828
subst 11827 293 3601 9699 11829
subst 11806 11807 11681 11826 11830
refl 11803
law 11832
subst 11805 2015 11681 11831 11833
* 1 11359
= 11510 11835
refl 11504
law 11837
subst 11836 168 3599 3647 11838
subst 11512 11803 11682 11834 11839
subst 11512 11682 11523 11802 11840
subst 11512 11523 11514 11680 11841
subst 11512 11514 5334 11520 11842
subst 11511 11504 5334 11843 11838
* 6890 1
= 11845 11385
= 1 11507
= 11507 1
* 249 293
* 11849 5334
* 676 295
* 11851 6890
* 1 6890
= 11852 11853
* 676 1
= 11855 3423
spec 66 249 1710
spec 11856 293 11857
refl 11850
law 11859
subst 11854 11849 5334 11858 11860
= 1 11852
* 11851 1
* 676 726
= 11863 11864
* 269 5
* 11866 1
* 269 59
= 11867 11868
all 11869
spec 86 249 1710
spec 11870 293 11871
spec 11865 5334 11872
subst 11862 11850 11505 11873 11860
subst 11848 11850 11326 11861 11874
refl 11505
law 11876
subst 11847 11505 11326 11875 11877
refl 11327
law 11879
subst 11846 11326 11505 11878 11880
subst 11509 5334 11504 11844 11881
* 11359 1
* 5902 11883
* 11510 11855
= 11884 11885
* 5948 59
* 269 1
* 296 11888
= 11887 11889
all 11890
* 4298 59
* 1049 70
= 11892 11893
all 11894
all 11895
spec 513 168 1710
spec 11896 249 11897
spec 11891 2015 11898
spec 11886 11368 11899
subst 11503 11506 11327 11882 11900
refl 11389
law 11902
subst 11502 11389 11327 11901 11903
refl 11383
law 11905
subst 11501 11327 11389 11904 11906
subst 11388 11391 11374 11499 11907
+ 11380 1
= 11381 11909
refl 11379
law 11911
subst 11910 11325 11328 1710 11912
subst 11382 11383 11374 11908 11913
+ 11361 1
* 6891 11915
+ 11380 11477
= 11916 11917
* 11349 8
+ 11350 11483
= 11919 11920
all 11921
spec 74 5335 1710
spec 11922 11369 11923
spec 11918 1 11924
subst 11377 11379 11374 11914 11925
mp 11375 11376 11926
intro 11927
mp 11367 11371 11928
intro 11929
mp 11358 1710 11930
intro 11931
gen 11932
mp 11331 11347 11933
intro 11934
dne 11935
mp 11324 1710 11936
intro 11937
gen 11938
mp 11224 11315 11939
intro 11940
dne 11941
mp 11221 1710 11942
intro 11943
gen 11944
mp 536 1710 11945
intro 11946
dne 11947
intro 11948
intro 11949
intro 11950
intro 11951
gen 11952
gen 11953
gen 11954
gen 11955
mp 559 11211 11956
intro 11957
* 3251 69
= 11959 1
* 112 83
* 112 69
* 127 11962
= 11963 1
* 112 9637
* 146 148
= 1 11966
spec 11582 70 11583
refl 509
law 11969
subst 11967 509 11965 11968 11970
= 11963 2758
= 11962 1
* 17 148
= 1 11974
= 11974 1
= 11974 70
refl 9637
law 11978
subst 11977 70 4915 10773 11979
subst 11976 11154 11017 11175 11980
subst 11975 9637 11017 11981 11979
* 17 64
= 11552 1
* 1 69
= 11561 59
refl 11985
law 11987
subst 11986 69 9344 10922 11988
* 4915 5
spec 10765 5 10766
* 70 5
= 11573 4915
refl 11992
law 11994
subst 11993 70 4915 10773 11995
= 1 11573
spec 10748 5 10778
subst 11997 11992 11983 11998 11995
subst 11984 11992 11990 11996 11999
subst 11984 11990 11985 11991 12000
subst 11984 11985 11017 11989 12001
= 11962 424
refl 83
law 12004
subst 12003 59 64 10741 12005
subst 11973 11983 11017 12002 12006
subst 11973 11017 9637 11982 12007
refl 11961
law 12009
subst 11972 83 9637 12008 12010
subst 11964 11965 509 11971 12011
spec 10033 59 10034
subst 11960 11961 509 12012 12013
gen 12014
gen 12015
gen 12016
gen 12017
mp 514 11958 12018
intro 12019
spec 496 1 1710
mp 358 12021 1710
* 168 1
* 17 10647
s 12024
= 12023 12025
imp 12026 89
all 12027
imp 12028 89
s 59
* 6 12030
= 12031 500
spec 12027 12030 1710
s 64
* 193 12034
* 1 1
* 1 12036
s 12037
= 12035 12038
subst 2712 5 193 1710 2720
* 6 5
s 12041
* 5581 12042
= 12043 1
+ 12036 12037
+ 12036 12045
+ 12036 12046
+ 1 12047
+ 1 12048
+ 1 12049
+ 51 12050
+ 51 12051
* 193 193
* 193 12053
s 12054
* 6 6
* 6 12056
s 12057
= 1 12058
= 12058 1
+ 12051 51
+ 498 499
+ 498 12062
+ 498 12063
+ 5 12064
+ 5 12065
+ 5 12066
+ 51 12067
+ 12068 51
= 12069 1
+ 12050 51
+ 51 12071
+ 12067 51
+ 51 12073
= 12074 222
= 12073 1
+ 51 12049
+ 1 12077
spec 10156 12049 10158
+ 12049 51
+ 1 12080
+ 12066 51
+ 5 12082
= 12083 8
= 12082 1
+ 51 12048
+ 1 12086
spec 10156 12048 10158
+ 12048 51
+ 1 12089
+ 12065 51
+ 5 12091
= 12092 8
= 12091 1
+ 51 12047
+ 1 12095
spec 10156 12047 10158
+ 12047 51
+ 1 12098
+ 12064 51
+ 5 12100
= 12101 8
= 12100 1
+ 51 12046
+ 12036 12104
+ 498 222
+ 498 1
+ 51 12107
= 12106 12108
+ 10647 8
+ 10647 1
+ 5 12111
= 12110 12112
all 12113
spec 34 12036 1710
spec 12114 51 12115
spec 12109 12046 12116
+ 12046 51
+ 12036 12118
+ 12063 51
+ 498 12120
= 12121 12107
= 12120 1
+ 51 12045
+ 12036 12124
spec 12109 12045 12116
+ 12045 51
+ 12036 12127
+ 12062 51
+ 498 12129
= 12130 12107
= 12129 1
+ 51 12037
+ 12036 12133
spec 12109 12037 12116
+ 12037 51
+ 12036 12136
+ 499 51
+ 498 12138
= 12139 12107
+ 499 1
+ 1 499
= 12141 12142
spec 15 12037 1710
spec 12143 51 12144
refl 12137
law 12146
subst 12140 12136 12133 12145 12147
+ 12062 1
+ 498 12141
= 12149 12150
+ 10647 5
+ 12152 1
= 12153 12110
all 12154
spec 23 12036 1710
spec 12155 12037 12156
spec 12151 51 12157
subst 12132 12137 12134 12148 12158
subst 12132 12134 12124 12135 12159
refl 12128
law 12161
subst 12131 12127 12124 12160 12162
+ 12063 1
+ 498 12149
= 12164 12165
spec 12155 12045 12156
spec 12166 51 12167
subst 12123 12128 12125 12163 12168
subst 12123 12125 12104 12126 12169
refl 12119
law 12171
subst 12122 12118 12104 12170 12172
+ 12064 1
+ 498 12164
= 12174 12175
spec 12155 12046 12156
spec 12176 51 12177
subst 12103 12119 12105 12173 12178
subst 12103 12105 12095 12117 12179
refl 12099
law 12181
subst 12102 12098 12095 12180 12182
+ 12065 1
+ 5 12174
= 12184 12185
spec 22 12047 8650
spec 12186 51 12187
subst 12094 12099 12096 12183 12188
subst 12094 12096 12086 12097 12189
refl 12090
law 12191
subst 12093 12089 12086 12190 12192
+ 12066 1
+ 5 12184
= 12194 12195
spec 22 12048 8650
spec 12196 51 12197
subst 12085 12090 12087 12193 12198
subst 12085 12087 12077 12088 12199
refl 12081
law 12201
subst 12084 12080 12077 12200 12202
+ 12067 1
+ 5 12194
= 12204 12205
spec 22 12049 8650
spec 12206 51 12207
subst 12076 12081 12078 12203 12208
subst 12076 12078 12051 12079 12209
refl 12072
law 12211
subst 12075 12071 12051 12210 12212
+ 12068 1
+ 51 12204
= 12214 12215
spec 10696 12050 10697
spec 12216 51 12217
subst 12070 12072 12052 12213 12218
s 12051
= 1 12069
+ 12051 0
s 12222
+ 12068 0
s 12224
= 12225 193
add0 12051
law 12227
refl 12223
law 12229
subst 12226 12222 12051 12228 12230
addS 12051 0
law 12232
subst 12070 12223 12220 12231 12233
refl 12061
law 12235
subst 12221 12061 12220 12234 12236
= 12058 193
= 12057 1
+ 1 12036
+ 1 12240
+ 51 12241
* 222 12242
+ 5 498
+ 5 12244
+ 51 12245
* 8865 12246
= 12247 1
+ 1 12046
+ 12242 12249
+ 5 12063
+ 12246 12251
= 12252 1
+ 12241 12249
+ 51 12254
+ 12245 12251
+ 51 12256
= 12257 222
= 12256 1
+ 12240 12249
+ 1 12260
+ 12244 12251
+ 5 12262
= 12263 8
= 12262 1
+ 12036 12249
+ 1 12266
+ 498 12251
+ 5 12268
= 12269 8
+ 498 8
+ 5 12107
= 12271 12272
spec 12114 1 12115
spec 12273 12046 12274
refl 12267
law 12276
subst 12270 12266 12048 12275 12277
+ 12244 1
= 12279 12272
spec 22 12036 8650
spec 12280 12249 12281
subst 12265 12267 12049 12278 12282
refl 12261
law 12284
subst 12264 12260 12049 12283 12285
+ 12245 1
+ 5 12279
= 12287 12288
spec 22 12240 8650
spec 12289 12249 12290
subst 12259 12261 12050 12286 12291
refl 12255
law 12293
subst 12258 12254 12050 12292 12294
+ 12246 1
+ 51 12287
= 12296 12297
spec 10696 12241 10697
spec 12298 12249 12299
subst 12253 12255 12051 12295 12300
* 51 12242
* 1 12242
+ 12302 12303
* 51 12246
* 5 12246
+ 12305 12306
= 12307 1
+ 12242 12303
+ 12246 12306
= 12310 12296
= 12306 1
* 1 12241
+ 52 12313
* 5 12245
+ 8701 12315
= 12316 1
+ 1 12313
+ 5 12315
= 12319 8
= 12315 1
* 1 12240
+ 12036 12322
* 5 12244
+ 498 12324
= 12325 12107
* 5 8
+ 498 59
= 12327 12328
spec 73 1 8754
spec 12329 12036 12330
refl 12323
law 12332
subst 12326 12322 12045 12331 12333
spec 12329 12240 12330
subst 12321 12323 12046 12334 12335
refl 12318
law 12337
subst 12320 12313 12046 12336 12338
+ 1 12315
= 12316 12340
refl 12314
law 12342
subst 12341 52 1 8762 12343
subst 12317 12318 12249 12339 12344
spec 8769 12241 8770
subst 12312 12314 12249 12345 12346
refl 12309
law 12348
subst 12311 12303 12249 12347 12349
+ 1 12306
= 12307 12351
= 12305 1
* 51 12241
+ 10821 12354
* 51 12245
+ 10821 12356
= 12357 1
+ 51 12354
+ 51 12356
= 12360 222
= 12356 1
* 51 12240
+ 55 12363
* 51 12244
+ 234 12365
= 12366 1
+ 1 12363
+ 5 12365
= 12369 8
= 12365 1
* 51 12036
+ 55 12372
* 51 498
+ 234 12374
= 12375 1
+ 1 12372
+ 5 12374
= 12378 8
spec 56 12036 1710
refl 12377
law 12381
subst 12379 12372 12036 12380 12382
+ 1 12374
= 12375 12384
refl 12373
law 12386
subst 12385 55 1 9251 12387
subst 12376 12377 12240 12383 12388
spec 10124 1 10125
spec 10123 12036 12390
subst 12371 12373 12240 12389 12391
refl 12368
law 12393
subst 12370 12363 12240 12392 12394
+ 1 12365
= 12366 12396
refl 12364
law 12398
subst 12397 55 1 9251 12399
subst 12367 12368 12241 12395 12400
spec 10123 12240 12390
subst 12362 12364 12241 12401 12402
refl 12359
law 12404
subst 12361 12354 12241 12403 12405
+ 1 12356
= 12357 12407
refl 12355
law 12409
subst 12408 10821 51 10836 12410
subst 12358 12359 12242 12406 12411
spec 10843 12241 10844
subst 12353 12355 12242 12412 12413
refl 12304
law 12415
subst 12352 12302 12242 12414 12416
subst 12308 12309 12250 12350 12417
spec 8869 1 8870
spec 8868 12242 12419
subst 12248 12304 12250 12418 12420
subst 12248 12250 12051 12301 12421
* 222 12053
* 8865 12056
= 12424 8866
= 12056 1
* 222 222
* 8865 8865
= 12428 1
+ 222 12240
spec 10695 12240 11281
* 1 222
+ 10841 12432
* 51 8865
* 5 8865
+ 12434 12435
= 12436 1
+ 222 12432
+ 8865 12435
= 12439 10694
= 12435 1
+ 52 12036
+ 8701 498
+ 1 498
= 12443 12444
refl 12442
law 12446
subst 12445 52 1 8762 12447
spec 8769 1 8770
subst 12441 12442 12240 12448 12449
refl 12438
law 12451
subst 12440 12432 12240 12450 12452
+ 1 12435
= 12436 12454
= 12434 1
+ 10821 234
= 12457 1
+ 51 55
+ 51 234
= 12460 222
refl 12459
law 12462
subst 12461 55 1 9251 12463
+ 1 234
= 12457 12465
refl 10842
law 12467
subst 12466 10821 51 10836 12468
subst 12458 12459 222 12464 12469
spec 10843 1 10844
subst 12456 10842 222 12470 12471
refl 12433
law 12473
subst 12455 10841 222 12472 12474
subst 12437 12438 12430 12453 12475
spec 8868 222 12419
subst 12429 12433 12430 12476 12477
subst 12429 12430 12242 12431 12478
* 222 193
* 8865 6
= 12481 8866
refl 12480
law 12483
subst 12482 193 222 11304 12484
* 1 6
= 12056 12486
refl 12053
law 12488
subst 12487 193 222 11304 12489
subst 12426 12480 12427 12485 12490
subst 12426 12427 12242 12479 12491
refl 12423
law 12493
subst 12425 12053 12242 12492 12494
* 1 12056
= 12057 12496
refl 12054
law 12498
subst 12497 193 222 11304 12499
subst 12239 12423 12243 12495 12500
subst 12239 12243 12051 12422 12501
refl 12055
law 12503
subst 12238 12054 12051 12502 12504
subst 12060 12220 12061 12237 12505
subst 12060 12061 12052 12219 12506
subst 12059 12055 12052 12507 12504
+ 51 222
+ 51 12240
* 12509 12510
+ 51 8865
+ 51 12244
* 12512 12513
= 12514 1
+ 1 12249
+ 51 12516
+ 12510 12517
+ 5 12251
+ 51 12519
+ 12513 12520
= 12521 1
+ 12240 12517
+ 51 12523
+ 12244 12520
+ 51 12525
= 12526 222
= 12525 1
+ 12036 12517
+ 1 12529
+ 498 12520
+ 5 12531
= 12532 8
= 12531 1
+ 12036 12516
+ 51 12535
+ 498 12519
+ 51 12537
= 12538 222
= 12537 1
spec 12273 12249 12274
subst 12540 12267 12049 12278 12541
refl 12536
law 12543
subst 12539 12535 12049 12542 12544
spec 12109 12516 12116
subst 12534 12536 12077 12545 12546
refl 12530
law 12548
subst 12533 12529 12077 12547 12549
spec 12280 12517 12281
subst 12528 12530 12078 12550 12551
subst 12528 12078 12051 12079 12552
refl 12524
law 12554
subst 12527 12523 12051 12553 12555
+ 12513 1
+ 51 12279
= 12557 12558
spec 10696 12240 10697
spec 12559 12517 12560
subst 12522 12524 12052 12556 12561
* 51 12510
* 222 12510
+ 12563 12564
* 51 12513
* 8865 12513
+ 12566 12567
= 12568 1
+ 12510 12564
+ 12513 12567
= 12571 12557
= 12567 1
+ 1 12045
+ 12510 12574
+ 5 12062
+ 12513 12576
= 12577 1
+ 12240 12574
+ 51 12579
+ 12244 12576
+ 51 12581
= 12582 222
= 12581 1
+ 12036 12574
+ 1 12585
+ 498 12576
+ 5 12587
= 12588 8
spec 12273 12045 12274
refl 12586
law 12591
subst 12589 12585 12249 12590 12592
spec 12280 12574 12281
subst 12584 12586 12516 12593 12594
refl 12580
law 12596
subst 12583 12579 12516 12595 12597
spec 12559 12574 12560
subst 12578 12580 12517 12598 12599
* 1 12510
+ 12563 12601
* 5 12513
+ 12566 12603
= 12604 1
+ 12510 12601
+ 12513 12603
= 12607 12557
= 12603 1
+ 52 12322
+ 8701 12324
= 12611 1
+ 1 12322
+ 5 12324
= 12614 8
refl 12613
law 12616
subst 12615 12322 12045 12331 12617
+ 1 12324
= 12611 12619
refl 12610
law 12621
subst 12620 52 1 8762 12622
subst 12612 12613 12574 12618 12623
spec 8769 12240 8770
subst 12609 12610 12574 12624 12625
refl 12606
law 12627
subst 12608 12601 12574 12626 12628
+ 1 12603
= 12604 12630
= 12566 1
+ 10821 12363
+ 10821 12365
= 12634 1
+ 51 12363
+ 51 12365
= 12637 222
refl 12636
law 12639
subst 12638 12363 12240 12392 12640
= 12634 12396
refl 12633
law 12643
subst 12642 10821 51 10836 12644
subst 12635 12636 12510 12641 12645
spec 10843 12240 10844
subst 12632 12633 12510 12646 12647
refl 12602
law 12649
subst 12631 12563 12510 12648 12650
subst 12605 12606 12575 12629 12651
spec 8868 12510 12419
subst 12573 12602 12575 12652 12653
subst 12573 12575 12517 12600 12654
refl 12570
law 12656
subst 12572 12564 12517 12655 12657
+ 1 12567
= 12568 12659
refl 12565
law 12661
subst 12660 12563 12510 12648 12662
subst 12569 12570 12518 12658 12663
* 12512 1
+ 55 8866
= 12665 12666
spec 8869 222 8870
spec 12667 12510 12668
subst 12515 12565 12518 12664 12669
subst 12515 12518 12052 12562 12670
* 193 1
s 12672
* 12509 12673
* 12512 12042
= 12675 12665
= 12042 1
+ 12240 51
+ 12244 51
= 12679 1
+ 51 12036
+ 1 12681
spec 10156 12036 10158
+ 12036 51
+ 1 12684
+ 498 51
+ 5 12686
= 12687 8
= 12107 12444
spec 15 12036 1710
spec 12689 51 12690
refl 12685
law 12692
subst 12688 12684 12681 12691 12693
spec 12280 51 12281
subst 12680 12685 12682 12694 12695
subst 12680 12682 12510 12683 12696
s 12240
= 1 12679
+ 12240 0
s 12700
+ 12244 0
s 12702
= 12703 193
add0 12240
law 12705
refl 12701
law 12707
subst 12704 12700 12240 12706 12708
addS 12240 0
law 12710
subst 12680 12701 12698 12709 12711
refl 12678
law 12713
subst 12699 12678 12698 12712 12714
= 12042 193
= 12041 1
* 222 1
* 8865 5
= 12719 1
+ 55 12036
+ 234 498
= 12722 12444
refl 12721
law 12724
subst 12723 55 1 9251 12725
spec 8868 1 12419
subst 12720 12721 12240 12726 12727
= 12041 64
refl 12672
law 12730
subst 12729 193 222 11304 12731
subst 12717 12718 12240 12728 12732
refl 12673
law 12734
subst 12716 12672 12240 12733 12735
subst 12677 12698 12678 12715 12736
subst 12677 12678 12510 12697 12737
refl 12674
law 12739
subst 12676 12673 12510 12738 12740
* 1 12042
= 12043 12742
s 193
= 5581 1
+ 222 51
+ 8865 51
= 12747 1
+ 51 11285
+ 51 11256
= 12750 222
refl 12749
law 12752
subst 12751 11285 222 11287 12753
spec 10695 51 11281
subst 12748 12749 12509 12754 12755
s 222
= 1 12747
+ 222 0
s 12759
+ 8865 0
s 12761
= 12762 193
add0 222
law 12764
refl 12760
law 12766
subst 12763 12759 222 12765 12767
addS 222 0
law 12769
subst 12748 12760 12757 12768 12770
refl 12746
law 12772
subst 12758 12746 12757 12771 12773
= 5581 193
refl 12744
law 12776
subst 12775 193 222 11304 12777
subst 12745 12757 12746 12774 12778
subst 12745 12746 12509 12756 12779
* 12744 12673
refl 12781
law 12782
subst 12743 12744 12509 12780 12783
subst 12044 12674 12511 12741 12784
subst 12044 12511 12052 12671 12785
subst 12044 12052 12055 12508 12786
subst 12039 193 5 12040 12787
mp 12032 12033 12788
intro 12789
mp 12029 1710 12790
intro 12791
gen 12792
mp 196 12022 12793
intro 12794
dne 12795
intro 12796
gen 12797
mp 506 12020 12798
intro 12799
spec 198 1 1710
mp 358 2573 1710
mp 1722 12802 2583
intro 12803
mp 192 12801 12804
intro 12805
gen 12806
mp 497 12800 12807
intro 12808
imp 484 89
all 12810
= 7280 17
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
imp 771 12816
imp 12817 89
imp 12818 89
all 12819
imp 12820 89
* 193 5
spec 474 12822 1710
spec 12821 17 12823
imp 779 89
all 12825
imp 12826 89
spec 12825 1 1710
imp 7287 779
* 539 1
+ 12830 5
= 12831 249
imp 12832 89
all 12833
imp 12834 89
imp 12835 89
imp 5049 12836
imp 12837 89
imp 12838 5058
all 12839
= 477 676
imp 12841 89
all 12842
imp 12843 89
imp 12844 89
imp 259 12845
imp 12846 89
= 676 261
imp 12848 89
all 12849
imp 12850 89
imp 12851 89
imp 259 12852
imp 12853 89
imp 12847 12854
all 12855
all 12856
spec 488 112 1710
spec 12857 17 12858
spec 12840 5 12859
spec 12829 1 12860
mp 484 12861 1710
mp 268 12828 12862
intro 12863
mp 12827 1710 12864
intro 12865
gen 12866
mp 12811 12824 12867
intro 12868
dne 12869
gen 12870
gen 12871
gen 12872
mp 495 12809 12873
intro 12874
mp 483 1710 7426
intro 12876
dne 12877
mp 259 1710 12878
mp 481 1710 1710
intro 12880
intro 12881
mp 483 1710 12882
intro 12883
dne 12884
spec 622 1 1710
= 378 1
= 1 7439
subst 12888 477 127 1710 7450
subst 12887 477 261 7451 12889
mp 262 12886 12890
intro 12891
mp 624 1710 12892
intro 12893
gen 12894
mp 480 12885 12895
intro 12896
dne 12897
mp 265 12879 12898
intro 12899
intro 12900
gen 12901
gen 12902
gen 12903
gen 12904
mp 489 12875 12905
intro 12906
= 463 168
imp 12908 89
all 12909
imp 12910 89
imp 12911 89
imp 461 12912
imp 12913 89
imp 12914 89
all 12915
imp 12916 89
imp 473 12917
all 12918
= 7 168
imp 12920 89
all 12921
imp 12922 89
+ 12023 5
= 12924 0
imp 12925 89
all 12926
imp 12927 89
imp 12928 89
imp 12923 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
ind 473
+ 58 0
= 12936 0
imp 12937 89
all 12938
imp 12939 89
imp 12940 89
imp 414 12941
imp 12942 89
spec 12932 0 1710
mp 414 1710 11226
* 193 0
+ 12946 0
= 12947 0
spec 12938 0 1710
* 6 0
+ 12950 0
= 12951 1
mul0 193
law 12953
add0 12946
law 12955
subst 12952 12946 0 12954 12956
mp 12948 12949 12957
intro 12958
mp 12940 12945 12959
intro 12960
mp 12943 12944 12961
intro 12962
mp 12934 12935 12963
+ 726 5
= 12965 293
imp 12966 89
all 12967
imp 12968 89
imp 12969 89
imp 10323 12970
imp 12971 89
imp 12972 89
all 12973
imp 12974 89
mp 467 1710 1710
intro 12976
intro 12977
mp 469 1710 12978
intro 12979
dne 12980
+ 7488 5
= 12982 295
imp 12983 89
all 12984
imp 12985 89
imp 12986 89
imp 10406 12987
imp 12988 89
imp 12989 89
all 12990
imp 12991 89
= 6 293
imp 12993 89
= 5273 295
imp 12995 89
all 12996
imp 12997 89
+ 726 168
= 12999 293
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
imp 12998 13004
imp 13005 89
spec 12990 6 1710
imp 11255 89
= 5278 5
imp 13009 89
all 13010
imp 13011 89
imp 13008 13012
imp 4495 13013
spec 210 6 1710
spec 13014 293 13015
mp 6621 13016 1710
mp 12994 13017 1710
mp 12998 1710 13018
+ 462 6
= 13020 168
spec 13001 1 1710
+ 296 168
= 13023 1
s 463
s 7472
= 13026 193
refl 13025
law 13028
subst 13027 463 17 1710 13029
addS 462 5
law 13031
subst 13024 13025 168 13030 13032
mp 13021 13022 13033
intro 13034
mp 13003 13019 13035
intro 13036
mp 13006 13007 13037
intro 13038
mp 12992 1710 13039
intro 13040
+ 726 0
= 13042 293
imp 13043 89
all 13044
imp 13045 89
imp 13046 89
imp 8226 13047
imp 13048 89
spec 12990 0 1710
spec 414 112 1710
mp 8226 1710 13051
* 293 193
+ 13053 0
= 13054 168
spec 13044 193 1710
+ 7915 0
= 13057 1
+ 462 293
= 7756 1
+ 64 1
+ 64 168
= 13061 13062
= 1 295
= 1 168
refl 6
law 13066
subst 13065 6 293 1710 13067
refl 293
law 13069
subst 13064 293 6 13068 13070
+ 58 6
refl 13072
law 13073
subst 13063 6 293 13071 13074
subst 13060 13020 168 13033 13075
mulS 293 1
law 13077
add0 13053
law 13079
subst 13058 13053 13059 13078 13080
subst 13058 13059 168 13076 13081
mp 13055 13056 13082
intro 13083
mp 13046 13052 13084
intro 13085
mp 13049 13050 13086
intro 13087
mp 12992 1710 13088
intro 13089
mp 12994 13041 13090
intro 13091
dne 13092
mp 12992 1710 13093
intro 13094
gen 13095
mp 466 12981 13096
intro 13097
dne 13098
intro 13099
mp 469 1710 7646
intro 13101
dne 13102
mp 461 13100 13103
mp 12975 1710 13104
intro 13105
gen 13106
mp 472 1710 13107
intro 13108
dne 13109
intro 13110
gen 13111
mp 12919 12964 13112
gen 13113
mp 475 12907 13114
intro 13115
= 8 293
imp 13117 89
all 13118
imp 13119 89
imp 13120 443
imp 358 13121
all 13122
imp 13123 447
imp 13124 89
imp 13125 89
imp 358 13126
imp 13127 89
imp 13128 89
all 13129
imp 13130 89
imp 455 13131
all 13132
imp 1365 443
imp 358 13134
all 13135
imp 13136 200
imp 13137 89
imp 13138 89
imp 358 13139
imp 13140 89
imp 13141 89
all 13142
imp 13143 89
ind 455
= 59 168
imp 13146 89
all 13147
imp 13148 89
imp 1365 13149
imp 358 13150
all 13151
imp 102 89
imp 13152 13153
imp 13154 89
imp 13155 89
imp 414 13156
imp 13157 89
spec 13142 193 1710
= 222 0
imp 13160 89
all 13161
imp 13162 89
spec 181 0 1710
spec 2358 1 2359
spec 2357 0 13165
mp 358 13166 1710
mp 1365 13167 1710
mp 13163 13164 13168
intro 13169
dne 13170
intro 13171
intro 13172
gen 13173
mp 13152 1710 13174
mp 102 13175 7262
intro 13176
mp 13155 12945 13177
intro 13178
mp 13158 13159 13179
intro 13180
mp 13144 13145 13181
= 8 295
imp 13183 89
all 13184
imp 13185 89
imp 13186 443
imp 358 13187
all 13188
imp 790 89
imp 13189 13190
imp 13191 89
imp 13192 89
imp 358 13193
imp 13194 89
imp 13195 89
all 13196
imp 13197 89
* 5 168
= 222 13199
imp 13200 89
all 13201
imp 13202 89
* 17 293
= 59 13204
imp 13205 89
all 13206
imp 13207 89
imp 13120 13208
imp 358 13209
all 13210
= 113 13199
imp 13212 89
all 13213
imp 13214 89
imp 13215 89
imp 13211 13216
imp 13217 89
imp 13218 89
imp 13203 13219
imp 13220 89
spec 13196 12486 1710
= 222 168
imp 13223 89
all 13224
imp 13225 89
spec 421 6 2722
mp 358 13227 1710
spec 414 5 1710
mp 13226 13228 13229
mp 13203 1710 13230
imp 13065 89
= 70 112
imp 13233 89
all 13234
imp 13235 89
= 70 148
imp 13237 89
all 13238
imp 13239 89
imp 13236 13240
spec 435 1 1710
spec 434 5 13242
spec 13241 168 13243
imp 522 574
imp 358 13245
spec 13246 1 1710
mp 358 13247 1710
spec 437 17 10529
spec 209 168 8012
mp 13120 13250 1710
mp 13232 13251 1710
mp 461 13249 13252
mp 326 13248 13253
mp 443 13244 13254
mp 13208 1710 13255
intro 13256
= 64 13199
spec 13206 5 1710
= 4915 13204
subst 1980 1 168 1710 2099
* 1 293
= 462 13262
spec 66 168 1710
spec 13263 5 13264
subst 13260 168 1 13261 13265
mp 13258 13259 13266
intro 13267
mp 13208 1710 13268
intro 13269
mp 13232 13257 13270
intro 13271
dne 13272
intro 13273
intro 13274
gen 13275
mp 13211 1710 13276
= 8 13199
imp 13278 89
all 13279
imp 13280 89
spec 6415 1 6416
spec 2159 12486 13282
mp 121 13283 1710
spec 364 1 1710
spec 363 6 13285
mp 13226 13286 13229
mp 13281 13284 13287
mp 13215 13277 13288
intro 13289
mp 13218 13231 13290
intro 13291
mp 13221 13222 13292
intro 13293
intro 13294
mp 121 1710 1710
intro 13296
intro 13297
mp 448 1710 13298
intro 13299
dne 13300
mp 121 13295 13301
intro 13302
mp 446 1710 1710
intro 13304
intro 13305
mp 448 1710 13306
intro 13307
dne 13308
mp 446 13303 13309
intro 13310
mp 449 1710 1710
intro 13312
intro 13313
mp 451 1710 13314
intro 13315
dne 13316
mp 449 13311 13317
intro 13318
mp 451 1710 6583
intro 13320
dne 13321
mp 358 13319 13322
intro 13323
mp 452 13324 1710
mp 13198 1710 13325
intro 13326
gen 13327
mp 454 1710 13328
intro 13329
dne 13330
intro 13331
gen 13332
mp 13133 13182 13333
gen 13334
mp 457 13116 13335
intro 13336
+ 3627 1
= 13338 11256
imp 13339 89
all 13340
imp 13341 89
= 3682 18
imp 13343 89
all 13344
imp 13345 89
imp 13346 2157
all 13347
spec 166 5 1710
spec 13348 1 13349
spec 164 51 13350
= 169 11256
imp 13352 89
all 13353
imp 13354 89
= 13338 168
imp 13356 89
all 13357
imp 13358 89
+ 3632 1
= 13360 293
imp 13361 89
all 13362
imp 13363 89
= 13360 5
imp 13365 89
all 13366
imp 13367 89
imp 4495 13368
imp 13364 13369
+ 3669 1
= 13371 17
imp 13372 89
all 13373
imp 13374 89
= 13371 5
imp 13376 89
all 13377
imp 13378 89
imp 108 13379
imp 13375 13380
all 13381
spec 125 11256 1710
spec 13382 6 13383
spec 13370 11285 13384
= 11256 6
imp 11259 13368
spec 110 11256 1710
spec 13387 6 13388
subst 13065 6 8865 11274 13067
subst 11259 8865 6 13390 11257
mp 13386 13389 13391
mp 13359 13385 13392
= 7 11256
imp 13394 89
all 13395
imp 13396 89
= 294 168
imp 13398 89
all 13399
imp 13400 89
imp 186 4495
imp 13401 13402
spec 4508 193 4509
spec 13403 11285 13404
mp 173 13405 1710
= 193 11285
imp 11284 186
spec 110 193 1710
spec 13408 11285 13409
subst 11288 11285 222 11287 11302
subst 11284 222 11285 13411 11304
mp 13407 13410 13412
mp 13397 13406 13413
mp 13355 13393 13414
mp 13342 13351 13415
intro 13416
gen 13417
gen 13418
mp 439 13337 13419
intro 13420
= 2758 507
imp 13422 89
all 13423
imp 13424 89
* 112 64
= 13426 69
spec 13423 64 1710
* 127 9344
= 13429 1
* 424 5
* 2833 17
= 13432 4915
refl 13431
law 13434
subst 13433 424 17 1710 13435
= 1 13432
spec 3543 5 3550
subst 13437 13431 13426 13438 13435
subst 13430 13431 69 13436 13439
mp 13427 13428 13440
intro 13441
mp 13425 1710 13442
intro 13443
gen 13444
mp 427 1710 13445
intro 13446
dne 13447
intro 13448
gen 13449
gen 13450
gen 13451
mp 436 13421 13452
intro 13453
+ 10821 1
= 13455 69
imp 13456 89
all 13457
imp 13458 89
= 222 10821
imp 13460 89
all 13461
imp 13462 89
= 13455 5
imp 13464 89
all 13465
imp 13466 89
imp 13467 358
imp 13463 13468
spec 2358 10821 2359
spec 13469 59 13470
= 51 10821
= 51 1
imp 13473 358
spec 110 51 1710
spec 13474 10821 13475
= 1 10821
refl 10821
law 13478
subst 13477 10821 51 10836 13479
mp 13472 13476 13480
mp 13463 13471 13481
= 13455 148
imp 13483 89
all 13484
imp 13485 89
imp 358 13486
imp 651 13487
= 8237 2833
imp 13489 89
all 13490
imp 13491 89
imp 108 13492
imp 518 13493
all 13494
spec 8252 5 8253
spec 13495 51 13496
spec 13488 1 13497
mp 226 13498 1710
mp 358 13499 1710
mp 13459 13482 13500
intro 13501
intro 13502
gen 13503
gen 13504
mp 423 13454 13505
intro 13506
imp 97 414
spec 175 0 1710
spec 13508 1 13509
mp 97 13510 2135
gen 13511
mp 415 13507 13512
intro 13513
= 51 241
imp 13515 89
all 13516
imp 13517 89
imp 13518 89
imp 239 13519
imp 13520 89
= 51 261
imp 13522 89
all 13523
imp 13524 89
imp 13525 89
imp 259 13526
imp 13527 89
s 327
+ 13529 1
= 13530 275
imp 13531 89
all 13532
imp 13533 89
+ 280 327
= 51 13535
imp 13536 89
all 13537
imp 13538 89
imp 13539 89
imp 13534 13540
imp 13541 89
imp 13528 13542
imp 377 13543
all 13544
all 13545
imp 13521 89
imp 13546 13547
imp 13548 89
imp 13549 89
imp 13521 13550
imp 13551 89
imp 13552 89
all 13553
imp 13554 89
spec 407 51 1710
s 10821
= 217 13557
imp 13558 89
all 13559
imp 13560 89
* 1 13557
+ 13562 51
= 51 13563
imp 13564 89
all 13565
imp 13566 89
imp 13567 89
imp 13561 13568
imp 13569 89
* 168 51
s 13571
= 7 13572
imp 13573 89
all 13574
imp 13575 89
* 1 13572
+ 13577 5
= 51 13578
imp 13579 89
all 13580
imp 13581 89
imp 13582 89
imp 13576 13583
imp 13584 89
s 9320
+ 13586 1
* 273 51
s 13588
= 13587 13589
imp 13590 89
all 13591
imp 13592 89
* 1 13589
+ 13594 9320
= 51 13595
imp 13596 89
all 13597
imp 13598 89
imp 13599 89
imp 13593 13600
imp 13601 89
imp 13585 13602
imp 377 13603
all 13604
all 13605
imp 13570 89
imp 13606 13607
imp 13608 89
imp 13609 89
imp 13570 13610
imp 13611 89
spec 13553 51 1710
+ 216 0
= 13614 13557
spec 13559 0 1710
= 13614 1
+ 51 51
= 1 13557
= 13557 1
= 1 13618
= 13618 1
+ 51 0
s 13623
= 13624 193
add0 51
law 13626
refl 13624
law 13628
subst 13625 13623 51 13627 13629
addS 51 0
law 13631
subst 13622 13624 216 13630 13632
refl 13618
law 13634
subst 13621 13618 216 13633 13635
= 13557 193
refl 13557
law 13638
subst 13637 10821 51 10836 13639
subst 13620 216 13618 13636 13640
subst 13619 13557 13618 13641 13639
+ 13618 0
add0 13618
law 13644
= 13614 11290
refl 13614
law 13647
subst 13646 216 13618 13636 13648
subst 13617 13643 13618 13645 13649
subst 13617 13618 13557 13642 13650
mp 13615 13616 13651
intro 13652
mp 13561 1710 13653
* 0 13557
+ 13655 51
= 51 13656
spec 13565 0 1710
= 1 13656
= 13656 1
+ 0 51
spec 3 51 1710
= 13656 11285
= 13655 1
* 0 13618
spec 49 13618 1710
= 13655 48
refl 13655
law 13668
subst 13667 13557 13618 13641 13669
subst 13664 13665 0 13666 13670
refl 13656
law 13672
subst 13663 13655 0 13671 13673
subst 13660 13661 51 13662 13674
subst 13659 13656 51 13675 13673
mp 13657 13658 13676
intro 13677
mp 13567 13654 13678
intro 13679
mp 13570 1710 13680
mp 13606 1710 6677
mp 13570 13682 13680
intro 13683
mp 13609 13681 13684
intro 13685
mp 13612 13613 13686
intro 13687
mp 13555 13556 13688
intro 13689
gen 13690
mp 410 13514 13691
intro 13692
+ 148 1
= 13694 17
imp 13695 89
all 13696
imp 13697 89
= 113 148
imp 13699 89
all 13700
imp 13701 89
= 128 146
imp 13703 89
all 13704
imp 13705 89
= 147 5
imp 13707 89
all 13708
imp 13709 89
imp 13710 790
imp 13706 13711
spec 6415 70 6416
spec 13712 5 13713
= 128 2833
imp 13715 89
all 13716
imp 13717 89
imp 358 13718
spec 364 17 1710
spec 13719 1 13720
spec 1725 1 1726
mp 97 13722 2135
subst 191 0 1 1710 1731
mp 191 1710 13724
intro 13725
mp 1723 13723 13726
mp 358 13721 13727
mp 13702 13714 13728
= 148 1
imp 13730 13710
spec 110 70 1710
spec 13731 5 13732
mp 366 13733 1710
mp 13698 13729 13734
intro 13735
* 17 0
mul0 17
law 13738
= 148 424
refl 70
law 13741
subst 13740 1 0 1710 13742
subst 13730 13737 0 13739 13743
= 1 148
subst 13745 70 5 1710 13742
subst 3987 70 0 13744 13746
mp 232 1710 13747
intro 13748
mp 192 13736 13749
mp 117 1710 13750
intro 13751
gen 13752
mp 368 1710 13753
intro 13754
dne 13755
intro 13756
intro 13757
gen 13758
gen 13759
mp 373 13693 13760
intro 13761
+ 8704 1
= 13763 69
imp 13764 89
all 13765
imp 13766 89
= 25 8704
imp 13768 89
all 13769
imp 13770 89
= 113 9525
imp 13772 89
all 13773
imp 13774 89
+ 9525 1
= 13776 5
imp 13777 89
all 13778
imp 13779 89
imp 13780 121
imp 13775 13781
spec 2160 8701 2161
spec 13782 59 13783
= 5 8701
spec 8019 8701 8020
= 1 8704
refl 8701
law 13788
subst 13787 8701 5 3330 13789
mp 13785 13786 13790
mp 13771 13784 13791
= 13776 148
imp 13793 89
all 13794
imp 13795 89
imp 358 13796
imp 1416 13797
= 147 2833
imp 13799 89
all 13800
imp 13801 89
imp 108 13802
imp 8218 13803
all 13804
= 1273 112
imp 13806 89
all 13807
imp 13808 89
* 378 17
+ 13810 1
= 13811 148
imp 13812 89
all 13813
imp 13814 89
imp 108 13815
imp 13809 13816
all 13817
all 13818
spec 157 5 1710
spec 13819 5 13820
spec 13805 51 13821
spec 13798 1 13822
mp 1381 13823 1738
mp 358 13824 1710
mp 13767 13792 13825
intro 13826
gen 13827
gen 13828
mp 365 13762 13829
intro 13830
mp 345 1710 1710
intro 13832
intro 13833
mp 347 1710 13834
intro 13835
dne 13836
mp 342 1710 1710
intro 13838
intro 13839
mp 344 13837 13840
intro 13841
dne 13842
mp 221 13843 1710
mp 226 13844 1710
intro 13845
intro 13846
intro 13847
gen 13848
gen 13849
gen 13850
mp 354 13831 13851
intro 13852
spec 4508 1 4509
spec 10300 5 13854
spec 5562 1 5563
mp 108 13856 1710
mp 187 13857 1710
mp 186 13855 13858
mp 204 13859 1710
mp 6658 6659 13860
intro 13861
dne 13862
intro 13863
intro 13864
gen 13865
gen 13866
mp 215 13853 13867
intro 13868
mp 192 12801 1710
= 718 112
imp 13871 89
all 13872
imp 13873 89
spec 13872 1 1710
+ 295 5
= 13876 1
= 1 133
refl 135
law 13879
subst 13878 135 17 1710 13880
subst 4187 17 135 13881 4195
= 13876 128
+ 51 3628
+ 112 193
+ 127 6
= 1 13886
= 13886 1
+ 127 8865
= 13889 1
+ 51 3681
= 13891 222
spec 9095 1 9096
refl 3660
law 13894
subst 13892 113 3628 13893 13895
+ 127 222
+ 51 128
= 13897 13898
spec 9107 51 9108
spec 13899 1 13900
subst 13890 3660 13884 13896 13901
= 13886 128
refl 13885
law 13904
subst 13903 193 222 11304 13905
subst 13888 3659 13884 13902 13906
subst 13887 13885 13884 13907 13905
+ 3601 1
+ 3657 5
= 13910 1
+ 3657 1
= 13912 13898
spec 10696 112 10697
spec 13913 1 13914
subst 13911 3660 13884 13896 13915
= 13876 13
refl 294
law 13918
subst 13917 293 3601 9699 13919
subst 13877 13909 13884 13916 13920
subst 13877 13884 13885 13908 13921
subst 13883 193 5 12040 13922
subst 13877 135 17 13882 13923
mp 10295 13875 13924
intro 13925
mp 13874 1710 13926
intro 13927
gen 13928
mp 196 13870 13929
intro 13930
dne 13931
mp 10298 1710 13932
intro 13933
= 112 113
subst 13935 0 1 2583 3369
subst 4791 25 5 1710 13936
mp 37 1710 13937
intro 13938
dne 13939
mp 10298 1710 13940
intro 13941
mp 192 13934 13942
intro 13943
dne 13944
mp 10298 1710 13945
intro 13946
gen 13947
mp 107 1710 13948
intro 13949
dne 13950
intro 13951
intro 13952
gen 13953
gen 13954
mp 211 13869 13955
intro 13956
imp 186 89
= 8 168
imp 13959 89
all 13960
imp 13961 89
imp 13958 13962
all 13963
imp 206 13964
all 13965
imp 97 89
imp 13967 1365
all 13968
ind 206
mp 97 1710 2135
intro 13971
dne 13972
intro 13973
gen 13974
mp 13969 13970 13975
= 25 293
imp 13977 89
all 13978
imp 13979 89
spec 175 1 1710
spec 174 17 13981
imp 13190 522
spec 13983 1 1710
= 718 6
imp 13985 89
all 13986
imp 13987 89
imp 790 13988
spec 175 17 1710
spec 13989 1 13990
mp 121 13991 1710
subst 4505 193 5 12040 13992
mp 10298 1710 13993
intro 13994
mp 447 13984 13995
mp 326 13982 13996
subst 13186 193 5 12040 13997
mp 13980 1710 13998
intro 13999
gen 14000
mp 196 13870 14001
intro 14002
dne 14003
mp 13962 1710 14004
intro 14005
spec 97 6 1710
subst 13120 0 1 2583 14007
mp 13962 1710 14008
intro 14009
mp 192 14006 14010
intro 14011
dne 14012
intro 14013
gen 14014
intro 14015
gen 14016
mp 13966 13976 14017
mp 207 13957 14018
intro 14019
= 193 0
imp 14021 89
= 6 193
imp 14023 89
all 14024
imp 14025 89
imp 14022 14026
imp 198 14027
all 14028
= 0 0
imp 14030 89
= 0 193
imp 14032 89
all 14033
imp 14034 89
imp 14031 14035
ind 198
mp 14030 1710 1731
intro 14038
dne 14039
intro 14040
mp 14036 14037 14041
= 193 193
spec 14024 1 1710
refl 193
law 14045
mp 14043 14044 14046
intro 14047
intro 14048
intro 14049
gen 14050
mp 14029 14042 14051
mp 199 14020 14052
intro 14053
mp 186 13855 1710
spec 110 1 1710
spec 109 5 14056
subst 2712 5 1 1710 2720
mp 1980 14057 14058
mp 204 14055 14059
mp 6658 6659 14060
intro 14061
intro 14062
gen 14063
gen 14064
mp 190 14054 14065
intro 14066
nz 1
law 14068
+ 5 193
= 14070 11260
+ 1 6
= 14072 11290
= 6 0
imp 14073 14074
+ 1 168
= 14076 13
= 168 5
imp 14077 14078
all 14079
spec 46 193 1710
spec 14080 0 14081
spec 14075 5 14082
+ 17 6
= 14084 1
= 1 3362
refl 11260
law 14087
subst 14086 11260 5 11264 14088
subst 11240 5 11260 14089 1710
+ 17 8865
= 14091 1
+ 17 222
= 14093 11249
spec 8949 51 8950
spec 14094 1 14095
subst 14092 10155 11237 11247 14096
= 14084 25
refl 14070
law 14099
subst 14098 193 222 11304 14100
subst 14085 10154 11237 14097 14101
subst 14085 11237 7 11279 14102
subst 14085 7 11260 14090 14103
mp 14071 14083 14104
mp 14021 14069 14105
mp 89 1710 14106
intro 14107
gen 14108
mp 179 1710 14109
intro 14110
dne 14111
intro 14112
gen 14113
mp 182 14067 14114
intro 14115
spec 13399 1 1710
+ 293 5
= 14118 193
= 1 135
refl 25
law 14121
subst 14120 25 5 1710 14122
subst 2712 5 25 14123 2720
= 14118 1
+ 51 42
s 25
s 135
= 1 14128
= 14128 1
+ 42 51
+ 5 112
+ 14132 51
= 14133 1
+ 1 3599
spec 10156 17 10158
+ 1 3627
+ 5 3632
= 14138 8
refl 14137
law 14140
subst 14139 3627 3599 3631 14141
+ 14132 1
= 14143 8947
spec 22 17 8650
spec 14144 51 14145
subst 14134 14137 14135 14142 14146
subst 14134 14135 14126 14136 14147
s 42
= 1 14133
+ 42 0
s 14151
+ 14132 0
s 14153
= 14154 193
add0 42
law 14156
refl 14152
law 14158
subst 14155 14151 42 14157 14159
addS 42 0
law 14161
subst 14134 14152 14149 14160 14162
refl 14131
law 14164
subst 14150 14131 14149 14163 14165
= 14128 193
spec 3629 1 3630
refl 14127
law 14169
subst 14167 25 42 14168 14170
subst 14130 14149 14131 14166 14171
subst 14130 14131 14126 14148 14172
subst 14129 14127 14126 14173 14170
+ 3601 5
= 14175 1
+ 51 135
= 14177 222
refl 11249
law 14179
subst 14178 25 42 14168 14180
= 13909 3660
spec 10696 17 10697
spec 14182 1 14183
subst 14176 11249 14126 14181 14184
= 14118 13
refl 169
law 14187
subst 14186 168 3599 3647 14188
subst 14125 11248 14126 14185 14189
subst 14125 14126 14127 14174 14190
subst 14119 25 5 14124 14191
mp 170 14117 14192
intro 14193
mp 13401 1710 14194
intro 14195
gen 14196
mp 107 1710 14197
intro 14198
dne 14199
intro 14200
gen 14201
gen 14202
mp 176 14116 14203
intro 14204
spec 130 1 1710
+ 113 5
= 14207 18
= 3682 113
= 3681 112
imp 14209 14210
= 6118 8
= 6117 5
imp 14212 14213
all 14214
spec 40 113 1710
spec 14215 17 14216
spec 14211 5 14217
+ 3681 17
= 14219 1
+ 1 14132
+ 133 5
= 1 14222
= 14222 1
+ 3594 5
= 14225 1
+ 5 3628
spec 32 112 8965
+ 17 3681
= 14229 25
refl 8947
law 14231
subst 14230 113 3628 13893 14232
+ 3594 1
+ 17 128
= 14234 14235
spec 8607 112 8608
spec 14236 1 14237
subst 14226 8947 14227 14233 14238
subst 14226 14227 14221 14228 14239
= 14222 13
spec 9095 5 9096
refl 159
law 14243
subst 14241 135 14132 14242 14244
subst 14224 14143 14221 14240 14245
subst 14223 159 14221 14246 14244
+ 3628 5
+ 5 127
+ 14249 17
= 14250 1
+ 1 135
+ 5 133
= 14253 8
refl 14252
law 14255
subst 14254 135 14132 14242 14256
+ 14249 1
= 14258 3663
spec 22 112 8650
spec 14259 5 14260
subst 14251 14252 14221 14257 14261
= 14219 42
refl 14207
law 14264
subst 14263 113 3628 13893 14265
subst 14220 14248 14221 14262 14266
subst 14220 14221 159 14247 14267
subst 14220 159 18 1710 14268
mp 14208 14218 14269
mp 114 14206 14270
intro 14271
mp 132 1710 14272
intro 14273
gen 14274
mp 162 1710 14275
intro 14276
dne 14277
intro 14278
gen 14279
gen 14280
gen 14281
mp 167 14205 14282
intro 14283
+ 1156 1
= 14285 146
imp 14286 89
all 14287
imp 14288 89
+ 3445 1
= 14290 1156
imp 14291 89
all 14292
imp 14293 89
+ 9320 2758
+ 1156 14295
= 14296 146
spec 14292 14295 1710
+ 5084 64
+ 3445 14299
= 14300 1076
= 1 8494
refl 633
law 14303
subst 14302 633 127 1710 14304
subst 7441 127 633 14305 7443
* 8494 5
+ 5084 14307
+ 3445 14308
* 8494 1
= 14309 14310
= 1 3681
refl 113
law 14313
subst 14312 113 17 1710 14314
subst 4187 17 113 14315 4195
= 14309 1
+ 9320 931
+ 2698 14318
+ 64 14319
* 633 113
* 8494 3681
= 1 14322
= 14322 1
+ 5 378
* 14325 3628
+ 17 249
* 14327 14249
= 14328 1
+ 64 9320
+ 2698 931
+ 14330 14331
+ 9344 5084
+ 971 4992
+ 14333 14334
= 14335 1
+ 9320 14331
+ 64 14337
+ 5084 14334
+ 9344 14339
= 14340 9362
+ 5084 8577
+ 971 10681
= 14342 14343
spec 11711 2698 11712
spec 14344 931 14345
refl 14338
law 14347
subst 14341 14337 14319 14346 14348
+ 14333 1
+ 9344 10681
= 14350 14351
spec 9472 9320 9473
spec 14352 14331 14353
subst 14336 14338 14320 14349 14354
* 5 3628
* 378 3628
+ 14356 14357
* 17 14249
* 249 14249
+ 14359 14360
= 14361 1
+ 14330 14357
+ 14333 14360
= 14364 14350
= 14360 1
+ 2763 1156
+ 9172 3445
= 14368 1
+ 2698 1156
+ 971 3445
= 14371 8577
spec 9179 112 9180
refl 14370
law 14374
subst 14372 1156 931 14373 14375
+ 1 3445
= 14368 14377
refl 14367
law 14379
subst 14378 2763 2698 9181 14380
subst 14369 14370 14331 14376 14381
* 249 8
+ 9172 9178
= 14383 14384
* 676 8
* 676 5
+ 14387 11855
= 14386 14388
all 14389
spec 74 378 1710
spec 14390 1 14391
spec 14385 112 14392
subst 14366 14367 14331 14382 14393
refl 14363
law 14395
subst 14365 14357 14331 14394 14396
+ 1 14360
= 14361 14398
= 14359 1
+ 59 9320
+ 69 5084
= 14402 11548
refl 14401
law 14404
subst 14403 59 64 10741 14405
spec 8718 1 8719
spec 72 112 14407
subst 14400 14401 14330 14406 14408
refl 14358
law 14410
subst 14399 14356 14330 14409 14411
subst 14362 14363 14332 14397 14412
* 14327 1
+ 70 9178
= 14414 14415
* 135 1
+ 424 59
= 14417 14418
all 14419
spec 80 5 1710
spec 14420 378 14421
spec 14416 3628 14422
subst 14329 14358 14332 14413 14423
subst 14329 14332 14320 14355 14424
* 14325 113
* 14327 3681
= 14427 14414
refl 14426
law 14429
subst 14428 113 3628 13893 14430
* 1 3681
= 14322 14432
spec 8810 5 8811
refl 14321
law 14435
subst 14433 633 14325 14434 14436
subst 14324 14426 14326 14431 14437
subst 14324 14326 14320 14425 14438
subst 14323 14321 14320 14439 14436
+ 2698 9320
+ 64 14441
+ 931 14442
+ 971 5084
+ 9344 14444
+ 4992 14445
= 14446 1
+ 931 14441
+ 64 14448
+ 4992 14444
+ 9344 14450
= 14451 9362
= 14450 1
+ 931 9320
+ 2698 14454
+ 4992 5084
+ 971 14456
= 14457 8577
+ 4992 1
+ 1 4992
= 14459 14460
spec 15 931 1710
spec 14461 9320 14462
refl 14455
law 14464
subst 14458 14454 14318 14463 14465
+ 4992 8577
+ 971 14459
= 14467 14468
+ 5019 8
+ 5019 1
+ 5 14471
= 14470 14472
all 14473
spec 34 931 1710
spec 14474 2698 14475
spec 14469 9320 14476
subst 14453 14455 14319 14466 14477
refl 14449
law 14479
subst 14452 14448 14319 14478 14480
+ 4992 9362
+ 9344 14459
= 14482 14483
spec 14474 64 14475
spec 14484 14441 14485
subst 14447 14449 14320 14481 14486
* 633 1
+ 9320 14488
+ 931 14489
+ 4992 14308
= 14491 14459
= 14308 1
+ 64 2698
+ 9320 14494
+ 9344 971
+ 5084 14496
= 14497 1
+ 9320 2698
+ 64 14499
+ 5084 971
+ 9344 14501
= 14502 9362
spec 11549 2698 11550
refl 14500
law 14505
subst 14503 14499 14441 14504 14506
+ 5084 9362
= 14508 14351
spec 11711 64 11712
spec 14509 2698 14510
subst 14498 14500 14442 14507 14511
= 14308 10681
= 14307 1
* 14325 1
* 14327 5
= 14516 1
+ 59 2763
+ 69 9172
= 14519 1
+ 64 2763
+ 9344 9172
= 14522 9362
refl 14521
law 14524
subst 14523 2763 2698 9181 14525
= 14519 9185
refl 14518
law 14528
subst 14527 59 64 10741 14529
subst 14520 14521 14494 14526 14530
spec 14416 1 14422
subst 14517 14518 14494 14531 14532
= 14307 64
refl 14488
law 14535
subst 14534 633 14325 14434 14536
subst 14514 14515 14494 14533 14537
refl 14489
law 14539
subst 14513 14488 14494 14538 14540
subst 14493 14495 14442 14512 14541
refl 14490
law 14543
subst 14492 14489 14442 14542 14544
+ 1 14308
= 14309 14546
+ 1156 14489
refl 14548
law 14549
subst 14547 1156 931 14373 14550
subst 14317 14490 14443 14545 14551
subst 14317 14443 14320 14487 14552
subst 14317 14320 14321 14440 14553
subst 14311 113 17 14316 14554
subst 14301 633 127 14306 14555
mp 14297 14298 14556
intro 14557
mp 14294 1710 14558
intro 14559
gen 14560
mp 116 1710 14561
intro 14562
dne 14563
mp 14289 1710 14564
intro 14565
gen 14566
mp 131 1710 14567
intro 14568
dne 14569
intro 14570
intro 14571
gen 14572
gen 14573
gen 14574
gen 14575
mp 158 14284 14576
intro 14577
+ 3591 1
= 14579 133
imp 14580 89
all 14581
imp 14582 89
+ 1159 1
= 14584 3591
imp 14585 89
all 14586
imp 14587 89
+ 3591 8
= 14589 133
spec 14586 8 1710
+ 1159 18
= 14592 3628
+ 8494 1
= 14592 14594
= 14592 1
+ 5 3654
+ 1 14597
+ 633 113
+ 8494 3681
= 1 14600
= 14600 1
+ 14325 3628
+ 14327 14249
= 14604 1
+ 1 3654
+ 5 14606
spec 32 3654 8965
+ 378 3628
+ 5 14609
+ 249 14249
+ 17 14611
= 14612 25
= 14611 1
+ 1 3591
+ 5 1159
= 14616 8
spec 8810 112 8811
refl 14615
law 14619
subst 14617 3591 3654 14618 14620
+ 676 8
+ 5 1538
= 14622 14623
all 14624
spec 34 378 1710
spec 14625 1 14626
spec 3619 112 14627
subst 14614 14615 14606 14621 14628
refl 14610
law 14630
subst 14613 14609 14606 14629 14631
+ 14327 1
+ 17 1421
= 14633 14634
spec 8607 378 8608
spec 14635 3628 14636
subst 14605 14610 14607 14632 14637
subst 14605 14607 14598 14608 14638
+ 14325 113
+ 14327 3681
= 14641 14633
refl 14640
law 14643
subst 14642 113 3628 13893 14644
+ 1 3681
= 14600 14646
refl 14599
law 14648
subst 14647 633 14325 14434 14649
subst 14602 14640 14603 14645 14650
subst 14602 14603 14598 14639 14651
subst 14601 14599 14598 14652 14649
+ 3654 13
+ 127 249
+ 14655 8659
= 14656 1
+ 1 14325
+ 112 14658
+ 5 14327
+ 127 14660
= 14661 1
+ 112 14325
+ 1 14663
+ 127 14327
+ 5 14665
= 14666 8
+ 127 25
= 14668 14235
spec 9107 5 9108
spec 14669 378 14670
refl 14664
law 14672
subst 14667 14663 14597 14671 14673
spec 3664 14325 9115
subst 14662 14664 14598 14674 14675
+ 378 13
+ 112 14677
+ 249 8659
+ 127 14679
= 14680 128
= 14679 1
+ 1 633
+ 5 8494
= 14684 8
refl 14683
law 14686
subst 14685 633 14325 14434 14687
spec 3619 5 14627
subst 14682 14683 14658 14688 14689
refl 14678
law 14691
subst 14681 14677 14658 14690 14692
+ 14655 1
+ 127 1421
= 14694 14695
+ 633 1
= 14697 9104
all 14698
spec 23 112 1710
spec 14699 378 14700
spec 14696 13 14701
subst 14657 14678 14659 14693 14702
subst 14657 14659 14598 14676 14703
+ 3654 8
+ 14655 18
= 14706 14694
refl 14705
law 14708
subst 14707 8 13 8907 14709
+ 1 18
= 14592 14711
refl 14589
law 14713
subst 14712 3591 3654 14618 14714
subst 14596 14705 14654 14710 14715
subst 14596 14654 14598 14704 14716
subst 14596 14598 14599 14653 14717
subst 14595 113 17 14316 14718
subst 14593 633 127 14306 14719
mp 14590 14591 14720
intro 14721
mp 14588 1710 14722
intro 14723
gen 14724
mp 116 1710 14725
intro 14726
dne 14727
mp 14583 1710 14728
intro 14729
gen 14730
mp 131 1710 14731
intro 14732
dne 14733
intro 14734
intro 14735
gen 14736
gen 14737
gen 14738
gen 14739
mp 145 14578 14740
intro 14741
= 3662 17
spec 13807 8 1710
+ 378 18
= 14745 1
= 14745 13
= 1 6117
subst 14748 3681 112 1710 6247
refl 112
law 14750
subst 10484 112 3681 14749 14751
+ 1 14249
+ 6117 5
= 1 14754
= 14754 1
+ 6419 5
= 14757 1
+ 5 7474
spec 32 127 8965
+ 17 633
= 14761 25
spec 3608 1 3609
refl 3663
law 14764
subst 14762 128 7474 14763 14765
+ 6419 1
+ 17 1273
= 14767 14768
spec 8607 127 8608
spec 14769 1 14770
subst 14758 3663 14759 14766 14771
subst 14758 14759 14753 14760 14772
= 14754 13
spec 3608 5 3609
refl 3682
law 14776
subst 14774 3681 14249 14775 14777
subst 14756 14258 14753 14773 14778
subst 14755 3682 14753 14779 14777
+ 127 13
+ 378 8659
= 14782 1
+ 5 6117
= 14784 8
refl 14646
law 14786
subst 14785 3681 14249 14775 14787
spec 3620 1 3621
spec 9106 5 14789
subst 14783 14646 14753 14788 14790
= 14745 1273
refl 3662
law 14793
subst 14792 8 13 8907 14794
subst 14746 14781 14753 14791 14795
subst 14746 14753 3682 14780 14796
subst 14747 3681 112 14752 14797
subst 14746 113 17 14316 14798
mp 14743 14744 14799
intro 14800
mp 13809 1710 14801
intro 14802
gen 14803
mp 116 1710 14804
intro 14805
dne 14806
mp 2157 1710 14807
intro 14808
gen 14809
mp 116 1710 14810
intro 14811
dne 14812
intro 14813
intro 14814
gen 14815
gen 14816
gen 14817
mp 126 14742 14818
intro 14819
= 11260 1
spec 106 0 1710
= 3362 1
subst 14823 5 1 1710 11264
mp 14821 14822 14824
intro 14825
intro 14826
gen 14827
gen 14828
mp 111 14820 14829
intro 14830
= 11285 193
spec 100 51 1710
= 1 6
subst 14834 193 222 11304 14046
subst 11289 222 193 14835 11287
mp 14832 14833 14836
intro 14837
gen 14838
mp 103 14831 14839
intro 14840
spec 95 1 1710
spec 3 1 1710
mp 3 14842 14843
intro 14844
gen 14845
mp 98 14841 14846
intro 14847
= 11290 1
spec 90 0 1710
mp 14849 14850 11294
intro 14851
gen 14852
mp 93 14848 14853
intro 14854
* 69 193
* 5 193
* 17 14857
= 14856 14858
imp 84 14859
all 14860
* 59 0
* 1 0
* 5 14863
= 14862 14864
ind 84
* 69 0
= 14867 1
* 5 0
= 13737 70
= 1 14869
mul0 1
law 14872
refl 14863
law 14874
subst 14871 14863 0 14873 14875
refl 14869
law 14877
subst 14870 0 14863 14876 14878
= 1 13737
mul0 5
law 14881
subst 14880 14869 0 14882 14878
subst 1722 14869 14864 14879 14883
mul0 59
law 14885
subst 14868 0 14864 14884 14886
mp 14865 14866 14887
* 507 6
= 14889 1
+ 82 69
* 507 5
+ 14892 507
= 14893 1
+ 83 69
+ 11962 507
= 14896 1
+ 59 5
* 17 14898
+ 69 17
* 112 14900
= 14901 424
* 17 6
= 1 14903
mulS 5 1
law 14905
refl 14857
law 14907
subst 14904 14857 14898 14906 14908
refl 14899
law 14910
subst 14902 14898 14857 14909 14911
= 1 14901
+ 69 1
* 112 14914
+ 11962 424
= 14915 14916
spec 9538 59 9539
spec 14917 5 14918
subst 14913 14899 14895 14919 14911
subst 14897 14899 14858 14912 14920
= 14893 11046
refl 14891
law 14923
subst 14922 82 83 1710 14924
subst 14894 14895 14858 14921 14925
mulS 69 1
law 14927
subst 14890 14891 14858 14926 14928
intro 14929
gen 14930
mp 14861 14888 14931
gen 14932
gen 14933
mp 87 14855 14934
intro 14935
+ 112 17
* 14937 5
= 14938 1
* 1 18
* 5 14937
= 14941 1
+ 4915 64
+ 9320 9344
= 14944 1
+ 70 64
+ 148 9344
= 14947 13694
spec 66 1 1710
spec 65 5 14949
refl 14946
law 14951
subst 14948 64 59 14950 14952
+ 1 9344
= 14944 14954
spec 65 17 14949
refl 14943
law 14957
subst 14955 4915 70 14956 14958
subst 14945 14946 77 14953 14959
* 5 113
+ 9320 59
= 14961 14962
spec 73 17 8754
spec 14963 5 14964
subst 14942 14943 77 14960 14965
* 14937 1
* 1 14937
= 14967 14968
spec 66 18 1710
spec 14969 1 14970
subst 14939 14940 77 14966 14971
gen 14972
gen 14973
gen 14974
mp 81 14936 14975
intro 14976
* 17 14070
* 17 193
+ 69 14979
= 14978 14980
imp 72 14981
all 14982
* 5 11290
+ 59 14869
= 14984 14985
ind 72
* 17 11260
= 14988 1
= 69 1
+ 59 0
+ 69 0
= 14992 14914
refl 14991
law 14994
subst 14993 0 14869 14883 14995
= 1 14992
add0 59
law 14998
subst 14997 14991 59 14999 14995
subst 14990 14991 14985 14996 15000
= 14988 70
refl 14984
law 15003
subst 15002 11290 1 11294 15004
subst 14989 59 14985 15001 15005
mp 14986 14987 15006
* 112 14084
= 15008 1
* 17 9
s 18
* 112 15011
= 15012 1
+ 68 17
* 112 18
+ 15015 112
= 15016 1
+ 71 17
+ 507 148
+ 15019 112
= 15020 1
+ 70 17
+ 69 15022
+ 148 112
+ 507 15024
+ 507 1
= 15025 15026
* 112 6
= 1 15028
mulS 17 1
law 15030
refl 14979
law 15032
subst 15029 14979 15022 15031 15033
refl 15023
law 15035
subst 15027 15022 14979 15034 15036
+ 15019 1
+ 507 13694
= 15038 15039
+ 3251 5
+ 15041 1
+ 3251 8
= 15042 15043
all 15044
spec 23 69 1710
spec 15045 70 15046
spec 15040 17 15047
subst 15021 15023 14980 15037 15048
= 15016 3628
refl 15014
law 15051
subst 15050 68 71 1710 15052
subst 15017 15018 14980 15049 15053
mulS 17 8
law 15055
subst 15013 15014 14980 15054 15056
= 15008 424
addS 5 1
law 15059
refl 14978
law 15061
subst 15058 14070 9 15060 15062
subst 15009 15010 14980 15057 15063
intro 15064
gen 15065
mp 14983 15007 15066
gen 15067
gen 15068
mp 75 14977 15069
intro 15070
= 14857 12822
imp 65 15072
all 15073
= 14863 48
ind 65
= 14869 1
* 0 5
= 1 15078
spec 49 1 1710
refl 48
law 15081
subst 15079 48 0 15080 15082
subst 15077 0 48 15083 14873
mp 15075 15076 15084
= 14903 1
= 14900 1
+ 64 5
* 6 17
= 1 15089
spec 62 1 1710
spec 61 5 15091
refl 12822
law 15093
subst 15090 12822 15088 15092 15094
= 14900 42
refl 14898
law 15097
subst 15096 59 64 1710 15098
subst 15087 15088 12822 15095 15099
subst 15086 14898 12822 15100 14906
intro 15101
gen 15102
mp 15074 15085 15103
gen 15104
mp 67 15071 15105
intro 15106
* 6 193
+ 14857 193
= 15108 15109
imp 61 15110
all 15111
+ 14863 0
= 12946 15113
ind 61
= 12950 1
+ 14869 0
= 1 15117
add0 14863
law 15119
refl 15113
law 15121
subst 15118 15113 14863 15120 15122
subst 1722 14863 15113 15123 14876
subst 15116 0 15113 15124 12954
mp 15114 15115 15125
* 168 6
= 15127 1
+ 11513 168
= 15129 1
+ 60 6
+ 69 5
+ 15132 168
= 15133 1
+ 60 5
s 15135
+ 15132 17
s 15137
= 15138 1
+ 14898 1
s 15140
+ 14900 5
s 15142
= 15143 1
+ 14898 193
+ 14900 6
= 15146 14072
refl 15145
law 15148
subst 15147 14898 14857 14909 15149
= 1 15146
addS 14898 1
law 15152
subst 15151 15145 15141 15153 15149
subst 15144 15145 15109 15150 15154
= 15138 193
+ 15132 1
+ 14914 5
= 15157 15158
+ 603 1
+ 15026 5
= 15160 15161
all 15162
spec 29 59 1710
spec 15163 1 15164
spec 15159 5 15165
refl 15136
law 15167
subst 15156 15135 15140 15166 15168
subst 15139 15141 15109 15155 15169
addS 60 5
law 15171
subst 15134 15136 15109 15170 15172
= 15129 14076
subst 15174 58 60 1710 13074
subst 15130 15131 15109 15173 15175
mulS 6 1
law 15177
subst 15128 13072 15109 15176 15178
intro 15179
gen 15180
mp 15112 15126 15181
gen 15182
mp 63 15107 15183
intro 15184
* 51 193
= 15186 193
imp 56 15187
all 15188
* 51 0
= 15190 0
ind 56
mul0 51
law 15193
mp 15191 15192 15194
* 51 6
= 15196 1
+ 55 51
+ 234 51
= 15199 1
+ 55 0
s 15201
+ 234 0
s 15203
= 15204 1
s 55
= 235 193
refl 15206
law 15208
subst 15207 55 1 1710 15209
= 15204 193
add0 55
law 15212
refl 15202
law 15214
subst 15211 15201 55 15213 15215
subst 15205 15206 193 15210 15216
addS 55 0
law 15218
subst 15200 15202 193 15217 15219
mulS 51 1
law 15221
subst 15197 15198 193 15220 15222
intro 15223
gen 15224
mp 15189 15195 15225
mp 57 15185 15226
intro 15227
= 8701 1
+ 14863 1
+ 14869 5
= 15231 1
= 15231 13
refl 15230
law 15234
subst 15233 14863 0 14873 15235
subst 15232 2 1 14843 15236
mulS 1 0
law 15238
subst 15229 15230 1 15237 15239
gen 15240
mp 54 15228 15241
intro 15242
* 0 193
= 15244 0
imp 49 15245
all 15246
* 0 0
= 15248 0
ind 49
mul0 0
law 15251
mp 15249 15250 15252
* 0 6
= 15254 1
+ 48 0
+ 15078 0
= 15257 1
add0 48
law 15259
subst 15258 48 0 1710 15260
mulS 0 1
law 15262
subst 15255 15256 0 15261 15263
intro 15264
gen 15265
mp 15247 15253 15266
mp 50 15243 15267
intro 15268
= 113 25
imp 15270 4183
= 128 8
= 127 5
imp 15272 15273
all 15274
spec 40 17 1710
spec 15275 5 15276
spec 15271 1 15277
= 135 1
= 14132 1
spec 14 5 11286
subst 15280 13 8 15281 1710
subst 15279 42 8 15282 14168
mp 36 15278 15283
intro 15284
gen 15285
gen 15286
gen 15287
mp 47 15269 15288
intro 15289
+ 17 193
= 15291 14070
imp 15292 37
imp 38 15293
all 15294
= 11260 11290
imp 15296 104
ind 38
subst 14823 11290 1 11294 1710
subst 3987 11260 1 15299 14089
intro 15300
mp 15297 15298 15301
= 14127 9
inj 25 8
law 15304
+ 112 6
= 15306 1
subst 15307 14070 9 15060 1710
= 1 15306
addS 17 1
law 15310
refl 15291
law 15312
subst 15309 15291 14127 15311 15313
subst 14130 15291 9 15308 15314
mp 15303 15305 15315
mp 36 1710 15316
intro 15317
intro 15318
gen 15319
mp 15295 15302 15320
gen 15321
gen 15322
mp 41 15290 15323
intro 15324
+ 112 18
= 15326 1
+ 14937 5
= 15328 1
+ 8659 1
+ 17 112
+ 15331 1
= 15332 9389
spec 8607 17 8608
spec 15333 1 15334
= 15328 13
spec 3629 5 3630
refl 19
law 15338
subst 15336 18 8659 15337 15339
subst 15329 15330 31 15335 15340
= 1 15328
+ 14937 1
= 15343 9388
spec 3684 5 3685
spec 15344 1 15345
subst 15342 19 20 15346 15339
subst 15327 19 31 15341 15347
gen 15348
gen 15349
gen 15350
mp 35 15325 15351
intro 15352
+ 17 13
+ 135 17
= 1 15355
spec 3684 1 3685
spec 8606 5 15357
refl 26
law 15359
subst 15356 26 15354 15358 15360
= 15326 113
refl 20
law 15363
subst 15362 8 13 8907 15364
subst 15327 15354 26 15361 15365
subst 15329 20 26 15366 15346
gen 15367
gen 15368
gen 15369
mp 30 15353 15370
intro 15371
+ 18 193
+ 17 14070
= 15373 15374
imp 21 15375
all 15376
+ 8 0
+ 5 11290
= 15378 15379
ind 21
+ 18 0
= 15382 1
= 18 25
= 1 11260
refl 11290
law 15386
subst 15385 11290 1 11294 15387
refl 8
law 15389
subst 15384 1 11290 15388 15390
add0 8
law 15392
subst 15383 8 15379 15391 15393
mp 15380 15381 15394
+ 14937 6
= 15396 1
s 19
s 15328
= 15399 1
s 20
s 15326
= 15402 1
+ 17 9
+ 112 15011
= 15405 113
= 1 14084
subst 15407 14070 9 15060 14100
refl 15404
law 15409
subst 15406 9 14070 15408 15410
= 1 15405
addS 17 8
law 15413
subst 15412 15404 15401 15414 15410
subst 15403 15404 15374 15411 15415
= 15399 193
refl 15398
law 15418
subst 15417 19 20 1710 15419
subst 15400 15401 15374 15416 15420
addS 18 1
law 15422
subst 15397 15398 15374 15421 15423
intro 15424
gen 15425
mp 15377 15395 15426
gen 15427
gen 15428
mp 24 15372 15429
intro 15430
= 14070 11232
imp 14 15432
all 15433
= 11290 2
ind 14
+ 0 5
= 1 15437
refl 2
law 15439
subst 15438 2 1 14843 15440
subst 14821 1 2 15441 11294
mp 15435 15436 15442
= 15011 1
s 13
= 1 11235
spec 11 1 1710
spec 10 5 15447
subst 15446 11232 15445 15448 11306
= 15011 193
refl 9
law 15451
subst 15450 8 13 1710 15452
subst 15444 15445 11232 15449 15453
subst 14085 9 11232 15454 15060
intro 15455
gen 15456
mp 15434 15443 15457
gen 15458
mp 16 15431 15459
intro 15460
+ 6 193
s 14070
= 15462 15463
imp 10 15464
all 15465
+ 193 0
= 15467 11291
ind 10
+ 6 0
= 15470 1
subst 14023 1 11290 15388 14046
add0 193
law 15473
subst 15471 193 11291 15472 15474
mp 15468 15469 15475
+ 168 6
= 15477 1
s 7
s 11238
= 15480 1
s 9
s 15011
= 15483 193
refl 15482
law 15485
subst 15484 9 14070 15408 15486
= 15480 193
refl 15479
law 15489
subst 15488 7 9 1710 15490
subst 15481 15482 15463 15487 15491
addS 6 1
law 15493
subst 15478 15479 15463 15492 15494
intro 15495
gen 15496
mp 15466 15476 15497
gen 15498
mp 12 15461 15499
intro 15500
+ 0 193
= 15502 193
imp 3 15503
all 15504
+ 0 0
= 15506 0
ind 3
add0 0
law 15509
mp 15507 15508 15510
+ 0 6
= 15512 1
s 2
s 15437
= 15515 193
refl 15514
law 15517
subst 15516 2 1 1710 15518
addS 0 1
law 15520
subst 15513 15514 193 15519 15521
intro 15522
gen 15523
mp 15505 15511 15524
mp 4 15501 15525"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 6 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 6 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n1)) ∧ (∃ n5 : Nat, (((Nat.succ n1) + n5) = (n4 * n0)))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 + n4) = n1))))))))) :=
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
