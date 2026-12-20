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
  peanis_table% "v n4
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
= 1 3
imp 9 10
v n3
+ 12 1
= 13 4
imp 14 6
all 15
imp 16 6
imp 17 10
s 4
+ 19 1
= 20 0
imp 21 6
all 22
imp 23 6
= 20 12
imp 25 6
all 26
imp 27 6
v n1
s 29
v n2
= 30 31
* 4 29
s 33
= 20 34
imp 35 6
all 36
imp 37 6
* 1 34
+ 39 4
= 31 40
imp 41 6
all 42
imp 43 6
imp 44 6
imp 38 45
imp 46 6
s 31
+ 48 1
v n6
= 49 50
imp 51 6
all 52
imp 53 6
+ 30 1
* 48 12
s 56
= 55 57
imp 58 6
all 59
imp 60 6
* 1 57
+ 62 29
= 0 63
imp 64 6
all 65
imp 66 6
imp 67 6
imp 61 68
imp 69 6
v n10
* 29 71
s 72
+ 73 1
s 48
* 75 12
s 76
= 74 77
imp 78 6
all 79
imp 80 6
* 1 77
+ 82 72
= 0 83
imp 84 6
all 85
imp 86 6
imp 87 6
imp 81 88
imp 89 6
imp 70 90
imp 54 91
all 92
all 93
s 12
+ 95 1
s 0
* 97 29
s 98
= 96 99
imp 100 6
all 101
imp 102 6
* 1 99
+ 104 12
= 31 105
imp 106 6
all 107
imp 108 6
imp 109 6
imp 103 110
imp 111 6
imp 112 6
imp 94 113
imp 114 6
imp 115 6
imp 47 116
imp 117 6
imp 118 6
all 119
imp 120 6
imp 121 6
all 122
imp 123 6
v n5
= 55 125
imp 126 6
all 127
imp 128 6
+ 125 1
* 29 50
= 130 131
imp 132 6
all 133
imp 134 6
imp 135 6
imp 129 136
imp 137 6
imp 138 6
imp 124 139
imp 140 6
imp 141 6
imp 32 142
imp 143 6
imp 144 6
all 145
imp 146 6
imp 147 6
all 148
imp 149 6
imp 28 150
imp 24 151
imp 152 6
imp 18 153
imp 154 6
imp 155 6
imp 11 156
imp 157 6
= 49 29
imp 159 6
all 160
imp 161 6
imp 158 162
all 163
v n8
* 29 165
s 166
+ 167 1
= 168 77
imp 169 6
all 170
imp 171 6
+ 82 166
= 0 173
imp 174 6
all 175
imp 176 6
imp 177 6
imp 172 178
imp 179 6
imp 70 180
imp 54 181
all 182
all 183
imp 184 113
imp 185 6
imp 186 6
imp 47 187
imp 188 6
imp 189 6
all 190
imp 191 6
imp 192 6
all 193
imp 194 6
= 55 12
imp 196 6
all 197
imp 198 6
imp 195 199
all 200
imp 164 201
all 202
all 203
all 204"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
+ 51 1
= 223 5
imp 224 89
all 225
imp 226 89
imp 227 197
all 228
s 51
+ 230 1
* 51 5
s 232
= 231 233
imp 234 89
all 235
imp 236 89
* 1 233
+ 238 51
= 17 239
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
= 169 0
imp 247 89
all 248
imp 249 89
* 168 112
s 251
= 7 252
imp 253 89
all 254
imp 255 89
* 1 252
+ 257 5
= 127 258
imp 259 89
all 260
imp 261 89
imp 262 89
imp 256 263
imp 264 89
v n5
* 5 266
s 267
+ 268 1
s 168
* 270 112
s 271
= 269 272
imp 273 89
all 274
imp 275 89
* 1 272
+ 277 267
= 127 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 265 285
imp 250 286
all 287
all 288
imp 246 89
imp 289 290
imp 291 89
imp 292 89
imp 246 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
all 301
= 25 51
imp 303 89
all 304
imp 305 89
= 0 0
imp 306 307
imp 191 307
= 231 17
imp 310 89
all 311
imp 312 89
v n7
* 5 314
s 315
+ 316 1
= 317 272
imp 318 89
all 319
imp 320 89
+ 277 315
= 127 322
imp 323 89
all 324
imp 325 89
imp 326 89
imp 321 327
imp 328 89
imp 265 329
imp 250 330
all 331
all 332
s 112
+ 334 1
= 335 233
imp 336 89
all 337
imp 338 89
+ 238 112
= 17 340
imp 341 89
all 342
imp 343 89
imp 344 89
imp 339 345
imp 346 89
imp 347 89
imp 333 348
imp 349 89
imp 350 89
imp 246 351
imp 352 89
imp 353 89
all 354
imp 355 89
imp 356 89
all 357
imp 358 89
* 5 112
= 169 360
imp 361 89
all 362
imp 363 89
imp 364 89
imp 204 365
imp 366 89
imp 367 89
imp 359 368
imp 369 89
imp 370 89
all 371
imp 372 89
imp 227 373
imp 313 374
imp 375 89
imp 309 376
imp 377 89
imp 378 89
imp 308 379
imp 380 89
imp 219 381
all 382
all 383
= 231 112
imp 385 89
all 386
imp 387 89
= 223 17
imp 389 89
all 390
imp 391 89
= 113 51
imp 393 89
all 394
imp 395 89
imp 396 191
= 5 0
imp 398 191
v n6
= 169 400
imp 401 89
all 402
imp 403 89
v n8
* 5 405
s 406
+ 407 1
= 408 272
imp 409 89
all 410
imp 411 89
+ 277 406
= 127 413
imp 414 89
all 415
imp 416 89
imp 417 89
imp 412 418
imp 419 89
imp 265 420
imp 404 421
all 422
all 423
s 127
* 425 5
s 426
= 335 427
imp 428 89
all 429
imp 430 89
* 1 427
+ 432 112
= 17 433
imp 434 89
all 435
imp 436 89
imp 437 89
imp 431 438
imp 439 89
imp 440 89
imp 424 441
imp 442 89
imp 443 89
imp 246 444
imp 445 89
imp 446 89
all 447
imp 448 89
imp 449 89
all 450
imp 451 89
= 8 112
imp 453 89
all 454
imp 455 89
* 5 127
= 335 457
imp 458 89
all 459
imp 460 89
imp 461 89
imp 456 462
imp 463 89
imp 464 89
imp 452 465
imp 466 89
imp 467 89
all 468
imp 469 89
imp 392 470
imp 388 471
imp 472 89
imp 399 473
imp 474 89
imp 475 89
imp 397 476
imp 477 89
imp 478 470
imp 392 479
imp 388 480
all 481
all 482
all 483
= 223 6
imp 485 89
all 486
imp 487 89
all 488
imp 186 89
imp 490 204
all 491
all 492
= 231 127
imp 494 89
all 495
imp 496 89
= 223 112
imp 498 89
all 499
imp 500 89
= 128 51
imp 502 89
all 503
imp 504 89
imp 505 398
= 17 0
imp 507 398
= 169 314
imp 509 89
all 510
imp 511 89
v n9
* 5 513
s 514
+ 515 1
= 516 272
imp 517 89
all 518
imp 519 89
+ 277 514
= 127 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 520 526
imp 527 89
imp 265 528
imp 512 529
all 530
all 531
s 266
* 533 5
s 534
= 335 535
imp 536 89
all 537
imp 538 89
* 1 535
+ 540 112
= 17 541
imp 542 89
all 543
imp 544 89
imp 545 89
imp 539 546
imp 547 89
imp 548 89
imp 532 549
imp 550 89
imp 551 89
imp 246 552
imp 553 89
imp 554 89
all 555
imp 556 89
imp 557 89
all 558
imp 559 89
= 8 127
imp 561 89
all 562
imp 563 89
+ 425 1
= 565 267
imp 566 89
all 567
imp 568 89
imp 569 89
imp 564 570
imp 571 89
imp 572 89
imp 560 573
imp 574 89
imp 575 89
all 576
imp 577 89
imp 501 578
imp 497 579
imp 580 89
imp 508 581
imp 582 89
imp 583 89
imp 506 584
imp 585 89
imp 461 586
imp 456 587
imp 452 588
imp 501 589
imp 497 590
all 591
all 592
all 593
all 594
= 565 533
imp 596 89
all 597
imp 598 89
+ 426 112
= 600 266
* 425 1
+ 602 17
= 603 266
imp 604 204
imp 601 605
imp 599 606
all 607
all 608
all 609
all 610
all 611
all 612
= 169 334
imp 614 89
all 615
imp 616 89
* 334 1
+ 618 17
= 619 127
imp 620 89
all 621
imp 622 89
imp 623 89
imp 617 624
imp 625 89
= 7 334
imp 627 89
all 628
imp 629 89
+ 618 5
= 631 127
imp 632 89
all 633
imp 634 89
imp 635 89
imp 630 636
imp 637 89
imp 638 104
imp 626 639
all 640
all 641
all 642
all 643
* 252 1
+ 645 5
= 646 127
imp 647 89
all 648
imp 649 89
imp 650 89
imp 256 651
imp 652 89
imp 265 653
all 654
all 655
all 656
all 657
* 334 127
s 659
= 169 660
imp 661 89
all 662
imp 663 89
* 1 660
+ 665 17
= 266 666
imp 667 89
all 668
imp 669 89
imp 670 89
imp 664 671
imp 672 89
= 7 660
imp 674 89
all 675
imp 676 89
+ 665 5
= 266 678
imp 679 89
all 680
imp 681 89
imp 682 89
imp 677 683
imp 684 89
imp 685 104
imp 673 686
all 687
all 688
all 689
all 690
all 691
* 5 400
s 693
+ 694 1
= 695 272
imp 696 89
all 697
imp 698 89
+ 277 693
= 127 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 699 705
imp 706 89
imp 265 707
imp 250 708
all 709
all 710
imp 711 348
imp 712 89
imp 713 89
imp 246 714
imp 715 89
imp 716 89
all 717
imp 718 89
imp 719 89
all 720
imp 721 89
= 1 51
imp 722 723
all 724
all 725
= 631 17
imp 727 89
all 728
imp 729 89
imp 730 89
imp 630 731
imp 732 89
imp 733 89
all 734
imp 735 89
all 736
all 737
imp 653 265
all 739
all 740
all 741
all 742
imp 265 89
all 744
imp 745 89
all 746
all 747
all 748
s 400
= 169 750
imp 751 89
all 752
imp 753 89
imp 754 330
all 755
all 756
s 425
* 758 5
s 759
= 335 760
imp 761 89
all 762
imp 763 89
* 1 760
+ 765 112
= 17 766
imp 767 89
all 768
imp 769 89
imp 770 89
imp 764 771
imp 772 89
imp 773 89
imp 757 774
imp 775 89
imp 776 89
imp 246 777
imp 778 89
imp 779 89
all 780
imp 781 89
imp 782 89
all 783
imp 784 89
imp 512 421
all 786
all 787
imp 788 549
imp 789 89
imp 790 89
imp 246 791
imp 792 89
imp 793 89
all 794
imp 795 89
imp 796 89
all 797
imp 798 89
* 1 112
= 5 800
imp 801 89
imp 799 802
imp 803 89
imp 804 89
all 805
imp 806 89
imp 785 807
all 808
all 809
all 810
= 223 69
imp 812 89
all 813
imp 814 89
imp 227 815
imp 392 816
all 817
all 818
imp 404 330
all 820
all 821
imp 822 441
imp 823 89
imp 824 89
imp 246 825
imp 826 89
imp 827 89
all 828
imp 829 89
imp 830 89
all 831
imp 832 89
imp 833 227
all 834
all 835
imp 227 836
all 837
= 565 112
imp 839 89
all 840
imp 841 89
s 146
+ 843 1
= 844 148
imp 845 89
all 846
imp 847 89
imp 108 848
imp 392 849
imp 842 850
all 851
all 852
all 853
all 854
imp 396 398
imp 191 398
= 169 457
imp 858 89
all 859
imp 860 89
imp 861 89
imp 204 862
imp 863 89
imp 864 89
imp 799 865
imp 866 89
imp 867 89
all 868
imp 869 89
imp 227 870
imp 388 871
imp 872 89
imp 857 873
imp 874 89
imp 875 89
imp 856 876
imp 877 89
imp 833 878
imp 388 879
all 880
all 881
all 882
* 112 1
= 884 17
imp 885 89
all 886
imp 887 89
= 884 69
imp 889 89
all 890
imp 891 89
imp 888 892
all 893
all 894
all 895
imp 173 108
all 897
all 898
= 25 69
imp 900 89
all 901
imp 902 89
imp 227 903
all 904
all 905
= 59 17
imp 907 89
all 908
imp 909 89
imp 456 910
imp 227 911
all 912
imp 121 89
imp 913 914
imp 915 89
imp 916 89
imp 227 917
imp 918 89
imp 919 89
all 920
imp 921 89
all 922
all 923
* 5 5
* 5 925
s 926
= 58 927
imp 928 89
all 929
imp 930 89
imp 227 931
all 932
* 112 17
* 934 59
* 148 70
= 935 936
all 937
all 938
all 939
all 940
= 223 127
imp 942 89
all 943
imp 944 89
= 59 266
imp 946 89
all 947
imp 948 89
imp 564 949
imp 227 950
all 951
= 25 112
imp 953 89
all 954
imp 955 89
* 168 266
s 957
* 958 5
* 334 266
s 960
* 961 1
s 962
= 959 963
imp 964 89
all 965
imp 966 89
imp 967 89
all 968
imp 969 89
imp 219 970
imp 956 971
imp 952 972
imp 945 973
all 974
all 975
all 976
all 977
s 70
* 5 979
+ 980 1
* 17 981
s 982
s 69
* 984 979
= 983 985
all 986
all 987
all 988
= 59 112
imp 990 89
all 991
imp 992 89
imp 204 993
imp 227 994
all 995
= 7 112
imp 997 89
all 998
imp 999 89
* 6 127
s 1001
* 1002 1
* 660 17
s 1004
= 1003 1005
imp 1006 89
all 1007
imp 1008 89
imp 1000 1009
all 1010
imp 1011 89
all 1012
imp 1013 89
imp 996 1014
imp 392 1015
all 1016
all 1017
s 618
+ 934 5
* 1019 1020
+ 17 1021
* 1 1020
+ 1023 17
* 1024 334
+ 1025 5
= 1022 1026
all 1027
all 1028
all 1029
all 1030
* 660 1
= 1032 5
imp 1033 89
all 1034
imp 1035 89
+ 266 5
= 1037 666
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 664 1042
imp 1043 89
imp 1036 1044
imp 673 1045
all 1046
all 1047
all 1048
all 1049
all 1050
= 59 127
imp 1052 89
all 1053
imp 1054 89
imp 456 1055
imp 227 1056
all 1057
= 5 666
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 664 1063
imp 1064 89
= 169 266
imp 1066 89
all 1067
imp 1068 89
* 168 400
s 1070
= 7 1071
imp 1072 89
all 1073
imp 1074 89
* 1 1071
+ 1076 5
= 314 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1075 1082
imp 1083 89
= 112 1077
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 1075 1089
imp 1090 89
imp 1084 1091
imp 1069 1092
all 1093
all 1094
imp 1095 89
imp 1065 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 456 1101
imp 1058 1102
imp 501 1103
all 1104
all 1105
all 1106
all 1107
imp 265 564
all 1109
all 1110
all 1111
all 1112
= 128 5
imp 1114 89
all 1115
imp 1116 89
* 168 127
s 1118
= 7 1119
imp 1120 89
all 1121
imp 1122 89
* 1 1119
+ 1124 5
= 112 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1123 1130
imp 1131 89
imp 1084 1132
imp 1069 1133
all 1134
all 1135
imp 1136 89
all 1137
imp 1138 89
imp 1117 1139
imp 913 1140
imp 227 1141
all 1142
all 1143
all 1144
all 1145
* 168 314
s 1147
= 7 1148
imp 1149 89
all 1150
imp 1151 89
* 1 1148
+ 1153 5
= 405 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1152 1159
imp 1160 89
imp 1161 265
imp 404 1162
all 1163
all 1164
imp 1165 89
imp 440 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
all 1174
all 1175
all 1176
all 1177
* 168 405
s 1179
= 7 1180
imp 1181 89
all 1182
imp 1183 89
* 1 1180
+ 1185 5
= 513 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1184 1191
imp 1192 89
imp 1193 1084
imp 1069 1194
all 1195
all 1196
= 169 112
imp 1198 89
all 1199
imp 1200 89
= 266 1125
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1123 1206
imp 1207 89
imp 1208 1084
imp 1201 1209
imp 1197 1210
all 1211
all 1212
all 1213
all 1214
all 1215
all 1216
all 1217
* 112 266
s 1219
+ 1220 1
= 1221 760
imp 1222 89
all 1223
imp 1224 89
+ 765 1219
= 17 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1225 1231
imp 1232 89
imp 1233 89
imp 757 1234
imp 1235 89
imp 1236 89
imp 246 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 833 1245
all 1246
all 1247
all 1248
= 231 5
imp 1250 89
all 1251
imp 1252 89
= 6 0
imp 1254 191
= 223 168
imp 1256 89
all 1257
imp 1258 89
= 8 334
imp 1260 89
all 1261
imp 1262 89
s 334
+ 1264 1
= 1265 457
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1272 89
imp 452 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1259 1278
imp 388 1279
imp 1280 89
imp 1255 1281
imp 1282 89
imp 1283 89
imp 397 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
all 1289
imp 1253 1290
all 1291
= 8 51
imp 1293 89
all 1294
imp 1295 89
imp 1296 307
imp 307 307
= 223 0
imp 1299 89
all 1300
imp 1301 89
= 8 0
imp 1303 89
all 1304
imp 1305 89
* 5 17
= 223 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1306 1312
imp 1313 89
imp 1314 89
imp 722 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1302 1320
imp 1253 1321
imp 1322 89
imp 1298 1323
imp 1324 89
imp 1325 89
imp 1297 1326
imp 1327 89
all 1328
imp 306 381
all 1330
all 1331
imp 478 89
all 1333
imp 1334 89
all 1335
all 1336
= 113 457
imp 1338 89
all 1339
imp 1340 89
imp 505 1254
imp 396 1254
= 6 334
v n10
* 5 1345
s 1346
+ 1347 1
= 1348 272
imp 1349 89
all 1350
imp 1351 89
+ 277 1346
= 127 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 265 1360
imp 404 1361
all 1362
all 1363
imp 1364 441
imp 1365 89
imp 1366 89
imp 246 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
= 7 266
imp 1376 89
all 1377
imp 1378 89
+ 266 1
= 1380 693
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
imp 1379 1385
imp 1386 89
imp 1387 89
imp 1375 1388
imp 1389 89
imp 1390 89
imp 1344 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 388 1399
imp 497 1400
imp 1401 89
imp 1343 1402
imp 1403 89
imp 1404 89
imp 1342 1405
imp 1406 89
imp 1341 1407
imp 1000 1408
imp 452 1409
imp 388 1410
imp 497 1411
all 1412
all 1413
all 1414
all 1415
imp 1341 89
imp 1000 1417
imp 1418 89
imp 1419 89
imp 452 1420
imp 1421 89
imp 1422 89
imp 1254 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1253 1431
imp 313 1432
imp 1433 89
imp 1297 1434
imp 1435 89
imp 1436 89
imp 308 1437
imp 1438 89
imp 1296 1439
all 1440
all 1441
imp 306 1439
all 1443
all 1444
imp 306 191
= 6 17
imp 404 529
all 1448
all 1449
imp 1450 441
imp 1451 89
imp 1452 89
imp 246 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
= 7 127
imp 1462 89
all 1463
imp 1464 89
= 128 267
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
imp 1465 1470
imp 1471 89
imp 1472 89
imp 1461 1473
imp 1474 89
imp 1475 89
imp 1447 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 313 1484
imp 388 1485
imp 1486 89
imp 1446 1487
imp 1488 89
imp 1489 89
imp 397 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
all 1495
all 1496
imp 1492 1484
imp 313 1498
imp 388 1499
all 1500
all 1501
all 1502
= 70 5
imp 1504 89
all 1505
imp 1506 89
imp 192 108
imp 1507 1508
all 1509
all 1510
imp 833 89
all 1512
imp 1513 89
all 1514
all 1515
= 565 535
imp 1517 89
all 1518
imp 1519 89
+ 540 127
= 17 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 1520 1526
imp 1527 89
imp 1528 89
imp 788 1529
imp 1530 89
imp 1531 89
imp 246 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 799 104
imp 1540 1541
all 1542
all 1543
all 1544
all 1545
+ 405 400
= 169 1547
imp 1548 89
all 1549
imp 1550 89
imp 1551 529
all 1552
all 1553
* 266 112
s 1555
+ 1556 1
+ 400 127
s 1558
* 1559 5
s 1560
= 1557 1561
imp 1562 89
all 1563
imp 1564 89
* 1 1561
+ 1566 1555
= 17 1567
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
imp 1565 1572
imp 1573 89
imp 1574 89
imp 1554 1575
imp 1576 89
imp 1577 89
imp 246 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 1461 1586
all 1587
all 1588
imp 833 1589
all 1590
all 1591
all 1592
= 169 405
imp 1594 89
all 1595
imp 1596 89
imp 1597 529
all 1598
all 1599
* 750 5
s 1601
= 565 1602
imp 1603 89
all 1604
imp 1605 89
* 1 1602
+ 1607 127
= 17 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 1606 1613
imp 1614 89
imp 1615 89
imp 1600 1616
imp 1617 89
imp 1618 89
imp 246 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 560 1507
imp 1627 1628
imp 132 1629
all 1630
all 1631
all 1632
all 1633
all 1634
= 223 266
imp 1636 89
all 1637
imp 1638 89
imp 560 108
imp 1627 1640
imp 132 1641
imp 1639 1642
all 1643
all 1644
all 1645
all 1646
all 1647
imp 1492 191
imp 306 1649
all 1650
all 1651
all 1652
imp 396 1649
all 1654
all 1655
all 1656
= 1380 51
imp 1658 89
all 1659
imp 1660 89
imp 1661 507
imp 505 507
= 231 266
imp 1664 89
all 1665
imp 1666 89
= 6 127
v n11
* 5 1669
s 1670
+ 1671 1
= 1672 272
imp 1673 89
all 1674
imp 1675 89
+ 277 1670
= 127 1677
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
imp 1676 1682
imp 1683 89
imp 265 1684
imp 404 1685
all 1686
all 1687
imp 1688 441
imp 1689 89
imp 1690 89
imp 246 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
= 7 400
imp 1700 89
all 1701
imp 1702 89
+ 400 1
= 1704 315
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
imp 1703 1709
imp 1710 89
imp 1711 89
imp 1699 1712
imp 1713 89
imp 1714 89
imp 1668 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 497 1723
imp 1667 1724
imp 1725 89
imp 1663 1726
imp 1727 89
imp 1728 89
imp 1662 1729
imp 1730 89
imp 1461 1465
imp 1201 1732
imp 1731 1733
all 1734
all 1735
all 1736
all 1737
all 1738
imp 1661 191
imp 505 191
imp 1447 1715
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 497 1749
imp 1667 1750
imp 1751 89
imp 1741 1752
imp 1753 89
imp 1754 89
imp 1740 1755
imp 1756 89
imp 1757 89
all 1758
= 1704 51
imp 1760 89
all 1761
imp 1762 89
imp 1763 191
= 231 400
imp 1765 89
all 1766
imp 1767 89
v n12
* 5 1769
s 1770
+ 1771 1
= 1772 272
imp 1773 89
all 1774
imp 1775 89
+ 277 1770
= 127 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1776 1782
imp 1783 89
imp 265 1784
imp 404 1785
all 1786
all 1787
imp 1788 441
imp 1789 89
imp 1790 89
imp 246 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
= 128 406
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
imp 1465 1804
imp 1805 89
imp 1806 89
imp 1799 1807
imp 1808 89
imp 1809 89
imp 1447 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
imp 313 1818
imp 1768 1819
imp 1820 89
imp 1446 1821
imp 1822 89
imp 1823 89
imp 1764 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
hyp
spec 1496 112 1830
spec 1829 17 1831
= 169 127
imp 1833 89
all 1834
imp 1835 89
imp 532 1529
imp 1837 89
imp 1838 89
imp 246 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
= 335 5
imp 1848 89
all 1849
imp 1850 89
imp 1763 398
imp 1661 398
= 6 112
= 7 314
imp 1855 89
all 1856
imp 1857 89
+ 314 1
= 1859 406
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
imp 1858 1864
imp 1865 89
imp 1866 89
imp 1799 1867
imp 1868 89
imp 1869 89
imp 1854 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1667 1878
imp 1768 1879
imp 1880 89
imp 1853 1881
imp 1882 89
imp 1883 89
imp 1852 1884
imp 1885 89
= 565 17
imp 1887 89
all 1888
imp 1889 89
imp 1597 1361
all 1891
all 1892
= 335 1602
imp 1894 89
all 1895
imp 1896 89
+ 1607 112
= 17 1898
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
imp 1897 1903
imp 1904 89
imp 1905 89
imp 1893 1906
imp 1907 89
imp 1908 89
imp 246 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 1379
imp 1890 1918
imp 1886 1919
= 1859 51
imp 1921 89
all 1922
imp 1923 89
imp 1924 507
imp 1763 507
= 231 314
imp 1927 89
all 1928
imp 1929 89
v n13
* 5 1931
s 1932
+ 1933 1
= 1934 272
imp 1935 89
all 1936
imp 1937 89
+ 277 1932
= 127 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1938 1944
imp 1945 89
imp 265 1946
imp 404 1947
all 1948
all 1949
imp 1950 441
imp 1951 89
imp 1952 89
imp 246 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
= 7 405
imp 1962 89
all 1963
imp 1964 89
+ 405 1
= 1966 514
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
imp 1965 1971
imp 1972 89
imp 1973 89
imp 1961 1974
imp 1975 89
imp 1976 89
imp 1668 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
imp 1768 1985
imp 1930 1986
imp 1987 89
imp 1926 1988
imp 1989 89
imp 1990 89
imp 1925 1991
imp 1992 89
imp 1699 1703
imp 1201 1994
imp 1993 1995
all 1996
= 1966 51
imp 1998 89
all 1999
imp 2000 89
imp 2001 507
= 231 405
imp 2003 89
all 2004
imp 2005 89
v n14
* 5 2007
s 2008
+ 2009 1
= 2010 272
imp 2011 89
all 2012
imp 2013 89
+ 277 2008
= 127 2015
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
imp 2014 2020
imp 2021 89
imp 265 2022
imp 404 2023
all 2024
all 2025
imp 2026 441
imp 2027 89
imp 2028 89
imp 246 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
= 7 513
imp 2038 89
all 2039
imp 2040 89
+ 513 1
= 2042 1346
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
imp 2041 2047
imp 2048 89
imp 2049 89
imp 2037 2050
imp 2051 89
imp 2052 89
imp 1668 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 1930 2061
imp 2006 2062
imp 2063 89
imp 1925 2064
imp 2065 89
imp 2066 89
imp 2002 2067
imp 2068 89
imp 1799 1858
imp 1201 2070
imp 2069 2071
all 2072
all 2073
= 2042 51
imp 2075 89
all 2076
imp 2077 89
imp 2078 507
= 231 513
imp 2080 89
all 2081
imp 2082 89
v n15
* 5 2084
s 2085
+ 2086 1
= 2087 272
imp 2088 89
all 2089
imp 2090 89
+ 277 2085
= 127 2092
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
imp 2091 2097
imp 2098 89
imp 265 2099
imp 404 2100
all 2101
all 2102
imp 2103 441
imp 2104 89
imp 2105 89
imp 246 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
= 1704 1670
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
imp 1703 2119
imp 2120 89
imp 2121 89
imp 2114 2122
imp 2123 89
imp 2124 89
imp 1668 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 497 2133
imp 2083 2134
imp 2135 89
imp 1663 2136
imp 2137 89
imp 2138 89
imp 2079 2139
imp 2140 89
imp 1961 1465
imp 1201 2142
imp 2141 2143
all 2144
all 2145
all 2146
spec 1738 127 1830
spec 2147 112 2148
spec 2074 1 2149
spec 1997 17 2150
spec 1920 5 2151
mp 1757 2152 1830
imp 1447 1870
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 1667 2161
imp 1768 2162
imp 2163 89
imp 1740 2164
imp 2165 89
imp 2166 89
imp 1764 2167
imp 2168 89
= 565 5
imp 2170 89
all 2171
imp 2172 89
imp 2169 2173
spec 2174 1 1830
mp 1757 2175 1830
mp 1851 2153 2176
mp 1847 2177 1830
mp 1836 1830 2178
intro 2179
gen 2180
mp 1759 1832 2181
intro 2182
dne 2183
intro 2184
gen 2185
intro 2186
gen 2187
gen 2188
gen 2189
intro 2190
imp 1661 89
imp 505 89
imp 2169 2161
imp 1667 2194
imp 1768 2195
imp 1924 191
= 128 514
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
imp 1465 2202
imp 2203 89
imp 2204 89
imp 1961 2205
imp 2206 89
imp 2207 89
imp 1447 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 313 2216
imp 1930 2217
imp 2218 89
imp 1446 2219
imp 2220 89
imp 2221 89
imp 2197 2222
imp 2223 89
imp 2224 2216
imp 313 2225
imp 1930 2226
all 2227
spec 1502 127 1830
spec 2228 112 2229
spec 2196 17 2230
mp 1667 2231 1830
= 1380 5
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
imp 2237 1379
spec 221 112 1830
spec 2238 51 2239
mp 2193 2240 1830
mp 497 2232 2241
mp 1731 2242 1830
= 335 400
imp 2244 89
all 2245
imp 2246 89
= 335 6
imp 2248 89
all 2249
imp 2250 89
= 565 168
imp 2252 89
all 2253
imp 2254 89
imp 186 2173
imp 2255 2256
+ 533 1
= 2258 17
imp 2259 89
all 2260
imp 2261 89
= 2258 5
imp 2263 89
all 2264
imp 2265 89
imp 108 2266
imp 2262 2267
all 2268
spec 125 168 1830
spec 2269 193 2270
spec 2257 266 2271
= 565 6
imp 2273 89
all 2274
imp 2275 89
imp 1117 2276
spec 175 17 1830
spec 2277 1 2278
imp 1597 1685
all 2280
all 2281
= 2258 1602
imp 2283 89
all 2284
imp 2285 89
+ 1607 266
= 17 2287
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
imp 2286 2292
imp 2293 89
imp 2294 89
imp 2282 2295
imp 2296 89
imp 2297 89
imp 246 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
= 128 17
imp 2307 89
all 2308
imp 2309 89
= 223 314
imp 2311 89
all 2312
imp 2313 89
= 223 405
imp 2315 89
all 2316
imp 2317 89
= 1380 112
imp 2319 89
all 2320
imp 2321 89
= 169 513
imp 2323 89
all 2324
imp 2325 89
imp 2326 1785
all 2327
all 2328
+ 750 1
s 314
* 2331 5
s 2332
= 2330 2333
imp 2334 89
all 2335
imp 2336 89
* 1 2333
+ 2338 400
= 17 2339
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
imp 2337 2344
imp 2345 89
imp 2346 89
imp 2329 2347
imp 2348 89
imp 2349 89
imp 246 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 512 1785
all 2359
all 2360
imp 2361 549
imp 2362 89
imp 2363 89
imp 246 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2372 1117
imp 2358 2373
imp 2322 2374
imp 2318 2375
= 223 513
imp 2377 89
all 2378
imp 2379 89
= 1704 127
imp 2381 89
all 2382
imp 2383 89
= 169 1345
imp 2385 89
all 2386
imp 2387 89
imp 2388 1947
all 2389
all 2390
s 405
* 2392 5
s 2393
= 565 2394
imp 2395 89
all 2396
imp 2397 89
* 1 2394
+ 2399 127
= 17 2400
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
imp 2398 2405
imp 2406 89
imp 2407 89
imp 2391 2408
imp 2409 89
imp 2410 89
imp 246 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 1597 1947
all 2420
all 2421
imp 2422 1906
imp 2423 89
imp 2424 89
imp 246 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2433 108
imp 2419 2434
imp 2384 2435
imp 2380 2436
all 2437
= 223 1345
imp 2439 89
all 2440
imp 2441 89
= 1859 112
imp 2443 89
all 2444
imp 2445 89
= 169 1669
imp 2447 89
all 2448
imp 2449 89
imp 2450 2023
all 2451
all 2452
s 513
* 2454 5
s 2455
= 565 2456
imp 2457 89
all 2458
imp 2459 89
* 1 2456
+ 2461 127
= 17 2462
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
imp 2460 2467
imp 2468 89
imp 2469 89
imp 2453 2470
imp 2471 89
imp 2472 89
imp 246 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 512 2023
all 2482
all 2483
imp 2484 549
imp 2485 89
imp 2486 89
imp 246 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2495 108
imp 2481 2496
imp 2446 2497
imp 2442 2498
all 2499
all 2500
= 223 1669
imp 2502 89
all 2503
imp 2504 89
imp 1597 2100
all 2506
all 2507
imp 2508 1616
imp 2509 89
imp 2510 89
imp 246 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 512 2100
all 2520
all 2521
imp 2522 549
imp 2523 89
imp 2524 89
imp 246 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2533 108
imp 2519 2534
imp 132 2535
imp 2505 2536
all 2537
all 2538
all 2539
spec 1647 400 1830
spec 2540 112 2541
spec 2501 5 2542
spec 2438 17 2543
spec 2376 1 2544
= 223 230
imp 2546 89
all 2547
imp 2548 89
imp 1253 227
imp 2549 2550
imp 108 227
imp 392 2552
all 2553
spec 125 51 1830
spec 2554 230 2555
spec 2551 400 2556
spec 102 51 1830
mp 2549 2557 2558
mp 1930 2559 1830
mp 2314 2545 2560
= 2258 6
imp 2562 89
all 2563
imp 2564 89
imp 2565 2236
spec 898 112 1830
spec 2566 5 2567
= 1 168
refl 6
law 2570
subst 2569 6 127 1830 2571
subst 2266 127 6 2572 1830
mp 2255 2568 2573
mp 2310 2561 2574
mp 2306 2575 1830
mp 1699 2576 1830
mp 121 2279 2577
mp 2251 2272 2578
mp 1703 2579 1830
intro 2580
mp 1708 1830 1830
intro 2582
intro 2583
mp 1710 1830 2584
intro 2585
dne 2586
mp 1708 2581 2587
intro 2588
mp 1703 1830 1830
intro 2590
intro 2591
mp 1710 1830 2592
intro 2593
dne 2594
mp 1703 2589 2595
intro 2596
mp 1711 1830 1830
intro 2598
intro 2599
mp 1713 1830 2600
intro 2601
dne 2602
mp 1711 2597 2603
intro 2604
mp 1699 1830 1830
intro 2606
intro 2607
mp 1713 1830 2608
intro 2609
dne 2610
mp 1699 2605 2611
intro 2612
mp 1714 1830 1830
intro 2614
intro 2615
mp 1716 1830 2616
intro 2617
dne 2618
mp 1714 2613 2619
intro 2620
mp 1668 1830 1830
intro 2622
intro 2623
mp 1716 1830 2624
intro 2625
dne 2626
mp 1668 2621 2627
intro 2628
mp 1717 2629 1830
mp 2247 1830 2630
intro 2631
gen 2632
mp 1719 1830 2633
intro 2634
dne 2635
mp 1069 1830 2636
intro 2637
gen 2638
mp 1722 2243 2639
intro 2640
dne 2641
intro 2642
= 1704 5
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
imp 2648 1703
spec 221 127 1830
spec 2649 51 2650
mp 2192 2651 1830
mp 1667 2643 2652
mp 1465 1830 2653
intro 2654
= 169 17
imp 2656 89
all 2657
imp 2658 89
spec 181 5 1830
= 335 127
imp 2661 89
all 2662
imp 2663 89
imp 1117 1851
imp 2664 2665
imp 108 2173
imp 1890 2667
all 2668
spec 125 6 1830
spec 2669 17 2670
spec 2666 5 2671
mp 1201 2672 1830
= 1 112
imp 2169 191
imp 1661 2675
imp 2224 191
imp 306 2677
all 2678
spec 1652 127 1830
spec 2679 112 2680
spec 2676 17 2681
mp 505 2682 1830
mp 1731 2683 1830
refl 17
law 2685
subst 2674 17 0 2684 2686
spec 97 5 1830
subst 456 0 17 2687 2688
mp 117 2673 2689
mp 2659 2660 2690
intro 2691
dne 2692
mp 1465 1830 2693
intro 2694
mp 2193 2655 2695
intro 2696
dne 2697
mp 1465 1830 2698
intro 2699
imp 1763 2675
imp 1924 2677
all 2702
spec 1656 127 1830
spec 2703 112 2704
spec 2701 17 2705
mp 1661 2706 1830
mp 1731 2707 1830
subst 2674 17 0 2708 2686
subst 456 0 17 2709 2688
mp 117 2673 2710
mp 2659 2660 2711
intro 2712
dne 2713
mp 1465 1830 2714
intro 2715
mp 2192 2700 2716
intro 2717
dne 2718
intro 2719
intro 2720
intro 2721
gen 2722
gen 2723
gen 2724
gen 2725
gen 2726
mp 1739 2191 2727
intro 2728
mp 397 1830 1830
intro 2730
intro 2731
mp 1491 1830 2732
intro 2733
dne 2734
mp 396 2735 1830
intro 2736
intro 2737
gen 2738
gen 2739
gen 2740
mp 1657 2729 2741
intro 2742
mp 1489 1830 1830
intro 2744
intro 2745
mp 1491 1830 2746
intro 2747
dne 2748
mp 1446 1830 1830
intro 2750
intro 2751
mp 1488 2749 2752
intro 2753
dne 2754
mp 306 2755 1830
intro 2756
intro 2757
gen 2758
gen 2759
gen 2760
mp 1653 2743 2761
intro 2762
= 884 5
imp 2764 89
all 2765
imp 2766 89
imp 192 121
imp 2767 2768
spec 1510 5 1830
spec 2769 1 2770
= 1380 127
imp 2772 89
all 2773
imp 2774 89
imp 2326 1361
all 2776
all 2777
= 2258 2333
imp 2779 89
all 2780
imp 2781 89
+ 2338 266
= 17 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2782 2788
imp 2789 89
imp 2790 89
imp 2778 2791
imp 2792 89
imp 2793 89
imp 246 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 1917 2767
imp 2802 2803
imp 2775 2804
= 1704 266
imp 2806 89
all 2807
imp 2808 89
imp 2388 1685
all 2810
all 2811
imp 2812 2408
imp 2813 89
imp 2814 89
imp 246 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2326 1685
all 2824
all 2825
= 335 2333
imp 2827 89
all 2828
imp 2829 89
+ 2338 112
= 17 2831
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
imp 2830 2836
imp 2837 89
imp 2838 89
imp 2826 2839
imp 2840 89
imp 2841 89
imp 246 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 1507
imp 2823 2851
imp 2809 2852
all 2853
imp 2450 1785
all 2855
all 2856
imp 2857 2470
imp 2858 89
imp 2859 89
imp 246 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2372 1507
imp 2868 2869
imp 2446 2870
all 2871
all 2872
imp 2422 1616
imp 2874 89
imp 2875 89
imp 246 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 512 1947
all 2885
all 2886
imp 2887 549
imp 2888 89
imp 2889 89
imp 246 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 1507
imp 2884 2899
imp 132 2900
all 2901
all 2902
all 2903
spec 1634 127 1830
spec 2904 112 2905
spec 2873 17 2906
spec 2854 5 2907
spec 2805 1 2908
mp 132 2909 1830
mp 1627 2910 1830
mp 560 2911 1830
mp 1507 2771 2912
= 0 1
imp 2914 89
imp 227 2915
spec 189 0 1830
spec 2916 1 2917
imp 1917 227
imp 1699 227
all 2920
spec 837 127 1830
mp 1639 2922 1830
spec 2921 17 2923
spec 2919 1 2924
mp 560 2925 1830
mp 227 2918 2926
= 1 5
refl 1
law 2929
subst 2928 1 0 1830 2930
mp 2914 2927 2931
intro 2932
mp 192 2913 2933
intro 2934
intro 2935
intro 2936
intro 2937
gen 2938
gen 2939
gen 2940
gen 2941
gen 2942
mp 1648 2763 2943
intro 2944
imp 1699 89
all 2946
imp 1799 89
all 2948
imp 2949 89
spec 1515 266 1830
spec 2950 1 2951
* 127 1
= 2953 112
imp 2954 89
all 2955
imp 2956 89
* 266 1
= 2958 5
imp 2959 89
all 2960
imp 2961 89
imp 2826 2791
imp 2963 89
imp 2964 89
imp 246 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
* 400 112
s 2974
+ 2975 1
= 2976 2333
imp 2977 89
all 2978
imp 2979 89
+ 2338 2974
= 17 2981
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 2980 2986
imp 2987 89
imp 2988 89
imp 2826 2989
imp 2990 89
imp 2991 89
imp 246 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 2388 1785
all 3001
all 3002
* 314 127
s 3004
+ 3005 1
= 3006 2394
imp 3007 89
all 3008
imp 3009 89
+ 2399 3004
= 17 3011
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
imp 3010 3016
imp 3017 89
imp 3018 89
imp 3003 3019
imp 3020 89
imp 3021 89
imp 246 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
= 335 2394
imp 3031 89
all 3032
imp 3033 89
+ 2399 112
= 17 3035
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
imp 3034 3040
imp 3041 89
imp 3042 89
imp 3003 3043
imp 3044 89
imp 3045 89
imp 246 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
* 127 5
= 3055 1
imp 3054 3056
imp 3030 3057
imp 2450 1947
all 3059
all 3060
imp 3061 2470
imp 3062 89
imp 3063 89
imp 246 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
= 335 2456
imp 3073 89
all 3074
imp 3075 89
+ 2461 112
= 17 3077
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
imp 3076 3082
imp 3083 89
imp 3084 89
imp 3061 3085
imp 3086 89
imp 3087 89
imp 246 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 3096 104
imp 3072 3097
all 3098
imp 2484 1529
imp 3100 89
imp 3101 89
imp 246 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 2495 104
imp 3110 3111
all 3112
all 3113
spec 1545 400 1830
spec 3114 127 3115
spec 3099 884 3116
spec 3058 17 3117
imp 1069 1785
all 3119
all 3120
* 334 5
s 3122
= 3006 3123
imp 3124 89
all 3125
imp 3126 89
* 1 3123
+ 3128 3004
= 17 3129
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
imp 3127 3134
imp 3135 89
imp 3136 89
imp 3121 3137
imp 3138 89
imp 3139 89
imp 246 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
+ 1669 314
= 169 3149
imp 3150 89
all 3151
imp 3152 89
imp 3153 1785
all 3154
all 3155
* 314 112
s 3157
+ 3158 1
+ 513 266
s 3160
* 3161 5
s 3162
= 3159 3163
imp 3164 89
all 3165
imp 3166 89
* 1 3163
+ 3168 3157
= 17 3169
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
imp 3167 3174
imp 3175 89
imp 3176 89
imp 3156 3177
imp 3178 89
imp 3179 89
imp 246 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 2372 3188
+ 1769 400
= 169 3190
imp 3191 89
all 3192
imp 3193 89
imp 3194 1947
all 3195
all 3196
* 405 112
s 3198
+ 3199 1
+ 1345 127
s 3201
* 3202 5
s 3203
= 3200 3204
imp 3205 89
all 3206
imp 3207 89
* 1 3204
+ 3209 3198
= 17 3210
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
imp 3208 3215
imp 3216 89
imp 3217 89
imp 3197 3218
imp 3219 89
imp 3220 89
imp 246 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 1961 3229
all 3230
= 2330 2394
imp 3232 89
all 3233
imp 3234 89
+ 2399 400
= 17 3236
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 3235 3241
imp 3242 89
imp 3243 89
imp 2812 3244
imp 3245 89
imp 3246 89
imp 246 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 2857 3085
imp 3256 89
imp 3257 89
imp 246 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
+ 1931 400
= 169 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 2023
all 3272
all 3273
+ 1669 127
s 3275
* 3276 5
s 3277
= 1557 3278
imp 3279 89
all 3280
imp 3281 89
* 1 3278
+ 3283 1555
= 17 3284
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
imp 3282 3289
imp 3290 89
imp 3291 89
imp 3274 3292
imp 3293 89
imp 3294 89
imp 246 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 2037 3303
all 3304
all 3305
imp 3266 3306
imp 1551 2100
all 3308
all 3309
imp 3310 1575
imp 3311 89
imp 3312 89
imp 246 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
imp 2114 3321
all 3322
all 3323
imp 1961 3324
all 3325
spec 1592 400 1830
spec 3326 266 3327
spec 3307 112 3328
mp 3255 3329 1830
spec 3231 5 3330
spec 3189 1 3331
mp 1699 3332 1830
subst 3148 1037 127 1830 3333
mp 3000 3118 3334
mp 2973 3335 1830
= 884 884
= 2953 3055
imp 3338 89
spec 3339 1 1830
refl 884
law 3341
mp 3337 3340 3342
intro 3343
subst 2962 884 17 3336 3344
mp 2957 1830 3345
intro 3346
gen 3347
mp 2947 2952 3348
intro 3349
dne 3350
mp 888 1830 3351
intro 3352
gen 3353
mp 131 1830 3354
intro 3355
dne 3356
intro 3357
intro 3358
intro 3359
gen 3360
gen 3361
gen 3362
gen 3363
gen 3364
mp 1635 2945 3365
intro 3366
imp 754 529
all 3368
all 3369
imp 3370 774
imp 3371 89
imp 3372 89
imp 246 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
+ 405 750
= 169 3382
imp 3383 89
all 3384
imp 3385 89
imp 3386 529
all 3387
all 3388
+ 400 425
s 3390
* 3391 5
s 3392
= 1557 3393
imp 3394 89
all 3395
imp 3396 89
* 1 3393
+ 3398 1555
= 17 3399
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
imp 3397 3404
imp 3405 89
imp 3406 89
imp 3389 3407
imp 3408 89
imp 3409 89
imp 246 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3381 3418
all 3419
imp 1588 3420
all 3421
imp 250 421
all 3423
all 3424
imp 3425 348
imp 3426 89
imp 3427 89
imp 246 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
+ 314 0
= 169 3437
imp 3438 89
all 3439
imp 3440 89
imp 3441 421
all 3442
all 3443
* 127 112
s 3445
+ 3446 1
+ 266 0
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
imp 246 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 3436 3476
all 3477
ind 1588
+ 405 0
= 169 3480
imp 3481 89
all 3482
imp 3483 89
imp 3484 529
all 3485
all 3486
+ 400 0
s 3488
* 3489 5
s 3490
= 335 3491
imp 3492 89
all 3493
imp 3494 89
* 1 3491
+ 3496 112
= 17 3497
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
imp 3495 3502
imp 3503 89
imp 3504 89
imp 3487 3505
imp 3506 89
imp 3507 89
imp 246 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
= 1 69
= 70 17
imp 250 529
all 3519
all 3520
imp 3521 348
imp 3522 89
imp 3523 89
imp 246 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3532 723
spec 725 112 1830
spec 3533 1 3534
mp 3436 3535 1830
subst 2928 1 51 3536 2930
spec 53 5 1830
subst 3518 51 1 3537 3538
refl 59
law 3540
subst 3517 59 5 3539 3541
imp 1069 529
all 3543
all 3544
= 2258 3123
imp 3546 89
all 3547
imp 3548 89
+ 3128 266
= 17 3550
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
imp 3549 3555
imp 3556 89
imp 3557 89
imp 3545 3558
imp 3559 89
imp 3560 89
imp 246 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
+ 17 0
+ 112 0
= 1 3571
add0 17
law 3573
refl 3570
law 3575
subst 3572 3570 17 3574 3576
subst 3569 17 3570 3577 1830
subst 3516 5 59 3542 3578
intro 3579
gen 3580
mp 3478 3479 3581
imp 512 1361
all 3583
all 3584
imp 3585 549
imp 3586 89
imp 3587 89
imp 246 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
* 1 266
= 5 3597
imp 3598 89
imp 3596 3599
imp 3600 89
imp 3601 89
all 3602
= 169 2331
imp 3604 89
all 3605
imp 3606 89
imp 3607 1361
all 3608
all 3609
s 533
* 3611 5
s 3612
= 335 3613
imp 3614 89
all 3615
imp 3616 89
* 1 3613
+ 3618 112
= 17 3619
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
imp 3617 3624
imp 3625 89
imp 3626 89
imp 3610 3627
imp 3628 89
imp 3629 89
imp 246 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 2282 1906
imp 3639 89
imp 3640 89
imp 246 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
* 1 400
= 5 3650
imp 3651 89
imp 3649 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3638 3657
imp 754 1685
all 3659
all 3660
imp 3661 774
imp 3662 89
imp 3663 89
imp 246 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
* 1 314
= 5 3673
imp 3674 89
imp 2372 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3672 3680
all 3681
spec 810 127 1830
spec 3682 5 3683
spec 3658 1 3684
mp 3381 3685 1830
+ 513 2331
= 169 3687
imp 3688 89
all 3689
imp 3690 89
imp 3691 1361
all 3692
all 3693
* 400 127
s 3695
+ 3696 1
+ 314 533
s 3698
* 3699 5
s 3700
= 3697 3701
imp 3702 89
all 3703
imp 3704 89
* 1 3701
+ 3706 3695
= 17 3707
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
imp 3705 3712
imp 3713 89
imp 3714 89
imp 3694 3715
imp 3716 89
imp 3717 89
imp 246 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
+ 1345 2392
= 169 3727
imp 3728 89
all 3729
imp 3730 89
imp 3731 1685
all 3732
all 3733
s 3382
* 3735 5
s 3736
= 335 3737
imp 3738 89
all 3739
imp 3740 89
* 1 3737
+ 3742 112
= 17 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 3741 3748
imp 3749 89
imp 3750 89
imp 3734 3751
imp 3752 89
imp 3753 89
imp 246 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
* 884 266
* 3055 400
= 3764 1
* 112 3597
* 127 693
= 3767 2953
= 1 17
refl 5
law 3770
subst 3769 5 3597 1830 3771
refl 3766
law 3773
subst 3768 3597 5 3772 3774
* 1 1219
= 1 3767
= 3767 1
* 800 266
* 457 1
* 5 2953
= 3780 3781
spec 86 1 1830
spec 85 112 3783
spec 3782 266 3784
= 3764 3650
* 1 127
= 2953 3787
spec 66 112 1830
spec 3788 1 3789
refl 3763
law 3791
subst 3786 884 800 3790 3792
= 1 3764
* 3055 1
* 127 59
= 3795 3796
* 266 5
* 3798 1
* 266 59
= 3799 3800
all 3801
spec 86 112 1830
spec 3802 1 3803
spec 3797 266 3804
subst 3794 3763 3766 3805 3792
subst 3778 3763 3779 3793 3806
subst 3778 3779 3776 3785 3807
subst 3777 3766 3776 3808 3774
subst 3765 3779 3776 3785 3793
subst 3765 3776 3766 3809 3810
subst 3765 3766 148 3775 3811
imp 1069 1685
all 3813
all 3814
* 3004 513
s 3816
+ 3817 1
= 3818 3123
imp 3819 89
all 3820
imp 3821 89
+ 3128 3816
= 17 3823
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 3822 3828
imp 3829 89
imp 3830 89
imp 3815 3831
imp 3832 89
imp 3833 89
imp 246 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
s 133
+ 127 168
+ 266 112
s 3845
= 3846 1
+ 17 127
+ 51 3848
+ 266 334
= 1 3850
= 3850 1
+ 51 17
+ 127 3853
+ 51 112
+ 266 3855
= 3856 1
+ 51 133
+ 51 3845
= 3859 223
+ 1 266
= 1380 3861
spec 15 127 1830
spec 3862 17 3863
refl 3858
law 3865
subst 3860 133 3848 3864 3866
+ 266 223
+ 51 1380
= 3868 3869
+ 400 8
+ 5 1704
= 3871 3872
all 3873
spec 34 127 1830
spec 3874 51 3875
spec 3870 17 3876
subst 3857 3858 3849 3867 3877
= 3850 1380
= 334 1
+ 17 51
+ 1 112
= 113 3882
spec 15 17 1830
spec 3883 51 3884
+ 112 51
= 1 3886
= 3886 1
s 3570
s 3571
= 3890 193
refl 3889
law 3892
subst 3891 3570 17 3574 3893
addS 17 0
law 3895
subst 3888 3889 168 3894 3896
refl 3881
law 3898
subst 3887 3881 168 3897 3899
subst 3880 3881 3853 3885 3900
refl 3844
law 3902
subst 3879 168 3853 3901 3903
subst 3852 3854 3849 3878 3904
subst 3851 3844 3849 3905 3903
+ 3848 51
+ 112 266
+ 3908 51
= 3909 1
+ 51 127
+ 17 3911
+ 112 223
+ 51 113
= 3913 3914
+ 127 8
+ 5 128
= 3916 3917
all 3918
spec 34 17 1830
spec 3919 51 3920
spec 3915 127 3921
+ 127 51
+ 17 3923
+ 266 51
+ 112 3925
= 3926 113
spec 3862 51 3863
refl 3924
law 3929
subst 3927 3923 3911 3928 3930
+ 3908 1
+ 112 1380
= 3932 3933
+ 127 5
+ 3935 1
= 3936 3916
all 3937
spec 23 17 1830
spec 3938 127 3939
spec 3934 51 3940
subst 3910 3924 3912 3931 3941
subst 3910 3912 3849 3922 3942
s 3848
= 1 3909
+ 3848 0
s 3946
+ 3908 0
s 3948
= 3949 193
add0 3848
law 3951
refl 3947
law 3953
subst 3950 3946 3848 3952 3954
addS 3848 0
law 3956
subst 3910 3947 3944 3955 3957
refl 3907
law 3959
subst 3945 3907 3944 3958 3960
= 3846 193
refl 3843
law 3963
subst 3962 133 3848 3864 3964
subst 3847 3944 3907 3961 3965
subst 3847 3907 3849 3943 3966
subst 3847 3849 3844 3906 3967
+ 513 314
= 169 3969
imp 3970 89
all 3971
imp 3972 89
imp 3973 1361
all 3974
all 3975
+ 314 266
s 3977
* 3978 5
s 3979
= 2976 3980
imp 3981 89
all 3982
imp 3983 89
* 1 3980
+ 3985 2974
= 17 3986
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
imp 3984 3991
imp 3992 89
imp 3993 89
imp 3976 3994
imp 3995 89
imp 3996 89
imp 246 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
+ 1345 405
= 169 4006
imp 4007 89
all 4008
imp 4009 89
imp 4010 1685
all 4011
all 4012
s 1547
* 4014 5
s 4015
= 335 4016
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
imp 246 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
s 4006
= 169 4042
imp 4043 89
all 4044
imp 4045 89
imp 4046 1685
all 4047
all 4048
* 112 513
s 4050
+ 4051 1
s 4014
* 4053 5
s 4054
= 4052 4055
imp 4056 89
all 4057
imp 4058 89
* 1 4055
+ 4060 4050
= 17 4061
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
imp 4059 4066
imp 4067 89
imp 4068 89
imp 4049 4069
imp 4070 89
imp 4071 89
imp 246 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4041 4080
imp 754 1785
all 4082
all 4083
* 112 1345
s 4085
+ 4086 1
= 4087 760
imp 4088 89
all 4089
imp 4090 89
+ 765 4085
= 17 4092
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
imp 4091 4097
imp 4098 89
imp 4099 89
imp 4084 4100
imp 4101 89
imp 4102 89
imp 246 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 1799 4111
all 4112
spec 1248 266 1830
spec 4113 133 4114
spec 4081 884 4115
= 3159 4016
imp 4117 89
all 4118
imp 4119 89
+ 4021 3157
= 17 4121
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
imp 4120 4126
imp 4127 89
imp 4128 89
imp 4013 4129
imp 4130 89
imp 4131 89
imp 246 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 3649 4140
spec 4141 1 1830
mp 3596 4142 1830
mp 4005 4116 4143
subst 3842 3843 3844 3968 4144
subst 3762 3763 148 3812 4145
intro 4146
mp 3598 1830 1830
intro 4148
intro 4149
mp 3600 1830 4150
intro 4151
dne 4152
mp 3598 4147 4153
intro 4154
mp 3596 1830 1830
intro 4156
intro 4157
mp 3600 1830 4158
intro 4159
dne 4160
mp 3596 4155 4161
intro 4162
mp 3601 4163 1830
mp 3726 1830 4164
intro 4165
gen 4166
mp 3603 3686 4167
intro 4168
dne 4169
intro 4170
gen 4171
intro 4172
gen 4173
mp 3422 3582 4174
intro 4175
gen 4176
gen 4177
gen 4178
mp 1593 3367 4179
intro 4180
imp 3607 421
all 4182
all 4183
= 565 3613
imp 4185 89
all 4186
imp 4187 89
+ 3618 127
= 17 4189
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
imp 4188 4194
imp 4195 89
imp 4196 89
imp 4184 4197
imp 4198 89
imp 4199 89
imp 246 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4184 3627
imp 4209 89
imp 4210 89
imp 246 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 104
imp 4208 4220
all 4221
all 4222
imp 1544 4223
all 4224
= 565 233
imp 4226 89
all 4227
imp 4228 89
+ 238 127
= 17 4230
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
imp 4229 4235
imp 4236 89
imp 4237 89
imp 333 4238
imp 4239 89
imp 4240 89
imp 246 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 359 104
imp 4249 4250
all 4251
all 4252
ind 1544
= 17 1
imp 3436 723
spec 725 17 1830
spec 4256 1 4257
mp 359 4258 1830
subst 2928 1 51 4259 2930
spec 4256 5 4257
mp 4249 4261 1830
subst 4255 51 1 4260 4262
intro 4263
intro 4264
gen 4265
gen 4266
mp 4253 4254 4267
imp 1600 1906
imp 4269 89
imp 4270 89
imp 246 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
= 17 3787
imp 4280 89
imp 4279 4281
imp 4282 89
imp 4283 89
all 4284
= 169 2392
imp 4286 89
all 4287
imp 4288 89
imp 4289 529
all 4290
all 4291
s 750
* 4293 5
s 4294
= 335 4295
imp 4296 89
all 4297
imp 4298 89
* 1 4295
+ 4300 112
= 17 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
imp 4299 4306
imp 4307 89
imp 4308 89
imp 4292 4309
imp 4310 89
imp 4311 89
imp 246 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 2778 2839
imp 4321 89
imp 4322 89
imp 246 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4331 3599
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4320 4336
imp 754 1361
all 4338
all 4339
imp 4340 774
imp 4341 89
imp 4342 89
imp 246 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 512 1685
all 4352
all 4353
imp 4354 549
imp 4355 89
imp 4356 89
imp 246 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4365 3652
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4351 4370
all 4371
spec 810 112 1830
spec 4372 17 4373
spec 4337 5 4374
mp 4208 4375 1830
= 17 3597
imp 4377 89
imp 4331 4378
imp 4379 89
imp 4380 89
all 4381
= 565 4295
imp 4383 89
all 4384
imp 4385 89
+ 4300 127
= 17 4387
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
imp 4386 4392
imp 4393 89
imp 4394 89
imp 4292 4395
imp 4396 89
imp 4397 89
imp 246 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
= 169 2454
imp 4407 89
all 4408
imp 4409 89
imp 4410 1361
all 4411
all 4412
s 2331
* 4414 5
s 4415
= 335 4416
imp 4417 89
all 4418
imp 4419 89
* 1 4416
+ 4421 112
= 17 4422
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
imp 4420 4427
imp 4428 89
imp 4429 89
imp 4413 4430
imp 4431 89
imp 4432 89
imp 246 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 2812 3043
imp 4442 89
imp 4443 89
imp 246 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4452 3652
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 4441 4457
spec 3682 112 3683
spec 4458 5 4459
mp 4406 4460 1830
= 112 17
= 127 1
* 17 400
= 4464 1
mp 4377 1830 1830
intro 4466
intro 4467
mp 4379 1830 4468
intro 4469
dne 4470
subst 2674 17 3597 4471 2686
= 4464 3650
= 565 2333
imp 4474 89
all 4475
imp 4476 89
+ 2338 127
= 17 4478
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
imp 4477 4483
imp 4484 89
imp 4485 89
imp 2778 4486
imp 4487 89
imp 4488 89
imp 246 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
= 2258 2394
imp 4498 89
all 4499
imp 4500 89
+ 2399 266
= 17 4502
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
imp 4501 4507
imp 4508 89
imp 4509 89
imp 2812 4510
imp 4511 89
imp 4512 89
imp 246 4513
imp 4514 89
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4452 4255
imp 4521 4522
imp 3266 104
imp 2868 4524
all 4525
spec 4526 5 1830
spec 4523 1 4527
= 112 267
imp 4529 89
imp 4497 4530
mp 4497 1830 1830
intro 4532
intro 4533
mp 4531 1830 4534
intro 4535
dne 4536
mp 4497 4528 4537
mp 4331 1830 1830
intro 4539
intro 4540
mp 4379 1830 4541
intro 4542
dne 4543
mp 4331 4538 4544
refl 267
law 4546
subst 4473 5 1 4545 4547
subst 4465 3597 17 4472 4548
mp 4529 1830 1830
intro 4550
intro 4551
mp 4531 1830 4552
intro 4553
dne 4554
subst 4463 267 17 4549 4555
mp 4462 1830 4556
intro 4557
gen 4558
mp 4382 4461 4559
intro 4560
dne 4561
mp 37 1830 4562
intro 4563
gen 4564
mp 4285 4376 4565
intro 4566
dne 4567
intro 4568
intro 4569
gen 4570
gen 4571
intro 4572
gen 4573
mp 4225 4268 4574
gen 4575
mp 1546 4181 4576
intro 4577
imp 785 89
all 4579
imp 4580 89
imp 1514 4581
all 4582
imp 722 89
all 4584
imp 4585 89
ind 1514
spec 4584 51 1830
spec 301 1 1830
mp 301 4588 4589
intro 4590
mp 4586 4587 4591
imp 4219 89
all 4593
imp 4594 89
* 1 17
spec 4593 4596 1830
* 112 400
s 4598
+ 4599 1
= 4600 3613
imp 4601 89
all 4602
imp 4603 89
+ 3618 4598
= 17 4605
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
imp 4604 4610
imp 4611 89
imp 4612 89
imp 4184 4613
imp 4614 89
imp 4615 89
imp 246 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 799 4624
* 112 314
s 4626
+ 4627 1
= 4628 760
imp 4629 89
all 4630
imp 4631 89
+ 765 4626
= 17 4633
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 4632 4638
imp 4639 89
imp 4640 89
imp 3370 4641
imp 4642 89
imp 4643 89
imp 246 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 1461 4652
all 4653
spec 1248 17 1830
spec 4654 5 4655
spec 4625 1 4656
mp 833 4657 1830
mp 1245 4597 4658
intro 4659
mp 4595 1830 4660
intro 4661
gen 4662
mp 1513 1830 4663
intro 4664
dne 4665
intro 4666
gen 4667
mp 4583 4592 4668
gen 4669
mp 1516 4578 4670
intro 4671
+ 148 1
= 4673 17
imp 4674 89
all 4675
imp 4676 89
= 113 148
imp 4678 89
all 4679
imp 4680 89
= 128 146
imp 4682 89
all 4683
imp 4684 89
= 147 5
imp 4686 89
all 4687
imp 4688 89
imp 4689 1117
imp 4685 4690
= 1380 17
imp 4692 89
all 4693
imp 4694 89
imp 108 2236
imp 4695 4696
all 4697
spec 125 17 1830
spec 4698 70 4699
spec 4691 5 4700
= 128 3055
imp 4702 89
all 4703
imp 4704 89
imp 227 4705
spec 905 17 1830
spec 4706 1 4707
imp 2915 227
imp 97 4709
spec 210 0 1830
spec 4710 1 4711
spec 97 1 1830
mp 97 4712 4713
refl 0
law 4715
subst 191 0 1 1830 4716
mp 191 1830 4717
intro 4718
mp 2915 4714 4719
mp 227 4708 4720
mp 4681 4701 4721
= 148 1
imp 4723 4689
spec 110 70 1830
spec 4724 5 4725
mp 1504 4726 1830
mp 4677 4722 4727
intro 4728
* 17 0
mul0 17
law 4731
= 148 884
refl 70
law 4734
subst 4733 1 0 1830 4735
subst 4723 4730 0 4732 4736
= 1 148
subst 4738 70 5 1830 4735
subst 4255 70 0 4737 4739
mp 398 1830 4740
intro 4741
mp 192 4729 4742
mp 117 1830 4743
intro 4744
gen 4745
mp 1506 1830 4746
intro 4747
dne 4748
intro 4749
intro 4750
gen 4751
gen 4752
mp 1511 4672 4753
intro 4754
mp 1486 1830 1830
intro 4756
intro 4757
mp 1488 2749 4758
intro 4759
dne 4760
mp 388 4761 1830
mp 313 4762 1830
intro 4763
intro 4764
intro 4765
gen 4766
gen 4767
gen 4768
mp 1503 4755 4769
intro 4770
imp 306 89
imp 1296 89
spec 228 1 1830
spec 2551 1 2556
mp 2549 4775 2558
mp 1253 4776 1830
mp 227 4774 4777
imp 1447 1391
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
imp 388 4786
imp 497 4787
imp 4788 89
imp 397 4789
imp 4790 89
imp 4791 89
imp 1741 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
= 335 267
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
imp 456 4802
imp 4803 89
imp 4804 89
imp 1461 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 392 4810
imp 497 4811
imp 4812 89
imp 399 4813
imp 4814 89
imp 4815 89
imp 1741 4816
imp 4817 89
imp 4818 89
all 4819
= 335 693
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
imp 456 4825
imp 4826 89
imp 4827 89
imp 1375 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 392 4833
imp 1667 4834
imp 4835 89
imp 399 4836
imp 4837 89
imp 4838 89
imp 1740 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
spec 1336 17 1830
spec 4844 1 4845
imp 1759 89
imp 507 191
= 565 693
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
imp 564 4853
imp 4854 89
imp 4855 89
imp 1375 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 501 4861
imp 1667 4862
imp 4863 89
imp 4848 4864
imp 4865 89
imp 4866 89
imp 1740 4867
imp 4868 89
imp 4869 4861
imp 501 4870
imp 1667 4871
= 335 315
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 456 4877
imp 4878 89
imp 4879 89
imp 1699 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 392 4885
imp 1768 4886
imp 4887 89
imp 399 4888
imp 4889 89
imp 4890 89
imp 1764 4891
imp 4892 89
imp 4893 4885
imp 392 4894
imp 1768 4895
all 4896
spec 483 112 1830
spec 4897 5 4898
spec 4872 1 4899
mp 497 4900 1830
= 231 168
imp 4902 89
all 4903
imp 4904 89
= 231 6
imp 4906 89
all 4907
imp 4908 89
imp 4909 227
spec 898 51 1830
spec 4910 5 4911
subst 1253 17 6 1830 1830
mp 4905 4912 4913
mp 392 4901 4914
mp 4818 4915 1830
imp 2169 89
all 4917
imp 4918 89
imp 1661 1254
imp 1344 1715
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 497 4928
imp 1667 4929
imp 4930 89
imp 1342 4931
imp 4932 89
imp 4933 89
imp 4920 4934
imp 4935 89
spec 4917 6 1830
= 168 0
imp 1763 4938
imp 1661 4938
= 6 425
imp 4941 1870
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 1667 4949
imp 1768 4950
imp 4951 89
imp 4940 4952
imp 4953 89
imp 4954 89
imp 4939 4955
imp 4956 89
imp 1384 4957
imp 1379 4958
imp 3596 4959
imp 1667 4960
imp 1768 4961
imp 1924 1254
imp 1763 1254
imp 1344 1977
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 1768 4972
imp 1930 4973
imp 4974 89
imp 4964 4975
imp 4976 89
imp 4977 89
imp 4963 4978
imp 4979 89
imp 1708 4980
imp 1703 4981
imp 1699 4982
imp 1768 4983
imp 1930 4984
all 4985
= 113 406
imp 4987 89
all 4988
imp 4989 89
imp 2001 1254
= 1380 1346
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
imp 1379 4996
imp 4997 89
imp 4998 89
imp 2037 4999
imp 5000 89
imp 5001 89
imp 1344 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 388 5010
imp 2006 5011
imp 5012 89
imp 1343 5013
imp 5014 89
imp 5015 89
imp 4991 5016
imp 5017 89
imp 4990 5018
imp 1000 5019
imp 1799 5020
imp 388 5021
imp 2006 5022
all 5023
all 5024
spec 1415 127 1830
spec 5025 112 5026
spec 4986 5 5027
spec 4962 1 5028
mp 1667 5029 1830
mp 497 5030 1830
mp 1461 5031 1830
= 1 127
refl 112
law 5034
subst 5033 112 168 1830 5035
spec 175 1 1830
spec 174 17 5037
mp 456 5038 1830
subst 186 168 112 5036 5039
mp 1465 5032 5040
= 8 4464
imp 5042 89
all 5043
imp 5044 89
subst 5045 168 112 5036 1830
mp 1469 5041 5046
mp 4936 4937 5047
intro 5048
intro 5049
mp 4801 1830 1830
intro 5051
intro 5052
mp 4803 1830 5053
intro 5054
dne 5055
mp 4801 5050 5056
intro 5057
mp 456 1830 1830
intro 5059
intro 5060
mp 4803 1830 5061
intro 5062
dne 5063
mp 456 5058 5064
intro 5065
mp 4804 1830 1830
intro 5067
intro 5068
mp 4806 1830 5069
intro 5070
dne 5071
mp 4804 5066 5072
intro 5073
mp 1461 1830 1830
intro 5075
intro 5076
mp 4806 1830 5077
intro 5078
dne 5079
mp 1461 5074 5080
intro 5081
mp 4807 5082 1830
mp 4919 1830 5083
intro 5084
gen 5085
mp 4809 4916 5086
intro 5087
dne 5088
mp 4847 1830 5089
intro 5090
gen 5091
mp 4820 4846 5092
intro 5093
dne 5094
mp 4797 1830 5095
intro 5096
gen 5097
mp 196 4778 5098
intro 5099
dne 5100
intro 5101
spec 221 1 1830
spec 220 51 5103
mp 4773 5104 1830
mp 1253 5102 5105
intro 5106
imp 914 1000
spec 221 5 1830
spec 5108 51 5109
mp 4772 5110 1830
mp 313 5107 5111
mp 1495 1830 5112
intro 5113
spec 1493 0 1830
imp 396 307
= 113 267
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
imp 1000 5121
imp 5122 89
imp 5123 89
imp 1461 5124
imp 5125 89
imp 5126 89
imp 1254 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 1253 5135
imp 388 5136
imp 5137 89
imp 1297 5138
imp 5139 89
imp 5140 89
imp 5116 5141
imp 5142 89
imp 1296 5143
spec 1441 5 1830
spec 5144 1 5145
mp 1296 5146 1830
mp 1439 5115 5147
intro 5148
mp 1495 1830 5149
intro 5150
mp 4773 5114 5151
intro 5152
dne 5153
mp 1495 1830 5154
intro 5155
imp 396 5143
spec 1444 5 1830
spec 5157 1 5158
mp 306 5159 1830
mp 1439 5115 5160
intro 5161
mp 1495 1830 5162
intro 5163
mp 4772 5156 5164
intro 5165
dne 5166
gen 5167
gen 5168
mp 1497 4771 5169
intro 5170
intro 4716
mp 308 1830 5172
mp 1297 1830 5172
= 231 51
imp 5175 89
all 5176
imp 5177 89
spec 181 51 1830
imp 121 1253
imp 388 5180
imp 108 1253
imp 313 5182
all 5183
spec 125 230 1830
spec 5184 5 5185
spec 5181 51 5186
mp 313 5187 1830
mp 306 5188 1830
mp 5178 5179 5189
intro 5190
dne 5191
intro 5192
intro 5193
mp 1433 5174 5194
intro 5195
mp 1436 5173 5196
intro 5197
intro 5198
gen 5199
gen 5200
mp 1445 5171 5201
intro 5202
spec 5184 1 5185
spec 5183 51 5204
mp 1253 5205 1830
mp 1296 5206 1830
mp 5178 5179 5207
intro 5208
dne 5209
intro 5210
intro 5211
mp 1433 5174 5212
intro 5213
mp 1436 5173 5214
intro 5215
intro 5216
gen 5217
gen 5218
mp 1442 5203 5219
intro 5220
imp 2236 1253
imp 1667 5222
spec 5184 112 5185
spec 5223 51 5224
mp 497 5225 1830
mp 505 5226 1830
mp 5178 5179 5227
intro 5228
dne 5229
intro 5230
mp 1342 1830 5231
imp 1117 1253
imp 497 5233
spec 5184 17 5185
spec 5234 51 5235
mp 388 5236 1830
mp 396 5237 1830
mp 5178 5179 5238
intro 5239
dne 5240
intro 5241
mp 1343 1830 5242
= 168 168
imp 560 1473
imp 5245 89
imp 5246 89
imp 5244 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
spec 1397 5 1830
= 6 6
imp 5254 1423
imp 5255 89
spec 5250 1 1830
mp 5254 1830 2571
mp 452 1830 1830
mp 1000 1830 1830
mp 1341 5260 1830
intro 5261
mp 1419 5259 5262
intro 5263
mp 1422 5258 5264
intro 5265
mp 5256 5257 5266
intro 5267
mp 5252 5253 5268
intro 5269
intro 5270
intro 5271
mp 1401 5243 5272
intro 5273
mp 1404 5232 5274
intro 5275
intro 5276
intro 5277
intro 5278
intro 5279
intro 5280
gen 5281
gen 5282
gen 5283
gen 5284
mp 1416 5221 5285
intro 5286
spec 198 1 1830
mp 192 5288 1830
imp 1461 573
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 501 5294
imp 497 5295
imp 5296 89
imp 4848 5297
imp 5298 89
imp 5299 89
imp 1741 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
subst 3769 5 193 1830 3771
= 1265 693
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
imp 1263 5311
imp 5312 89
imp 5313 89
imp 1375 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 1259 5319
imp 1667 5320
imp 5321 89
imp 1255 5322
imp 5323 89
imp 5324 89
imp 1740 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
spec 1291 17 1830
imp 396 89
imp 1117 89
imp 5333 1465
spec 221 17 1830
spec 5334 51 5335
mp 5332 5336 1830
mp 388 5331 5337
spec 5330 1 5338
subst 4844 193 5 5306 5339
mp 5305 1830 5340
intro 5341
gen 5342
mp 196 5289 5343
intro 5344
dne 5345
mp 1335 1830 5346
intro 5347
spec 1333 0 1830
imp 3436 865
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 227 5354
imp 388 5355
imp 5356 89
imp 309 5357
imp 5358 89
imp 5359 89
imp 5116 5360
imp 5361 89
spec 1328 5 1830
subst 5362 0 1 2931 5363
mp 381 5349 5364
intro 5365
mp 1335 1830 5366
intro 5367
mp 192 5348 5368
intro 5369
dne 5370
mp 1335 1830 5371
intro 5372
imp 396 5362
spec 1331 5 1830
spec 5374 1 5375
mp 306 5376 1830
mp 381 5349 5377
intro 5378
mp 1335 1830 5379
intro 5380
mp 4772 5373 5381
intro 5382
dne 5383
gen 5384
gen 5385
mp 1337 5287 5386
intro 5387
mp 309 1830 5172
mp 375 5389 5194
intro 5390
mp 378 5173 5391
intro 5392
intro 5393
gen 5394
gen 5395
mp 1332 5388 5396
intro 5397
mp 1298 1830 5172
spec 181 0 1830
= 2 0
imp 5401 89
all 5402
imp 5403 89
imp 97 227
imp 1302 5405
spec 2554 0 2555
spec 5406 0 5407
mp 1302 5408 1830
spec 92 0 1830
mp 5404 5409 5410
mp 1302 5400 5411
intro 5412
dne 5413
intro 5414
intro 5415
mp 1322 5399 5416
intro 5417
mp 1325 5174 5418
intro 5419
gen 5420
mp 1329 5398 5421
intro 5422
s 6
= 5424 0
imp 5425 191
= 223 270
imp 5427 89
all 5428
imp 5429 89
= 8 1264
imp 5431 89
all 5432
imp 5433 89
s 1264
+ 5435 1
= 5436 457
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
imp 5434 5441
imp 5442 89
imp 5443 89
imp 452 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5430 5449
imp 388 5450
imp 5451 89
imp 5426 5452
imp 5453 89
imp 5454 89
imp 397 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 1289 5460
all 5461
= 51 0
imp 5463 191
= 223 51
imp 5465 89
all 5466
imp 5467 89
= 231 360
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
imp 1296 5473
imp 5474 89
imp 5475 89
imp 833 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 5468 5481
imp 313 5482
imp 5483 89
imp 5464 5484
imp 5485 89
imp 5486 89
imp 1446 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
ind 1289
imp 5463 307
= 231 1307
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
imp 1296 5499
imp 5500 89
imp 5501 89
imp 722 5502
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 5468 5507
imp 1253 5508
imp 5509 89
imp 5494 5510
imp 5511 89
imp 5512 89
imp 1297 5513
imp 5514 89
spec 5490 0 1830
spec 383 1 1830
spec 382 51 5517
mp 1253 5518 1830
mp 5515 5516 5519
intro 5520
mp 5492 5493 5521
= 270 0
imp 5523 191
= 223 1264
imp 5525 89
all 5526
imp 5527 89
= 8 758
imp 5529 89
all 5530
imp 5531 89
s 758
+ 5533 1
= 5534 267
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
imp 5532 5539
imp 5540 89
imp 5541 89
imp 1461 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5528 5547
imp 497 5548
imp 5549 89
imp 5524 5550
imp 5551 89
imp 5552 89
imp 1741 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
= 223 334
imp 5559 89
all 5560
imp 5561 89
imp 4938 191
= 8 425
imp 5564 89
all 5565
imp 5566 89
+ 758 1
= 5568 267
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 5567 5573
imp 5574 89
imp 5575 89
imp 1461 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5562 5581
imp 497 5582
imp 5583 89
imp 5563 5584
imp 5585 89
imp 5586 89
imp 1741 5587
imp 5588 89
imp 5589 5581
imp 5562 5590
imp 497 5591
imp 4841 4833
imp 392 5593
imp 1667 5594
all 5595
spec 483 17 1830
spec 5596 6 5597
spec 5592 1 5598
mp 388 5599 1830
spec 488 5 1830
mp 1259 5600 5601
mp 1286 5602 1830
= 1264 0
imp 5604 191
= 223 758
imp 5606 89
all 5607
imp 5608 89
= 8 3611
imp 5610 89
all 5611
imp 5612 89
s 3611
+ 5614 1
= 5615 693
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
imp 5613 5620
imp 5621 89
imp 5622 89
imp 1375 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5609 5628
imp 1667 5629
imp 5630 89
imp 5605 5631
imp 5632 89
imp 5633 89
imp 1740 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5523 1254
imp 3607 529
all 5641
all 5642
imp 5643 3627
imp 5644 89
imp 5645 89
imp 246 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 5654 5542
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 5528 5659
imp 497 5660
imp 5661 89
imp 5640 5662
imp 5663 89
imp 5664 89
imp 1342 5665
imp 5666 89
spec 5637 6 1830
imp 191 4938
imp 4289 1361
all 5670
all 5671
imp 5672 4309
imp 5673 89
imp 5674 89
imp 246 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
= 169 693
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
imp 204 5688
imp 5689 89
imp 5690 89
imp 5683 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
imp 227 5696
imp 1667 5697
imp 5698 89
imp 5669 5699
imp 5700 89
imp 5701 89
imp 4940 5702
imp 5703 89
+ 457 1
= 5705 1264
imp 5706 89
all 5707
imp 5708 89
* 17 266
+ 5710 1
= 5711 5
imp 5712 89
all 5713
imp 5714 89
= 8 5710
imp 5716 89
all 5717
imp 5718 89
= 457 1
imp 5719 5720
imp 5715 5721
spec 214 800 1830
spec 5722 270 5723
= 5534 5
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
imp 5729 5532
spec 492 270 1830
spec 5730 800 5731
mp 5441 5732 1830
mp 5709 5724 5733
mp 1269 5734 1830
imp 754 421
all 5736
all 5737
= 4600 760
imp 5739 89
all 5740
imp 5741 89
+ 765 4598
= 17 5743
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
imp 5742 5748
imp 5749 89
imp 5750 89
imp 5738 5751
imp 5752 89
imp 5753 89
imp 246 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
imp 5654 5704
imp 1667 5763
= 169 315
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
imp 204 5769
imp 5770 89
imp 5771 89
imp 4365 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 227 5777
imp 1768 5778
imp 5779 89
imp 857 5780
imp 5781 89
imp 5782 89
imp 1852 5783
imp 5784 89
imp 1375 5785
imp 1768 5786
all 5787
spec 882 112 1830
spec 5788 6 5789
spec 5764 800 5790
mp 497 5791 1830
= 4628 3613
imp 5793 89
all 5794
imp 5795 89
+ 3618 4626
= 17 5797
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
imp 5796 5802
imp 5803 89
imp 5804 89
imp 5643 5805
imp 5806 89
imp 5807 89
imp 246 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 560 5816
* 112 405
s 5818
+ 5819 1
= 5820 760
imp 5821 89
all 5822
imp 5823 89
+ 765 5818
= 17 5825
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
imp 5824 5830
imp 5831 89
imp 5832 89
imp 4340 5833
imp 5834 89
imp 5835 89
imp 246 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 1375 5844
all 5845
spec 1248 112 1830
spec 5846 5 5847
spec 5817 1 5848
mp 452 5849 1830
mp 5762 5792 5850
subst 5704 800 270 5735 5851
mp 5667 5668 5852
intro 5853
mp 5639 1830 5854
intro 5855
imp 5523 398
imp 560 5542
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
imp 5528 5862
imp 497 5863
imp 5864 89
imp 5857 5865
imp 5866 89
imp 5867 89
imp 506 5868
imp 5869 89
spec 5637 5 1830
imp 5604 507
imp 1917 5623
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5609 5877
imp 1667 5878
imp 5879 89
imp 5872 5880
imp 5881 89
imp 5882 89
imp 1662 5883
imp 5884 89
imp 5538 5885
imp 5532 5886
imp 560 5887
imp 5609 5888
imp 1667 5889
= 223 3611
imp 5891 89
all 5892
imp 5893 89
= 758 0
imp 5895 398
= 8 4293
imp 5897 89
all 5898
imp 5899 89
s 4293
+ 5901 1
= 5902 315
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
imp 5900 5907
imp 5908 89
imp 5909 89
imp 4365 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 5894 5915
imp 1768 5916
imp 5917 89
imp 5896 5918
imp 5919 89
imp 5920 89
imp 1852 5921
imp 5922 89
imp 5619 5923
imp 5613 5924
imp 1375 5925
imp 5894 5926
imp 1768 5927
all 5928
imp 1924 398
= 565 406
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
imp 564 5935
imp 5936 89
imp 5937 89
imp 2372 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 501 5943
imp 1930 5944
imp 5945 89
imp 508 5946
imp 5947 89
imp 5948 89
imp 5930 5949
imp 5950 89
imp 4876 5951
imp 456 5952
imp 1699 5953
imp 501 5954
imp 1930 5955
all 5956
all 5957
spec 594 112 1830
spec 5958 270 5959
spec 5929 5 5960
spec 5890 1 5961
mp 497 5962 1830
spec 488 168 1830
mp 5528 5963 5964
mp 452 5965 1830
= 335 1264
imp 5967 89
all 5968
imp 5969 89
= 25 425
imp 5971 89
all 5972
imp 5973 89
imp 2173 108
imp 5974 5975
spec 125 1 1830
spec 124 168 5977
spec 5976 270 5978
mp 1263 5979 1830
spec 102 168 1830
mp 5970 5980 5981
mp 5434 5966 5982
mp 5440 5983 1830
mp 5870 5871 5984
intro 5985
mp 5639 1830 5986
intro 5987
mp 5441 5856 5988
intro 5989
dne 5990
intro 5991
mp 1269 1830 1830
intro 5993
intro 5994
mp 1271 1830 5995
intro 5996
dne 5997
mp 1269 5992 5998
intro 5999
mp 1263 1830 1830
intro 6001
intro 6002
mp 1271 1830 6003
intro 6004
dne 6005
mp 1263 6000 6006
intro 6007
mp 1272 1830 1830
intro 6009
intro 6010
mp 1274 1830 6011
intro 6012
dne 6013
mp 1272 6008 6014
intro 6015
intro 5259
intro 6017
mp 1274 1830 6018
intro 6019
dne 6020
mp 452 6016 6021
intro 6022
mp 1275 6023 1830
mp 5639 1830 6024
intro 6025
gen 6026
mp 1277 5603 6027
intro 6028
dne 6029
mp 5558 1830 6030
intro 6031
gen 6032
mp 1288 1830 6033
intro 6034
dne 6035
intro 6036
gen 6037
mp 5462 5522 6038
intro 6039
gen 6040
mp 1292 5423 6041
intro 6042
* 127 400
s 6044
+ 6045 1
= 6046 3613
imp 6047 89
all 6048
imp 6049 89
+ 3618 6044
= 17 6051
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
imp 6050 6056
imp 6057 89
imp 6058 89
imp 4184 6059
imp 6060 89
imp 6061 89
imp 246 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
* 266 314
s 6071
+ 6072 1
= 6073 4295
imp 6074 89
all 6075
imp 6076 89
+ 4300 6071
= 17 6078
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
imp 6077 6083
imp 6084 89
imp 6085 89
imp 4292 6086
imp 6087 89
imp 6088 89
imp 246 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
= 7 958
imp 6098 89
all 6099
imp 6100 89
* 1 958
+ 6102 5
= 400 6103
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
imp 6101 6108
imp 6109 89
imp 6110 265
imp 4289 6111
all 6112
all 6113
imp 6114 89
imp 6085 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
all 6121
imp 1084 265
imp 4410 6123
all 6124
all 6125
imp 6126 89
imp 4429 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
* 17 127
= 513 1154
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 1152 6141
imp 6142 89
imp 6143 265
imp 404 6144
all 6145
all 6146
imp 6147 89
imp 440 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
all 6156
all 6157
spec 1177 5 1830
spec 6158 1 6159
spec 1175 334 6160
spec 6135 6136 6161
* 400 405
s 6163
+ 6164 1
= 6165 4416
imp 6166 89
all 6167
imp 6168 89
+ 4421 6163
= 17 6170
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
imp 6169 6175
imp 6176 89
imp 6177 89
imp 4413 6178
imp 6179 89
imp 6180 89
imp 246 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
s 1345
= 169 6190
imp 6191 89
all 6192
imp 6193 89
imp 6194 1685
all 6195
all 6196
* 314 513
s 6198
+ 6199 1
s 2392
* 6201 5
s 6202
= 6200 6203
imp 6204 89
all 6205
imp 6206 89
* 1 6203
+ 6208 6198
= 17 6209
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
imp 6207 6214
imp 6215 89
imp 6216 89
imp 6197 6217
imp 6218 89
imp 6219 89
imp 246 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
= 112 239
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
imp 237 6233
imp 6234 89
= 266 258
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 256 6240
imp 6241 89
= 266 1353
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
imp 1352 6247
imp 6248 89
imp 6242 6249
imp 4410 6250
all 6251
all 6252
= 112 6170
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
imp 6169 6258
imp 6259 89
imp 6260 89
imp 6253 6261
imp 6262 89
imp 6263 89
imp 6235 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
spec 6226 5 1830
spec 6267 1 1830
* 51 112
s 6272
= 231 6273
imp 6274 89
all 6275
imp 6276 89
* 1 6273
+ 6278 51
= 127 6279
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
imp 6277 6284
imp 6285 89
= 223 750
imp 6287 89
all 6288
imp 6289 89
= 223 2331
imp 6291 89
all 6292
imp 6293 89
* 51 127
s 6295
= 7 6296
imp 6297 89
all 6298
imp 6299 89
* 1 6296
+ 6301 5
= 266 6302
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
imp 6300 6307
imp 6308 89
* 51 17
s 6310
= 7 6311
imp 6312 89
all 6313
imp 6314 89
* 1 6311
+ 6316 5
= 112 6317
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
imp 6315 6322
imp 6323 89
imp 6309 6324
imp 6294 6325
spec 6113 0 1830
spec 6326 51 6327
spec 488 266 1830
mp 6290 6328 6329
mp 6286 6330 1830
mp 246 1830 6331
= 5 314
imp 6333 89
* 270 266
s 6335
= 516 6336
imp 6337 89
all 6338
imp 6339 89
* 1 6336
+ 6341 514
= 400 6342
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
imp 6340 6347
imp 6348 89
+ 270 1
= 6350 2392
imp 6351 89
all 6352
imp 6353 89
= 1265 2454
imp 6355 89
all 6356
imp 6357 89
* 1264 400
s 6359
= 7 6360
imp 6361 89
all 6362
imp 6363 89
* 1 6360
+ 6365 5
= 314 6366
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
imp 6364 6371
imp 6372 89
* 1264 127
s 6374
= 7 6375
imp 6376 89
all 6377
imp 6378 89
* 1 6375
+ 6380 5
= 266 6381
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
imp 6379 6386
imp 6387 89
imp 6373 6388
imp 6358 6389
* 1 405
imp 1161 6110
imp 6194 6392
all 6393
spec 6394 6 1830
spec 6390 6391 6395
= 1265 6
imp 6397 89
all 6398
imp 6399 89
imp 1851 6400
spec 175 6 1830
spec 6401 314 6402
mp 1597 6403 1830
mp 6354 6396 6404
= 335 513
imp 6406 89
all 6407
imp 6408 89
* 334 400
s 6410
= 7 6411
imp 6412 89
all 6413
imp 6414 89
* 1 6411
+ 6416 5
= 314 6417
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
imp 6415 6422
imp 6423 89
= 1348 6360
imp 6425 89
all 6426
imp 6427 89
+ 6365 1346
= 314 6429
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
imp 6428 6434
imp 6435 89
imp 6424 6436
imp 6409 6437
* 270 314
s 6439
= 1672 6440
imp 6441 89
all 6442
imp 6443 89
* 1 6440
+ 6445 1670
= 405 6446
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
imp 6444 6451
imp 6452 89
imp 1161 6453
imp 2388 6454
all 6455
spec 6456 5 1830
spec 6438 1 6457
mp 1597 6458 1830
all 6394
s 1669
= 169 6461
imp 6462 89
all 6463
imp 6464 89
imp 6465 1194
all 6466
all 6467
= 335 2454
imp 6469 89
all 6470
imp 6471 89
imp 685 6424
imp 6472 6473
imp 6468 6474
s 1769
= 169 6476
imp 6477 89
all 6478
imp 6479 89
* 168 513
s 6481
= 7 6482
imp 6483 89
all 6484
imp 6485 89
* 1 6482
+ 6487 5
= 1345 6488
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
imp 6486 6493
imp 6494 89
imp 6495 1161
imp 6480 6496
all 6497
all 6498
imp 6110 1161
imp 6194 6500
imp 6499 6501
all 6502
* 168 1345
s 6504
= 7 6505
imp 6506 89
all 6507
imp 6508 89
* 1 6505
+ 6510 5
= 1669 6511
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
imp 6509 6516
imp 6517 89
imp 6518 1193
imp 1069 6519
all 6520
all 6521
imp 1084 1193
imp 1201 6523
imp 6522 6524
all 6525
all 6526
* 168 1669
s 6528
= 7 6529
imp 6530 89
all 6531
imp 6532 89
* 1 6529
+ 6534 5
= 1769 6535
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
imp 6533 6540
imp 6541 89
= 1345 1077
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
imp 1075 6547
imp 6548 89
imp 6542 6549
imp 1069 6550
all 6551
all 6552
= 405 1125
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
imp 1123 6558
imp 6559 89
imp 6560 6495
imp 1201 6561
imp 6553 6562
all 6563
all 6564
all 6565
* 168 1769
s 6567
= 7 6568
imp 6569 89
all 6570
imp 6571 89
* 1 6568
+ 6573 5
= 1931 6574
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
imp 6572 6579
imp 6580 89
imp 6581 1084
imp 1069 6582
all 6583
all 6584
imp 1208 6518
imp 1201 6586
imp 6585 6587
all 6588
all 6589
all 6590
all 6591
= 2007 1186
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
imp 1184 6597
imp 6598 89
imp 6599 1084
imp 1069 6600
all 6601
all 6602
= 1769 1077
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
imp 1075 6608
imp 6609 89
imp 1208 6610
imp 1201 6611
imp 6603 6612
all 6613
all 6614
all 6615
all 6616
all 6617
spec 1217 266 1830
spec 6618 127 6619
spec 6592 112 6620
spec 6566 17 6621
spec 6527 2331 6622
spec 6503 5 6623
spec 6475 1 6624
mp 6460 6625 1830
mp 4289 6626 1830
mp 265 6627 1830
mp 6110 6459 6628
mp 6349 6405 6629
intro 6630
= 25 405
imp 6632 89
all 6633
imp 6634 89
imp 4255 89
imp 6636 1851
imp 121 6637
spec 210 5 1830
spec 6638 314 6639
imp 2251 121
spec 898 5 1830
spec 6641 314 6642
mp 4289 6643 1830
mp 6635 6640 6644
mp 6334 6645 1830
mp 1597 6631 6646
mp 528 1830 6647
intro 6648
* 17 1345
s 6650
+ 6651 1
* 5424 127
s 6653
= 6652 6654
imp 6655 89
all 6656
imp 6657 89
* 1 6654
+ 6659 6650
= 266 6660
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
imp 6658 6665
imp 6666 89
subst 3769 5 314 1830 3771
s 2454
* 6669 127
s 6670
= 1348 6671
imp 6672 89
all 6673
imp 6674 89
* 1 6671
+ 6676 1346
= 266 6677
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
imp 6675 6682
imp 6683 89
* 2392 112
s 6685
= 7 6686
imp 6687 89
all 6688
imp 6689 89
* 1 6686
+ 6691 5
= 127 6692
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
imp 6690 6697
imp 6698 89
+ 2331 1
= 6700 6686
imp 6701 89
all 6702
imp 6703 89
+ 6691 314
= 127 6705
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
imp 6704 6710
imp 6711 89
+ 2392 1
* 2454 127
s 6714
= 6713 6715
imp 6716 89
all 6717
imp 6718 89
* 1 6715
+ 6720 405
= 266 6721
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
imp 6719 6726
imp 6727 89
= 7 6715
imp 6729 89
all 6730
imp 6731 89
+ 6720 5
= 266 6733
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
imp 6732 6738
imp 6739 89
= 314 1
imp 6740 6741
imp 6728 6742
* 6190 266
s 6744
= 169 6745
imp 6746 89
all 6747
imp 6748 89
* 1 6745
+ 6750 17
= 400 6751
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
imp 6749 6756
imp 6757 89
= 7 6745
imp 6759 89
all 6760
imp 6761 89
+ 6750 5
= 400 6763
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
imp 6762 6768
imp 6769 89
imp 6770 104
imp 6758 6771
all 6772
= 169 6411
imp 6774 89
all 6775
imp 6776 89
+ 6416 17
= 314 6778
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
imp 6777 6783
imp 6784 89
imp 6424 104
imp 6785 6786
all 6787
all 6788
= 405 666
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
imp 664 6794
imp 6795 89
= 405 678
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
imp 677 6801
imp 6802 89
imp 6803 104
imp 6796 6804
all 6805
all 6806
all 6807
spec 691 112 1830
spec 6808 17 6809
spec 6789 314 6810
spec 6773 400 6811
spec 6743 1 6812
* 2392 266
s 6814
= 6700 6815
imp 6816 89
all 6817
imp 6818 89
* 1 6815
+ 6820 314
= 400 6821
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
imp 6819 6826
imp 6827 89
= 6713 2392
imp 6829 89
all 6830
imp 6831 89
+ 2454 1
= 6833 2454
imp 6834 89
all 6835
imp 6836 89
* 2454 400
s 6838
= 7 6839
imp 6840 89
all 6841
imp 6842 89
* 1 6839
+ 6844 5
= 314 6845
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
imp 6843 6850
imp 6851 89
imp 6852 6740
imp 6837 6853
spec 6394 314 1830
spec 6854 400 6855
spec 92 2331 1830
mp 6832 6856 6857
mp 6828 6858 1830
mp 6712 6813 6859
= 169 1002
imp 6861 89
all 6862
imp 6863 89
* 1 1002
+ 6865 17
= 266 6866
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 6864 6871
imp 6872 89
subst 6873 5 314 1830 1830
mp 6699 6860 6874
subst 6684 400 1 6875 1830
subst 6667 314 5 6668 6876
mp 528 1830 6877
intro 6878
mp 6334 6649 6879
intro 6880
dne 6881
intro 6882
intro 6883
gen 6884
gen 6885
mp 4292 1830 6886
mp 6085 6887 1830
intro 6888
mp 6088 6332 6889
intro 6890
mp 6091 6271 6891
intro 6892
mp 6269 6270 6893
intro 6894
intro 6895
mp 6114 1830 1830
intro 6897
intro 6898
mp 6116 1830 6899
intro 6900
dne 6901
mp 6114 6896 6902
intro 6903
mp 6085 1830 1830
intro 6905
intro 6906
mp 6116 1830 6907
intro 6908
dne 6909
mp 6085 6904 6910
intro 6911
mp 6117 6912 1830
mp 6228 1830 6913
intro 6914
gen 6915
mp 6119 1830 6916
intro 6917
dne 6918
mp 6189 1830 6919
intro 6920
gen 6921
mp 6122 6162 6922
intro 6923
dne 6924
intro 6925
mp 440 1830 1830
intro 6927
intro 6928
mp 823 1830 6929
intro 6930
dne 6931
mp 440 6926 6932
intro 6933
mp 822 1830 1830
intro 6935
intro 6936
mp 823 1830 6937
intro 6938
dne 6939
mp 822 6934 6940
intro 6941
mp 824 1830 1830
intro 6943
intro 6944
mp 826 1830 6945
intro 6946
dne 6947
mp 824 6942 6948
intro 6949
mp 246 1830 1830
intro 6951
intro 6952
mp 826 1830 6953
intro 6954
dne 6955
mp 246 6950 6956
intro 6957
mp 827 6958 1830
mp 6097 1830 6959
intro 6960
gen 6961
mp 829 1830 6962
intro 6963
dne 6964
mp 6070 1830 6965
intro 6966
gen 6967
mp 832 1830 6968
intro 6969
dne 6970
intro 6971
gen 6972
gen 6973
gen 6974
mp 1249 6043 6975
intro 6976
* 334 314
s 6978
= 7 6979
imp 6980 89
all 6981
imp 6982 89
* 1 6979
+ 6984 5
= 405 6985
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
imp 6983 6990
imp 6991 89
imp 6992 89
all 6993
imp 1193 89
all 6995
imp 6996 89
= 1345 258
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
imp 256 7002
imp 7003 89
imp 7004 89
all 7005
imp 7006 89
all 7007
spec 748 400 1830
spec 7008 266 7009
spec 6997 5 7010
= 169 6979
imp 7012 89
all 7013
imp 7014 89
+ 6984 17
= 405 7016
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
imp 7015 7021
imp 7022 89
* 425 405
s 7024
= 7 7025
imp 7026 89
all 7027
imp 7028 89
* 1 7025
+ 7030 5
= 513 7031
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
imp 7029 7036
imp 7037 89
= 169 961
imp 7039 89
all 7040
imp 7041 89
* 1 961
+ 7043 17
= 400 7044
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 7042 7049
imp 7050 89
= 7 961
imp 7052 89
all 7053
imp 7054 89
+ 7043 5
= 400 7056
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
imp 7055 7061
imp 7062 89
* 425 400
s 7064
= 169 7065
imp 7066 89
all 7067
imp 7068 89
* 1 7065
+ 7070 17
= 314 7071
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
imp 7069 7076
imp 7077 89
= 7 7065
imp 7079 89
all 7080
imp 7081 89
+ 7070 5
= 314 7083
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
imp 7082 7088
imp 7089 89
imp 7090 104
imp 7078 7091
* 533 314
s 7093
= 169 7094
imp 7095 89
all 7096
imp 7097 89
* 1 7094
+ 7099 17
= 405 7100
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 7098 7105
imp 7106 89
= 7 7094
imp 7108 89
all 7109
imp 7110 89
+ 7099 5
= 405 7112
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
imp 7111 7117
imp 7118 89
imp 7119 104
imp 7107 7120
all 7121
* 334 405
s 7123
= 169 7124
imp 7125 89
all 7126
imp 7127 89
* 1 7124
+ 7129 17
= 513 7130
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
imp 7128 7135
imp 7136 89
= 7 7124
imp 7138 89
all 7139
imp 7140 89
+ 7129 5
= 513 7142
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
imp 7141 7147
imp 7148 89
imp 7149 104
imp 7137 7150
all 7151
all 7152
= 1345 666
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
imp 664 7158
imp 7159 89
= 1345 678
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
imp 677 7165
imp 7166 89
imp 7167 104
imp 7160 7168
all 7169
all 7170
all 7171
spec 691 266 1830
spec 7172 127 7173
spec 7153 17 7174
spec 7122 1 7175
spec 7092 5 7176
= 565 266
imp 7178 89
all 7179
imp 7180 89
imp 7038 7090
imp 7181 7182
imp 404 6496
all 7184
spec 7185 17 1830
spec 7183 1 7186
mp 2664 7187 1830
mp 6992 7188 1830
mp 7063 7177 7189
mp 7051 7190 1830
subst 7038 1 5 7191 1830
mp 7023 1830 7192
intro 7193
gen 7194
mp 6994 7011 7195
intro 7196
dne 7197
intro 7198
intro 7199
intro 7200
gen 7201
gen 7202
gen 7203
gen 7204
gen 7205
gen 7206
gen 7207
mp 1218 6977 7208
intro 7209
imp 564 910
imp 227 7211
all 7212
+ 266 17
+ 7214 1
= 7215 5
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
imp 7213 7220
imp 7221 89
imp 7222 89
imp 227 7223
imp 7224 89
imp 7225 89
all 7226
+ 400 112
+ 7228 1
= 7229 5
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 913 7234
imp 7235 89
imp 7236 89
imp 227 7237
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
spec 923 113 1830
spec 7242 5 7243
imp 1193 265
imp 512 7245
all 7246
all 7247
imp 7248 89
imp 1528 7249
imp 7250 89
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
imp 1161 1132
imp 404 7258
all 7259
all 7260
imp 7261 89
all 7262
= 8 266
imp 7264 89
all 7265
imp 7266 89
imp 7267 910
imp 227 7268
all 7269
imp 1193 1132
imp 512 7271
all 7272
all 7273
imp 7274 89
all 7275
imp 7276 89
imp 2647 7277
imp 7270 7278
imp 227 7279
= 1859 5
imp 7281 89
all 7282
imp 7283 89
imp 6495 1132
imp 1069 7285
all 7286
all 7287
imp 7288 89
all 7289
imp 7290 89
imp 7284 7291
imp 913 7292
imp 227 7293
all 7294
= 1966 5
imp 7296 89
all 7297
imp 7298 89
= 1669 1077
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
imp 1075 7304
imp 7305 89
imp 7306 1132
imp 1069 7307
all 7308
all 7309
imp 7310 89
all 7311
imp 7312 89
imp 7299 7313
imp 913 7314
imp 227 7315
all 7316
all 7317
spec 1145 127 1830
spec 7318 112 7319
spec 7295 17 7320
spec 7280 1 7321
mp 227 7322 1830
mp 7213 7323 1830
= 1380 7214
imp 7325 89
all 7326
imp 7327 89
= 1704 7228
imp 7329 89
all 7330
imp 7331 89
imp 7233 2647
imp 7332 7333
= 1859 17
imp 7335 89
all 7336
imp 7337 89
imp 108 7284
imp 7338 7339
all 7340
spec 125 127 1830
spec 7341 3935 7342
spec 7334 1 7343
= 3935 3935
spec 7326 5 1830
refl 3935
law 7347
mp 7345 7346 7348
intro 7349
mp 7328 7344 7350
mp 7219 7351 1830
mp 2236 7324 7352
imp 6495 265
imp 1597 7354
all 7355
all 7356
imp 7357 89
imp 2294 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
* 533 112
s 7367
= 565 7368
imp 7369 89
all 7370
imp 7371 89
* 1 7368
+ 7373 127
= 5 7374
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
imp 7372 7379
imp 7380 89
= 127 6103
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
imp 6101 7386
imp 7387 89
= 112 6103
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
imp 6101 7393
imp 7394 89
imp 7388 7395
imp 512 7396
all 7397
all 7398
imp 7399 89
imp 7381 7400
imp 7401 89
imp 7402 89
all 7403
imp 7267 993
imp 227 7405
all 7406
= 8 400
imp 7408 89
all 7409
imp 7410 89
imp 7411 1055
imp 227 7412
all 7413
* 750 127
s 7415
= 169 7416
imp 7417 89
all 7418
imp 7419 89
* 1 7416
+ 7421 17
= 5 7422
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
imp 7420 7427
imp 7428 89
= 266 1077
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
imp 1075 7434
imp 7435 89
imp 7436 1091
imp 1597 7437
all 7438
all 7439
imp 7440 89
imp 7429 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
imp 456 7446
imp 7414 7447
imp 501 7448
imp 456 949
imp 227 7450
all 7451
= 5 7044
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
imp 7042 7457
imp 7458 89
= 400 1154
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
imp 1152 7464
imp 7465 89
= 112 1154
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
imp 1152 7471
imp 7472 89
imp 7466 7473
imp 1069 7474
all 7475
all 7476
imp 7477 89
imp 7459 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 564 7483
imp 7452 7484
imp 945 7485
all 7486
spec 1107 1 1830
spec 1106 5 7488
spec 7487 112 7489
spec 7449 17 7490
mp 392 7491 1830
mp 7407 7492 1830
= 7229 17
imp 7494 89
all 7495
imp 7496 89
= 113 7228
imp 7498 89
all 7499
imp 7500 89
+ 314 127
= 128 7502
imp 7503 89
all 7504
imp 7505 89
+ 7502 1
= 7507 5
imp 7508 89
all 7509
imp 7510 89
imp 7511 1117
imp 7506 7512
spec 4698 7214 4699
spec 7513 5 7514
+ 17 266
= 7516 7214
spec 7499 266 1830
spec 3883 266 3884
mp 7517 7518 7519
intro 7520
mp 7501 7515 7521
mp 7497 7522 1830
mp 117 7493 7523
imp 6518 265
imp 2326 7525
all 7526
all 7527
imp 7528 89
imp 2346 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
spec 7535 1 1830
imp 1193 7395
imp 512 7539
all 7540
all 7541
imp 7542 89
imp 7381 7543
imp 7544 89
spec 7361 17 1830
mp 7381 1830 1830
= 335 405
imp 7548 89
all 7549
imp 7550 89
= 266 6417
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
imp 6415 7556
imp 7557 89
= 127 6417
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
imp 6415 7563
imp 7564 89
imp 7558 7565
imp 7551 7566
= 266 1154
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
imp 1152 7572
imp 7573 89
imp 7466 7574
imp 2326 7575
all 7576
spec 7577 5 1830
spec 7567 1 7578
mp 512 7579 1830
* 334 513
s 7581
= 7 7582
imp 7583 89
all 7584
imp 7585 89
* 1 7582
+ 7587 5
= 1345 7588
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
imp 7586 7593
imp 7594 89
imp 7595 7558
imp 7551 7596
imp 6518 7466
imp 2326 7598
all 7599
spec 7600 5 1830
spec 7597 1 7601
mp 512 7602 1830
mp 1193 7603 1830
mp 7388 7580 7604
intro 7605
intro 7606
gen 7607
gen 7608
mp 7542 7547 7609
intro 7610
mp 7545 7546 7611
intro 7612
mp 7363 7538 7613
intro 7614
intro 7615
mp 7399 1830 1830
intro 7617
intro 7618
mp 7401 1830 7619
intro 7620
dne 7621
mp 7399 7616 7622
intro 7623
intro 7547
intro 7625
mp 7401 1830 7626
intro 7627
dne 7628
mp 7381 7624 7629
intro 7630
mp 7402 7631 1830
mp 7537 1830 7632
intro 7633
gen 7634
mp 7404 7524 7635
intro 7636
dne 7637
mp 7366 1830 7638
intro 7639
gen 7640
mp 7263 7353 7641
intro 7642
dne 7643
intro 7644
mp 7219 1830 1830
intro 7646
intro 7647
mp 7221 1830 7648
intro 7649
dne 7650
mp 7219 7645 7651
intro 7652
mp 7213 1830 1830
intro 7654
intro 7655
mp 7221 1830 7656
intro 7657
dne 7658
mp 7213 7653 7659
intro 7660
mp 7222 1830 1830
intro 7662
intro 7663
mp 7224 1830 7664
intro 7665
dne 7666
mp 7222 7661 7667
intro 7668
mp 227 1830 1830
intro 7670
intro 7671
mp 7224 1830 7672
intro 7673
dne 7674
mp 227 7669 7675
intro 7676
mp 7225 7677 1830
mp 7257 1830 7678
intro 7679
gen 7680
mp 7227 7244 7681
intro 7682
dne 7683
gen 7684
gen 7685
gen 7686
gen 7687
mp 1178 7210 7688
intro 7689
imp 1161 7395
imp 1836 7691
all 7692
all 7693
imp 7694 89
all 7695
imp 7696 89
imp 456 7697
all 7698
= 25 17
imp 7700 89
all 7701
imp 7702 89
spec 7698 5 1830
spec 92 5 1830
mp 7703 7704 7705
intro 7706
= 169 425
imp 7708 89
all 7709
imp 7710 89
imp 7711 7691
all 7712
all 7713
imp 7714 89
all 7715
imp 7716 89
imp 1000 7717
imp 7698 7718
all 7719
= 2 17
imp 7721 89
all 7722
imp 7723 89
imp 250 1133
all 7725
all 7726
imp 7727 89
all 7728
imp 7729 89
imp 7724 7730
ind 7698
= 0 258
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
imp 256 7737
imp 7738 89
imp 6110 7739
imp 250 7740
all 7741
all 7742
spec 7728 0 1830
= 335 0
imp 7745 89
all 7746
imp 7747 89
imp 97 1851
imp 7748 7749
spec 2669 0 2670
spec 7750 5 7751
mp 250 7752 1830
mp 7724 7753 2688
mp 2659 2660 7754
intro 7755
dne 7756
intro 7757
intro 7758
gen 7759
gen 7760
mp 7743 7744 7761
intro 7762
intro 7763
mp 7731 7732 7764
= 169 533
imp 7766 89
all 7767
imp 7768 89
imp 1193 1091
imp 7769 7770
all 7771
all 7772
imp 7773 89
all 7774
imp 7775 89
imp 6424 89
all 7777
imp 1161 89
all 7779
imp 7780 89
= 513 258
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 256 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
all 7791
spec 748 266 1830
spec 7792 127 7793
spec 7781 5 7794
imp 6495 7473
imp 754 7796
all 7797
all 7798
imp 7799 89
all 7800
imp 7801 89
* 425 266
s 7803
= 169 7804
imp 7805 89
all 7806
imp 7807 89
* 1 7804
+ 7809 17
= 5 7810
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
imp 7808 7815
imp 7816 89
imp 7574 7473
imp 404 7818
all 7819
all 7820
imp 7821 89
imp 7817 7822
imp 7823 89
imp 7824 89
all 7825
= 59 400
imp 7827 89
all 7828
imp 7829 89
imp 7267 7830
imp 227 7831
all 7832
* 533 400
s 7834
= 169 7835
imp 7836 89
all 7837
imp 7838 89
* 1 7835
+ 7840 17
= 5 7841
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
imp 7839 7846
imp 7847 89
= 400 1186
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
imp 1184 7853
imp 7854 89
= 112 1186
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
imp 1184 7860
imp 7861 89
imp 7855 7862
imp 512 7863
all 7864
all 7865
imp 7866 89
imp 7848 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
imp 7267 7872
imp 7833 7873
imp 1639 7874
= 223 400
imp 7876 89
all 7877
imp 7878 89
= 59 314
imp 7880 89
all 7881
imp 7882 89
imp 456 7883
imp 227 7884
all 7885
= 5 7016
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
imp 7015 7891
imp 7892 89
= 314 6488
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
imp 6486 7898
imp 7899 89
= 112 6488
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
imp 6486 7905
imp 7906 89
imp 7900 7907
imp 1069 7908
all 7909
all 7910
imp 7911 89
imp 7893 7912
imp 7913 89
imp 7914 89
all 7915
imp 7916 89
imp 7411 7917
imp 7886 7918
imp 7879 7919
all 7920
= 405 1077
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
imp 1075 7926
imp 7927 89
imp 7928 1091
imp 1069 7929
all 7930
all 7931
imp 7932 89
imp 1065 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
imp 456 7938
imp 1058 7939
imp 501 7940
all 7941
all 7942
spec 1107 5 1830
spec 7943 112 7944
spec 7921 17 7945
spec 7875 1 7946
mp 945 7947 1830
= 8 314
imp 7949 89
all 7950
imp 7951 89
imp 7952 7830
imp 227 7953
spec 7954 1 1830
mp 227 7955 1830
= 128 400
imp 7957 89
all 7958
imp 7959 89
= 25 266
imp 7961 89
all 7962
imp 7963 89
imp 2236 108
imp 7964 7965
spec 124 112 5977
spec 7966 266 7967
mp 564 7968 1830
mp 7960 7969 1830
mp 7411 7956 7970
intro 7971
intro 7972
gen 7973
mp 952 7948 7974
= 1859 127
imp 7976 89
all 7977
imp 7978 89
imp 7299 108
imp 6635 7980
spec 124 400 5977
spec 7981 112 7982
* 425 314
s 7984
= 7 7985
imp 7986 89
all 7987
imp 7988 89
* 1 7985
+ 7990 5
= 405 7991
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
imp 7989 7996
imp 7997 89
= 8 405
imp 7999 89
all 8000
imp 8001 89
imp 7998 8002
= 8 513
imp 8004 89
all 8005
imp 8006 89
imp 1193 8007
all 8008
= 8 1345
imp 8010 89
all 8011
imp 8012 89
imp 7004 8013
all 8014
all 8015
spec 1112 400 1830
spec 8016 266 8017
spec 8009 17 8018
spec 8003 1 8019
mp 6424 8020 1830
mp 7952 7983 8021
mp 7979 8022 1830
mp 564 7975 8023
imp 6518 7862
imp 3607 8025
all 8026
all 8027
imp 8028 89
all 8029
imp 8030 89
spec 8029 1 1830
= 5 266
imp 8033 89
= 335 314
imp 8035 89
all 8036
imp 8037 89
= 400 7142
imp 8039 89
all 8040
imp 8041 89
imp 8042 89
imp 7141 8043
imp 8044 89
= 127 7142
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
imp 7141 8050
imp 8051 89
imp 8045 8052
imp 8038 8053
= 266 6488
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
imp 6486 8059
imp 8060 89
imp 7900 8061
imp 1597 8062
all 8063
spec 8064 5 1830
spec 8054 1 8065
mp 404 8066 1830
* 334 1345
s 8068
= 7 8069
imp 8070 89
all 8071
imp 8072 89
* 1 8069
+ 8074 5
= 1669 8075
imp 8076 89
all 8077
imp 8078 89
imp 8079 89
imp 8073 8080
imp 8081 89
imp 8082 8045
imp 8038 8083
imp 6542 7900
imp 1597 8085
all 8086
spec 8087 5 1830
spec 8084 1 8088
mp 404 8089 1830
mp 6495 8090 1830
mp 7574 8067 8091
intro 8092
= 25 400
imp 8094 89
all 8095
imp 8096 89
spec 6638 266 6639
spec 6641 266 6642
mp 754 8099 1830
mp 8097 8098 8100
mp 8034 8101 1830
mp 404 8093 8102
mp 7473 1830 8103
intro 8104
* 6 405
s 8106
= 169 8107
imp 8108 89
all 8109
imp 8110 89
* 1 8107
+ 8112 17
= 127 8113
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
imp 8111 8118
imp 8119 89
subst 3769 5 266 1830 3771
* 750 513
s 8122
= 7 8123
imp 8124 89
all 8125
imp 8126 89
* 1 8123
+ 8128 5
= 1345 8129
imp 8130 89
all 8131
imp 8132 89
imp 8133 89
imp 8127 8134
imp 8135 89
* 2331 405
s 8137
= 7 8138
imp 8139 89
all 8140
imp 8141 89
* 1 8138
+ 8143 5
= 127 8144
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
imp 8142 8149
imp 8150 89
= 565 8123
imp 8152 89
all 8153
imp 8154 89
+ 8128 127
= 1345 8156
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
imp 8155 8161
imp 8162 89
* 2331 1345
s 8164
= 2258 8165
imp 8166 89
all 8167
imp 8168 89
* 1 8165
+ 8170 266
= 1669 8171
imp 8172 89
all 8173
imp 8174 89
imp 8175 89
imp 8169 8176
imp 8177 89
= 7 8165
imp 8179 89
all 8180
imp 8181 89
+ 8170 5
= 1669 8183
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
imp 8182 8188
imp 8189 89
imp 8190 4463
imp 8178 8191
* 2392 1669
s 8193
= 169 8194
imp 8195 89
all 8196
imp 8197 89
* 1 8194
+ 8199 17
= 1769 8200
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
imp 8198 8205
imp 8206 89
= 7 8194
imp 8208 89
all 8209
imp 8210 89
+ 8199 5
= 1769 8212
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
imp 8211 8217
imp 8218 89
imp 8219 104
imp 8207 8220
all 8221
* 334 1769
s 8223
= 169 8224
imp 8225 89
all 8226
imp 8227 89
* 1 8224
+ 8229 17
= 1931 8230
imp 8231 89
all 8232
imp 8233 89
imp 8234 89
imp 8228 8235
imp 8236 89
= 7 8224
imp 8238 89
all 8239
imp 8240 89
+ 8229 5
= 1931 8242
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
imp 8241 8247
imp 8248 89
imp 8249 104
imp 8237 8250
all 8251
all 8252
= 2007 666
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
imp 664 8258
imp 8259 89
= 2007 678
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
imp 677 8265
imp 8266 89
imp 8267 104
imp 8260 8268
all 8269
all 8270
all 8271
spec 691 513 1830
spec 8272 405 8273
spec 8253 266 8274
spec 8222 112 8275
spec 8192 1 8276
mp 8163 8277 1830
mp 8136 8278 1830
subst 8151 112 1 8279 1830
intro 8280
* 6 1345
s 8282
= 169 8283
imp 8284 89
all 8285
imp 8286 89
* 1 8283
+ 8288 17
= 1669 8289
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
imp 8287 8294
imp 8295 89
= 1 400
refl 266
law 8298
subst 8297 266 5 8121 8299
subst 8296 5 266 8300 1830
mp 8136 8281 8301
subst 8120 266 5 8121 8302
mp 7473 1830 8303
intro 8304
mp 8034 8105 8305
intro 8306
dne 8307
intro 8308
intro 8309
gen 8310
gen 8311
mp 7799 8032 8312
intro 8313
intro 8314
mp 7821 1830 1830
intro 8316
intro 8317
mp 7823 1830 8318
intro 8319
dne 8320
mp 7821 8315 8321
intro 8322
mp 7817 1830 1830
intro 8324
intro 8325
mp 7823 1830 8326
intro 8327
dne 8328
mp 7817 8323 8329
intro 8330
mp 7824 8331 1830
mp 8031 1830 8332
intro 8333
gen 8334
mp 7826 8024 8335
intro 8336
dne 8337
mp 7802 1830 8338
intro 8339
gen 8340
mp 7778 7795 8341
intro 8342
dne 8343
mp 7776 1830 8344
intro 8345
gen 8346
mp 7696 5059 8347
intro 8348
dne 8349
intro 8350
= 25 168
imp 8352 89
all 8353
imp 8354 89
imp 186 108
imp 8355 8356
spec 124 193 5977
spec 8357 17 8358
spec 102 1 1830
mp 102 8359 8360
mp 1000 8361 1830
mp 456 8351 8362
intro 8363
intro 8364
gen 8365
mp 7720 7765 8366
mp 7699 7707 8367
intro 8368
intro 8369
intro 8370
gen 8371
gen 8372
gen 8373
gen 8374
mp 1146 7690 8375
intro 8376
mp 262 1830 1830
intro 8378
intro 8379
mp 264 1830 8380
intro 8381
dne 8382
+ 5 257
= 8384 127
spec 7962 257 1830
* 5 660
+ 17 8387
= 8388 1
= 1 266
refl 127
law 8391
subst 8390 127 258 1830 8392
= 25 42
spec 15 5 1830
spec 8394 257 8395
subst 8389 258 127 8393 8396
mp 8385 8386 8397
intro 8398
mp 7964 1830 8399
intro 8400
gen 8401
mp 261 8383 8402
intro 8403
dne 8404
intro 8405
gen 8406
gen 8407
gen 8408
gen 8409
mp 1113 8377 8410
intro 8411
* 6 266
s 8413
* 8414 1
* 7804 17
s 8416
= 8415 8417
imp 8418 89
all 8419
imp 8420 89
imp 1465 8421
all 8422
imp 8423 89
all 8424
imp 204 949
imp 227 8426
all 8427
* 6 400
s 8429
* 8430 1
* 6411 17
s 8432
= 8431 8433
imp 8434 89
all 8435
imp 8436 89
imp 1000 8437
all 8438
imp 8439 89
all 8440
imp 8441 89
imp 8428 8442
imp 945 8443
spec 1017 17 1830
spec 8444 5 8445
mp 501 8446 1830
mp 1058 8447 1830
= 335 7804
imp 8449 89
all 8450
imp 8451 89
+ 7809 112
= 5 8453
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
imp 8452 8458
imp 8459 89
imp 1161 7473
imp 404 8461
all 8462
all 8463
imp 8464 89
imp 8460 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
* 660 5
s 8471
* 659 266
+ 8473 17
* 8472 8474
+ 266 8475
= 8476 666
imp 8477 89
all 8478
imp 8479 89
imp 8480 89
imp 664 8481
imp 8482 89
* 7835 112
s 8484
* 7834 314
+ 8486 127
* 8485 8487
+ 314 8488
= 8489 1077
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
imp 1075 8494
imp 8495 89
imp 1084 8496
imp 1069 8497
all 8498
all 8499
imp 8500 89
imp 8483 8501
imp 8502 89
s 645
* 251 127
+ 8505 5
* 8504 8506
+ 127 8507
spec 8468 8508 1830
= 25 659
imp 8510 89
all 8511
imp 8512 89
imp 121 2251
spec 175 5 1830
spec 8514 251 8515
= 128 659
imp 8517 89
all 8518
imp 8519 89
= 25 127
imp 8521 89
all 8522
imp 8523 89
= 113 266
imp 8525 89
all 8526
imp 8527 89
imp 2236 121
imp 8528 8529
imp 108 1117
imp 2310 8531
all 8532
spec 125 5 1830
spec 8533 112 8534
spec 8530 251 8535
mp 8524 8536 1830
+ 6295 1
= 8538 659
imp 8539 89
all 8540
imp 8541 89
= 128 6295
imp 8543 89
all 8544
imp 8545 89
* 51 266
= 1380 8547
imp 8548 89
all 8549
imp 8550 89
+ 8547 1
= 8552 5
imp 8553 89
all 8554
imp 8555 89
imp 8556 2236
imp 8551 8557
= 1704 17
imp 8559 89
all 8560
imp 8561 89
imp 108 2647
imp 8562 8563
all 8564
spec 125 112 1830
spec 8565 6272 8566
spec 8558 251 8567
= 112 6272
imp 4463 2236
spec 110 112 1830
spec 8570 6272 8571
= 1 6295
spec 56 112 1830
refl 6272
law 8575
subst 8573 6272 112 8574 8576
mp 8569 8572 8577
mp 8546 8568 8578
= 128 127
imp 8580 89
all 8581
imp 8582 89
= 223 425
imp 8584 89
all 8585
imp 8586 89
= 8552 426
imp 8588 89
all 8589
imp 8590 89
imp 2236 8591
imp 8587 8592
= 223 533
imp 8594 89
all 8595
imp 8596 89
+ 6310 1
= 8598 534
imp 8599 89
all 8600
imp 8601 89
imp 108 8602
imp 8597 8603
all 8604
= 8598 148
imp 8606 89
all 8607
imp 8608 89
imp 108 8609
imp 501 8610
all 8611
all 8612
spec 157 51 1830
spec 8613 168 8614
spec 8605 112 8615
spec 8593 112 8616
spec 488 17 1830
mp 5562 8617 8618
spec 92 112 1830
mp 8583 8619 8620
mp 8542 8579 8621
mp 8520 8537 8622
mp 8513 8516 8623
mp 664 1830 8624
* 1 8506
+ 8626 127
* 8627 252
+ 8628 5
= 8508 8629
spec 8478 8627 1830
s 1032
* 8632 8474
+ 266 8633
* 1 8474
+ 8635 266
* 8636 660
+ 8637 17
= 8634 8638
* 7804 1
s 8640
* 7803 400
+ 8642 5
* 8641 8643
+ 400 8644
* 1 8643
+ 8646 400
* 8647 7804
+ 8648 5
= 8645 8649
all 8650
* 7835 1
s 8652
* 7834 17
+ 8654 5
* 8653 8655
+ 17 8656
* 1 8655
+ 8658 17
* 8659 7835
+ 8660 5
= 8657 8661
all 8662
all 8663
spec 1030 251 1830
spec 8664 127 8665
spec 8651 5 8666
spec 8639 1 8667
mp 8630 8631 8668
intro 8669
mp 8480 8625 8670
intro 8671
mp 8483 1830 8672
* 1071 1
= 8674 8488
imp 8675 89
all 8676
imp 8677 89
* 6979 1
= 8679 5
imp 8680 89
all 8681
imp 8682 89
+ 405 5
= 8684 7016
imp 8685 89
all 8686
imp 8687 89
imp 8688 89
imp 7015 8689
imp 8690 89
imp 8683 8691
imp 7023 8692
+ 8642 112
* 8417 8694
= 169 7025
imp 8696 89
all 8697
imp 8698 89
+ 7030 17
= 513 8700
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
imp 8699 8705
imp 8706 89
* 7025 1
= 8708 5
imp 8709 89
all 8710
imp 8711 89
+ 513 5
= 8713 8700
imp 8714 89
all 8715
imp 8716 89
imp 8717 89
imp 8699 8718
imp 8719 89
imp 8712 8720
imp 8707 8721
all 8722
= 169 7582
imp 8724 89
all 8725
imp 8726 89
+ 7587 17
= 1345 8728
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
imp 8727 8733
imp 8734 89
* 7582 1
= 8736 5
imp 8737 89
all 8738
imp 8739 89
+ 1345 5
= 8741 8728
imp 8742 89
all 8743
imp 8744 89
imp 8745 89
imp 8727 8746
imp 8747 89
imp 8740 8748
imp 8735 8749
all 8750
all 8751
= 1669 666
imp 8753 89
all 8754
imp 8755 89
imp 8756 89
imp 664 8757
imp 8758 89
+ 1669 5
= 8760 666
imp 8761 89
all 8762
imp 8763 89
imp 8764 89
imp 664 8765
imp 8766 89
imp 1036 8767
imp 8759 8768
all 8769
all 8770
all 8771
spec 1050 400 1830
spec 8772 266 8773
spec 8752 5 8774
spec 8723 1 8775
spec 8693 8695 8776
mp 1084 8777 1830
= 8674 8485
imp 8779 89
all 8780
imp 8781 89
* 750 314
s 8783
* 8784 127
s 8785
= 8679 8786
imp 8787 89
all 8788
imp 8789 89
* 8786 5
= 8679 8791
imp 8792 89
all 8793
imp 8794 89
imp 8790 8795
= 8708 17
imp 8797 89
all 8798
imp 8799 89
= 8708 69
imp 8801 89
all 8802
imp 8803 89
imp 8800 8804
all 8805
spec 895 8414 1830
spec 8806 8417 8807
spec 8796 8694 8808
* 6 314
s 8810
* 8811 1
= 8812 8786
imp 8813 89
all 8814
imp 8815 89
imp 1703 8816
spec 8817 5 1830
mp 1069 8818 1830
mp 8782 8809 8819
mp 8678 8778 8820
intro 8821
intro 8822
gen 8823
gen 8824
mp 8500 8673 8825
intro 8826
mp 8503 8509 8827
intro 8828
mp 8470 1830 8829
intro 8830
gen 8831
mp 8425 8448 8832
intro 8833
dne 8834
intro 8835
intro 8836
intro 8837
gen 8838
gen 8839
gen 8840
gen 8841
mp 1108 8412 8842
intro 8843
mp 664 1830 1830
intro 8845
intro 8846
mp 672 1830 8847
intro 8848
dne 8849
mp 664 1830 8850
mp 670 1830 1830
intro 8852
intro 8853
mp 672 1830 8854
intro 8855
dne 8856
+ 400 17
= 8858 8453
imp 8859 89
all 8860
imp 8861 89
= 8640 17
imp 8863 89
all 8864
+ 314 112
+ 7840 127
= 8866 8867
imp 8868 89
all 8869
imp 8870 89
* 8 7804
+ 8872 112
= 8858 8873
spec 8869 8 1830
* 18 7835
+ 8876 127
= 3882 8877
* 5 7804
+ 8879 112
= 1 314
refl 400
law 8882
subst 8881 400 8880 1830 8883
* 17 7835
+ 8885 127
+ 8886 1
= 8887 8877
* 7835 5
= 1 8889
refl 8640
law 8891
subst 8890 8640 17 1830 8892
subst 2674 17 8640 8893 2686
+ 8886 8889
= 8895 1
* 127 266
* 1 8897
* 5 8897
+ 267 112
+ 8899 8900
+ 5 8901
+ 3597 8902
+ 8898 8903
+ 1 8904
= 1 8877
= 8877 1
+ 8899 267
+ 5 8908
+ 3597 8909
+ 8898 8910
+ 1 8911
+ 8912 112
* 266 400
* 5 8914
* 17 8914
+ 8916 4464
+ 17 8917
+ 693 8918
+ 8915 8919
+ 5 8920
+ 8921 127
= 8922 1
+ 8911 112
+ 1 8924
+ 8920 127
+ 5 8926
= 8927 8
= 8926 1
+ 8910 112
+ 8898 8930
+ 8919 127
+ 8915 8932
+ 8915 1
= 8933 8934
= 8932 1
+ 8909 112
+ 3597 8937
+ 8918 127
+ 693 8939
+ 693 1
= 8940 8941
= 8939 1
+ 8908 112
+ 5 8944
+ 8917 127
+ 17 8946
= 8947 25
+ 8917 1
+ 4464 1
+ 8916 8950
= 8949 8951
* 400 314
* 112 8953
+ 8954 5
+ 8955 1
+ 8954 8
= 8956 8957
all 8958
spec 23 8899 1830
spec 8959 267 8960
spec 8952 112 8961
refl 8945
law 8963
subst 8948 8944 8901 8962 8964
+ 8918 1
+ 17 8949
= 8966 8967
+ 112 8
= 159 8969
all 8970
spec 23 5 1830
spec 8971 8908 8972
spec 8968 112 8973
subst 8943 8945 8902 8965 8974
refl 8938
law 8976
subst 8942 8937 8902 8975 8977
+ 8919 1
+ 693 8966
= 8979 8980
* 17 314
+ 8982 5
+ 8983 1
+ 8982 8
= 8984 8985
all 8986
spec 23 3597 1830
spec 8987 8909 8988
spec 8981 112 8989
subst 8936 8938 8903 8978 8990
refl 8931
law 8992
subst 8935 8930 8903 8991 8993
+ 8920 1
+ 8915 8979
= 8995 8996
* 17 8953
+ 8998 5
+ 8999 1
+ 8998 8
= 9000 9001
all 9002
spec 23 8898 1830
spec 9003 8910 9004
spec 8997 112 9005
subst 8929 8931 8904 8994 9006
refl 8925
law 9008
subst 8928 8924 8904 9007 9009
+ 8921 1
+ 5 8995
= 9011 9012
spec 23 1 1830
spec 22 8911 9014
spec 9013 112 9015
subst 8923 8925 8905 9010 9016
+ 1 127
= 8877 9018
= 8876 1
+ 8897 266
+ 51 9021
* 13 9022
+ 5 17
+ 8914 400
+ 51 9025
* 9024 9026
= 9027 1
+ 8898 3597
+ 1 9029
+ 9030 8909
+ 8915 693
+ 5 9032
+ 9033 8918
= 9034 1
+ 9029 8909
+ 1 9036
+ 9032 8918
+ 5 9038
= 9039 8
+ 9032 1
+ 8915 8941
= 9041 9042
spec 9003 3597 9004
spec 9043 8909 9044
refl 9037
law 9046
subst 9040 9036 8911 9045 9047
+ 9033 1
+ 5 9041
= 9049 9050
spec 22 9029 9014
spec 9051 8909 9052
subst 9035 9037 8912 9048 9053
* 1 9022
* 5 9022
+ 9055 9056
* 5 9026
* 17 9026
+ 9058 9059
= 9060 1
+ 9030 9056
+ 9033 9059
= 9063 9049
= 9059 1
* 5 51
* 5 9021
+ 9066 9067
* 17 51
* 17 9025
+ 9069 9070
= 9071 1
+ 5 9067
+ 17 9070
= 9074 25
+ 8914 1
* 17 9076
+ 8916 70
= 9077 9078
* 112 8
+ 148 884
= 9080 9081
all 9082
spec 74 5 1830
spec 9083 8897 9084
spec 9079 266 9085
refl 9073
law 9087
subst 9075 9067 8908 9086 9088
+ 1 9070
= 9071 9090
refl 9068
law 9092
subst 9091 9066 5 3538 9093
subst 9072 9073 8909 9089 9094
* 17 223
+ 9069 70
= 9096 9097
spec 9083 51 9084
spec 9098 9021 9099
subst 9065 9068 8909 9095 9100
refl 9062
law 9102
subst 9064 9056 8909 9101 9103
+ 1 9059
= 9060 9105
= 9058 1
* 1 9021
+ 52 9108
* 5 9025
+ 9066 9110
= 9111 1
+ 1 9108
+ 5 9110
= 9114 8
* 5 9076
+ 8915 59
= 9116 9117
spec 74 1 1830
spec 73 8897 9119
spec 9118 266 9120
refl 9113
law 9122
subst 9115 9108 9029 9121 9123
+ 1 9110
= 9111 9125
spec 53 1 1830
refl 9109
law 9128
subst 9126 52 1 9127 9129
subst 9112 9113 9030 9124 9130
* 5 223
+ 9066 59
= 9132 9133
spec 73 51 9119
spec 9134 9021 9135
subst 9107 9109 9030 9131 9136
refl 9057
law 9138
subst 9106 9055 9030 9137 9139
subst 9061 9062 9031 9104 9140
* 9024 1
+ 59 70
= 9142 9143
spec 80 1 1830
spec 79 5 9145
spec 9144 9022 9146
subst 9028 9057 9031 9141 9147
subst 9028 9031 8912 9054 9148
* 13 7804
* 9024 7835
= 9151 9142
= 7835 1
+ 9021 51
+ 9025 51
= 9155 1
+ 51 266
+ 8897 9157
+ 8914 223
+ 51 9076
= 9159 9160
+ 8953 8
+ 8953 1
+ 5 9163
= 9162 9164
all 9165
spec 34 8897 1830
spec 9166 51 9167
spec 9161 266 9168
+ 8897 3925
+ 400 51
+ 8914 9171
= 9172 9076
+ 1 400
= 1704 9174
spec 15 266 1830
spec 9175 51 9176
refl 9170
law 9178
subst 9173 3925 9157 9177 9179
+ 9025 1
+ 8914 1704
= 9181 9182
+ 8953 5
+ 9184 1
= 9185 9162
all 9186
spec 23 8897 1830
spec 9187 266 9188
spec 9183 51 9189
subst 9156 9170 9158 9180 9190
subst 9156 9158 9022 9169 9191
s 9021
= 1 9155
+ 9021 0
s 9195
+ 9025 0
s 9197
= 9198 193
add0 9021
law 9200
refl 9196
law 9202
subst 9199 9195 9021 9201 9203
addS 9021 0
law 9205
subst 9156 9196 9193 9204 9206
refl 9154
law 9208
subst 9194 9154 9193 9207 9209
= 7835 193
= 7834 1
* 3911 266
* 9157 400
= 9214 1
+ 266 8897
spec 9175 8897 9176
+ 8547 8897
* 51 400
+ 9219 8914
+ 1 8914
= 9220 9221
spec 56 266 1830
refl 9218
law 9224
subst 9222 8547 266 9223 9225
* 9157 1
+ 55 2958
= 9227 9228
+ 51 5
* 9230 1
+ 55 59
= 9231 9232
all 9233
spec 80 51 1830
spec 9234 127 9235
spec 9229 266 9236
subst 9215 9218 9216 9226 9237
subst 9215 9216 9021 9217 9238
= 7834 3650
= 533 1
= 1 3925
= 3925 1
+ 127 0
s 9244
= 3449 193
add0 127
law 9247
refl 9245
law 9249
subst 9246 9244 127 9248 9250
addS 127 0
law 9252
subst 9243 9245 425 9251 9253
refl 3923
law 9255
subst 9242 3923 425 9254 9256
subst 9241 3923 3911 3928 9257
refl 7803
law 9259
subst 9240 425 3911 9258 9260
subst 9212 9213 9021 9239 9261
refl 7804
law 9263
subst 9211 7803 9021 9262 9264
subst 9153 9193 9154 9210 9265
subst 9153 9154 9022 9192 9266
refl 9150
law 9268
subst 9152 7804 9022 9267 9269
= 8876 7840
spec 8394 1 8395
refl 8872
law 9273
subst 9271 8 13 9272 9274
subst 9020 9150 9023 9270 9275
subst 9020 9023 8912 9149 9276
refl 8873
law 9278
subst 9019 8872 8912 9277 9279
subst 8907 8913 8905 9017 9280
subst 8906 8873 8905 9281 9279
+ 8902 9030
+ 4464 127
+ 8916 9284
+ 17 9285
+ 9286 9033
= 9287 1
+ 3597 8901
+ 8898 9289
+ 1 9290
+ 5 9291
+ 693 9285
+ 8915 9293
+ 5 9294
+ 17 9295
= 9296 1
+ 5 9290
+ 1 9298
+ 17 9294
+ 5 9300
= 9301 8
= 9300 1
+ 5 9289
+ 8898 9304
+ 17 9293
+ 8915 9306
= 9307 8934
+ 17 8941
+ 693 25
= 9309 9310
+ 5 113
= 8969 9312
all 9313
spec 34 5 1830
spec 9314 3597 9315
spec 9311 8901 9316
refl 9305
law 9318
subst 9308 9304 8903 9317 9319
+ 17 8934
+ 8915 25
= 9321 9322
spec 9314 8898 9315
spec 9323 9289 9324
subst 9303 9305 8904 9320 9325
refl 9299
law 9327
subst 9302 9298 8904 9326 9328
spec 9314 1 9315
spec 32 9290 9330
subst 9297 9299 8905 9329 9331
+ 8901 9030
+ 5 9333
+ 9285 9033
+ 17 9335
= 9336 25
= 9335 1
+ 3597 8900
+ 8898 9339
+ 1 9340
+ 8899 9341
+ 693 9284
+ 8915 9343
+ 5 9344
+ 8916 9345
= 9346 1
+ 8899 9340
+ 1 9348
+ 8916 9344
+ 5 9350
= 9351 8
= 9350 1
+ 8899 9339
+ 8898 9354
+ 8916 9343
+ 8915 9356
= 9357 8934
+ 8916 8941
+ 8916 1
+ 693 9360
= 9359 9361
+ 8954 1
+ 5 9363
= 8957 9364
all 9365
spec 34 8899 1830
spec 9366 3597 9367
spec 9362 8900 9368
refl 9355
law 9370
subst 9358 9354 9289 9369 9371
+ 8916 8934
+ 8915 9360
= 9373 9374
spec 9366 8898 9367
spec 9375 9339 9376
subst 9353 9355 9290 9372 9377
refl 9349
law 9379
subst 9352 9348 9290 9378 9380
+ 8916 8
+ 5 9360
= 9382 9383
spec 9366 1 9367
spec 9384 9340 9385
subst 9347 9349 9291 9381 9386
+ 8900 9030
+ 8899 9388
+ 9284 9033
+ 8916 9390
= 9391 9360
= 9390 1
+ 3597 112
+ 8898 9394
+ 1 9395
+ 267 9396
+ 693 127
+ 8915 9398
+ 5 9399
+ 4464 9400
= 9401 1
+ 267 9395
+ 1 9403
+ 4464 9399
+ 5 9405
= 9406 8
= 9405 1
+ 267 9394
+ 8898 9409
+ 4464 9398
+ 8915 9411
= 9412 8934
+ 4464 8941
+ 693 8950
= 9414 9415
+ 4626 8
+ 4626 1
+ 5 9418
= 9417 9419
all 9420
spec 34 267 1830
spec 9421 3597 9422
spec 9416 112 9423
refl 9410
law 9425
subst 9413 9409 9339 9424 9426
+ 4464 8934
+ 8915 8950
= 9428 9429
spec 9421 8898 9422
spec 9430 9394 9431
subst 9408 9410 9340 9427 9432
refl 9404
law 9434
subst 9407 9403 9340 9433 9435
+ 4464 8
+ 5 8950
= 9437 9438
spec 9421 1 9422
spec 9439 9395 9440
subst 9402 9404 9341 9436 9441
+ 112 9030
+ 267 9443
+ 127 9033
+ 4464 9445
= 9446 8950
= 9445 1
+ 112 9029
+ 1 9449
+ 127 9032
+ 5 9451
= 9452 8
= 9451 1
+ 112 3597
+ 8898 9455
+ 127 693
+ 8915 9457
= 9458 8934
= 128 9018
spec 15 112 1830
spec 9460 3597 9461
refl 9456
law 9463
subst 9459 9455 9394 9462 9464
+ 127 8934
+ 8915 128
= 9466 9467
+ 266 8
+ 5 1380
= 9469 9470
all 9471
spec 34 112 1830
spec 9472 8898 9473
spec 9468 3597 9474
subst 9454 9456 9395 9465 9475
refl 9450
law 9477
subst 9453 9449 9395 9476 9478
spec 9472 1 9473
spec 3918 9029 9480
subst 9448 9450 9396 9479 9481
refl 9444
law 9483
subst 9447 9443 9396 9482 9484
+ 9284 1
+ 4464 128
= 9486 9487
+ 4626 5
+ 9489 1
= 9490 9417
all 9491
spec 23 267 1830
spec 9492 112 9493
spec 9488 9030 9494
subst 9393 9444 9397 9485 9495
subst 9393 9397 9341 9442 9496
refl 9389
law 9498
subst 9392 9388 9341 9497 9499
+ 9285 1
+ 8916 9486
= 9501 9502
spec 8959 8900 8960
spec 9503 9030 9504
subst 9338 9389 9342 9500 9505
subst 9338 9342 9291 9387 9506
refl 9334
law 9508
subst 9337 9333 9291 9507 9509
+ 9286 1
+ 17 9501
= 9511 9512
spec 8971 8901 8972
spec 9513 9030 9514
subst 9288 9334 9292 9510 9515
subst 9288 9292 8905 9332 9516
+ 8902 8640
+ 9286 8889
= 9519 9511
= 8889 1
* 9022 1
* 9026 5
= 9523 1
* 9021 1
+ 55 9525
* 9025 5
+ 232 9527
= 9528 1
+ 1 9525
+ 5 9527
= 9531 8
= 9527 1
* 8897 1
+ 9534 2958
* 8914 5
* 400 5
+ 9536 9537
= 9538 1
+ 8898 2958
+ 8915 9537
= 9541 8934
* 400 1
= 9543 3650
spec 66 266 1830
spec 9544 1 9545
refl 9540
law 9547
subst 9542 2958 3597 9546 9548
+ 1 9537
= 9538 9550
= 9536 1
* 127 3597
* 266 693
= 9554 1
* 3787 266
* 267 1
* 5 2958
= 9557 9558
spec 85 127 3783
spec 9559 266 9560
* 2953 266
* 3798 400
= 9563 3650
= 2958 3597
spec 66 127 1830
spec 9565 1 9566
refl 9562
law 9568
subst 9564 2953 3787 9567 9569
= 1 9563
* 9537 1
* 400 59
= 9572 9573
all 9574
spec 86 127 1830
spec 9575 1 9576
spec 3801 266 9577
subst 9571 9562 9553 9578 9569
subst 9555 9562 9556 9570 9579
subst 9555 9556 8898 9561 9580
* 127 2958
* 266 9537
= 9583 2958
refl 9582
law 9585
subst 9584 2958 3597 9546 9586
* 8914 1
* 266 9543
= 9588 9589
spec 9575 266 9576
spec 9590 1 9591
subst 9552 9582 9553 9587 9592
subst 9552 9553 8898 9581 9593
refl 9535
law 9595
subst 9551 9534 8898 9594 9596
subst 9539 9540 9029 9549 9597
* 9025 1
+ 9588 9543
= 9599 9600
* 9184 1
* 8953 1
+ 9603 59
= 9602 9604
all 9605
spec 80 8897 1830
spec 9606 266 9607
spec 9601 1 9608
subst 9533 9535 9029 9598 9609
refl 9530
law 9611
subst 9532 9525 9029 9610 9612
+ 1 9527
= 9528 9614
spec 56 1 1830
refl 9526
law 9617
subst 9615 55 1 9616 9618
subst 9529 9530 9030 9613 9619
* 9026 1
+ 55 9599
= 9621 9622
spec 9234 9021 9235
spec 9623 1 9624
subst 9524 9526 9030 9620 9625
= 8889 64
subst 9627 7804 9022 9267 8892
subst 9521 9522 9030 9626 9628
refl 9518
law 9630
subst 9520 8640 9030 9629 9631
+ 1 8889
= 8895 9633
= 8886 1
= 8886 9018
= 8885 1
= 8885 70
refl 8879
law 9639
subst 9638 7804 9022 9267 9640
subst 9637 9056 8909 9101 9641
refl 8880
law 9643
subst 9636 8879 8909 9642 9644
subst 9635 8937 8902 8975 9645
+ 8880 8640
refl 9647
law 9648
subst 9634 8880 8902 9646 9649
subst 8896 9518 9283 9632 9650
subst 8896 9283 8905 9517 9651
subst 8896 8905 8873 9282 9652
subst 8888 8640 17 8894 9653
subst 8878 8880 400 8884 9654
mp 8874 8875 9655
intro 9656
mp 8871 1830 9657
intro 9658
gen 9659
mp 8865 1830 9660
intro 9661
dne 9662
mp 8862 1830 9663
intro 9664
gen 9665
mp 669 8857 9666
intro 9667
dne 9668
mp 1041 8851 9669
intro 9670
intro 9671
intro 9672
gen 9673
gen 9674
gen 9675
gen 9676
gen 9677
mp 1051 8844 9678
intro 9679
+ 3445 17
* 427 9681
+ 112 9682
= 9683 1
* 1 360
* 17 112
* 1 9686
* 112 112
* 17 9688
* 1 9689
+ 17 9686
+ 5 9691
+ 9690 9692
+ 9687 9693
+ 9685 9694
+ 64 9695
* 5 9681
+ 9697 112
* 9698 425
+ 9699 17
= 1 9700
= 9700 1
+ 9690 9691
+ 9687 9703
+ 9685 9704
+ 64 9705
+ 9706 5
* 5 6136
* 112 127
* 5 9709
* 127 127
* 112 9711
* 5 9712
+ 112 9709
+ 9713 9714
+ 9710 9715
+ 9708 9716
+ 1307 9717
+ 9718 17
= 9719 1
+ 9705 5
+ 64 9721
+ 9717 17
+ 1307 9723
+ 1307 1
= 9724 9725
= 9723 1
+ 9704 5
+ 9685 9728
+ 9716 17
+ 9708 9730
+ 9708 1
= 9731 9732
= 9730 1
+ 9703 5
+ 9687 9735
+ 9715 17
+ 9710 9737
+ 9710 1
= 9738 9739
= 9737 1
+ 9691 5
+ 9690 9742
+ 9714 17
+ 9713 9744
+ 9713 1
= 9745 9746
= 9744 1
+ 5 9686
+ 17 9749
+ 112 25
+ 17 113
= 9751 9752
spec 3919 5 3920
spec 9753 9686 9754
+ 9686 5
+ 17 9756
+ 9709 17
+ 112 9758
= 9759 113
+ 9709 1
+ 1 9709
= 9761 9762
spec 15 9686 1830
spec 9763 5 9764
refl 9757
law 9766
subst 9760 9756 9749 9765 9767
+ 9714 1
+ 112 9761
= 9769 9770
spec 3938 9686 3939
spec 9771 5 9772
subst 9748 9757 9750 9768 9773
subst 9748 9750 9692 9755 9774
refl 9743
law 9776
subst 9747 9742 9692 9775 9777
+ 9715 1
+ 9713 9769
= 9779 9780
* 266 266
* 127 9782
* 17 9783
+ 9784 5
+ 9785 1
+ 9784 8
= 9786 9787
all 9788
spec 23 9690 1830
spec 9789 9691 9790
spec 9781 5 9791
subst 9741 9743 9693 9778 9792
refl 9736
law 9794
subst 9740 9735 9693 9793 9795
+ 9716 1
+ 9710 9779
= 9797 9798
* 17 8897
+ 9800 5
+ 9801 1
+ 9800 8
= 9802 9803
all 9804
spec 23 9687 1830
spec 9805 9703 9806
spec 9799 5 9807
subst 9734 9736 9694 9796 9808
refl 9729
law 9810
subst 9733 9728 9694 9809 9811
+ 9717 1
+ 9708 9797
= 9813 9814
* 17 1219
+ 9816 5
+ 9817 1
+ 9816 8
= 9818 9819
all 9820
spec 23 9685 1830
spec 9821 9704 9822
spec 9815 5 9823
subst 9727 9729 9695 9812 9824
refl 9722
law 9826
subst 9726 9721 9695 9825 9827
+ 9718 1
+ 1307 9813
= 9829 9830
+ 9756 1
+ 9686 8
= 9832 9833
all 9834
spec 23 64 1830
spec 9835 9705 9836
spec 9831 5 9837
subst 9720 9722 9696 9828 9838
= 9700 42
= 9699 1
+ 9687 17
+ 64 9842
* 9843 3855
+ 9710 112
+ 1307 9845
* 9846 3911
= 9847 1
+ 64 9685
+ 9849 9704
+ 1307 9708
+ 9851 1
+ 1307 9732
= 9852 9853
spec 9835 9685 9836
spec 9854 9704 9855
* 64 3855
* 9842 3855
+ 9857 9858
* 1307 3911
* 9845 3911
+ 9860 9861
= 9862 1
+ 9849 9858
+ 9851 9861
= 9865 9852
= 9861 1
+ 9687 9690
+ 9868 9691
+ 9710 9713
+ 9870 1
+ 9710 9746
= 9871 9872
spec 9805 9690 9806
spec 9873 9691 9874
* 9687 3855
* 17 3855
+ 9876 9877
* 9710 3911
* 112 3911
+ 9879 9880
= 9881 1
+ 9868 9877
+ 9870 9880
= 9884 9871
= 9880 1
+ 9069 9686
* 112 51
+ 9888 9709
= 9889 9762
spec 53 17 1830
refl 9887
law 9892
subst 9890 9069 17 9891 9893
* 112 223
+ 9888 884
= 9895 9896
* 127 8
+ 3055 2953
= 9898 9899
all 9900
spec 74 17 1830
spec 9901 51 9902
spec 9897 112 9903
subst 9886 9887 9691 9894 9904
refl 9883
law 9906
subst 9885 9877 9691 9905 9907
+ 1 9880
= 9881 9909
= 9879 1
* 9687 51
* 9687 112
+ 9912 9913
* 9710 51
* 9710 127
+ 9915 9916
= 9917 1
+ 9687 9913
+ 9710 9916
= 9920 9739
= 9916 1
* 9686 112
* 1 9923
* 9709 127
* 5 9925
= 9926 59
* 9709 1
* 112 2953
= 9928 9929
all 3797
spec 86 17 1830
spec 9931 112 9932
spec 9930 112 9933
refl 9924
law 9935
subst 9927 9923 9689 9934 9936
* 9710 1
* 5 9928
= 9938 9939
spec 85 9686 3783
spec 9940 112 9941
subst 9922 9924 9690 9937 9942
refl 9919
law 9944
subst 9921 9913 9690 9943 9945
+ 1 9916
= 9917 9947
spec 53 9687 1830
refl 9914
law 9950
subst 9948 9912 9687 9949 9951
subst 9918 9919 9868 9946 9952
* 9710 223
+ 9915 9938
= 9954 9955
* 9800 8
* 9800 5
* 9800 1
+ 9958 9959
= 9957 9960
all 9961
spec 74 9687 1830
spec 9962 51 9963
spec 9956 112 9964
subst 9911 9914 9868 9953 9965
refl 9878
law 9967
subst 9910 9876 9868 9966 9968
subst 9882 9883 9869 9908 9969
* 9845 1
+ 9938 884
= 9971 9972
* 9801 1
+ 9959 59
= 9974 9975
all 9976
spec 80 9687 1830
spec 9977 17 9978
spec 9973 3855 9979
subst 9867 9878 9869 9970 9980
subst 9867 9869 9704 9875 9981
refl 9864
law 9983
subst 9866 9858 9704 9982 9984
+ 1 9861
= 9862 9986
= 9860 1
* 64 51
* 64 112
+ 9989 9990
* 1307 51
* 1307 127
+ 9992 9993
= 9994 1
+ 64 9990
+ 1307 9993
= 9997 9725
* 1307 1
* 5 70
= 9999 10000
spec 85 5 3783
spec 10001 112 10002
refl 9996
law 10004
subst 9998 9990 9685 10003 10005
+ 1 9993
= 9994 10007
spec 53 64 1830
refl 9991
law 10010
subst 10008 9989 64 10009 10011
subst 9995 9996 9849 10006 10012
* 1307 223
+ 9992 9999
= 10014 10015
* 9686 8
* 9686 5
* 9686 1
+ 10018 10019
= 10017 10020
all 10021
spec 74 64 1830
spec 10022 51 10023
spec 10016 112 10024
subst 9988 9991 9849 10013 10025
refl 9859
law 10027
subst 9987 9857 9849 10026 10028
subst 9863 9864 9850 9985 10029
* 9846 1
+ 9999 9971
= 10031 10032
* 9756 1
+ 10019 59
= 10034 10035
all 10036
spec 80 64 1830
spec 10037 9842 10038
spec 10033 3855 10039
subst 9848 9859 9850 10030 10040
subst 9848 9850 9706 9856 10041
* 9843 334
* 9846 425
= 10044 10031
= 425 1
spec 9460 51 9461
= 1 3923
= 3923 1
= 9245 193
add0 112
law 10051
refl 3890
law 10053
subst 10050 3571 112 10052 10054
addS 112 0
law 10056
subst 10049 3890 334 10055 10057
refl 3886
law 10059
subst 10048 3886 334 10058 10060
subst 10046 3886 3855 10047 10061
refl 10043
law 10063
subst 10045 334 3855 10062 10064
* 1 425
= 9699 10066
= 9698 1
+ 64 9687
+ 10069 17
+ 1307 9710
+ 10071 1
+ 1307 9739
= 10072 10073
spec 9835 9687 9836
spec 10074 17 10075
= 9698 3882
= 9697 1
* 1 9749
* 5 25
+ 1307 59
= 10080 10081
spec 73 5 9119
spec 10082 9686 10083
= 9697 59
= 9681 1
= 9681 42
spec 3788 17 3789
refl 1020
law 10089
subst 10087 934 9686 10088 10090
subst 10086 9756 9749 9765 10091
refl 1023
law 10093
subst 10085 1020 9749 10092 10094
subst 10078 10079 10069 10084 10095
refl 1024
law 10097
subst 10077 1023 10069 10096 10098
subst 10068 10070 9843 10076 10099
refl 1025
law 10101
subst 10067 1024 9843 10100 10102
subst 9841 10043 9844 10065 10103
subst 9841 9844 9706 10042 10104
refl 1026
law 10106
subst 9840 1025 9706 10105 10107
subst 9702 9707 9696 9839 10108
subst 9701 1026 9696 10109 10107
+ 9690 9749
+ 9687 10111
+ 9685 10112
+ 64 10113
+ 17 10114
+ 17 9709
+ 9713 10116
+ 9710 10117
+ 9708 10118
+ 1307 10119
+ 112 10120
= 10121 1
+ 17 10113
+ 64 10123
+ 112 10119
+ 1307 10125
= 10126 9725
= 10125 1
+ 17 10112
+ 9685 10129
+ 112 10118
+ 9708 10131
= 10132 9732
= 10131 1
+ 17 10111
+ 9687 10135
+ 112 10117
+ 9710 10137
= 10138 9739
= 10137 1
+ 9690 9750
+ 112 10116
+ 9713 10142
= 10143 9746
refl 10141
law 10145
subst 10144 9750 9692 9755 10146
+ 112 9746
+ 9713 113
= 10148 10149
spec 3919 9690 3920
spec 10150 9749 10151
subst 10140 10141 9693 10147 10152
refl 10136
law 10154
subst 10139 10135 9693 10153 10155
+ 112 9739
+ 9710 113
= 10157 10158
spec 3919 9687 3920
spec 10159 10111 10160
subst 10134 10136 9694 10156 10161
refl 10130
law 10163
subst 10133 10129 9694 10162 10164
+ 112 9732
+ 9708 113
= 10166 10167
spec 3919 9685 3920
spec 10168 10112 10169
subst 10128 10130 9695 10165 10170
refl 10124
law 10172
subst 10127 10123 9695 10171 10173
+ 112 9725
+ 1307 113
= 10175 10176
spec 3919 64 3920
spec 10177 10113 10178
subst 10122 10124 9696 10174 10179
= 9683 113
= 9682 1
+ 1 800
+ 51 10183
* 10184 9749
+ 5 457
+ 51 10186
* 10187 10116
= 10188 1
+ 9685 9868
+ 64 10190
+ 9749 10191
+ 9708 9870
+ 1307 10193
+ 10116 10194
= 10195 1
+ 9690 9686
+ 9687 10197
+ 9685 10198
+ 64 10199
+ 5 10200
+ 9713 9709
+ 9710 10202
+ 9708 10203
+ 1307 10204
+ 17 10205
= 10206 1
+ 5 10199
+ 64 10208
+ 17 10204
+ 1307 10210
= 10211 9725
= 10210 1
+ 5 10198
+ 9685 10214
+ 17 10203
+ 9708 10216
= 10217 9732
= 10216 1
+ 5 10197
+ 9687 10220
+ 17 10202
+ 9710 10222
= 10223 9739
+ 17 9746
+ 9713 25
= 10225 10226
spec 9314 9690 9315
spec 10227 9686 10228
refl 10221
law 10230
subst 10224 10220 10111 10229 10231
+ 17 9739
+ 9710 25
= 10233 10234
spec 9314 9687 9315
spec 10235 10197 10236
subst 10219 10221 10112 10232 10237
refl 10215
law 10239
subst 10218 10214 10112 10238 10240
+ 17 9732
+ 9708 25
= 10242 10243
spec 9314 9685 9315
spec 10244 10198 10245
subst 10213 10215 10113 10241 10246
refl 10209
law 10248
subst 10212 10208 10113 10247 10249
+ 17 9725
+ 1307 25
= 10251 10252
spec 9314 64 9315
spec 10253 10199 10254
subst 10207 10209 10114 10250 10255
+ 9686 10191
+ 5 10257
+ 9709 10194
+ 17 10259
= 10260 25
= 10259 1
+ 9686 10190
+ 64 10263
+ 9709 10193
+ 1307 10265
= 10266 9725
= 10265 1
+ 9686 9868
+ 9685 10269
+ 9709 9870
+ 9708 10271
= 10272 9732
= 10271 1
+ 9686 9690
+ 9687 10275
+ 9709 9713
+ 9710 10277
= 10278 9739
spec 9763 9690 9764
refl 10276
law 10281
subst 10279 10275 10197 10280 10282
+ 9709 9739
+ 9710 9761
= 10284 10285
+ 8897 8
+ 8897 1
+ 5 10288
= 10287 10289
all 10290
spec 34 9686 1830
spec 10291 9687 10292
spec 10286 9690 10293
subst 10274 10276 10198 10283 10294
refl 10270
law 10296
subst 10273 10269 10198 10295 10297
+ 9709 9732
+ 9708 9761
= 10299 10300
spec 10291 9685 10292
spec 10301 9868 10302
subst 10268 10270 10199 10298 10303
refl 10264
law 10305
subst 10267 10263 10199 10304 10306
+ 9709 9725
+ 1307 9761
= 10308 10309
spec 10291 64 10292
spec 10310 10190 10311
subst 10262 10264 10200 10307 10312
refl 10258
law 10314
subst 10261 10257 10200 10313 10315
+ 10116 1
+ 17 9761
= 10317 10318
spec 8971 9686 8972
spec 10319 10191 10320
subst 10196 10258 10201 10316 10321
subst 10196 10201 10114 10256 10322
* 51 9749
* 10183 9749
+ 10324 10325
* 51 10116
* 10186 10116
+ 10327 10328
= 10329 1
+ 9749 10325
+ 10116 10328
= 10332 10317
= 10328 1
+ 9685 9690
+ 10069 10335
+ 9708 9713
+ 10071 10337
= 10338 1
+ 9687 10335
+ 64 10340
+ 9710 10337
+ 1307 10342
= 10343 9725
+ 9710 9732
+ 9708 9739
= 10345 10346
+ 9800 1
+ 5 10348
= 9803 10349
all 10350
spec 34 9687 1830
spec 10351 9685 10352
spec 10347 9690 10353
refl 10341
law 10355
subst 10344 10340 10190 10354 10356
spec 10074 10335 10075
subst 10339 10341 10191 10357 10358
* 800 9749
+ 10079 10360
* 5 10116
* 457 10116
+ 10362 10363
= 10364 1
+ 10069 10360
+ 10071 10363
= 10367 10072
= 10363 1
* 800 5
* 800 9686
+ 10370 10371
* 457 17
* 457 9709
+ 10373 10374
= 10375 1
+ 9685 10371
+ 9708 10374
= 10378 9732
= 10374 1
* 112 9686
* 1 10381
* 127 9709
* 5 10383
= 10384 59
= 10383 1
* 934 112
* 3445 127
= 10388 3787
refl 10387
law 10390
subst 10389 934 9686 10088 10391
= 1 10388
* 3445 1
* 127 884
= 10394 10395
spec 3802 17 3803
spec 10396 112 10397
subst 10393 10387 10381 10398 10391
subst 10386 10387 9923 10392 10399
subst 10386 9923 9689 9934 10400
refl 10382
law 10402
subst 10385 10381 9689 10401 10403
spec 3782 9686 3784
subst 10380 10382 9690 10404 10405
refl 10377
law 10407
subst 10379 10371 9690 10406 10408
+ 1 10374
= 10375 10410
= 10373 1
* 1 148
* 5 146
= 10414 59
spec 3788 5 3789
refl 10413
law 10417
subst 10415 148 360 10416 10418
spec 3782 5 3784
subst 10412 10413 9685 10419 10420
refl 10372
law 10422
subst 10411 10370 9685 10421 10423
subst 10376 10377 10335 10409 10424
* 457 25
+ 10373 3780
= 10426 10427
* 5710 8
* 5710 5
* 5710 1
+ 10430 10431
= 10429 10432
all 10433
spec 74 800 1830
spec 10434 5 10435
spec 10428 9686 10436
subst 10369 10372 10335 10425 10437
refl 10366
law 10439
subst 10368 10360 10335 10438 10440
+ 1 10363
= 10364 10442
refl 10361
law 10444
subst 10443 10079 10069 10084 10445
subst 10365 10366 10336 10441 10446
* 10186 1
+ 59 3780
= 10448 10449
spec 79 800 9145
spec 10450 9749 10451
subst 10334 10361 10336 10447 10452
subst 10334 10336 10191 10359 10453
refl 10331
law 10455
subst 10333 10325 10191 10454 10456
+ 1 10328
= 10329 10458
= 10327 1
* 51 9686
+ 232 10461
* 51 9709
+ 6310 10463
= 10464 1
+ 5 10461
+ 17 10463
= 10467 25
spec 56 9686 1830
refl 10466
law 10470
subst 10468 10461 9686 10469 10471
+ 1 10463
= 10464 10473
spec 56 5 1830
refl 10462
law 10476
subst 10474 232 5 10475 10477
subst 10465 10466 9749 10472 10478
* 51 25
+ 6310 55
= 10480 10481
* 51 8
+ 232 55
= 10483 10484
all 10485
spec 74 51 1830
spec 10486 5 10487
spec 10482 9686 10488
subst 10460 10462 9749 10479 10489
refl 10326
law 10491
subst 10459 10324 9749 10490 10492
subst 10330 10331 10192 10457 10493
* 10187 1
+ 55 10448
= 10495 10496
spec 9234 10183 9235
spec 10497 9749 10498
subst 10189 10326 10192 10494 10499
subst 10189 10192 10114 10323 10500
* 10184 1020
* 10187 9681
= 10503 10495
refl 10502
law 10505
subst 10504 1020 9749 10092 10506
* 1 9681
= 9682 10508
= 427 1
+ 10183 51
+ 10186 51
= 10512 1
+ 51 800
+ 1 10514
+ 5 223
+ 51 8
= 10516 10517
spec 34 1 1830
spec 33 51 10519
spec 10518 800 10520
+ 800 51
+ 1 10522
+ 457 51
+ 5 10524
= 10525 8
+ 1 457
= 5705 10527
spec 15 800 1830
spec 10528 51 10529
refl 10523
law 10531
subst 10526 10522 10514 10530 10532
+ 10186 1
+ 5 5705
= 10534 10535
spec 22 800 9014
spec 10536 51 10537
subst 10513 10523 10515 10533 10538
subst 10513 10515 10184 10521 10539
s 10183
= 1 10512
+ 10183 0
s 10543
+ 10186 0
s 10545
= 10546 193
add0 10183
law 10548
refl 10544
law 10550
subst 10547 10543 10183 10549 10551
addS 10183 0
law 10553
subst 10513 10544 10541 10552 10554
refl 10511
law 10556
subst 10542 10511 10541 10555 10557
= 427 193
= 426 1
* 3855 1
* 3911 5
= 10562 1
+ 55 884
+ 232 3055
= 10565 1
+ 1 884
+ 5 3055
= 10568 8
refl 10567
law 10570
subst 10569 884 800 3790 10571
+ 1 3055
= 10565 10573
refl 10564
law 10575
subst 10574 55 1 9616 10576
subst 10566 10567 10183 10572 10577
* 3911 1
+ 55 2953
= 10579 10580
spec 9234 112 9235
spec 10581 1 10582
subst 10563 10564 10183 10578 10583
= 426 64
refl 618
law 10586
subst 10585 334 3855 10062 10587
subst 10560 10561 10183 10584 10588
refl 1019
law 10590
subst 10559 618 10183 10589 10591
subst 10510 10541 10511 10558 10592
subst 10510 10511 10184 10540 10593
refl 1021
law 10595
subst 10509 1019 10184 10594 10596
subst 10182 10502 10185 10507 10597
subst 10182 10185 10114 10501 10598
refl 1022
law 10600
subst 10181 1021 10114 10599 10601
subst 9684 10115 9696 10180 10602
subst 9684 9696 1026 10110 10603
gen 10604
gen 10605
gen 10606
gen 10607
mp 1031 9680 10608
intro 10609
imp 1000 8421
all 10611
imp 10612 89
all 10613
imp 10614 89
imp 204 10615
all 10616
spec 10616 1 1830
spec 92 1 1830
mp 92 10618 10619
intro 10620
imp 630 8421
all 10622
imp 10623 89
all 10624
imp 10625 89
imp 219 10626
imp 10616 10627
all 10628
= 7 0
imp 10630 89
all 10631
imp 10632 89
imp 10633 1009
all 10634
imp 10635 89
all 10636
imp 10637 89
imp 97 10638
ind 10616
* 6 112
s 10641
* 10642 1
* 252 0
s 10644
= 10643 10645
imp 10646 89
all 10647
imp 10648 89
imp 10633 10649
all 10650
spec 10636 0 1830
spec 181 1 1830
imp 97 186
imp 250 10654
= 335 17
imp 10656 89
all 10657
imp 10658 89
imp 108 1851
imp 10659 10660
all 10661
spec 125 193 1830
spec 10662 0 10663
spec 10655 1 10664
mp 10633 10665 1830
mp 97 10666 4713
mp 180 10653 10667
intro 10668
dne 10669
intro 10670
gen 10671
mp 10651 10652 10672
intro 10673
intro 10674
mp 10639 10640 10675
spec 8357 5 8358
mp 102 10677 8360
mp 219 10678 1830
mp 204 1830 10679
= 7 425
imp 10681 89
all 10682
imp 10683 89
* 7835 17
s 10685
= 8431 10686
imp 10687 89
all 10688
imp 10689 89
imp 10684 10690
all 10691
imp 10692 89
all 10693
imp 10694 89
* 961 5
= 10696 8641
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
all 10701
= 113 112
imp 10703 89
all 10704
imp 10705 89
* 1071 5
= 10707 8653
imp 10708 89
all 10709
imp 10710 89
imp 10711 89
all 10712
imp 10713 89
imp 1465 10714
imp 8583 10715
imp 7833 10716
imp 1639 10717
imp 7411 7883
imp 227 10719
all 10720
* 1148 5
s 8679
= 10722 10723
imp 10724 89
all 10725
imp 10726 89
imp 10727 89
all 10728
imp 10729 89
imp 219 10730
imp 7964 10731
imp 10721 10732
imp 7879 10733
all 10734
= 59 405
imp 10736 89
all 10737
imp 10738 89
imp 564 10739
imp 227 10740
all 10741
* 1180 5
* 7124 1
s 10744
= 10743 10745
imp 10746 89
all 10747
imp 10748 89
imp 10749 89
all 10750
imp 10751 89
imp 219 10752
imp 956 10753
imp 10742 10754
imp 2314 10755
all 10756
all 10757
spec 977 112 1830
spec 10758 17 10759
spec 10735 17 10760
spec 10718 5 10761
mp 945 10762 1830
mp 952 10763 1830
spec 92 17 1830
mp 10706 10764 10765
mp 1201 10766 1830
= 7 533
imp 10768 89
all 10769
imp 10770 89
* 8784 17
s 10772
= 8812 10773
imp 10774 89
all 10775
imp 10776 89
imp 10771 10777
all 10778
imp 10779 89
all 10780
imp 10781 89
= 7 750
imp 10783 89
all 10784
imp 10785 89
* 8107 1
* 8138 17
s 10788
= 10787 10789
imp 10790 89
all 10791
imp 10792 89
imp 10786 10793
all 10794
imp 10795 89
all 10796
imp 10797 89
* 127 10773
+ 10799 17
* 8784 10800
s 10801
= 8812 10802
imp 10803 89
all 10804
imp 10805 89
imp 10771 10806
all 10807
* 17 8641
+ 10809 1
spec 10796 10810 1830
* 1180 1
= 10812 5
imp 10813 89
all 10814
imp 10815 89
s 8889
* 8485 10817
* 112 10817
+ 10819 5
* 7835 10820
s 10821
= 1 10802
* 8784 1
s 10824
* 127 10825
+ 10826 1
* 8784 10827
s 10828
* 8786 10825
= 10829 10830
* 8138 1
s 10832
* 5 10833
+ 10834 1
* 8138 10835
s 10836
* 8138 5
s 10838
* 10839 10833
= 10837 10840
all 10841
spec 988 7835 1830
spec 10842 112 10843
spec 10831 5 10844
refl 10822
law 10846
subst 10823 10822 10818 10845 10847
imp 5033 89
* 8786 10773
= 8812 10850
imp 10851 89
all 10852
imp 10853 89
* 8138 266
s 10855
= 10812 10856
imp 10857 89
all 10858
imp 10859 89
* 10856 5
= 10812 10861
imp 10862 89
all 10863
imp 10864 89
imp 10860 10865
= 8736 17
imp 10867 89
all 10868
imp 10869 89
= 8736 69
imp 10871 89
all 10872
imp 10873 89
imp 10870 10874
all 10875
* 193 400
s 10877
spec 895 10878 1830
spec 10876 8485 10879
spec 10866 10817 10880
= 10787 10856
imp 10882 89
all 10883
imp 10884 89
imp 1703 10885
spec 10886 1 1830
spec 210 1 1830
spec 209 127 10888
spec 898 1 1830
spec 897 127 10890
mp 10771 10891 1830
mp 7267 10889 10892
mp 10849 10893 1830
mp 1379 10887 10894
mp 8816 10881 10895
mp 10854 1830 10896
intro 10897
* 8138 112
s 10899
* 10856 10900
= 10787 10901
imp 10902 89
all 10903
imp 10904 89
subst 2928 1 127 1830 2930
* 750 405
s 10907
* 10908 1
= 10909 5
imp 10910 89
all 10911
imp 10912 89
* 10817 8485
= 1 10850
* 8786 1
* 1 8786
= 10916 10917
spec 66 8485 1830
spec 10918 10817 10919
refl 10818
law 10921
subst 10915 10818 10914 10920 10922
* 7094 1
= 10924 10773
imp 10925 89
all 10926
imp 10927 89
= 10909 10900
imp 10929 89
all 10930
imp 10931 89
* 10900 5
= 10909 10933
imp 10934 89
all 10935
imp 10936 89
imp 10932 10937
* 2331 513
s 10939
* 10940 1
= 10941 17
imp 10942 89
all 10943
imp 10944 89
= 10941 69
imp 10946 89
all 10947
imp 10948 89
imp 10945 10949
all 10950
spec 895 7065 1830
spec 10951 10817 10952
spec 10938 8485 10953
* 7065 17
= 10955 10817
spec 10926 17 1830
mp 10956 10957 1830
intro 10958
mp 10928 10954 10959
subst 10913 10914 10818 10923 10960
subst 10905 127 1 10906 10961
mp 10854 1830 10962
intro 10963
mp 10849 10898 10964
intro 10965
dne 10966
subst 10816 10818 10822 10848 10967
intro 10968
gen 10969
mp 10808 10811 10970
intro 10971
mp 10798 1830 10972
intro 10973
gen 10974
mp 10699 1830 10975
intro 10976
dne 10977
mp 10782 1830 10978
intro 10979
gen 10980
mp 10702 10767 10981
intro 10982
dne 10983
mp 10695 1830 10984
intro 10985
gen 10986
mp 10614 10680 10987
intro 10988
dne 10989
intro 10990
intro 10991
gen 10992
mp 10629 10676 10993
mp 10617 10621 10994
intro 10995
intro 10996
gen 10997
gen 10998
mp 1018 10610 10999
intro 11000
s 148
* 17 11002
+ 11003 5
* 112 11004
s 11005
= 11006 1
* 17 17
* 5 11008
* 1 11009
+ 4596 1307
+ 11010 11011
+ 51 11012
s 934
* 11014 11002
= 1 11015
= 11015 1
+ 51 1307
+ 51 4596
* 11018 11019
+ 51 9686
+ 51 360
* 11021 11022
= 11023 1
+ 11010 1307
+ 11019 11025
* 5 9689
+ 11027 9686
+ 11022 11028
= 11029 1
+ 4596 11025
+ 51 11031
+ 360 11028
+ 51 11033
= 11034 223
+ 11027 1
+ 360 11036
+ 360 1
+ 11027 11038
= 11037 11039
+ 6136 8
+ 6136 1
+ 5 11042
= 11041 11043
all 11044
spec 34 4596 1830
spec 11045 11010 11046
spec 11040 1307 11047
refl 11032
law 11049
subst 11035 11031 11012 11048 11050
+ 11022 1
+ 51 11038
= 11052 11053
+ 9230 1
= 11055 10517
all 11056
spec 23 51 1830
spec 11057 4596 11058
spec 11054 11025 11059
subst 11030 11032 11013 11051 11060
* 51 11019
* 1307 11019
+ 11062 11063
* 51 11022
* 9686 11022
+ 11065 11066
= 11067 1
+ 11019 11063
+ 11022 11066
= 11070 11052
= 11066 1
+ 1307 11010
+ 9686 1
+ 1 9686
= 11074 11075
spec 15 1307 1830
spec 11076 11010 11077
* 1307 4596
+ 9992 11079
* 9686 51
* 9686 360
+ 11081 11082
= 11083 1
+ 1307 11079
+ 9686 11082
= 11086 11074
= 11082 1
* 1 11008
* 5 11089
* 5 9688
* 17 11091
= 11092 1
* 64 11008
spec 10001 11008 10002
* 59 11008
* 69 9688
* 1 9688
= 11097 11098
= 70 4596
spec 66 5 1830
spec 11100 1 11101
refl 11096
law 11103
subst 11099 59 64 11102 11104
= 1 11097
* 148 1
* 112 59
= 11107 11108
all 11109
spec 86 5 1830
spec 11110 1 11111
spec 84 11008 11112
subst 11106 11096 11090 11113 11104
subst 11093 11096 11094 11105 11114
subst 11093 11094 11010 11095 11115
* 17 4596
* 5 11117
* 112 360
* 17 11119
= 11120 70
= 11119 1
* 4596 17
* 360 1
* 5 884
= 11124 11125
spec 85 17 3783
spec 11126 17 11127
* 70 17
* 148 112
= 11130 800
= 884 800
spec 66 17 1830
spec 11132 1 11133
refl 11129
law 11135
subst 11131 70 4596 11134 11136
= 1 11130
spec 9931 1 9932
spec 11109 17 11139
subst 11138 11129 11117 11140 11136
subst 11122 11129 11123 11137 11141
subst 11122 11123 11089 11128 11142
refl 11118
law 11144
subst 11121 11117 11089 11143 11145
* 17 884
= 10019 11147
spec 11110 17 11111
spec 11148 4596 11149
subst 11088 11118 11090 11146 11150
subst 11088 11090 11010 11116 11151
refl 11085
law 11153
subst 11087 11079 11010 11152 11154
+ 1 11082
= 11083 11156
spec 53 1307 1830
refl 11080
law 11159
subst 11157 9992 1307 11158 11160
subst 11084 11085 11073 11155 11161
* 9686 223
+ 11081 10019
= 11163 11164
* 9709 8
* 9709 5
+ 11167 9928
= 11166 11168
all 11169
spec 74 1307 1830
spec 11170 51 11171
spec 11165 4596 11172
subst 11072 11080 11073 11162 11173
subst 11072 11073 11025 11078 11174
refl 11069
law 11176
subst 11071 11063 11025 11175 11177
+ 1 11066
= 11067 11179
= 11065 1
* 51 51
* 51 4596
+ 11182 11183
* 51 360
+ 11182 11185
= 11186 1
+ 51 11183
+ 51 11185
= 11189 223
spec 56 4596 1830
refl 11188
law 11192
subst 11190 11183 4596 11191 11193
+ 1 11185
= 11186 11195
spec 56 51 1830
refl 11184
law 11198
subst 11196 11182 51 11197 11199
subst 11187 11188 11019 11194 11200
* 51 223
+ 11182 55
= 11202 11203
spec 10486 51 10487
spec 11204 4596 11205
subst 11181 11184 11019 11201 11206
refl 11064
law 11208
subst 11180 11062 11019 11207 11209
subst 11068 11069 11026 11178 11210
* 11021 1
+ 55 10019
= 11212 11213
spec 9234 1307 9235
spec 11214 11019 11215
subst 11024 11064 11026 11211 11216
subst 11024 11026 11013 11061 11217
* 11018 979
* 11021 11002
= 11220 11212
= 11002 1
+ 4596 51
+ 1 360
= 11038 11224
spec 15 4596 1830
spec 11225 51 11226
s 4596
+ 360 51
= 1 11229
= 11229 1
+ 4596 0
s 11232
+ 360 0
s 11234
= 11235 193
add0 4596
law 11237
refl 11233
law 11239
subst 11236 11232 4596 11238 11240
addS 4596 0
law 11242
subst 11231 11233 11228 11241 11243
refl 11223
law 11245
subst 11230 11223 11228 11244 11246
= 11002 193
refl 979
law 11249
subst 11248 70 4596 11134 11250
subst 11222 11228 11223 11247 11251
subst 11222 11223 11019 11227 11252
refl 11219
law 11254
subst 11221 979 11019 11253 11255
* 1 11002
= 11015 11257
= 11014 1
+ 1307 51
spec 11076 51 11077
s 1307
+ 9686 51
= 1 11263
= 11263 1
+ 1307 0
s 11266
+ 9686 0
s 11268
= 11269 193
add0 1307
law 11271
refl 11267
law 11273
subst 11270 11266 1307 11272 11274
addS 1307 0
law 11276
subst 11265 11267 11262 11275 11277
refl 11260
law 11279
subst 11264 11260 11262 11278 11280
= 11014 193
spec 11132 5 11133
refl 984
law 11284
subst 11282 69 1307 11283 11285
subst 11259 11262 11260 11281 11286
subst 11259 11260 11018 11261 11287
refl 985
law 11289
subst 11258 984 11018 11288 11290
subst 11017 11219 11020 11256 11291
subst 11017 11020 11013 11218 11292
subst 11016 985 11013 11293 11290
+ 11012 51
+ 360 9686
+ 11027 11296
+ 11297 51
= 11298 1
+ 51 11011
+ 11010 11300
+ 11027 223
+ 51 11036
= 11302 11303
* 17 9712
+ 11305 8
+ 11305 1
+ 5 11307
= 11306 11308
all 11309
spec 34 11010 1830
spec 11310 51 11311
spec 11304 11011 11312
+ 11011 51
+ 11010 11314
+ 11296 51
+ 11027 11316
= 11317 11036
= 11316 1
+ 4596 11018
+ 360 223
= 11321 11053
spec 11045 51 11046
spec 11322 1307 11323
+ 4596 11260
+ 360 11263
= 11326 11038
refl 11325
law 11328
subst 11327 11260 11018 11261 11329
+ 11296 1
+ 360 11074
= 11331 11332
+ 6136 5
+ 11334 1
= 11335 11041
all 11336
spec 23 4596 1830
spec 11337 1307 11338
spec 11333 51 11339
subst 11319 11325 11320 11330 11340
subst 11319 11320 11300 11324 11341
refl 11315
law 11343
subst 11318 11314 11300 11342 11344
+ 11297 1
+ 11027 11331
= 11346 11347
+ 11305 5
+ 11349 1
= 11350 11306
all 11351
spec 23 11010 1830
spec 11352 11011 11353
spec 11348 51 11354
subst 11299 11315 11301 11345 11355
subst 11299 11301 11013 11313 11356
s 11012
= 1 11298
+ 11012 0
s 11360
+ 11297 0
s 11362
= 11363 193
add0 11012
law 11365
refl 11361
law 11367
subst 11364 11360 11012 11366 11368
addS 11012 0
law 11370
subst 11299 11361 11358 11369 11371
refl 11295
law 11373
subst 11359 11295 11358 11372 11374
= 11006 193
= 11005 1
* 1 1307
+ 11378 5
+ 1 11379
* 17 11380
* 5 9686
+ 11382 17
+ 5 11383
* 112 11384
= 11385 1
* 17 11379
+ 70 11387
* 112 11383
+ 148 11389
= 11390 1
+ 4596 11387
+ 360 11389
= 11393 11038
= 11389 1
* 17 11378
+ 11396 69
* 112 11382
+ 11398 934
= 11399 1
+ 11010 69
+ 11027 934
= 11402 11036
refl 11401
law 11404
subst 11403 69 1307 11283 11405
+ 1 934
= 11399 11407
= 11398 1
* 17 1307
* 1 11410
* 5 10381
= 11412 59
= 10381 1
* 1307 17
spec 11148 17 11149
* 69 17
= 10387 800
refl 11417
law 11419
subst 11418 69 1307 11283 11420
= 1 10387
* 934 1
* 112 70
= 11423 11424
spec 9931 5 9932
spec 11425 17 11426
subst 11422 11417 11410 11427 11420
subst 11414 11417 11415 11421 11428
subst 11414 11415 11009 11416 11429
refl 11411
law 11431
subst 11413 11410 11009 11430 11432
* 4596 1307
spec 11126 1307 11127
* 70 1307
* 148 9686
= 11437 9687
refl 11436
law 11439
subst 11438 70 4596 11134 11440
= 1 11437
spec 11109 1307 11139
subst 11442 11436 11396 11443 11440
subst 11409 11436 11434 11441 11444
subst 11409 11434 11411 11435 11445
subst 11409 11411 11010 11433 11446
refl 11397
law 11448
subst 11408 11396 11010 11447 11449
subst 11400 11401 11025 11406 11450
+ 11382 1
* 112 11452
+ 11398 884
= 11453 11454
spec 9901 11378 9902
spec 11455 5 11456
subst 11395 11397 11025 11451 11457
refl 11392
law 11459
subst 11394 11387 11025 11458 11460
+ 1 11389
= 11390 11462
refl 11388
law 11464
subst 11463 70 4596 11134 11465
subst 11391 11392 11031 11461 11466
spec 9901 1 9902
spec 9082 11379 11468
subst 11386 11388 11031 11467 11469
subst 11386 11031 11012 11048 11470
= 11005 884
= 11004 1
+ 11379 1
+ 11383 5
= 11475 1
+ 11378 13
+ 11382 8
+ 5 11452
= 11478 11479
* 17 9709
+ 11481 8
+ 11481 1
+ 5 11483
= 11482 11484
all 11485
spec 34 11378 1830
spec 11486 1 11487
spec 11480 5 11488
+ 11378 8
+ 11382 18
= 11491 11452
refl 11490
law 11493
subst 11492 8 13 9272 11494
+ 11383 1
+ 11382 25
= 11496 11497
+ 11481 5
+ 11499 1
= 11500 11482
all 11501
spec 23 11378 1830
spec 11502 5 11503
spec 11498 1 11504
subst 11476 11490 11477 11495 11505
subst 11476 11477 11380 11489 11506
= 11004 13
= 11003 1
* 5 11019
* 17 11022
= 11511 1
+ 5 11378
spec 8394 11378 8395
* 5 4596
+ 9066 11515
* 17 360
+ 9069 11517
= 11518 1
+ 5 11515
+ 17 11517
= 11521 25
= 11517 1
* 64 17
spec 10001 17 10002
* 59 17
* 69 112
= 11527 800
refl 11526
law 11529
subst 11528 59 64 11102 11530
= 1 11527
spec 84 17 11112
subst 11532 11526 11515 11533 11530
subst 11523 11526 11524 11531 11534
subst 11523 11524 11378 11525 11535
refl 11520
law 11537
subst 11522 11515 11378 11536 11538
+ 1 11517
= 11518 11540
refl 11516
law 11542
subst 11541 9066 5 3538 11543
subst 11519 11520 11513 11539 11544
spec 9098 4596 9099
subst 11512 11516 11513 11545 11546
subst 11512 11513 11379 11514 11547
= 11003 70
refl 980
law 11550
subst 11549 979 11019 11253 11551
subst 11509 11510 11379 11548 11552
refl 981
law 11554
subst 11508 980 11379 11553 11555
subst 11473 11474 11380 11507 11556
refl 982
law 11558
subst 11472 981 11380 11557 11559
subst 11377 11381 11012 11471 11560
refl 983
law 11562
subst 11376 982 11012 11561 11563
subst 11007 11358 11295 11375 11564
subst 11007 11295 11013 11357 11565
subst 11007 11013 985 11294 11566
gen 11567
gen 11568
gen 11569
mp 989 11001 11570
intro 11571
* 6411 5
* 7065 1
s 11574
= 11573 11575
imp 11576 89
all 11577
imp 11578 89
imp 11579 89
all 11580
imp 11581 89
= 58 266
imp 11583 89
all 11584
spec 7832 193 1830
spec 488 1 1830
mp 488 11586 11587
= 113 127
imp 11589 89
all 11590
imp 11591 89
imp 1117 186
imp 1836 11593
spec 10662 17 10663
spec 11594 112 11595
+ 193 5
= 11597 17
spec 998 5 1830
+ 6 17
= 11600 1
+ 51 13
+ 168 5
= 1 11603
= 11603 1
+ 3853 5
= 11606 1
+ 51 18
= 11608 223
refl 10517
law 11610
subst 11609 8 13 9272 11611
+ 3853 1
+ 51 25
= 11613 11614
spec 11057 5 11058
spec 11615 1 11616
subst 11607 10517 11602 11612 11617
= 11603 13
= 168 1
+ 5 51
spec 8394 51 8395
= 1 3881
= 3881 1
+ 5 0
s 11625
= 3889 193
add0 5
law 11628
refl 11626
law 11630
subst 11627 11625 5 11629 11631
addS 5 0
law 11633
subst 11624 11626 6 11632 11634
refl 11621
law 11636
subst 11623 11621 6 11635 11637
subst 11620 11621 9230 11622 11638
refl 7
law 11640
subst 11619 6 9230 11639 11641
subst 11605 11055 11602 11618 11642
subst 11604 7 11602 11643 11641
+ 223 5
spec 11057 1 11058
spec 11056 5 11646
= 11600 42
= 6 1
+ 1 51
spec 15 1 1830
spec 14 51 11651
= 1 11621
= 11621 1
+ 1 0
s 11655
= 11626 193
add0 1
law 11658
refl 11656
law 11660
subst 11657 11655 1 11659 11661
addS 1 0
law 11663
subst 11654 11656 193 11662 11664
refl 11650
law 11666
subst 11653 11650 193 11665 11667
subst 11649 11650 223 11652 11668
refl 11597
law 11670
subst 11648 193 223 11669 11671
subst 11601 11645 11602 11647 11672
subst 11601 11602 7 11644 11673
subst 11601 7 17 1830 11674
mp 11598 11599 11675
intro 11676
mp 1000 11596 11677
mp 11592 11678 1830
mp 1465 11588 11679
* 7985 5
s 10924
= 11681 11682
imp 11683 89
all 11684
imp 11685 89
imp 11686 89
all 11687
imp 11688 89
* 6411 1
* 6410 6410
* 6410 11691
s 11692
= 11690 11693
imp 11694 89
all 11695
= 223 6410
imp 11697 89
all 11698
imp 11699 89
spec 932 957 1830
= 223 426
imp 11702 89
all 11703
imp 11704 89
imp 227 11705
imp 8587 11706
spec 818 168 1830
spec 11707 266 11708
mp 5562 11709 8618
mp 7879 11710 1830
mp 11700 11701 11711
* 533 405
s 11713
* 11714 5
s 10909
= 11715 11716
imp 11717 89
all 11718
imp 11719 89
imp 11720 89
all 11721
imp 11722 89
* 425 17
* 425 7984
* 11724 11725
+ 11726 5
* 7985 11727
= 11728 11682
imp 11729 89
all 11730
imp 11731 89
* 334 6410
* 3122 11733
+ 11734 1
spec 11721 11735 1830
* 6411 11735
* 7065 11734
s 11738
= 11737 11739
spec 11730 11734 1830
= 11728 1
* 6411 11734
+ 11743 11690
* 7985 11726
+ 11745 11681
= 11746 1
+ 11743 11693
* 7984 7984
* 7984 11749
s 11750
+ 11745 11751
= 11752 1
* 1070 11734
s 11754
+ 11743 11755
* 6978 11726
s 11757
+ 11745 11758
= 11759 1
+ 6411 1070
* 11761 11734
s 11762
+ 7985 6978
* 11764 11726
s 11765
* 1 11726
s 11767
= 11766 11768
= 1 7094
= 7094 1
+ 334 168
* 11772 400
s 11773
+ 425 334
* 11775 314
s 11776
= 11777 1
+ 6410 1070
s 11779
= 1 11764
+ 7985 1
+ 7984 1
s 11783
= 11782 11784
spec 11 6410 1830
spec 11785 1070 11786
refl 11761
law 11788
subst 11781 11761 11780 11787 11789
= 11777 193
* 11775 1
+ 602 618
= 11792 11793
+ 533 5
* 11795 1
* 533 1
+ 11797 59
= 11796 11798
all 11799
spec 80 334 1830
spec 11800 168 11801
spec 11794 400 11802
refl 11774
law 11804
subst 11791 11773 11779 11803 11805
subst 11778 11780 11761 11790 11806
s 3673
= 7094 11808
+ 334 17
s 11810
= 1 11775
addS 334 17
law 11813
refl 11772
law 11815
subst 11812 11772 11811 11814 11816
= 533 193
+ 425 112
= 1 11819
refl 11810
law 11821
subst 11820 11810 127 1830 11822
refl 425
law 11824
subst 11818 127 11810 11823 11825
subst 9241 11811 11772 11817 11826
refl 7065
law 11828
subst 11809 425 11772 11827 11829
subst 11771 11774 11761 11807 11830
subst 11770 7065 11761 11831 11829
refl 11763
law 11833
subst 11769 11761 7065 11832 11834
+ 11743 11754
s 11836
+ 11745 11757
s 11838
= 11839 193
= 1 11765
* 11764 1
* 7985 1
* 6978 1
+ 11843 11844
= 11842 11845
+ 11714 5
* 11847 1
* 11714 1
+ 11849 59
= 11848 11850
all 11851
spec 80 6411 1830
spec 11852 1070 11853
spec 11846 11734 11854
refl 11762
law 11856
subst 11841 11762 11836 11855 11857
refl 11837
law 11859
subst 11840 11836 11762 11858 11860
addS 11743 11754
law 11862
subst 11760 11837 11763 11861 11863
subst 11760 11763 11739 11835 11864
+ 11745 193
= 11752 11866
= 1 11757
= 11757 1
* 168 3122
* 400 11733
* 11870 11871
* 314 11725
* 1 11873
= 11874 11750
* 334 11724
= 1 11876
= 11876 1
* 168 5
* 334 11879
* 334 17
* 425 11881
= 11882 602
refl 11880
law 11884
subst 11883 11879 400 1830 11885
+ 11382 360
+ 1307 11887
+ 5 11888
= 1 11882
= 11882 1
+ 5 1307
* 3855 11892
* 3911 9691
= 11894 1
+ 11892 11887
+ 9691 1
+ 17 11074
= 11897 11898
spec 8971 1307 8972
spec 11899 11887 11900
* 51 11892
* 112 11892
+ 11902 11903
* 51 9691
* 127 9691
+ 11905 11906
= 11907 1
+ 11892 11903
+ 9691 11906
= 11910 11897
= 11906 1
+ 360 11382
+ 1 6136
= 11042 11914
spec 15 360 1830
spec 11915 11382 11916
* 112 1307
+ 148 11918
* 127 9686
+ 146 11920
= 11921 1
+ 360 11918
+ 6136 11920
= 11924 11042
= 11920 1
* 5 934
* 17 3445
= 11928 70
refl 11927
law 11930
subst 11929 934 9686 10088 11931
* 360 17
* 6136 1
* 17 2953
= 11934 11935
spec 11110 112 11111
spec 11936 17 11937
* 148 17
* 146 112
= 11940 800
refl 11939
law 11942
subst 11941 148 360 10416 11943
= 1 11940
* 146 1
* 127 70
= 11946 11947
spec 3802 5 3803
spec 11948 17 11949
subst 11945 11939 11918 11950 11943
subst 11926 11939 11933 11944 11951
subst 11926 11933 11927 11938 11952
subst 11926 11927 11382 11932 11953
refl 11923
law 11955
subst 11925 11918 11382 11954 11956
+ 1 11920
= 11921 11958
refl 11919
law 11960
subst 11959 148 360 10416 11961
subst 11922 11923 11913 11957 11962
* 127 25
+ 146 2953
= 11964 11965
* 266 8
+ 3798 2958
= 11967 11968
all 11969
spec 74 112 1830
spec 11970 5 11971
spec 11966 1307 11972
subst 11912 11919 11913 11963 11973
subst 11912 11913 11887 11917 11974
refl 11909
law 11976
subst 11911 11903 11887 11975 11977
+ 1 11906
= 11907 11979
= 11905 1
* 51 1307
+ 232 11982
+ 6310 10461
= 11984 1
+ 5 11982
+ 17 10461
= 11987 25
spec 56 1307 1830
refl 11986
law 11990
subst 11988 11982 1307 11989 11991
+ 1 10461
= 11984 11993
refl 11983
law 11995
subst 11994 232 5 10475 11996
subst 11985 11986 11892 11992 11997
spec 10482 1307 10488
subst 11981 11983 11892 11998 11999
refl 11904
law 12001
subst 11980 11902 11892 12000 12002
subst 11908 11909 11896 11978 12003
spec 10581 11892 10582
subst 11895 11904 11896 12004 12005
subst 11895 11896 11889 11901 12006
* 3855 11879
* 3911 11881
= 12009 10579
= 11881 1
* 3853 5
* 3855 17
= 12013 1
+ 232 69
+ 6310 934
= 12016 1
+ 5 69
+ 17 934
= 12019 25
refl 12018
law 12021
subst 12020 69 1307 11283 12022
= 12016 11407
refl 12015
law 12025
subst 12024 232 5 10475 12026
subst 12017 12018 11892 12023 12027
= 10561 10564
spec 9234 17 9235
spec 12029 5 12030
subst 12014 12015 11892 12028 12031
= 11881 4596
refl 11879
law 12034
subst 12033 168 3853 3901 12035
subst 12011 12012 11892 12032 12036
refl 12008
law 12038
subst 12010 11879 11892 12037 12039
* 1 11881
= 11882 12041
subst 12042 334 3855 10062 11885
subst 11891 12008 11893 12040 12043
subst 11891 11893 11889 12007 12044
subst 11890 11880 11889 12045 11885
+ 5 360
* 3853 12047
+ 17 6136
* 3855 12049
= 12050 1
+ 1307 11382
+ 12047 12052
+ 9686 11481
+ 12049 12054
= 12055 1
+ 360 12052
+ 5 12057
+ 6136 12054
+ 17 12059
= 12060 25
= 12059 1
+ 1307 11913
+ 6136 11481
+ 9686 12064
= 12065 11074
refl 12063
law 12067
subst 12066 11913 11887 11917 12068
+ 6136 11074
+ 9686 11042
= 12070 12071
+ 1219 8
+ 1219 1
+ 5 12074
= 12073 12075
all 12076
spec 34 360 1830
spec 12077 1307 12078
spec 12072 11382 12079
subst 12062 12063 11888 12069 12080
refl 12058
law 12082
subst 12061 12057 11888 12081 12083
+ 12049 1
+ 17 11042
= 12085 12086
spec 8971 360 8972
spec 12087 12052 12088
subst 12056 12058 11889 12084 12089
* 51 12047
* 17 12047
+ 12091 12092
* 51 12049
* 112 12049
+ 12094 12095
= 12096 1
+ 12047 12092
+ 12049 12095
= 12099 12085
= 12095 1
+ 69 11517
* 112 6136
+ 934 12103
= 12104 1
+ 1307 11517
+ 9686 12103
= 12107 11074
= 12103 1
* 1307 112
spec 11148 112 11149
* 934 127
= 12112 3787
refl 11527
law 12114
subst 12113 69 1307 11283 12115
= 1 12112
spec 11425 112 11426
subst 12117 11527 11517 12118 12115
subst 12109 11527 12110 12116 12119
subst 12109 12110 11382 12111 12120
refl 12106
law 12122
subst 12108 11517 11382 12121 12123
+ 1 12103
= 12104 12125
refl 12102
law 12127
subst 12126 69 1307 11283 12128
subst 12105 12106 12052 12124 12129
* 112 25
+ 934 884
= 12131 12132
spec 9901 5 9902
spec 12133 360 12134
subst 12101 12102 12052 12130 12135
refl 12098
law 12137
subst 12100 12092 12052 12136 12138
+ 1 12095
= 12096 12140
= 12094 1
+ 232 11185
* 51 6136
+ 6310 12144
= 12145 1
+ 5 11185
+ 17 12144
= 12148 25
spec 56 360 1830
refl 12147
law 12151
subst 12149 11185 360 12150 12152
+ 1 12144
= 12145 12154
refl 12143
law 12156
subst 12155 232 5 10475 12157
subst 12146 12147 12047 12153 12158
spec 10482 360 10488
subst 12142 12143 12047 12159 12160
refl 12093
law 12162
subst 12141 12091 12047 12161 12163
subst 12097 12098 12053 12139 12164
spec 12029 12047 12030
subst 12051 12093 12053 12165 12166
subst 12051 12053 11889 12090 12167
* 3853 3122
* 3855 11724
= 12170 10561
= 11724 1
* 3855 5
* 3911 17
= 12174 1
+ 232 148
+ 6310 146
= 12177 1
+ 5 148
+ 17 146
= 12180 25
refl 12179
law 12182
subst 12181 148 360 10416 12183
+ 1 146
= 12177 12185
refl 12176
law 12187
subst 12186 232 5 10475 12188
subst 12178 12179 12047 12184 12189
spec 10581 5 10582
subst 12175 12176 12047 12190 12191
= 11724 4596
refl 3122
law 12194
subst 12193 334 3855 10062 12195
subst 12172 12173 12047 12192 12196
refl 12169
law 12198
subst 12171 3122 12047 12197 12199
* 1 11724
= 11876 12201
refl 11870
law 12203
subst 12202 168 3853 3901 12204
subst 11878 12169 12048 12200 12205
subst 11878 12048 11889 12168 12206
subst 11878 11889 11880 12046 12207
subst 11878 11880 6410 11886 12208
subst 11877 11870 6410 12209 12204
* 7984 1
= 12211 11750
= 1 11873
= 11873 1
* 400 334
* 12215 6410
* 314 425
* 12217 7984
* 1 7984
= 12218 12219
* 314 1
= 12221 3673
spec 66 400 1830
spec 12222 334 12223
refl 12216
law 12225
subst 12220 12215 6410 12224 12226
= 1 12218
* 12217 1
* 314 602
= 12229 12230
* 405 5
* 12232 1
* 405 59
= 12233 12234
all 12235
spec 86 400 1830
spec 12236 334 12237
spec 12231 6410 12238
subst 12228 12216 11871 12239 12226
subst 12214 12216 11691 12227 12240
refl 11871
law 12242
subst 12213 11871 11691 12241 12243
refl 11692
law 12245
subst 12212 11691 11871 12244 12246
subst 11875 6410 11870 12210 12247
* 11724 1
* 6978 12249
* 11876 12221
= 12250 12251
* 7024 59
* 405 1
* 426 12254
= 12253 12255
all 12256
* 533 17
* 12258 59
* 534 70
= 12259 12260
all 12261
all 12262
spec 940 168 1830
spec 12263 400 12264
spec 12257 3122 12265
spec 12252 11733 12266
subst 11869 11872 11692 12248 12267
refl 11754
law 12269
subst 11868 11754 11692 12268 12270
refl 11748
law 12272
subst 11867 11692 11754 12271 12273
subst 11753 11756 11739 11865 12274
+ 11745 1
= 11746 12276
refl 11744
law 12278
subst 12277 11690 11693 1830 12279
subst 11747 11748 11739 12275 12280
+ 11726 1
* 7985 12282
+ 11745 11843
= 12283 12284
* 11714 8
+ 11715 11849
= 12286 12287
all 12288
spec 74 6411 1830
spec 12289 11734 12290
spec 12285 1 12291
subst 11742 11744 11739 12281 12292
mp 11740 11741 12293
intro 12294
mp 11732 11736 12295
intro 12296
mp 11723 1830 12297
intro 12298
gen 12299
mp 11696 11712 12300
intro 12301
dne 12302
mp 11689 1830 12303
intro 12304
gen 12305
mp 11585 11680 12306
intro 12307
dne 12308
mp 11582 1830 12309
intro 12310
gen 12311
mp 218 1830 12312
intro 12313
dne 12314
intro 12315
intro 12316
intro 12317
intro 12318
gen 12319
gen 12320
gen 12321
gen 12322
mp 978 11572 12323
intro 12324
* 3445 69
= 12326 1
* 112 83
* 112 69
* 127 12329
= 12330 1
* 112 10000
* 146 148
= 1 12333
spec 11948 70 11949
refl 936
law 12336
subst 12334 936 12332 12335 12337
= 12330 2953
= 12329 1
* 17 148
= 1 12341
= 12341 1
= 12341 70
refl 10000
law 12345
subst 12344 70 4596 11134 12346
subst 12343 11515 11378 11536 12347
subst 12342 10000 11378 12348 12346
* 17 64
= 11918 1
* 1 69
= 11927 59
refl 12352
law 12354
subst 12353 69 1307 11283 12355
* 4596 5
spec 11126 5 11127
* 70 5
= 11939 4596
refl 12359
law 12361
subst 12360 70 4596 11134 12362
= 1 11939
spec 11109 5 11139
subst 12364 12359 12350 12365 12362
subst 12351 12359 12357 12363 12366
subst 12351 12357 12352 12358 12367
subst 12351 12352 11378 12356 12368
= 12329 884
refl 83
law 12371
subst 12370 59 64 11102 12372
subst 12340 12350 11378 12369 12373
subst 12340 11378 10000 12349 12374
refl 12328
law 12376
subst 12339 83 10000 12375 12377
subst 12331 12332 936 12338 12378
spec 10396 59 10397
subst 12327 12328 936 12379 12380
gen 12381
gen 12382
gen 12383
gen 12384
mp 941 12325 12385
intro 12386
mp 227 4774 1830
* 168 1
* 17 11008
s 12390
= 12389 12391
imp 12392 89
all 12393
imp 12394 89
s 59
* 6 12396
= 12397 927
spec 12393 12396 1830
s 64
* 193 12400
* 1 1
* 1 12402
s 12403
= 12401 12404
* 6 5
s 12406
* 5424 12407
= 12408 1
+ 12402 12403
+ 12402 12410
+ 12402 12411
+ 1 12412
+ 1 12413
+ 1 12414
+ 51 12415
+ 51 12416
* 193 193
* 193 12418
s 12419
* 6 6
* 6 12421
s 12422
= 1 12423
= 12423 1
+ 12416 51
+ 925 926
+ 925 12427
+ 925 12428
+ 5 12429
+ 5 12430
+ 5 12431
+ 51 12432
+ 12433 51
= 12434 1
+ 12415 51
+ 51 12436
+ 12432 51
+ 51 12438
= 12439 223
= 12438 1
+ 51 12414
+ 1 12442
spec 10518 12414 10520
+ 12414 51
+ 1 12445
+ 12431 51
+ 5 12447
= 12448 8
= 12447 1
+ 51 12413
+ 1 12451
spec 10518 12413 10520
+ 12413 51
+ 1 12454
+ 12430 51
+ 5 12456
= 12457 8
= 12456 1
+ 51 12412
+ 1 12460
spec 10518 12412 10520
+ 12412 51
+ 1 12463
+ 12429 51
+ 5 12465
= 12466 8
= 12465 1
+ 51 12411
+ 12402 12469
+ 925 223
+ 925 1
+ 51 12472
= 12471 12473
+ 11008 8
+ 11008 1
+ 5 12476
= 12475 12477
all 12478
spec 34 12402 1830
spec 12479 51 12480
spec 12474 12411 12481
+ 12411 51
+ 12402 12483
+ 12428 51
+ 925 12485
= 12486 12472
= 12485 1
+ 51 12410
+ 12402 12489
spec 12474 12410 12481
+ 12410 51
+ 12402 12492
+ 12427 51
+ 925 12494
= 12495 12472
= 12494 1
+ 51 12403
+ 12402 12498
spec 12474 12403 12481
+ 12403 51
+ 12402 12501
+ 926 51
+ 925 12503
= 12504 12472
+ 926 1
+ 1 926
= 12506 12507
spec 15 12403 1830
spec 12508 51 12509
refl 12502
law 12511
subst 12505 12501 12498 12510 12512
+ 12427 1
+ 925 12506
= 12514 12515
+ 11008 5
+ 12517 1
= 12518 12475
all 12519
spec 23 12402 1830
spec 12520 12403 12521
spec 12516 51 12522
subst 12497 12502 12499 12513 12523
subst 12497 12499 12489 12500 12524
refl 12493
law 12526
subst 12496 12492 12489 12525 12527
+ 12428 1
+ 925 12514
= 12529 12530
spec 12520 12410 12521
spec 12531 51 12532
subst 12488 12493 12490 12528 12533
subst 12488 12490 12469 12491 12534
refl 12484
law 12536
subst 12487 12483 12469 12535 12537
+ 12429 1
+ 925 12529
= 12539 12540
spec 12520 12411 12521
spec 12541 51 12542
subst 12468 12484 12470 12538 12543
subst 12468 12470 12460 12482 12544
refl 12464
law 12546
subst 12467 12463 12460 12545 12547
+ 12430 1
+ 5 12539
= 12549 12550
spec 22 12412 9014
spec 12551 51 12552
subst 12459 12464 12461 12548 12553
subst 12459 12461 12451 12462 12554
refl 12455
law 12556
subst 12458 12454 12451 12555 12557
+ 12431 1
+ 5 12549
= 12559 12560
spec 22 12413 9014
spec 12561 51 12562
subst 12450 12455 12452 12558 12563
subst 12450 12452 12442 12453 12564
refl 12446
law 12566
subst 12449 12445 12442 12565 12567
+ 12432 1
+ 5 12559
= 12569 12570
spec 22 12414 9014
spec 12571 51 12572
subst 12441 12446 12443 12568 12573
subst 12441 12443 12416 12444 12574
refl 12437
law 12576
subst 12440 12436 12416 12575 12577
+ 12433 1
+ 51 12569
= 12579 12580
spec 11057 12415 11058
spec 12581 51 12582
subst 12435 12437 12417 12578 12583
s 12416
= 1 12434
+ 12416 0
s 12587
+ 12433 0
s 12589
= 12590 193
add0 12416
law 12592
refl 12588
law 12594
subst 12591 12587 12416 12593 12595
addS 12416 0
law 12597
subst 12435 12588 12585 12596 12598
refl 12426
law 12600
subst 12586 12426 12585 12599 12601
= 12423 193
= 12422 1
+ 1 12402
+ 1 12605
+ 51 12606
* 223 12607
+ 5 925
+ 5 12609
+ 51 12610
* 9230 12611
= 12612 1
+ 1 12411
+ 12607 12614
+ 5 12428
+ 12611 12616
= 12617 1
+ 12606 12614
+ 51 12619
+ 12610 12616
+ 51 12621
= 12622 223
= 12621 1
+ 12605 12614
+ 1 12625
+ 12609 12616
+ 5 12627
= 12628 8
= 12627 1
+ 12402 12614
+ 1 12631
+ 925 12616
+ 5 12633
= 12634 8
+ 925 8
+ 5 12472
= 12636 12637
spec 12479 1 12480
spec 12638 12411 12639
refl 12632
law 12641
subst 12635 12631 12413 12640 12642
+ 12609 1
= 12644 12637
spec 22 12402 9014
spec 12645 12614 12646
subst 12630 12632 12414 12643 12647
refl 12626
law 12649
subst 12629 12625 12414 12648 12650
+ 12610 1
+ 5 12644
= 12652 12653
spec 22 12605 9014
spec 12654 12614 12655
subst 12624 12626 12415 12651 12656
refl 12620
law 12658
subst 12623 12619 12415 12657 12659
+ 12611 1
+ 51 12652
= 12661 12662
spec 11057 12606 11058
spec 12663 12614 12664
subst 12618 12620 12416 12660 12665
* 51 12607
* 1 12607
+ 12667 12668
* 51 12611
* 5 12611
+ 12670 12671
= 12672 1
+ 12607 12668
+ 12611 12671
= 12675 12661
= 12671 1
* 1 12606
+ 52 12678
* 5 12610
+ 9066 12680
= 12681 1
+ 1 12678
+ 5 12680
= 12684 8
= 12680 1
* 1 12605
+ 12402 12687
* 5 12609
+ 925 12689
= 12690 12472
* 5 8
+ 925 59
= 12692 12693
spec 73 1 9119
spec 12694 12402 12695
refl 12688
law 12697
subst 12691 12687 12410 12696 12698
spec 12694 12605 12695
subst 12686 12688 12411 12699 12700
refl 12683
law 12702
subst 12685 12678 12411 12701 12703
+ 1 12680
= 12681 12705
refl 12679
law 12707
subst 12706 52 1 9127 12708
subst 12682 12683 12614 12704 12709
spec 9134 12606 9135
subst 12677 12679 12614 12710 12711
refl 12674
law 12713
subst 12676 12668 12614 12712 12714
+ 1 12671
= 12672 12716
= 12670 1
* 51 12606
+ 11182 12719
* 51 12610
+ 11182 12721
= 12722 1
+ 51 12719
+ 51 12721
= 12725 223
= 12721 1
* 51 12605
+ 55 12728
* 51 12609
+ 232 12730
= 12731 1
+ 1 12728
+ 5 12730
= 12734 8
= 12730 1
* 51 12402
+ 55 12737
* 51 925
+ 232 12739
= 12740 1
+ 1 12737
+ 5 12739
= 12743 8
spec 56 12402 1830
refl 12742
law 12746
subst 12744 12737 12402 12745 12747
+ 1 12739
= 12740 12749
refl 12738
law 12751
subst 12750 55 1 9616 12752
subst 12741 12742 12605 12748 12753
spec 10486 1 10487
spec 10485 12402 12755
subst 12736 12738 12605 12754 12756
refl 12733
law 12758
subst 12735 12728 12605 12757 12759
+ 1 12730
= 12731 12761
refl 12729
law 12763
subst 12762 55 1 9616 12764
subst 12732 12733 12606 12760 12765
spec 10485 12605 12755
subst 12727 12729 12606 12766 12767
refl 12724
law 12769
subst 12726 12719 12606 12768 12770
+ 1 12721
= 12722 12772
refl 12720
law 12774
subst 12773 11182 51 11197 12775
subst 12723 12724 12607 12771 12776
spec 11204 12606 11205
subst 12718 12720 12607 12777 12778
refl 12669
law 12780
subst 12717 12667 12607 12779 12781
subst 12673 12674 12615 12715 12782
spec 9234 1 9235
spec 9233 12607 12784
subst 12613 12669 12615 12783 12785
subst 12613 12615 12416 12666 12786
* 223 12418
* 9230 12421
= 12789 9231
= 12421 1
* 223 223
* 9230 9230
= 12793 1
+ 223 12605
spec 11056 12605 11646
* 1 223
+ 11202 12797
* 51 9230
* 5 9230
+ 12799 12800
= 12801 1
+ 223 12797
+ 9230 12800
= 12804 11055
= 12800 1
+ 52 12402
+ 9066 925
+ 1 925
= 12808 12809
refl 12807
law 12811
subst 12810 52 1 9127 12812
spec 9134 1 9135
subst 12806 12807 12605 12813 12814
refl 12803
law 12816
subst 12805 12797 12605 12815 12817
+ 1 12800
= 12801 12819
= 12799 1
+ 11182 232
= 12822 1
+ 51 55
+ 51 232
= 12825 223
refl 12824
law 12827
subst 12826 55 1 9616 12828
+ 1 232
= 12822 12830
refl 11203
law 12832
subst 12831 11182 51 11197 12833
subst 12823 12824 223 12829 12834
spec 11204 1 11205
subst 12821 11203 223 12835 12836
refl 12798
law 12838
subst 12820 11202 223 12837 12839
subst 12802 12803 12795 12818 12840
spec 9233 223 12784
subst 12794 12798 12795 12841 12842
subst 12794 12795 12607 12796 12843
* 223 193
* 9230 6
= 12846 9231
refl 12845
law 12848
subst 12847 193 223 11669 12849
* 1 6
= 12421 12851
refl 12418
law 12853
subst 12852 193 223 11669 12854
subst 12791 12845 12792 12850 12855
subst 12791 12792 12607 12844 12856
refl 12788
law 12858
subst 12790 12418 12607 12857 12859
* 1 12421
= 12422 12861
refl 12419
law 12863
subst 12862 193 223 11669 12864
subst 12604 12788 12608 12860 12865
subst 12604 12608 12416 12787 12866
refl 12420
law 12868
subst 12603 12419 12416 12867 12869
subst 12425 12585 12426 12602 12870
subst 12425 12426 12417 12584 12871
subst 12424 12420 12417 12872 12869
+ 51 223
+ 51 12605
* 12874 12875
+ 51 9230
+ 51 12609
* 12877 12878
= 12879 1
+ 1 12614
+ 51 12881
+ 12875 12882
+ 5 12616
+ 51 12884
+ 12878 12885
= 12886 1
+ 12605 12882
+ 51 12888
+ 12609 12885
+ 51 12890
= 12891 223
= 12890 1
+ 12402 12882
+ 1 12894
+ 925 12885
+ 5 12896
= 12897 8
= 12896 1
+ 12402 12881
+ 51 12900
+ 925 12884
+ 51 12902
= 12903 223
= 12902 1
spec 12638 12614 12639
subst 12905 12632 12414 12643 12906
refl 12901
law 12908
subst 12904 12900 12414 12907 12909
spec 12474 12881 12481
subst 12899 12901 12442 12910 12911
refl 12895
law 12913
subst 12898 12894 12442 12912 12914
spec 12645 12882 12646
subst 12893 12895 12443 12915 12916
subst 12893 12443 12416 12444 12917
refl 12889
law 12919
subst 12892 12888 12416 12918 12920
+ 12878 1
+ 51 12644
= 12922 12923
spec 11057 12605 11058
spec 12924 12882 12925
subst 12887 12889 12417 12921 12926
* 51 12875
* 223 12875
+ 12928 12929
* 51 12878
* 9230 12878
+ 12931 12932
= 12933 1
+ 12875 12929
+ 12878 12932
= 12936 12922
= 12932 1
+ 1 12410
+ 12875 12939
+ 5 12427
+ 12878 12941
= 12942 1
+ 12605 12939
+ 51 12944
+ 12609 12941
+ 51 12946
= 12947 223
= 12946 1
+ 12402 12939
+ 1 12950
+ 925 12941
+ 5 12952
= 12953 8
spec 12638 12410 12639
refl 12951
law 12956
subst 12954 12950 12614 12955 12957
spec 12645 12939 12646
subst 12949 12951 12881 12958 12959
refl 12945
law 12961
subst 12948 12944 12881 12960 12962
spec 12924 12939 12925
subst 12943 12945 12882 12963 12964
* 1 12875
+ 12928 12966
* 5 12878
+ 12931 12968
= 12969 1
+ 12875 12966
+ 12878 12968
= 12972 12922
= 12968 1
+ 52 12687
+ 9066 12689
= 12976 1
+ 1 12687
+ 5 12689
= 12979 8
refl 12978
law 12981
subst 12980 12687 12410 12696 12982
+ 1 12689
= 12976 12984
refl 12975
law 12986
subst 12985 52 1 9127 12987
subst 12977 12978 12939 12983 12988
spec 9134 12605 9135
subst 12974 12975 12939 12989 12990
refl 12971
law 12992
subst 12973 12966 12939 12991 12993
+ 1 12968
= 12969 12995
= 12931 1
+ 11182 12728
+ 11182 12730
= 12999 1
+ 51 12728
+ 51 12730
= 13002 223
refl 13001
law 13004
subst 13003 12728 12605 12757 13005
= 12999 12761
refl 12998
law 13008
subst 13007 11182 51 11197 13009
subst 13000 13001 12875 13006 13010
spec 11204 12605 11205
subst 12997 12998 12875 13011 13012
refl 12967
law 13014
subst 12996 12928 12875 13013 13015
subst 12970 12971 12940 12994 13016
spec 9233 12875 12784
subst 12938 12967 12940 13017 13018
subst 12938 12940 12882 12965 13019
refl 12935
law 13021
subst 12937 12929 12882 13020 13022
+ 1 12932
= 12933 13024
refl 12930
law 13026
subst 13025 12928 12875 13013 13027
subst 12934 12935 12883 13023 13028
* 12877 1
+ 55 9231
= 13030 13031
spec 9234 223 9235
spec 13032 12875 13033
subst 12880 12930 12883 13029 13034
subst 12880 12883 12417 12927 13035
* 193 1
s 13037
* 12874 13038
* 12877 12407
= 13040 13030
= 12407 1
+ 12605 51
+ 12609 51
= 13044 1
+ 51 12402
+ 1 13046
spec 10518 12402 10520
+ 12402 51
+ 1 13049
+ 925 51
+ 5 13051
= 13052 8
= 12472 12809
spec 15 12402 1830
spec 13054 51 13055
refl 13050
law 13057
subst 13053 13049 13046 13056 13058
spec 12645 51 12646
subst 13045 13050 13047 13059 13060
subst 13045 13047 12875 13048 13061
s 12605
= 1 13044
+ 12605 0
s 13065
+ 12609 0
s 13067
= 13068 193
add0 12605
law 13070
refl 13066
law 13072
subst 13069 13065 12605 13071 13073
addS 12605 0
law 13075
subst 13045 13066 13063 13074 13076
refl 13043
law 13078
subst 13064 13043 13063 13077 13079
= 12407 193
= 12406 1
* 223 1
* 9230 5
= 13084 1
+ 55 12402
+ 232 925
= 13087 12809
refl 13086
law 13089
subst 13088 55 1 9616 13090
spec 9233 1 12784
subst 13085 13086 12605 13091 13092
= 12406 64
refl 13037
law 13095
subst 13094 193 223 11669 13096
subst 13082 13083 12605 13093 13097
refl 13038
law 13099
subst 13081 13037 12605 13098 13100
subst 13042 13063 13043 13080 13101
subst 13042 13043 12875 13062 13102
refl 13039
law 13104
subst 13041 13038 12875 13103 13105
* 1 12407
= 12408 13107
s 193
= 5424 1
+ 223 51
+ 9230 51
= 13112 1
+ 51 11650
+ 51 11621
= 13115 223
refl 13114
law 13117
subst 13116 11650 223 11652 13118
spec 11056 51 11646
subst 13113 13114 12874 13119 13120
s 223
= 1 13112
+ 223 0
s 13124
+ 9230 0
s 13126
= 13127 193
add0 223
law 13129
refl 13125
law 13131
subst 13128 13124 223 13130 13132
addS 223 0
law 13134
subst 13113 13125 13122 13133 13135
refl 13111
law 13137
subst 13123 13111 13122 13136 13138
= 5424 193
refl 13109
law 13141
subst 13140 193 223 11669 13142
subst 13110 13122 13111 13139 13143
subst 13110 13111 12874 13121 13144
* 13109 13038
refl 13146
law 13147
subst 13108 13109 12874 13145 13148
subst 12409 13039 12876 13106 13149
subst 12409 12876 12417 13036 13150
subst 12409 12417 12420 12873 13151
subst 12405 193 5 5306 13152
mp 12398 12399 13153
intro 13154
mp 12395 1830 13155
intro 13156
gen 13157
mp 196 12388 13158
intro 13159
dne 13160
intro 13161
gen 13162
mp 933 12387 13163
intro 13164
imp 1263 910
imp 227 13166
all 13167
imp 13168 914
imp 13169 89
imp 13170 89
imp 227 13171
imp 13172 89
imp 13173 89
all 13174
imp 13175 89
imp 922 13176
all 13177
imp 1306 910
imp 227 13179
all 13180
imp 13181 200
imp 13182 89
imp 13183 89
imp 227 13184
imp 13185 89
imp 13186 89
all 13187
imp 13188 89
ind 922
= 59 168
imp 13191 89
all 13192
imp 13193 89
imp 1306 13194
imp 227 13195
all 13196
imp 102 89
imp 13197 13198
imp 13199 89
imp 13200 89
imp 488 13201
imp 13202 89
spec 13187 193 1830
mp 488 1830 11587
spec 2554 1 2555
spec 2553 0 13206
mp 227 13207 1830
mp 1306 13208 1830
mp 1302 5400 13209
intro 13210
dne 13211
intro 13212
intro 13213
gen 13214
mp 13197 1830 13215
mp 102 13216 8360
intro 13217
mp 13200 13205 13218
intro 13219
mp 13203 13204 13220
intro 13221
mp 13189 13190 13222
imp 5567 910
imp 227 13224
all 13225
imp 13226 5333
imp 13227 89
imp 13228 89
imp 227 13229
imp 13230 89
imp 13231 89
all 13232
imp 13233 89
* 5 168
= 223 13235
imp 13236 89
all 13237
imp 13238 89
* 17 334
= 59 13240
imp 13241 89
all 13242
imp 13243 89
imp 1263 13244
imp 227 13245
all 13246
= 113 13235
imp 13248 89
all 13249
imp 13250 89
imp 13251 89
imp 13247 13252
imp 13253 89
imp 13254 89
imp 13239 13255
imp 13256 89
spec 13232 12851 1830
spec 818 1 1830
spec 817 6 13259
mp 227 13260 1830
mp 1259 13261 5601
mp 13239 1830 13262
imp 2569 89
= 70 112
imp 13265 89
all 13266
imp 13267 89
= 70 148
imp 13269 89
all 13270
imp 13271 89
imp 13268 13272
spec 895 1 1830
spec 894 5 13274
spec 13273 168 13275
imp 564 993
imp 227 13277
spec 13278 1 1830
mp 227 13279 1830
spec 897 17 10890
spec 209 168 10888
mp 1263 13282 1830
mp 13264 13283 1830
mp 630 13281 13284
mp 456 13280 13285
mp 910 13276 13286
mp 13244 1830 13287
intro 13288
= 64 13235
spec 13242 5 1830
= 4596 13240
subst 2928 1 168 1830 2930
* 1 334
= 618 13294
spec 66 168 1830
spec 13295 5 13296
subst 13292 168 1 13293 13297
mp 13290 13291 13298
intro 13299
mp 13244 1830 13300
intro 13301
mp 13264 13289 13302
intro 13303
dne 13304
intro 13305
intro 13306
gen 13307
mp 13247 1830 13308
= 8 13235
imp 13310 89
all 13311
imp 13312 89
spec 4698 1 4699
spec 8532 12851 13314
mp 121 13315 1830
spec 905 1 1830
spec 904 6 13317
mp 1259 13318 5601
mp 13313 13316 13319
mp 13251 13309 13320
intro 13321
mp 13254 13263 13322
intro 13323
mp 13257 13258 13324
intro 13325
intro 13326
mp 121 1830 1830
intro 13328
intro 13329
mp 915 1830 13330
intro 13331
dne 13332
mp 121 13327 13333
intro 13334
mp 913 1830 1830
intro 13336
intro 13337
mp 915 1830 13338
intro 13339
dne 13340
mp 913 13335 13341
intro 13342
mp 916 1830 1830
intro 13344
intro 13345
mp 918 1830 13346
intro 13347
dne 13348
mp 916 13343 13349
intro 13350
mp 918 1830 7672
intro 13352
dne 13353
mp 227 13351 13354
intro 13355
mp 919 13356 1830
mp 13234 1830 13357
intro 13358
gen 13359
mp 921 1830 13360
intro 13361
dne 13362
intro 13363
gen 13364
mp 13178 13223 13365
gen 13366
mp 924 13165 13367
intro 13368
+ 9069 1
= 13370 69
imp 13371 89
all 13372
imp 13373 89
= 25 9069
imp 13375 89
all 13376
imp 13377 89
= 113 9888
imp 13379 89
all 13380
imp 13381 89
+ 9888 1
= 13383 5
imp 13384 89
all 13385
imp 13386 89
imp 13387 121
imp 13382 13388
spec 8533 9066 8534
spec 13389 59 13390
= 5 9066
imp 4255 121
spec 110 5 1830
spec 13393 9066 13394
= 1 9069
refl 9066
law 13397
subst 13396 9066 5 3538 13398
mp 13392 13395 13399
mp 13378 13391 13400
= 13383 148
imp 13402 89
all 13403
imp 13404 89
imp 227 13405
imp 10706 13406
= 147 3055
imp 13408 89
all 13409
imp 13410 89
imp 108 13411
imp 8583 13412
all 13413
* 266 17
+ 13415 1
= 13416 148
imp 13417 89
all 13418
imp 13419 89
imp 108 13420
imp 2322 13421
all 13422
all 13423
spec 157 5 1830
spec 13424 5 13425
spec 13414 51 13426
spec 13407 1 13427
mp 7703 13428 7705
mp 227 13429 1830
mp 13374 13401 13430
intro 13431
gen 13432
gen 13433
mp 906 13369 13434
intro 13435
+ 3881 1
= 13437 11621
imp 13438 89
all 13439
imp 13440 89
= 3936 18
imp 13442 89
all 13443
imp 13444 89
imp 13445 2310
all 13446
spec 166 5 1830
spec 13447 1 13448
spec 164 51 13449
= 169 11621
imp 13451 89
all 13452
imp 13453 89
= 13437 168
imp 13455 89
all 13456
imp 13457 89
+ 3886 1
= 13459 334
imp 13460 89
all 13461
imp 13462 89
= 13459 5
imp 13464 89
all 13465
imp 13466 89
imp 1851 13467
imp 13463 13468
+ 3923 1
= 13470 17
imp 13471 89
all 13472
imp 13473 89
= 13470 5
imp 13475 89
all 13476
imp 13477 89
imp 108 13478
imp 13474 13479
all 13480
spec 125 11621 1830
spec 13481 6 13482
spec 13469 11650 13483
= 11621 6
imp 11624 13467
spec 110 11621 1830
spec 13486 6 13487
subst 2569 6 9230 11639 2571
subst 11624 9230 6 13489 11622
mp 13485 13488 13490
mp 13458 13484 13491
= 7 11621
imp 13493 89
all 13494
imp 13495 89
= 335 168
imp 13497 89
all 13498
imp 13499 89
imp 186 1851
imp 13500 13501
spec 2669 193 2670
spec 13502 11650 13503
mp 173 13504 1830
= 193 11650
imp 11649 186
spec 110 193 1830
spec 13507 11650 13508
subst 11653 11650 223 11652 11667
subst 11649 223 11650 13510 11669
mp 13506 13509 13511
mp 13496 13505 13512
mp 13454 13492 13513
mp 13441 13450 13514
intro 13515
gen 13516
gen 13517
mp 899 13436 13518
intro 13519
= 2953 934
imp 13521 89
all 13522
imp 13523 89
* 112 64
= 13525 69
spec 13522 64 1830
* 127 1307
= 13528 1
* 884 5
* 3055 17
= 13531 4596
refl 13530
law 13533
subst 13532 884 17 1830 13534
= 1 13531
spec 3797 5 3804
subst 13536 13530 13525 13537 13534
subst 13529 13530 69 13535 13538
mp 13526 13527 13539
intro 13540
mp 13524 1830 13541
intro 13542
gen 13543
mp 887 1830 13544
intro 13545
dne 13546
intro 13547
gen 13548
gen 13549
gen 13550
mp 896 13520 13551
intro 13552
= 7 360
imp 13554 89
all 13555
imp 13556 89
imp 398 507
imp 4279 4805
imp 13559 89
imp 13560 89
all 13561
imp 13562 89
imp 392 13563
imp 497 13564
imp 13565 89
imp 13558 13566
imp 13567 89
imp 13568 89
imp 1663 13569
imp 13570 89
imp 861 13571
imp 204 13572
imp 799 13573
imp 392 13574
imp 497 13575
imp 3596 4856
imp 13577 89
imp 13578 89
all 13579
imp 13580 89
imp 501 13581
imp 1667 13582
imp 13583 89
imp 508 13584
imp 13585 89
imp 13586 89
imp 1853 13587
imp 13588 89
imp 4801 13589
imp 456 13590
imp 1461 13591
imp 501 13592
imp 1667 13593
all 13594
= 565 315
imp 13596 89
all 13597
imp 13598 89
imp 13599 89
imp 564 13600
imp 13601 89
imp 13602 89
imp 4365 13603
imp 13604 89
imp 13605 89
all 13606
imp 13607 89
imp 501 13608
imp 1768 13609
imp 13610 89
imp 508 13611
imp 13612 89
imp 13613 89
imp 1852 13614
imp 13615 89
imp 4824 13616
imp 456 13617
imp 1375 13618
imp 501 13619
imp 1768 13620
all 13621
all 13622
spec 594 17 1830
spec 13623 1 13624
spec 13595 5 13625
spec 13576 1 13626
mp 388 13627 1830
imp 799 227
imp 1461 227
all 13630
spec 837 17 1830
spec 2551 17 2556
mp 2549 13633 2558
mp 388 13634 1830
mp 501 13632 13635
spec 13631 5 13636
spec 13629 1 13637
mp 833 13638 1830
mp 227 13628 13639
mp 833 13640 1830
mp 92 13641 10619
+ 233 1
= 13643 360
imp 13644 89
all 13645
imp 13646 89
= 7 233
imp 13648 89
all 13649
imp 13650 89
= 169 6311
imp 13652 89
all 13653
imp 13654 89
+ 6311 1
= 13656 5
imp 13657 89
all 13658
imp 13659 89
imp 13660 186
imp 13655 13661
s 55
spec 10662 13663 10663
spec 13662 4596 13664
= 193 13663
spec 13507 13663 13508
= 1 233
= 233 1
= 233 193
refl 13663
law 13671
subst 13670 55 1 9616 13672
subst 13669 193 11650 11668 13673
subst 13669 11650 223 11652 13674
subst 13668 13663 223 13675 13672
subst 11649 223 13663 13676 11669
mp 13666 13667 13677
mp 13651 13665 13678
= 4673 360
imp 13680 89
all 13681
imp 13682 89
= 13643 148
imp 13684 89
all 13685
imp 13686 89
= 13656 146
imp 13688 89
all 13689
imp 13690 89
imp 4689 13660
imp 13691 13692
+ 6273 1
= 13694 17
imp 13695 89
all 13696
imp 13697 89
= 13694 5
imp 13699 89
all 13700
imp 13701 89
imp 108 13702
imp 13698 13703
all 13704
spec 125 13663 1830
spec 13705 70 13706
spec 13693 4596 13707
= 13656 3055
imp 13709 89
all 13710
imp 13711 89
imp 108 13712
imp 392 13713
imp 497 13714
= 13656 3798
imp 13716 89
all 13717
imp 13718 89
imp 108 13719
imp 392 13720
imp 1667 13721
all 13722
= 13656 148
imp 13724 89
all 13725
imp 13726 89
imp 108 13727
imp 392 13728
imp 388 13729
all 13730
all 13731
spec 854 51 1830
spec 13732 17 13733
spec 13723 1 13734
spec 13715 1 13735
mp 388 13736 1830
mp 227 13737 13639
mp 92 13738 10619
mp 13687 13708 13739
spec 4724 4596 4725
mp 11100 13741 11134
mp 13683 13740 13742
mp 13647 13679 13743
mp 13557 13642 13744
intro 13745
intro 13746
gen 13747
gen 13748
gen 13749
mp 883 13553 13750
intro 13751
+ 11724 1
= 13753 148
imp 13754 89
all 13755
imp 13756 89
= 844 11724
imp 13758 89
all 13759
imp 13760 89
= 1557 7367
imp 13762 89
all 13763
imp 13764 89
+ 7367 1
= 13766 5
imp 13767 89
all 13768
imp 13769 89
= 1557 5
imp 13771 89
all 13772
imp 13773 89
imp 13770 13774
imp 13765 13775
= 3697 17
imp 13777 89
all 13778
imp 13779 89
= 3697 5
imp 13781 89
all 13782
imp 13783 89
imp 108 13784
imp 13780 13785
all 13786
spec 125 11002 1830
spec 13787 3122 13788
spec 13776 70 13789
+ 146 51
+ 13791 1
= 13792 11724
imp 13793 89
all 13794
imp 13795 89
= 844 13791
imp 13797 89
all 13798
imp 13799 89
+ 1555 51
= 1557 13801
imp 13802 89
all 13803
imp 13804 89
+ 13801 1
= 13806 5
imp 13807 89
all 13808
imp 13809 89
imp 13810 13774
imp 13805 13811
+ 148 51
spec 13787 13813 13788
spec 13812 3122 13814
= 11002 13813
= 843 1
imp 13817 13774
spec 110 11002 1830
spec 13818 13813 13819
= 1 13791
= 13791 1
spec 11915 51 11916
= 13791 11650
refl 13813
law 13825
subst 13824 148 360 10416 13826
subst 13822 11229 11022 13823 13827
subst 13821 13813 11022 13828 13826
s 360
+ 6136 51
= 1 13831
= 13831 1
+ 6136 0
s 13834
= 13835 193
add0 360
law 13837
refl 11235
law 13839
subst 13836 11234 360 13838 13840
addS 360 0
law 13842
subst 13833 11235 13830 13841 13843
refl 11229
law 13845
subst 13832 11229 13830 13844 13846
= 843 193
refl 11002
law 13849
subst 13848 148 360 10416 13850
subst 13817 13830 11229 13847 13851
subst 13817 11229 11022 13823 13852
subst 13817 11022 13813 13829 13853
mp 13816 13820 13854
mp 13800 13815 13855
+ 146 17
+ 13857 1
= 13858 11724
imp 13859 89
all 13860
imp 13861 89
= 13792 13857
imp 13863 89
all 13864
imp 13865 89
+ 1555 112
= 13806 13867
imp 13868 89
all 13869
imp 13870 89
+ 13867 1
= 13872 5
imp 13873 89
all 13874
imp 13875 89
imp 13876 13810
imp 13871 13877
+ 3695 51
+ 13879 1
= 13880 17
imp 13881 89
all 13882
imp 13883 89
= 13880 5
imp 13885 89
all 13886
imp 13887 89
imp 108 13888
imp 13884 13889
all 13890
+ 148 5
spec 125 13813 1830
spec 13891 13892 13893
spec 13878 3122 13894
= 147 146
imp 13896 89
all 13897
imp 13898 89
+ 1555 1
= 13900 1555
imp 13901 89
all 13902
imp 13903 89
+ 1555 5
= 13806 13905
imp 13906 89
all 13907
imp 13908 89
imp 227 13909
imp 13904 13910
+ 3695 1
= 13912 3695
imp 13913 89
all 13914
imp 13915 89
+ 3695 17
+ 13917 1
+ 3695 5
= 13918 13919
imp 13920 89
all 13921
imp 13922 89
imp 108 13923
imp 13916 13924
all 13925
* 314 266
+ 13927 1
= 13928 112
imp 13929 89
all 13930
imp 13931 89
+ 13927 17
+ 13933 1
= 13934 135
imp 13935 89
all 13936
imp 13937 89
imp 108 13938
imp 13932 13939
all 13940
all 13941
spec 144 148 1830
spec 13942 148 13943
spec 13926 51 13944
spec 13911 5 13945
spec 92 148 1830
mp 13899 13946 13947
mp 392 13948 1830
mp 13866 13895 13949
= 13892 3122
= 13857 1
imp 13952 13876
spec 110 13892 1830
spec 13953 3122 13954
= 1 11724
subst 13956 3122 12047 12197 12195
+ 360 5
spec 11915 5 11916
= 13857 42
refl 13892
law 13961
subst 13960 148 360 10416 13962
subst 13952 13958 12047 13959 13963
subst 13952 12047 3122 13957 13964
mp 13951 13955 13965
mp 13862 13950 13966
mp 13796 13856 13967
mp 13761 13790 13968
= 2258 127
imp 13970 89
all 13971
imp 13972 89
= 13766 3055
imp 13974 89
all 13975
imp 13976 89
imp 121 13977
imp 13973 13978
= 2330 266
imp 13980 89
all 13981
imp 13982 89
* 750 17
+ 13984 1
= 13985 3798
imp 13986 89
all 13987
imp 13988 89
imp 108 13989
imp 13983 13990
all 13991
= 6700 112
imp 13993 89
all 13994
imp 13995 89
* 2331 17
+ 13997 1
= 13998 148
imp 13999 89
all 14000
imp 14001 89
imp 108 14002
imp 13996 14003
all 14004
all 14005
spec 157 334 1830
spec 14006 17 14007
spec 13992 5 14008
spec 13979 1 14009
mp 842 14010 1830
mp 108 14011 1830
mp 13757 13969 14012
intro 14013
intro 14014
intro 14015
gen 14016
gen 14017
gen 14018
gen 14019
mp 855 13752 14020
intro 14021
imp 785 227
all 14023
imp 835 14024
all 14025
imp 722 227
all 14027
ind 835
imp 359 723
spec 725 5 1830
spec 14030 1 14031
mp 722 14032 1830
subst 2928 1 51 14033 2930
spec 92 51 1830
subst 227 51 1 14034 14035
intro 14036
gen 14037
mp 14028 14029 14038
= 5 3787
imp 14040 89
imp 4279 14041
imp 14042 89
imp 14043 89
all 14044
imp 14045 89
imp 4219 14046
imp 3603 89
imp 3381 14048
all 14049
spec 810 17 1830
spec 14050 5 14051
spec 14047 1 14052
mp 785 14053 1830
mp 801 1830 1830
intro 14055
intro 14056
mp 803 1830 14057
intro 14058
dne 14059
subst 3769 5 800 14060 3771
spec 817 112 13259
imp 4279 227
spec 14063 1 1830
mp 799 1830 1830
intro 14065
intro 14066
mp 803 1830 14067
intro 14068
dne 14069
mp 799 14064 14070
mp 227 14062 14071
mp 945 14072 1830
subst 227 800 5 14061 14073
mp 392 1830 14074
intro 14075
gen 14076
mp 806 14054 14077
intro 14078
dne 14079
intro 14080
gen 14081
intro 14082
gen 14083
mp 14026 14039 14084
intro 14085
gen 14086
mp 838 14022 14087
intro 14088
+ 11182 1
= 14090 69
imp 14091 89
all 14092
imp 14093 89
= 223 11182
imp 14095 89
all 14096
imp 14097 89
= 14090 5
imp 14099 89
all 14100
imp 14101 89
imp 14102 227
imp 14098 14103
spec 2554 11182 2555
spec 14104 59 14105
= 51 11182
= 51 1
imp 14108 227
spec 110 51 1830
spec 14109 11182 14110
= 1 11182
refl 11182
law 14113
subst 14112 11182 51 11197 14114
mp 14107 14111 14115
mp 14098 14106 14116
= 14090 148
imp 14118 89
all 14119
imp 14120 89
imp 227 14121
imp 501 14122
= 8598 3055
imp 14124 89
all 14125
imp 14126 89
imp 108 14127
imp 945 14128
all 14129
spec 8613 5 8614
spec 14130 51 14131
spec 14123 1 14132
mp 392 14133 1830
mp 227 14134 1830
mp 14094 14117 14135
intro 14136
intro 14137
gen 14138
gen 14139
mp 819 14089 14140
intro 14141
imp 4285 89
= 112 3597
imp 14144 89
imp 4331 14145
imp 14146 89
imp 14147 89
all 14148
imp 14149 89
s 12258
= 7 14151
imp 14152 89
all 14153
imp 14154 89
* 1 14151
+ 14156 5
= 112 14157
imp 14158 89
all 14159
imp 14160 89
imp 14161 89
imp 14155 14162
imp 14163 89
imp 14164 89
all 14165
imp 6242 89
all 14167
imp 14168 89
all 14169
spec 748 5 1830
spec 14170 1 14171
spec 746 112 14172
= 127 3650
imp 14174 89
imp 4452 14175
imp 14176 89
imp 14177 89
all 14178
imp 14179 89
spec 14178 1 1830
= 127 239
imp 14182 89
all 14183
imp 14184 89
imp 14185 89
imp 237 14186
imp 14187 89
= 400 258
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
imp 256 14193
imp 14194 89
= 400 521
imp 14196 89
all 14197
imp 14198 89
imp 14199 89
imp 520 14200
imp 14201 89
imp 14195 14202
imp 1597 14203
all 14204
all 14205
= 169 1602
imp 14207 89
all 14208
imp 14209 89
+ 1607 17
= 127 14211
imp 14212 89
all 14213
imp 14214 89
imp 14215 89
imp 14210 14216
imp 14217 89
imp 14218 89
imp 14206 14219
imp 14220 89
imp 14221 89
imp 14188 14222
imp 14223 89
imp 14224 89
all 14225
imp 14226 89
spec 4329 17 1830
= 231 6311
imp 14229 89
all 14230
imp 14231 89
+ 6316 51
= 112 14233
imp 14234 89
all 14235
imp 14236 89
imp 14237 89
imp 14232 14238
imp 14239 89
* 270 127
s 14241
= 408 14242
imp 14243 89
all 14244
imp 14245 89
* 1 14242
+ 14247 406
= 266 14248
imp 14249 89
all 14250
imp 14251 89
imp 14252 89
imp 14246 14253
imp 14254 89
imp 1208 14255
imp 512 14256
all 14257
all 14258
imp 14259 14165
imp 14260 89
imp 14261 89
imp 14240 14262
imp 14263 89
spec 14225 5 1830
mp 14240 1830 1830
= 335 2392
imp 14267 89
all 14268
imp 14269 89
* 1264 266
s 14271
= 516 14272
imp 14273 89
all 14274
imp 14275 89
* 1 14272
+ 14277 514
= 400 14278
imp 14279 89
all 14280
imp 14281 89
imp 14282 89
imp 14276 14283
imp 14284 89
imp 7063 14285
imp 14270 14286
* 270 400
s 14288
= 1348 14289
imp 14290 89
all 14291
imp 14292 89
* 1 14289
+ 14294 1346
= 314 14295
imp 14296 89
all 14297
imp 14298 89
imp 14299 89
imp 14293 14300
imp 14301 89
imp 1084 14302
imp 4410 14303
all 14304
spec 14305 5 1830
spec 14287 1 14306
= 1859 2331
imp 14308 89
all 14309
imp 14310 89
imp 7299 1851
imp 7551 14312
spec 2669 400 2670
spec 14313 750 14314
mp 512 14315 1830
spec 102 400 1830
mp 14311 14316 14317
mp 3607 14307 14318
mp 1208 14319 1830
intro 14320
intro 14321
gen 14322
gen 14323
mp 14259 1830 14324
mp 14164 14325 1830
intro 14326
mp 14261 14266 14327
intro 14328
mp 14264 14265 14329
intro 14330
mp 14227 14228 14331
intro 14332
mp 4331 1830 14333
* 3611 17
s 14335
= 695 14336
imp 14337 89
all 14338
imp 14339 89
* 1 14336
+ 14341 693
= 112 14342
imp 14343 89
all 14344
imp 14345 89
imp 14346 89
imp 14340 14347
imp 14348 89
= 565 14336
imp 14350 89
all 14351
imp 14352 89
+ 14341 127
= 112 14354
imp 14355 89
all 14356
imp 14357 89
imp 14358 89
imp 14353 14359
imp 14360 89
* 4293 112
s 14362
= 2258 14363
imp 14364 89
all 14365
imp 14366 89
* 1 14363
+ 14368 266
= 127 14369
imp 14370 89
all 14371
imp 14372 89
imp 14373 89
imp 14367 14374
imp 14375 89
= 7 14363
imp 14377 89
all 14378
imp 14379 89
+ 14368 5
= 127 14381
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
imp 14380 14386
imp 14387 89
imp 14388 4463
imp 14376 14389
* 4414 127
s 14391
= 169 14392
imp 14393 89
all 14394
imp 14395 89
* 1 14392
+ 14397 17
= 266 14398
imp 14399 89
all 14400
imp 14401 89
imp 14402 89
imp 14396 14403
imp 14404 89
= 7 14392
imp 14406 89
all 14407
imp 14408 89
+ 14397 5
= 266 14410
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
imp 14409 14415
imp 14416 89
imp 14417 104
imp 14405 14418
all 14419
imp 7063 104
imp 7051 14421
all 14422
all 14423
= 314 666
imp 14425 89
all 14426
imp 14427 89
imp 14428 89
imp 664 14429
imp 14430 89
= 314 678
imp 14432 89
all 14433
imp 14434 89
imp 14435 89
imp 677 14436
imp 14437 89
imp 14438 104
imp 14431 14439
all 14440
all 14441
all 14442
spec 691 17 1830
spec 14443 5 14444
spec 14424 425 14445
spec 14420 112 14446
spec 14390 3597 14447
mp 14361 14448 1830
= 2258 533
imp 14450 89
all 14451
imp 14452 89
= 2330 750
imp 14454 89
all 14455
imp 14456 89
* 750 112
s 14458
= 7 14459
imp 14460 89
all 14461
imp 14462 89
* 1 14459
+ 14464 5
= 127 14465
imp 14466 89
all 14467
imp 14468 89
imp 14469 89
imp 14463 14470
imp 14471 89
= 317 14363
imp 14473 89
all 14474
imp 14475 89
+ 14368 315
= 127 14477
imp 14478 89
all 14479
imp 14480 89
imp 14481 89
imp 14476 14482
imp 14483 89
imp 14472 14484
imp 14457 14485
imp 3607 14256
all 14487
spec 14488 127 1830
spec 14486 1 14489
spec 92 425 1830
mp 14453 14490 14491
mp 14164 14492 1830
mp 14349 14449 14493
mp 14144 14334 14494
intro 14495
mp 14147 14181 14496
intro 14497
mp 14180 1830 14498
intro 14499
gen 14500
mp 14166 14173 14501
intro 14502
dne 14503
intro 14504
mp 773 1830 1830
intro 14506
intro 14507
mp 775 1830 14508
intro 14509
dne 14510
mp 773 14505 14511
intro 14512
mp 757 1830 1830
intro 14514
intro 14515
mp 775 1830 14516
intro 14517
dne 14518
mp 757 14513 14519
intro 14520
mp 776 1830 1830
intro 14522
intro 14523
mp 778 1830 14524
intro 14525
dne 14526
mp 776 14521 14527
intro 14528
mp 778 1830 6953
intro 14530
dne 14531
mp 246 14529 14532
intro 14533
mp 779 14534 1830
mp 14150 1830 14535
intro 14536
gen 14537
mp 781 1830 14538
intro 14539
dne 14540
mp 14143 1830 14541
intro 14542
gen 14543
mp 784 1830 14544
intro 14545
dne 14546
intro 14547
gen 14548
gen 14549
gen 14550
mp 811 14142 14551
intro 14552
imp 653 89
all 14554
+ 1032 5
= 14556 17
imp 14557 89
all 14558
imp 14559 89
imp 14560 89
imp 677 14561
imp 14562 89
imp 14563 89
all 14564
imp 14565 89
* 193 5
spec 737 14567 1830
spec 14566 17 14568
imp 685 89
all 14570
imp 14571 89
spec 14570 1 1830
= 14556 266
imp 14574 89
all 14575
imp 14576 89
imp 14577 89
imp 677 14578
imp 14579 89
imp 14580 685
* 958 1
+ 14582 5
= 14583 400
imp 14584 89
all 14585
imp 14586 89
imp 14587 89
imp 6101 14588
imp 14589 89
imp 14590 6110
all 14591
= 646 314
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
imp 256 14597
imp 14598 89
= 314 258
imp 14600 89
all 14601
imp 14602 89
imp 14603 89
imp 256 14604
imp 14605 89
imp 14599 14606
all 14607
all 14608
spec 742 112 1830
spec 14609 17 14610
spec 14592 5 14611
spec 14581 1 14612
mp 653 14613 1830
mp 265 14573 14614
intro 14615
mp 14572 1830 14616
intro 14617
gen 14618
mp 14555 14569 14619
intro 14620
dne 14621
gen 14622
gen 14623
gen 14624
mp 749 14553 14625
intro 14626
mp 256 1830 1830
intro 14628
intro 14629
mp 652 1830 14630
intro 14631
dne 14632
mp 256 1830 14633
mp 650 1830 1830
intro 14635
intro 14636
mp 652 1830 14637
intro 14638
dne 14639
spec 668 1 1830
= 266 1
+ 8471 17
= 14643 42
= 1032 665
spec 66 252 1830
spec 14645 1 14646
refl 646
law 14648
subst 14644 645 257 14647 14649
= 1 14643
subst 14651 646 127 1830 14649
subst 14642 646 258 14650 14652
mp 259 14641 14653
intro 14654
mp 670 1830 14655
intro 14656
gen 14657
mp 649 14640 14658
intro 14659
dne 14660
mp 262 14634 14661
intro 14662
intro 14663
gen 14664
gen 14665
gen 14666
gen 14667
mp 743 14627 14668
intro 14669
= 631 168
imp 14671 89
all 14672
imp 14673 89
imp 14674 89
imp 630 14675
imp 14676 89
imp 14677 89
all 14678
imp 14679 89
imp 736 14680
all 14681
= 7 168
imp 14683 89
all 14684
imp 14685 89
+ 12389 5
= 14687 0
imp 14688 89
all 14689
imp 14690 89
imp 14691 89
imp 14686 14692
imp 14693 89
imp 14694 89
all 14695
imp 14696 89
ind 736
+ 58 0
= 14699 0
imp 14700 89
all 14701
imp 14702 89
imp 14703 89
imp 488 14704
imp 14705 89
spec 14695 0 1830
* 193 0
+ 14708 0
= 14709 0
spec 14701 0 1830
* 6 0
+ 14712 0
= 14713 1
mul0 193
law 14715
add0 14708
law 14717
subst 14714 14708 0 14716 14718
mp 14710 14711 14719
intro 14720
mp 14703 13205 14721
intro 14722
mp 14706 14707 14723
intro 14724
mp 14697 14698 14725
+ 602 5
= 14727 334
imp 14728 89
all 14729
imp 14730 89
imp 14731 89
imp 10684 14732
imp 14733 89
imp 14734 89
all 14735
imp 14736 89
mp 730 1830 1830
intro 14738
intro 14739
mp 732 1830 14740
intro 14741
dne 14742
+ 11797 5
= 14744 425
imp 14745 89
all 14746
imp 14747 89
imp 14748 89
imp 10771 14749
imp 14750 89
imp 14751 89
all 14752
imp 14753 89
imp 1344 89
= 6350 425
imp 14756 89
all 14757
imp 14758 89
+ 602 168
= 14760 334
imp 14761 89
all 14762
imp 14763 89
imp 14764 89
imp 14759 14765
imp 14766 89
spec 14752 6 1830
imp 11620 89
= 1265 5
imp 14770 89
all 14771
imp 14772 89
imp 14769 14773
imp 1851 14774
spec 210 6 1830
spec 14775 334 14776
mp 7711 14777 1830
mp 14755 14778 1830
mp 14759 1830 14779
+ 618 6
= 14781 168
spec 14762 1 1830
+ 426 168
= 14784 1
s 631
+ 426 17
s 14787
= 14788 193
refl 14786
law 14790
subst 14789 631 17 1830 14791
addS 618 5
law 14793
subst 14785 14786 168 14792 14794
mp 14782 14783 14795
intro 14796
mp 14764 14780 14797
intro 14798
mp 14767 14768 14799
intro 14800
mp 14754 1830 14801
intro 14802
+ 602 0
= 14804 334
imp 14805 89
all 14806
imp 14807 89
imp 14808 89
imp 8587 14809
imp 14810 89
spec 14752 0 1830
spec 488 112 1830
mp 8587 1830 14813
* 334 193
+ 14815 0
= 14816 168
spec 14806 193 1830
* 425 6
+ 14819 0
= 14820 1
+ 618 334
+ 426 425
= 14823 1
+ 64 1
+ 64 168
= 14825 14826
= 1 425
subst 2569 6 334 1830 2571
refl 334
law 14830
subst 14828 334 6 14829 14831
+ 58 6
refl 14833
law 14834
subst 14827 6 334 14832 14835
subst 14824 14781 168 14795 14836
mulS 334 1
law 14838
add0 14815
law 14840
subst 14821 14815 14822 14839 14841
subst 14821 14822 168 14837 14842
mp 14817 14818 14843
intro 14844
mp 14808 14814 14845
intro 14846
mp 14811 14812 14847
intro 14848
mp 14754 1830 14849
intro 14850
mp 14755 14803 14851
intro 14852
dne 14853
mp 14754 1830 14854
intro 14855
gen 14856
mp 729 14743 14857
intro 14858
dne 14859
intro 14860
mp 630 1830 1830
intro 14862
intro 14863
mp 732 1830 14864
intro 14865
dne 14866
mp 630 14861 14867
mp 14737 1830 14868
intro 14869
gen 14870
mp 735 1830 14871
intro 14872
dne 14873
intro 14874
gen 14875
mp 14682 14726 14876
gen 14877
mp 738 14670 14878
intro 14879
= 5 51
= 17 51
= 565 6311
imp 14883 89
all 14884
imp 14885 89
+ 6316 127
= 112 14887
imp 14888 89
all 14889
imp 14890 89
imp 14891 89
imp 14886 14892
imp 14893 89
= 112 1
imp 6324 14895
imp 14894 14896
= 169 6273
imp 14898 89
all 14899
imp 14900 89
+ 6278 17
= 127 14902
imp 14903 89
all 14904
imp 14905 89
imp 14906 89
imp 14901 14907
imp 14908 89
= 7 6273
imp 14910 89
all 14911
imp 14912 89
+ 6278 5
= 127 14914
imp 14915 89
all 14916
imp 14917 89
imp 14918 89
imp 14913 14919
imp 14920 89
imp 14921 104
imp 14909 14922
all 14923
= 400 666
imp 14925 89
all 14926
imp 14927 89
imp 14928 89
imp 664 14929
imp 14930 89
= 400 678
imp 14932 89
all 14933
imp 14934 89
imp 14935 89
imp 677 14936
imp 14937 89
imp 14938 104
imp 14931 14939
all 14940
all 14941
all 14942
spec 691 5 1830
spec 14943 1 14944
spec 689 0 14945
spec 14924 17 14946
spec 14897 51 14947
mp 347 14948 1830
mp 246 14949 1830
intro 14950
mp 347 1830 1830
intro 14952
intro 14953
mp 712 1830 14954
intro 14955
dne 14956
mp 347 14951 14957
intro 14958
mp 711 1830 1830
intro 14960
intro 14961
mp 712 1830 14962
intro 14963
dne 14964
mp 711 14959 14965
intro 14966
mp 713 1830 1830
intro 14968
intro 14969
mp 715 1830 14970
intro 14971
dne 14972
mp 713 14967 14973
intro 14974
mp 715 1830 6953
intro 14976
dne 14977
mp 246 14975 14978
intro 14979
mp 716 14980 1830
mp 14882 1830 14981
intro 14982
gen 14983
mp 718 1830 14984
intro 14985
dne 14986
mp 14881 1830 14987
intro 14988
gen 14989
mp 721 1830 14990
intro 14991
dne 14992
intro 14993
gen 14994
gen 14995
mp 726 14880 14996
intro 14997
+ 1032 17
= 14999 266
imp 15000 89
all 15001
imp 15002 89
imp 15003 89
imp 664 15004
imp 15005 89
+ 8640 112
= 15007 400
imp 15008 89
all 15009
imp 15010 89
imp 15011 89
imp 8452 15012
imp 15013 89
= 7 7804
imp 15015 89
all 15016
imp 15017 89
+ 8640 5
= 15019 400
imp 15020 89
all 15021
imp 15022 89
imp 15023 89
imp 15018 15024
imp 15025 89
imp 15026 4255
imp 15014 15027
+ 8652 17
= 15029 314
imp 15030 89
all 15031
imp 15032 89
imp 15033 89
imp 7839 15034
imp 15035 89
= 7 7835
imp 15037 89
all 15038
imp 15039 89
+ 8652 5
= 15041 314
imp 15042 89
all 15043
imp 15044 89
imp 15045 89
imp 15040 15046
imp 15047 89
imp 15048 104
imp 15036 15049
all 15050
= 619 405
imp 15052 89
all 15053
imp 15054 89
imp 15055 89
imp 617 15056
imp 15057 89
= 631 405
imp 15059 89
all 15060
imp 15061 89
imp 15062 89
imp 630 15063
imp 15064 89
imp 15065 104
imp 15058 15066
all 15067
all 15068
spec 643 127 1830
spec 15069 251 15070
spec 15051 5 15071
spec 15028 1 15072
+ 7809 5
= 400 15074
imp 15075 89
all 15076
imp 15077 89
imp 15078 89
imp 15018 15079
imp 15080 89
imp 15081 15026
+ 8674 5
= 15083 314
imp 15084 89
all 15085
imp 15086 89
imp 15087 89
imp 1075 15088
imp 15089 89
imp 1084 15090
all 15091
= 405 258
imp 15093 89
all 15094
imp 15095 89
imp 15096 89
imp 256 15097
imp 15098 89
= 646 405
imp 15100 89
all 15101
imp 15102 89
imp 15103 89
imp 256 15104
imp 15105 89
imp 15099 15106
all 15107
all 15108
spec 657 127 1830
spec 15109 112 15110
spec 15092 17 15111
spec 15082 5 15112
mp 673 15113 1830
mp 15006 15073 15114
spec 15082 1 15112
mp 685 15116 1830
mp 14580 15115 15117
intro 15118
intro 15119
gen 15120
gen 15121
gen 15122
gen 15123
gen 15124
mp 692 14998 15125
intro 15126
mp 264 1830 14630
intro 15128
dne 15129
mp 256 1830 15130
spec 15001 1 1830
= 14643 1
subst 15133 258 127 8393 14650
mp 647 15132 15134
intro 15135
mp 15003 1830 15136
intro 15137
gen 15138
mp 261 8383 15139
intro 15140
dne 15141
mp 650 15131 15142
intro 15143
intro 15144
gen 15145
gen 15146
gen 15147
gen 15148
mp 658 15127 15149
intro 15150
imp 604 89
all 15152
= 600 14787
= 9018 3882
= 127 112
imp 15155 15156
= 3861 13
= 266 5
imp 15158 15159
all 15160
spec 46 112 1830
spec 15161 17 15162
spec 15157 426 15163
+ 12258 127
= 15165 1
= 400 1
+ 11797 112
+ 12258 112
= 15168 15169
imp 456 4255
imp 121 15171
spec 214 5 1830
spec 15172 1 15173
= 335 533
imp 15175 89
all 15176
imp 15177 89
= 565 750
imp 15179 89
all 15180
imp 15181 89
+ 534 112
= 15183 400
+ 11797 127
= 15185 400
imp 15186 204
imp 15184 15187
imp 15182 15188
= 2258 2331
imp 15190 89
all 15191
imp 15192 89
+ 1601 127
= 15194 314
* 750 1
+ 15196 266
= 15197 314
imp 15198 204
imp 15195 15199
imp 15193 15200
all 15201
= 2330 2392
imp 15203 89
all 15204
imp 15205 89
+ 2332 266
= 15207 405
* 2331 1
+ 15209 17
= 15210 405
imp 15211 204
imp 15208 15212
imp 15206 15213
all 15214
all 15215
= 565 2454
imp 15217 89
all 15218
imp 15219 89
+ 2393 112
= 15221 513
* 2392 1
+ 15223 17
= 15224 513
imp 15225 204
imp 15222 15226
imp 15220 15227
all 15228
all 15229
all 15230
= 600 1345
= 603 1345
imp 15233 204
imp 15232 15234
imp 599 15235
all 15236
all 15237
all 15238
all 15239
spec 612 266 1830
spec 15240 127 15241
spec 15231 17 15242
spec 15216 112 15243
spec 15202 1 15244
spec 15189 5 15245
mp 15178 15246 1830
mp 604 15247 1830
mp 601 15248 1830
mp 108 15174 15249
= 2258 750
imp 15251 89
all 15252
imp 15253 89
= 15165 400
= 15168 400
imp 15256 456
imp 15255 15257
imp 15254 15258
= 2330 2331
imp 15260 89
all 15261
imp 15262 89
+ 1601 266
= 15264 314
+ 15196 127
= 15266 314
imp 15267 204
imp 15265 15268
imp 15263 15269
all 15270
= 6700 2392
imp 15272 89
all 15273
imp 15274 89
+ 2332 400
= 15276 405
imp 15277 15212
imp 15275 15278
all 15279
all 15280
spec 15231 112 15242
spec 15281 17 15282
spec 15271 5 15283
spec 15259 1 15284
mp 599 15285 1830
mp 601 15286 1830
mp 604 15287 1830
mp 204 15250 15288
subst 3769 5 1 15289 3771
subst 2928 1 5 15290 2930
refl 14787
law 15292
subst 15170 5 1 15291 15293
= 1 15183
refl 603
law 15296
subst 15295 603 266 1830 15297
subst 15167 603 14787 15294 15298
subst 15166 266 14787 15299 1830
mp 15154 15164 15300
mp 4462 1830 15301
intro 15302
gen 15303
mp 15153 1830 15304
intro 15305
dne 15306
mp 37 1830 15307
intro 15308
gen 15309
mp 622 1830 15310
intro 15311
dne 15312
intro 15313
mp 635 1830 1830
intro 15315
intro 15316
mp 637 1830 15317
intro 15318
dne 15319
mp 635 15314 15320
intro 15321
mp 637 1830 14864
intro 15323
dne 15324
mp 630 15322 15325
intro 15326
mp 638 15327 1830
intro 15328
mp 623 1830 1830
intro 15330
intro 15331
mp 625 1830 15332
intro 15333
dne 15334
mp 623 15329 15335
intro 15336
mp 617 1830 1830
intro 15338
intro 15339
mp 625 1830 15340
intro 15341
dne 15342
mp 617 15337 15343
intro 15344
mp 626 15345 1830
intro 15346
intro 15347
gen 15348
gen 15349
gen 15350
gen 15351
mp 644 15151 15352
intro 15353
s 15165
+ 15355 1
= 15356 15165
imp 15357 89
all 15358
imp 15359 89
spec 181 600 1830
+ 15183 1
= 15362 15165
imp 15363 89
all 15364
imp 15365 89
= 15356 15183
imp 15367 89
all 15368
imp 15369 89
+ 14458 266
s 15371
+ 15372 1
+ 13984 127
= 15373 15374
imp 15375 89
all 15376
imp 15377 89
+ 15374 1
= 15379 5
imp 15380 89
all 15381
imp 15382 89
= 15373 5
imp 15384 89
all 15385
imp 15386 89
imp 15383 15387
imp 15378 15388
* 2331 127
+ 15390 400
s 15391
+ 15392 1
= 15393 17
imp 15394 89
all 15395
imp 15396 89
= 15393 5
imp 15398 89
all 15399
imp 15400 89
imp 108 15401
imp 15397 15402
all 15403
s 600
spec 125 15405 1830
spec 15404 603 15406
spec 15389 600 15407
+ 12258 533
+ 15409 1
= 15410 15183
imp 15411 89
all 15412
imp 15413 89
= 15356 15409
imp 15415 89
all 15416
imp 15417 89
+ 14458 750
= 15373 15419
imp 15420 89
all 15421
imp 15422 89
+ 15419 1
= 15424 5
imp 15425 89
all 15426
imp 15427 89
imp 15428 15387
imp 15423 15429
spec 15404 14823 15406
spec 15430 603 15431
+ 12258 425
+ 15433 1
= 15434 15409
imp 15435 89
all 15436
imp 15437 89
= 15356 15433
imp 15439 89
all 15440
imp 15441 89
+ 14458 533
= 15373 15443
imp 15444 89
all 15445
imp 15446 89
+ 15443 1
= 15448 5
imp 15449 89
all 15450
imp 15451 89
imp 15452 15387
imp 15447 15453
+ 426 334
spec 15404 15455 15406
spec 15454 14823 15456
= 15405 15455
= 15355 1
imp 15459 15387
spec 110 15405 1830
spec 15460 15455 15461
= 1 15433
addS 426 112
law 15464
refl 15455
law 15466
subst 15463 15455 15405 15465 15467
mp 15458 15462 15468
mp 15442 15457 15469
+ 12258 1
= 15471 12258
imp 15472 89
all 15473
imp 15474 89
+ 14458 1
= 15476 14458
imp 15477 89
all 15478
imp 15479 89
+ 14458 5
= 15448 15481
imp 15482 89
all 15483
imp 15484 89
imp 2266 15485
imp 15480 15486
+ 15390 1
= 15488 15390
imp 15489 89
all 15490
imp 15491 89
+ 15390 17
+ 15493 1
+ 15390 5
= 15494 15495
imp 15496 89
all 15497
imp 15498 89
imp 108 15499
imp 15492 15500
all 15501
+ 6814 1
= 15503 112
imp 15504 89
all 15505
imp 15506 89
+ 6814 17
+ 15508 1
= 15509 135
imp 15510 89
all 15511
imp 15512 89
imp 108 15513
imp 15507 15514
all 15515
all 15516
spec 144 426 1830
spec 15517 426 15518
spec 15502 334 15519
spec 15487 425 15520
spec 92 426 1830
mp 15475 15521 15522
mp 599 15523 1830
mp 15438 15470 15524
mp 15418 15432 15525
+ 534 1
= 15527 15183
imp 15528 89
all 15529
imp 15530 89
= 15410 534
imp 15532 89
all 15533
imp 15534 89
= 15424 13984
imp 15536 89
all 15537
imp 15538 89
= 13985 5
imp 15540 89
all 15541
imp 15542 89
imp 15543 15428
imp 15539 15544
+ 15390 2331
+ 15546 1
= 15547 17
imp 15548 89
all 15549
imp 15550 89
= 15547 5
imp 15552 89
all 15553
imp 15554 89
imp 108 15555
imp 15551 15556
all 15557
spec 125 14823 1830
spec 15558 602 15559
spec 15545 603 15560
* 533 168
+ 15562 1
= 15563 534
imp 15564 89
all 15565
imp 15566 89
= 15410 15562
imp 15568 89
all 15569
imp 15570 89
* 750 334
= 15424 15572
imp 15573 89
all 15574
imp 15575 89
+ 15572 1
= 15577 5
imp 15578 89
all 15579
imp 15580 89
imp 15581 15428
imp 15576 15582
spec 15558 14819 15559
spec 15583 602 15584
= 14823 14819
= 15409 1
imp 15587 15428
spec 110 14823 1830
spec 15588 14819 15589
= 1 15562
mulS 425 5
law 15592
refl 14819
law 15594
subst 15591 14819 14823 15593 15595
mp 15586 15590 15596
mp 15571 15585 15597
= 15577 1601
imp 15599 89
all 15600
imp 15601 89
imp 1851 15602
imp 14457 15603
= 6700 2331
imp 15605 89
all 15606
imp 15607 89
= 13998 2332
imp 15609 89
all 15610
imp 15611 89
imp 108 15612
imp 15608 15613
all 15614
= 6713 112
imp 15616 89
all 15617
imp 15618 89
* 2392 17
+ 15620 1
= 15621 148
imp 15622 89
all 15623
imp 15624 89
imp 108 15625
imp 15619 15626
all 15627
all 15628
spec 157 425 1830
spec 15629 425 15630
spec 15615 6 15631
spec 15604 1 15632
mp 14453 15633 14491
mp 186 15634 1830
mp 15567 15598 15635
mp 15535 15561 15636
= 603 603
spec 15529 17 1830
mp 15638 15639 15297
intro 15640
mp 15531 15637 15641
mp 15414 15526 15642
mp 15370 15408 15643
= 603 600
= 15183 1
imp 15646 15383
spec 110 603 1830
spec 15647 600 15648
= 1 15165
refl 600
law 15651
subst 15650 600 266 1830 15652
subst 15646 266 600 15653 1830
mp 15645 15649 15654
mp 15366 15644 15655
mp 15360 15361 15656
intro 15657
imp 204 89
spec 220 5 5103
mp 15659 15660 1830
mp 186 15658 15661
intro 15662
dne 15663
intro 15664
intro 15665
intro 15666
gen 15667
gen 15668
gen 15669
gen 15670
gen 15671
gen 15672
mp 613 15354 15673
intro 15674
mp 506 1830 5231
= 113 0
imp 15677 89
all 15678
imp 15679 89
imp 1117 227
imp 945 15681
spec 2554 17 2555
spec 15682 0 15683
mp 501 15684 1830
imp 14895 1117
spec 110 17 1830
spec 15686 0 15687
mp 507 15688 1830
mp 15680 15685 15689
mp 1302 5400 15690
intro 15691
dne 15692
intro 15693
mp 508 1830 15694
spec 576 1 1830
mp 461 5059 1830
intro 15697
mp 464 5259 15698
intro 15699
mp 467 15696 15700
intro 15701
intro 15702
intro 15703
mp 580 15695 15704
intro 15705
mp 583 15676 15706
intro 15707
intro 15708
intro 15709
intro 15710
intro 15711
intro 15712
gen 15713
gen 15714
gen 15715
gen 15716
mp 595 15675 15717
intro 15718
mp 186 1830 15661
intro 15720
dne 15721
intro 15722
gen 15723
gen 15724
mp 493 15719 15725
intro 15726
imp 97 488
spec 175 0 1830
spec 15728 1 15729
mp 97 15730 4713
gen 15731
mp 489 15727 15732
intro 15733
mp 475 1830 1830
intro 15735
intro 15736
mp 477 1830 15737
intro 15738
dne 15739
mp 472 1830 1830
intro 15741
intro 15742
mp 474 15740 15743
intro 15744
dne 15745
mp 388 15746 1830
mp 392 15747 1830
intro 15748
intro 15749
intro 15750
gen 15751
gen 15752
gen 15753
mp 484 15734 15754
intro 15755
imp 711 290
imp 15757 89
imp 15758 89
imp 246 15759
imp 15760 89
imp 15761 89
all 15762
imp 15763 89
imp 15764 89
all 15765
imp 15766 89
= 7 6310
imp 15768 89
all 15769
imp 15770 89
imp 15771 89
imp 227 15772
imp 15773 89
imp 15774 89
imp 15767 15775
imp 15776 89
spec 371 51 1830
spec 301 5 1830
mp 15767 1830 15779
= 1 6310
refl 232
law 15782
subst 15781 232 5 10475 15783
subst 186 5 232 15784 1830
mp 15771 7670 15785
intro 15786
mp 15774 15780 15787
intro 15788
mp 15777 15778 15789
intro 15790
intro 15791
intro 15792
mp 375 5389 15793
intro 15794
mp 378 5173 15795
intro 15796
intro 15797
gen 15798
gen 15799
mp 384 15756 15800
intro 15801
= 51 239
imp 15803 89
all 15804
imp 15805 89
imp 15806 89
imp 237 15807
imp 15808 89
= 51 258
imp 15810 89
all 15811
imp 15812 89
imp 15813 89
imp 256 15814
imp 15815 89
s 457
+ 15817 1
= 15818 272
imp 15819 89
all 15820
imp 15821 89
+ 277 457
= 51 15823
imp 15824 89
all 15825
imp 15826 89
imp 15827 89
imp 15822 15828
imp 15829 89
imp 15816 15830
imp 250 15831
all 15832
all 15833
imp 15809 89
imp 15834 15835
imp 15836 89
imp 15837 89
imp 15809 15838
imp 15839 89
imp 15840 89
all 15841
imp 15842 89
spec 299 51 1830
s 11182
= 231 15845
imp 15846 89
all 15847
imp 15848 89
* 1 15845
+ 15850 51
= 51 15851
imp 15852 89
all 15853
imp 15854 89
imp 15855 89
imp 15849 15856
imp 15857 89
* 168 51
s 15859
= 7 15860
imp 15861 89
all 15862
imp 15863 89
* 1 15860
+ 15865 5
= 51 15866
imp 15867 89
all 15868
imp 15869 89
imp 15870 89
imp 15864 15871
imp 15872 89
+ 13830 1
* 270 51
s 15875
= 15874 15876
imp 15877 89
all 15878
imp 15879 89
* 1 15876
+ 15881 360
= 51 15882
imp 15883 89
all 15884
imp 15885 89
imp 15886 89
imp 15880 15887
imp 15888 89
imp 15873 15889
imp 250 15890
all 15891
all 15892
imp 15858 89
imp 15893 15894
imp 15895 89
imp 15896 89
imp 15858 15897
imp 15898 89
spec 15841 51 1830
+ 230 0
= 15901 15845
spec 15847 0 1830
= 15901 1
+ 51 51
= 1 15845
= 15845 1
= 1 15905
= 15905 1
+ 51 0
s 15910
= 15911 193
add0 51
law 15913
refl 15911
law 15915
subst 15912 15910 51 15914 15916
addS 51 0
law 15918
subst 15909 15911 230 15917 15919
refl 15905
law 15921
subst 15908 15905 230 15920 15922
= 15845 193
refl 15845
law 15925
subst 15924 11182 51 11197 15926
subst 15907 230 15905 15923 15927
subst 15906 15845 15905 15928 15926
+ 15905 0
add0 15905
law 15931
= 15901 11655
refl 15901
law 15934
subst 15933 230 15905 15923 15935
subst 15904 15930 15905 15932 15936
subst 15904 15905 15845 15929 15937
mp 15902 15903 15938
intro 15939
mp 15849 1830 15940
* 0 15845
+ 15942 51
= 51 15943
spec 15853 0 1830
= 1 15943
= 15943 1
+ 0 51
spec 3 51 1830
= 15943 11650
= 15942 1
* 0 15905
spec 49 15905 1830
= 15942 48
refl 15942
law 15955
subst 15954 15845 15905 15928 15956
subst 15951 15952 0 15953 15957
refl 15943
law 15959
subst 15950 15942 0 15958 15960
subst 15947 15948 51 15949 15961
subst 15946 15943 51 15962 15960
mp 15944 15945 15963
intro 15964
mp 15855 15941 15965
intro 15966
mp 15858 1830 15967
mp 15893 1830 7761
mp 15858 15969 15967
intro 15970
mp 15896 15968 15971
intro 15972
mp 15899 15900 15973
intro 15974
mp 15843 15844 15975
intro 15976
gen 15977
mp 302 15802 15978
intro 15979
mp 227 2918 1830
mp 2914 15981 2931
intro 15982
mp 192 5288 15983
intro 15984
gen 15985
mp 229 15980 15986
intro 15987
imp 2928 89
spec 209 5 10888
imp 914 456
spec 206 5 1830
spec 15991 1 15992
mp 200 15993 1830
mp 204 15990 15994
spec 13393 1 13394
subst 2928 1 5 1830 2930
mp 104 15996 15997
mp 108 1830 15998
intro 15999
mp 15989 15995 16000
intro 16001
gen 16002
gen 16003
mp 222 15988 16004
intro 16005
spec 2669 1 2670
spec 10661 5 16007
spec 6638 1 6639
mp 108 16009 1830
mp 187 16010 1830
mp 186 16008 16011
mp 204 16012 1830
mp 2659 2660 16013
intro 16014
dne 16015
intro 16016
intro 16017
gen 16018
gen 16019
mp 215 16006 16020
intro 16021
spec 840 1 1830
+ 425 5
= 16024 1
= 1 133
refl 135
law 16027
subst 16026 135 17 1830 16028
subst 2674 17 135 16029 2686
= 16024 128
+ 51 3882
+ 112 193
+ 127 6
= 1 16034
= 16034 1
+ 127 9230
= 16037 1
+ 51 3935
= 16039 223
spec 9460 1 9461
refl 3914
law 16042
subst 16040 113 3882 16041 16043
+ 127 223
+ 51 128
= 16045 16046
spec 9472 51 9473
spec 16047 1 16048
subst 16038 3914 16032 16044 16049
= 16034 128
refl 16033
law 16052
subst 16051 193 223 11669 16053
subst 16036 3913 16032 16050 16054
subst 16035 16033 16032 16055 16053
+ 3855 1
+ 3911 5
= 16058 1
+ 3911 1
= 16060 16046
spec 11057 112 11058
spec 16061 1 16062
subst 16059 3914 16032 16044 16063
= 16024 13
refl 335
law 16066
subst 16065 334 3855 10062 16067
subst 16025 16057 16032 16064 16068
subst 16025 16032 16033 16056 16069
subst 16031 193 5 5306 16070
subst 16025 135 17 16030 16071
mp 10656 16023 16072
intro 16073
mp 842 1830 16074
intro 16075
gen 16076
mp 196 5289 16077
intro 16078
dne 16079
mp 10659 1830 16080
intro 16081
= 112 113
subst 16083 0 1 2931 3577
subst 14895 25 5 1830 16084
mp 37 1830 16085
intro 16086
dne 16087
mp 10659 1830 16088
intro 16089
mp 192 16082 16090
intro 16091
dne 16092
mp 10659 1830 16093
intro 16094
gen 16095
mp 107 1830 16096
intro 16097
dne 16098
intro 16099
intro 16100
gen 16101
gen 16102
mp 211 16022 16103
intro 16104
= 8 168
imp 16106 89
all 16107
imp 16108 89
imp 490 16109
all 16110
imp 206 16111
all 16112
imp 97 89
imp 16114 1306
all 16115
ind 206
mp 97 1830 4713
intro 16118
dne 16119
intro 16120
gen 16121
mp 16116 16117 16122
= 25 334
imp 16124 89
all 16125
imp 16126 89
imp 5333 564
spec 16128 1 1830
mp 121 2279 1830
subst 2173 193 5 5306 16130
mp 10659 1830 16131
intro 16132
mp 914 16129 16133
mp 456 5038 16134
subst 5567 193 5 5306 16135
mp 16127 1830 16136
intro 16137
gen 16138
mp 196 5289 16139
intro 16140
dne 16141
mp 16109 1830 16142
intro 16143
spec 97 6 1830
subst 1263 0 1 2931 16145
mp 16109 1830 16146
intro 16147
mp 192 16144 16148
intro 16149
dne 16150
intro 16151
gen 16152
intro 16153
gen 16154
mp 16113 16123 16155
mp 207 16105 16156
intro 16157
= 193 0
imp 16159 89
= 6 193
imp 16161 89
all 16162
imp 16163 89
imp 16160 16164
imp 198 16165
all 16166
imp 307 89
= 0 193
imp 16169 89
all 16170
imp 16171 89
imp 16168 16172
ind 198
mp 307 1830 4716
intro 16175
dne 16176
intro 16177
mp 16173 16174 16178
= 193 193
spec 16162 1 1830
refl 193
law 16182
mp 16180 16181 16183
intro 16184
intro 16185
intro 16186
gen 16187
mp 16167 16179 16188
mp 199 16158 16189
intro 16190
mp 186 16008 1830
spec 110 1 1830
spec 109 5 16193
subst 3769 5 1 1830 3771
mp 2928 16194 16195
mp 204 16192 16196
mp 2659 2660 16197
intro 16198
intro 16199
gen 16200
gen 16201
mp 190 16191 16202
intro 16203
nz 1
law 16205
+ 5 193
= 16207 11625
+ 1 6
= 16209 11655
imp 16210 1254
+ 1 168
= 16212 13
= 168 5
imp 16213 16214
all 16215
spec 46 193 1830
spec 16216 0 16217
spec 16211 5 16218
+ 17 6
= 16220 1
= 1 3570
refl 11625
law 16223
subst 16222 11625 5 11629 16224
subst 11605 5 11625 16225 1830
+ 17 9230
= 16227 1
+ 17 223
= 16229 11614
spec 9314 51 9315
spec 16230 1 16231
subst 16228 10517 11602 11612 16232
= 16220 25
refl 16207
law 16235
subst 16234 193 223 11669 16236
subst 16221 10516 11602 16233 16237
subst 16221 11602 7 11644 16238
subst 16221 7 11625 16226 16239
mp 16208 16219 16240
mp 16159 16206 16241
mp 89 1830 16242
intro 16243
gen 16244
mp 179 1830 16245
intro 16246
dne 16247
intro 16248
gen 16249
mp 182 16204 16250
intro 16251
spec 13498 1 1830
+ 334 5
= 16254 193
= 1 135
refl 25
law 16257
subst 16256 25 5 1830 16258
subst 3769 5 25 16259 3771
= 16254 1
+ 51 42
s 25
s 135
= 1 16264
= 16264 1
+ 42 51
+ 5 112
+ 16268 51
= 16269 1
+ 1 3853
spec 10518 17 10520
+ 1 3881
+ 5 3886
= 16274 8
refl 16273
law 16276
subst 16275 3881 3853 3885 16277
+ 16268 1
= 16279 9312
spec 22 17 9014
spec 16280 51 16281
subst 16270 16273 16271 16278 16282
subst 16270 16271 16262 16272 16283
s 42
= 1 16269
+ 42 0
s 16287
+ 16268 0
s 16289
= 16290 193
add0 42
law 16292
refl 16288
law 16294
subst 16291 16287 42 16293 16295
addS 42 0
law 16297
subst 16270 16288 16285 16296 16298
refl 16267
law 16300
subst 16286 16267 16285 16299 16301
= 16264 193
spec 3883 1 3884
refl 16263
law 16305
subst 16303 25 42 16304 16306
subst 16266 16285 16267 16302 16307
subst 16266 16267 16262 16284 16308
subst 16265 16263 16262 16309 16306
+ 3855 5
= 16311 1
+ 51 135
= 16313 223
refl 11614
law 16315
subst 16314 25 42 16304 16316
= 16057 3914
spec 11057 17 11058
spec 16318 1 16319
subst 16312 11614 16262 16317 16320
= 16254 13
refl 169
law 16323
subst 16322 168 3853 3901 16324
subst 16261 11613 16262 16321 16325
subst 16261 16262 16263 16310 16326
subst 16255 25 5 16260 16327
mp 170 16253 16328
intro 16329
mp 13500 1830 16330
intro 16331
gen 16332
mp 107 1830 16333
intro 16334
dne 16335
intro 16336
gen 16337
gen 16338
mp 176 16252 16339
intro 16340
spec 130 1 1830
+ 113 5
= 16343 18
= 3936 113
= 3935 112
imp 16345 16346
= 7215 8
= 7214 5
imp 16348 16349
all 16350
spec 40 113 1830
spec 16351 17 16352
spec 16347 5 16353
+ 3935 17
= 16355 1
+ 1 16268
+ 133 5
= 1 16358
= 16358 1
+ 3848 5
= 16361 1
+ 5 3882
spec 32 112 9330
+ 17 3935
= 16365 25
refl 9312
law 16367
subst 16366 113 3882 16041 16368
+ 3848 1
+ 17 128
= 16370 16371
spec 8971 112 8972
spec 16372 1 16373
subst 16362 9312 16363 16369 16374
subst 16362 16363 16357 16364 16375
= 16358 13
spec 9460 5 9461
refl 159
law 16379
subst 16377 135 16268 16378 16380
subst 16360 16279 16357 16376 16381
subst 16359 159 16357 16382 16380
+ 3882 5
+ 5 127
+ 16385 17
= 16386 1
+ 1 135
+ 5 133
= 16389 8
refl 16388
law 16391
subst 16390 135 16268 16378 16392
+ 16385 1
= 16394 3917
spec 22 112 9014
spec 16395 5 16396
subst 16387 16388 16357 16393 16397
= 16355 42
refl 16343
law 16400
subst 16399 113 3882 16041 16401
subst 16356 16384 16357 16398 16402
subst 16356 16357 159 16383 16403
subst 16356 159 18 1830 16404
mp 16344 16354 16405
mp 114 16342 16406
intro 16407
mp 132 1830 16408
intro 16409
gen 16410
mp 162 1830 16411
intro 16412
dne 16413
intro 16414
gen 16415
gen 16416
gen 16417
mp 167 16341 16418
intro 16419
= 13900 146
imp 16421 89
all 16422
imp 16423 89
= 13912 1555
imp 16425 89
all 16426
imp 16427 89
+ 360 2953
+ 1555 16429
= 16430 146
spec 16426 16429 1830
+ 6136 64
+ 3695 16433
= 16434 800
= 1 8858
refl 1037
law 16437
subst 16436 1037 127 1830 16438
subst 8390 127 1037 16439 8392
* 8858 5
+ 6136 16441
+ 3695 16442
* 8858 1
= 16443 16444
= 1 3935
refl 113
law 16447
subst 16446 113 17 1830 16448
subst 2674 17 113 16449 2686
= 16443 1
+ 360 1219
+ 3597 16452
+ 64 16453
* 1037 113
* 8858 3935
= 1 16456
= 16456 1
+ 5 266
* 16459 3882
+ 17 400
* 16461 16385
= 16462 1
+ 64 360
+ 3597 1219
+ 16464 16465
+ 1307 6136
+ 693 6044
+ 16467 16468
= 16469 1
+ 360 16465
+ 64 16471
+ 6136 16468
+ 1307 16473
= 16474 9725
+ 6136 8941
+ 693 11042
= 16476 16477
spec 12077 3597 12078
spec 16478 1219 16479
refl 16472
law 16481
subst 16475 16471 16453 16480 16482
+ 16467 1
+ 1307 11042
= 16484 16485
spec 9835 360 9836
spec 16486 16465 16487
subst 16470 16472 16454 16483 16488
* 5 3882
* 266 3882
+ 16490 16491
* 17 16385
* 400 16385
+ 16493 16494
= 16495 1
+ 16464 16491
+ 16467 16494
= 16498 16484
= 16494 1
+ 2958 1555
+ 9537 3695
= 16502 1
+ 3597 1555
+ 693 3695
= 16505 8941
spec 9544 112 9545
refl 16504
law 16508
subst 16506 1555 1219 16507 16509
+ 1 3695
= 16502 16511
refl 16501
law 16513
subst 16512 2958 3597 9546 16514
subst 16503 16504 16465 16510 16515
* 400 8
+ 9537 9543
= 16517 16518
* 314 8
* 314 5
+ 16521 12221
= 16520 16522
all 16523
spec 74 266 1830
spec 16524 1 16525
spec 16519 112 16526
subst 16500 16501 16465 16516 16527
refl 16497
law 16529
subst 16499 16491 16465 16528 16530
+ 1 16494
= 16495 16532
= 16493 1
+ 59 360
+ 69 6136
= 16536 11914
refl 16535
law 16538
subst 16537 59 64 11102 16539
spec 9083 1 9084
spec 72 112 16541
subst 16534 16535 16464 16540 16542
refl 16492
law 16544
subst 16533 16490 16464 16543 16545
subst 16496 16497 16466 16531 16546
* 16461 1
+ 70 9543
= 16548 16549
* 135 1
+ 884 59
= 16551 16552
all 16553
spec 80 5 1830
spec 16554 266 16555
spec 16550 3882 16556
subst 16463 16492 16466 16547 16557
subst 16463 16466 16454 16489 16558
* 16459 113
* 16461 3935
= 16561 16548
refl 16560
law 16563
subst 16562 113 3882 16041 16564
* 1 3935
= 16456 16566
spec 9175 5 9176
refl 16455
law 16569
subst 16567 1037 16459 16568 16570
subst 16458 16560 16460 16565 16571
subst 16458 16460 16454 16559 16572
subst 16457 16455 16454 16573 16570
+ 3597 360
+ 64 16575
+ 1219 16576
+ 693 6136
+ 1307 16578
+ 6044 16579
= 16580 1
+ 1219 16575
+ 64 16582
+ 6044 16578
+ 1307 16584
= 16585 9725
= 16584 1
+ 1219 360
+ 3597 16588
+ 6044 6136
+ 693 16590
= 16591 8941
+ 6044 1
+ 1 6044
= 16593 16594
spec 15 1219 1830
spec 16595 360 16596
refl 16589
law 16598
subst 16592 16588 16452 16597 16599
+ 6044 8941
+ 693 16593
= 16601 16602
+ 6071 8
+ 6071 1
+ 5 16605
= 16604 16606
all 16607
spec 34 1219 1830
spec 16608 3597 16609
spec 16603 360 16610
subst 16587 16589 16453 16600 16611
refl 16583
law 16613
subst 16586 16582 16453 16612 16614
+ 6044 9725
+ 1307 16593
= 16616 16617
spec 16608 64 16609
spec 16618 16575 16619
subst 16581 16583 16454 16615 16620
* 1037 1
+ 360 16622
+ 1219 16623
+ 6044 16442
= 16625 16593
= 16442 1
+ 64 3597
+ 360 16628
+ 1307 693
+ 6136 16630
= 16631 1
+ 360 3597
+ 64 16633
+ 6136 693
+ 1307 16635
= 16636 9725
spec 11915 3597 11916
refl 16634
law 16639
subst 16637 16633 16575 16638 16640
+ 6136 9725
= 16642 16485
spec 12077 64 12078
spec 16643 3597 16644
subst 16632 16634 16576 16641 16645
= 16442 11042
= 16441 1
* 16459 1
* 16461 5
= 16650 1
+ 59 2958
+ 69 9537
= 16653 1
+ 64 2958
+ 1307 9537
= 16656 9725
refl 16655
law 16658
subst 16657 2958 3597 9546 16659
= 16653 9550
refl 16652
law 16662
subst 16661 59 64 11102 16663
subst 16654 16655 16628 16660 16664
spec 16550 1 16556
subst 16651 16652 16628 16665 16666
= 16441 64
refl 16622
law 16669
subst 16668 1037 16459 16568 16670
subst 16648 16649 16628 16667 16671
refl 16623
law 16673
subst 16647 16622 16628 16672 16674
subst 16627 16629 16576 16646 16675
refl 16624
law 16677
subst 16626 16623 16576 16676 16678
+ 1 16442
= 16443 16680
+ 1555 16623
refl 16682
law 16683
subst 16681 1555 1219 16507 16684
subst 16451 16624 16577 16679 16685
subst 16451 16577 16454 16621 16686
subst 16451 16454 16455 16574 16687
subst 16445 113 17 16450 16688
subst 16435 1037 127 16440 16689
mp 16431 16432 16690
intro 16691
mp 16428 1830 16692
intro 16693
gen 16694
mp 116 1830 16695
intro 16696
dne 16697
mp 16424 1830 16698
intro 16699
gen 16700
mp 131 1830 16701
intro 16702
dne 16703
intro 16704
intro 16705
gen 16706
gen 16707
gen 16708
gen 16709
mp 158 16420 16710
intro 16711
+ 3845 1
= 16713 133
imp 16714 89
all 16715
imp 16716 89
+ 1558 1
= 16718 3845
imp 16719 89
all 16720
imp 16721 89
+ 3845 8
= 16723 133
spec 16720 8 1830
+ 1558 18
= 16726 3882
+ 8858 1
= 16726 16728
= 16726 1
+ 5 3908
+ 1 16731
+ 1037 113
+ 8858 3935
= 1 16734
= 16734 1
+ 16459 3882
+ 16461 16385
= 16738 1
+ 1 3908
+ 5 16740
spec 32 3908 9330
+ 266 3882
+ 5 16743
+ 400 16385
+ 17 16745
= 16746 25
= 16745 1
+ 1 3845
+ 5 1558
= 16750 8
spec 9175 112 9176
refl 16749
law 16753
subst 16751 3845 3908 16752 16754
+ 314 8
+ 5 1859
= 16756 16757
all 16758
spec 34 266 1830
spec 16759 1 16760
spec 3873 112 16761
subst 16748 16749 16740 16755 16762
refl 16744
law 16764
subst 16747 16743 16740 16763 16765
+ 16461 1
+ 17 1704
= 16767 16768
spec 8971 266 8972
spec 16769 3882 16770
subst 16739 16744 16741 16766 16771
subst 16739 16741 16732 16742 16772
+ 16459 113
+ 16461 3935
= 16775 16767
refl 16774
law 16777
subst 16776 113 3882 16041 16778
+ 1 3935
= 16734 16780
refl 16733
law 16782
subst 16781 1037 16459 16568 16783
subst 16736 16774 16737 16779 16784
subst 16736 16737 16732 16773 16785
subst 16735 16733 16732 16786 16783
+ 3908 13
+ 127 400
+ 16789 9024
= 16790 1
+ 1 16459
+ 112 16792
+ 5 16461
+ 127 16794
= 16795 1
+ 112 16459
+ 1 16797
+ 127 16461
+ 5 16799
= 16800 8
+ 127 25
= 16802 16371
spec 9472 5 9473
spec 16803 266 16804
refl 16798
law 16806
subst 16801 16797 16731 16805 16807
spec 3918 16459 9480
subst 16796 16798 16732 16808 16809
+ 266 13
+ 112 16811
+ 400 9024
+ 127 16813
= 16814 128
= 16813 1
+ 1 1037
+ 5 8858
= 16818 8
refl 16817
law 16820
subst 16819 1037 16459 16568 16821
spec 3873 5 16761
subst 16816 16817 16792 16822 16823
refl 16812
law 16825
subst 16815 16811 16792 16824 16826
+ 16789 1
+ 127 1704
= 16828 16829
+ 1037 1
= 16831 9469
all 16832
spec 23 112 1830
spec 16833 266 16834
spec 16830 13 16835
subst 16791 16812 16793 16827 16836
subst 16791 16793 16732 16810 16837
+ 3908 8
+ 16789 18
= 16840 16828
refl 16839
law 16842
subst 16841 8 13 9272 16843
+ 1 18
= 16726 16845
refl 16723
law 16847
subst 16846 3845 3908 16752 16848
subst 16730 16839 16788 16844 16849
subst 16730 16788 16732 16838 16850
subst 16730 16732 16733 16787 16851
subst 16729 113 17 16450 16852
subst 16727 1037 127 16440 16853
mp 16724 16725 16854
intro 16855
mp 16722 1830 16856
intro 16857
gen 16858
mp 116 1830 16859
intro 16860
dne 16861
mp 16717 1830 16862
intro 16863
gen 16864
mp 131 1830 16865
intro 16866
dne 16867
intro 16868
intro 16869
gen 16870
gen 16871
gen 16872
gen 16873
mp 145 16712 16874
intro 16875
= 3916 17
spec 2320 8 1830
+ 266 18
= 16879 1
= 16879 13
= 1 7214
subst 16882 3935 112 1830 7348
subst 5033 112 3935 16883 5035
+ 1 16385
+ 7214 5
= 1 16886
= 16886 1
+ 7516 5
= 16889 1
+ 5 9018
spec 32 127 9330
+ 17 1037
= 16893 25
spec 3862 1 3863
refl 3917
law 16896
subst 16894 128 9018 16895 16897
+ 7516 1
+ 17 1380
= 16899 16900
spec 8971 127 8972
spec 16901 1 16902
subst 16890 3917 16891 16898 16903
subst 16890 16891 16885 16892 16904
= 16886 13
spec 3862 5 3863
refl 3936
law 16908
subst 16906 3935 16385 16907 16909
subst 16888 16394 16885 16905 16910
subst 16887 3936 16885 16911 16909
+ 127 13
+ 266 9024
= 16914 1
+ 5 7214
= 16916 8
refl 16780
law 16918
subst 16917 3935 16385 16907 16919
spec 3874 1 3875
spec 9471 5 16921
subst 16915 16780 16885 16920 16922
= 16879 1380
refl 3916
law 16925
subst 16924 8 13 9272 16926
subst 16880 16913 16885 16923 16927
subst 16880 16885 3936 16912 16928
subst 16881 3935 112 16884 16929
subst 16880 113 17 16450 16930
mp 16877 16878 16931
intro 16932
mp 2322 1830 16933
intro 16934
gen 16935
mp 116 1830 16936
intro 16937
dne 16938
mp 2310 1830 16939
intro 16940
gen 16941
mp 116 1830 16942
intro 16943
dne 16944
intro 16945
intro 16946
gen 16947
gen 16948
gen 16949
mp 126 16876 16950
intro 16951
= 11625 1
spec 106 0 1830
= 3570 1
subst 16955 5 1 1830 11629
mp 16953 16954 16956
intro 16957
intro 16958
gen 16959
gen 16960
mp 111 16952 16961
intro 16962
= 11650 193
spec 100 51 1830
= 1 6
subst 16966 193 223 11669 16183
subst 11654 223 193 16967 11652
mp 16964 16965 16968
intro 16969
gen 16970
mp 103 16963 16971
intro 16972
spec 95 1 1830
spec 3 1 1830
mp 3 16974 16975
intro 16976
gen 16977
mp 98 16973 16978
intro 16979
= 11655 1
spec 90 0 1830
mp 16981 16982 11659
intro 16983
gen 16984
mp 93 16980 16985
intro 16986
* 69 193
* 5 193
* 17 16989
= 16988 16990
imp 84 16991
all 16992
* 59 0
* 1 0
* 5 16995
= 16994 16996
ind 84
* 69 0
= 16999 1
* 5 0
= 4730 70
= 1 17001
mul0 1
law 17004
refl 16995
law 17006
subst 17003 16995 0 17005 17007
refl 17001
law 17009
subst 17002 0 16995 17008 17010
= 1 4730
mul0 5
law 17013
subst 17012 17001 0 17014 17010
subst 2914 17001 16996 17011 17015
mul0 59
law 17017
subst 17000 0 16996 17016 17018
mp 16997 16998 17019
* 934 6
= 17021 1
+ 82 69
* 934 5
+ 17024 934
= 17025 1
+ 83 69
+ 12329 934
= 17028 1
+ 59 5
* 17 17030
+ 69 17
* 112 17032
= 17033 884
* 17 6
= 1 17035
mulS 5 1
law 17037
refl 16989
law 17039
subst 17036 16989 17030 17038 17040
refl 17031
law 17042
subst 17034 17030 16989 17041 17043
= 1 17033
+ 69 1
* 112 17046
+ 12329 884
= 17047 17048
spec 9901 59 9902
spec 17049 5 17050
subst 17045 17031 17027 17051 17043
subst 17029 17031 16990 17044 17052
= 17025 11407
refl 17023
law 17055
subst 17054 82 83 1830 17056
subst 17026 17027 16990 17053 17057
mulS 69 1
law 17059
subst 17022 17023 16990 17058 17060
intro 17061
gen 17062
mp 16993 17020 17063
gen 17064
gen 17065
mp 87 16987 17066
intro 17067
+ 112 17
* 17069 5
= 17070 1
* 1 18
* 5 17069
= 17073 1
+ 4596 64
+ 360 1307
= 17076 1
+ 70 64
+ 148 1307
= 17079 4673
spec 66 1 1830
spec 65 5 17081
refl 17078
law 17083
subst 17080 64 59 17082 17084
+ 1 1307
= 17076 17086
spec 65 17 17081
refl 17075
law 17089
subst 17087 4596 70 17088 17090
subst 17077 17078 77 17085 17091
* 5 113
+ 360 59
= 17093 17094
spec 73 17 9119
spec 17095 5 17096
subst 17074 17075 77 17092 17097
* 17069 1
* 1 17069
= 17099 17100
spec 66 18 1830
spec 17101 1 17102
subst 17071 17072 77 17098 17103
gen 17104
gen 17105
gen 17106
mp 81 17068 17107
intro 17108
* 17 16207
* 17 193
+ 69 17111
= 17110 17112
imp 72 17113
all 17114
* 5 11655
+ 59 17001
= 17116 17117
ind 72
* 17 11625
= 17120 1
= 69 1
+ 59 0
+ 69 0
= 17124 17046
refl 17123
law 17126
subst 17125 0 17001 17015 17127
= 1 17124
add0 59
law 17130
subst 17129 17123 59 17131 17127
subst 17122 17123 17117 17128 17132
= 17120 70
refl 17116
law 17135
subst 17134 11655 1 11659 17136
subst 17121 59 17117 17133 17137
mp 17118 17119 17138
* 112 16220
= 17140 1
* 17 9
s 18
* 112 17143
= 17144 1
+ 68 17
* 112 18
+ 17147 112
= 17148 1
+ 71 17
+ 934 148
+ 17151 112
= 17152 1
+ 70 17
+ 69 17154
+ 148 112
+ 934 17156
+ 934 1
= 17157 17158
* 112 6
= 1 17160
mulS 17 1
law 17162
refl 17111
law 17164
subst 17161 17111 17154 17163 17165
refl 17155
law 17167
subst 17159 17154 17111 17166 17168
+ 17151 1
+ 934 4673
= 17170 17171
+ 3445 5
+ 17173 1
+ 3445 8
= 17174 17175
all 17176
spec 23 69 1830
spec 17177 70 17178
spec 17172 17 17179
subst 17153 17155 17112 17169 17180
= 17148 3882
refl 17146
law 17183
subst 17182 68 71 1830 17184
subst 17149 17150 17112 17181 17185
mulS 17 8
law 17187
subst 17145 17146 17112 17186 17188
= 17140 884
addS 5 1
law 17191
refl 17110
law 17193
subst 17190 16207 9 17192 17194
subst 17141 17142 17112 17189 17195
intro 17196
gen 17197
mp 17115 17139 17198
gen 17199
gen 17200
mp 75 17109 17201
intro 17202
= 16989 14567
imp 65 17204
all 17205
= 16995 48
ind 65
= 17001 1
* 0 5
= 1 17210
spec 49 1 1830
refl 48
law 17213
subst 17211 48 0 17212 17214
subst 17209 0 48 17215 17005
mp 17207 17208 17216
= 17035 1
= 17032 1
+ 64 5
* 6 17
= 1 17221
spec 62 1 1830
spec 61 5 17223
refl 14567
law 17225
subst 17222 14567 17220 17224 17226
= 17032 42
refl 17030
law 17229
subst 17228 59 64 1830 17230
subst 17219 17220 14567 17227 17231
subst 17218 17030 14567 17232 17038
intro 17233
gen 17234
mp 17206 17217 17235
gen 17236
mp 67 17203 17237
intro 17238
* 6 193
+ 16989 193
= 17240 17241
imp 61 17242
all 17243
+ 16995 0
= 14708 17245
ind 61
= 14712 1
+ 17001 0
= 1 17249
add0 16995
law 17251
refl 17245
law 17253
subst 17250 17245 16995 17252 17254
subst 2914 16995 17245 17255 17008
subst 17248 0 17245 17256 14716
mp 17246 17247 17257
* 168 6
= 17259 1
+ 11879 168
= 17261 1
+ 60 6
+ 69 5
+ 17264 168
= 17265 1
+ 60 5
s 17267
+ 17264 17
s 17269
= 17270 1
+ 17030 1
s 17272
+ 17032 5
s 17274
= 17275 1
+ 17030 193
+ 17032 6
= 17278 16209
refl 17277
law 17280
subst 17279 17030 16989 17041 17281
= 1 17278
addS 17030 1
law 17284
subst 17283 17277 17273 17285 17281
subst 17276 17277 17241 17282 17286
= 17270 193
+ 17264 1
+ 17046 5
= 17289 17290
+ 1020 1
+ 17158 5
= 17292 17293
all 17294
spec 29 59 1830
spec 17295 1 17296
spec 17291 5 17297
refl 17268
law 17299
subst 17288 17267 17272 17298 17300
subst 17271 17273 17241 17287 17301
addS 60 5
law 17303
subst 17266 17268 17241 17302 17304
= 17261 16212
subst 17306 58 60 1830 14835
subst 17262 17263 17241 17305 17307
mulS 6 1
law 17309
subst 17260 14833 17241 17308 17310
intro 17311
gen 17312
mp 17244 17258 17313
gen 17314
mp 63 17239 17315
intro 17316
* 51 193
= 17318 193
imp 56 17319
all 17320
* 51 0
= 17322 0
ind 56
mul0 51
law 17325
mp 17323 17324 17326
* 51 6
= 17328 1
+ 55 51
+ 232 51
= 17331 1
+ 55 0
s 17333
+ 232 0
s 17335
= 17336 1
subst 13670 55 1 1830 13672
= 17336 193
add0 55
law 17340
refl 17334
law 17342
subst 17339 17333 55 17341 17343
subst 17337 13663 193 17338 17344
addS 55 0
law 17346
subst 17332 17334 193 17345 17347
mulS 51 1
law 17349
subst 17329 17330 193 17348 17350
intro 17351
gen 17352
mp 17321 17327 17353
mp 57 17317 17354
intro 17355
= 9066 1
+ 16995 1
+ 17001 5
= 17359 1
= 17359 13
refl 17358
law 17362
subst 17361 16995 0 17005 17363
subst 17360 2 1 16975 17364
mulS 1 0
law 17366
subst 17357 17358 1 17365 17367
gen 17368
mp 54 17356 17369
intro 17370
* 0 193
= 17372 0
imp 49 17373
all 17374
* 0 0
= 17376 0
ind 49
mul0 0
law 17379
mp 17377 17378 17380
* 0 6
= 17382 1
+ 48 0
+ 17210 0
= 17385 1
add0 48
law 17387
subst 17386 48 0 1830 17388
mulS 0 1
law 17390
subst 17383 17384 0 17389 17391
intro 17392
gen 17393
mp 17375 17381 17394
mp 50 17371 17395
intro 17396
= 113 25
imp 17398 4462
= 128 8
= 127 5
imp 17400 17401
all 17402
spec 40 17 1830
spec 17403 5 17404
spec 17399 1 17405
= 135 1
= 16268 1
spec 14 5 11651
subst 17408 13 8 17409 1830
subst 17407 42 8 17410 16304
mp 36 17406 17411
intro 17412
gen 17413
gen 17414
gen 17415
mp 47 17397 17416
intro 17417
+ 17 193
= 17419 16207
imp 17420 37
imp 38 17421
all 17422
= 11625 11655
imp 17424 104
ind 38
subst 16955 11655 1 11659 1830
subst 4255 11625 1 17427 16225
intro 17428
mp 17425 17426 17429
= 16263 9
inj 25 8
law 17432
+ 112 6
= 17434 1
subst 17435 16207 9 17192 1830
= 1 17434
addS 17 1
law 17438
refl 17419
law 17440
subst 17437 17419 16263 17439 17441
subst 16266 17419 9 17436 17442
mp 17431 17433 17443
mp 36 1830 17444
intro 17445
intro 17446
gen 17447
mp 17423 17430 17448
gen 17449
gen 17450
mp 41 17418 17451
intro 17452
+ 112 18
= 17454 1
+ 17069 5
= 17456 1
+ 9024 1
+ 17 112
+ 17459 1
= 17460 9752
spec 8971 17 8972
spec 17461 1 17462
= 17456 13
spec 3883 5 3884
refl 19
law 17466
subst 17464 18 9024 17465 17467
subst 17457 17458 31 17463 17468
= 1 17456
+ 17069 1
= 17471 9751
spec 3938 5 3939
spec 17472 1 17473
subst 17470 19 20 17474 17467
subst 17455 19 31 17469 17475
gen 17476
gen 17477
gen 17478
mp 35 17453 17479
intro 17480
+ 17 13
+ 135 17
= 1 17483
spec 3938 1 3939
spec 8970 5 17485
refl 26
law 17487
subst 17484 26 17482 17486 17488
= 17454 113
refl 20
law 17491
subst 17490 8 13 9272 17492
subst 17455 17482 26 17489 17493
subst 17457 20 26 17494 17474
gen 17495
gen 17496
gen 17497
mp 30 17481 17498
intro 17499
+ 18 193
+ 17 16207
= 17501 17502
imp 21 17503
all 17504
+ 8 0
+ 5 11655
= 17506 17507
ind 21
+ 18 0
= 17510 1
= 18 25
= 1 11625
refl 11655
law 17514
subst 17513 11655 1 11659 17515
refl 8
law 17517
subst 17512 1 11655 17516 17518
add0 8
law 17520
subst 17511 8 17507 17519 17521
mp 17508 17509 17522
+ 17069 6
= 17524 1
s 19
s 17456
= 17527 1
s 20
s 17454
= 17530 1
+ 17 9
+ 112 17143
= 17533 113
= 1 16220
subst 17535 16207 9 17192 16236
refl 17532
law 17537
subst 17534 9 16207 17536 17538
= 1 17533
addS 17 8
law 17541
subst 17540 17532 17529 17542 17538
subst 17531 17532 17502 17539 17543
= 17527 193
refl 17526
law 17546
subst 17545 19 20 1830 17547
subst 17528 17529 17502 17544 17548
addS 18 1
law 17550
subst 17525 17526 17502 17549 17551
intro 17552
gen 17553
mp 17505 17523 17554
gen 17555
gen 17556
mp 24 17500 17557
intro 17558
= 16207 11597
imp 14 17560
all 17561
= 11655 2
ind 14
+ 0 5
= 1 17565
refl 2
law 17567
subst 17566 2 1 16975 17568
subst 16953 1 2 17569 11659
mp 17563 17564 17570
= 17143 1
s 13
= 1 11600
spec 11 1 1830
spec 10 5 17575
subst 17574 11597 17573 17576 11671
= 17143 193
refl 9
law 17579
subst 17578 8 13 1830 17580
subst 17572 17573 11597 17577 17581
subst 16221 9 11597 17582 17192
intro 17583
gen 17584
mp 17562 17571 17585
gen 17586
mp 16 17559 17587
intro 17588
+ 6 193
s 16207
= 17590 17591
imp 10 17592
all 17593
+ 193 0
= 17595 11656
ind 10
+ 6 0
= 17598 1
subst 16161 1 11655 17516 16183
add0 193
law 17601
subst 17599 193 11656 17600 17602
mp 17596 17597 17603
+ 168 6
= 17605 1
s 7
s 11603
= 17608 1
s 9
s 17143
= 17611 193
refl 17610
law 17613
subst 17612 9 16207 17536 17614
= 17608 193
refl 17607
law 17617
subst 17616 7 9 1830 17618
subst 17609 17610 17591 17615 17619
addS 6 1
law 17621
subst 17606 17607 17591 17620 17622
intro 17623
gen 17624
mp 17594 17604 17625
gen 17626
mp 12 17589 17627
intro 17628
+ 0 193
= 17630 193
imp 3 17631
all 17632
+ 0 0
= 17634 0
ind 3
add0 0
law 17637
mp 17635 17636 17638
+ 0 6
= 17640 1
s 2
s 17565
= 17643 193
refl 17642
law 17645
subst 17644 2 1 1830 17646
addS 0 1
law 17648
subst 17641 17642 193 17647 17649
intro 17650
gen 17651
mp 17633 17639 17652
mp 4 17629 17653"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 6
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 11
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 6 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 11 result9
    (link Peanis.Theory.pa target part9.rest 7 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((Nat.succ n4) = n3) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n1 + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (∃ n4 : Nat, (∃ n5 : Nat, (((Nat.succ n4) = n3) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (∃ n6 : Nat, ((n1 + n6) = (n5 * n0)))))))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)))) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)))))))) :=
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
