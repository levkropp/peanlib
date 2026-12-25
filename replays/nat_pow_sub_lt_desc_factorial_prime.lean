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
s 2
+ 0 3
v n0
+ 4 5
v n2
= 6 7
bot
imp 8 9
all 10
imp 11 9
v n4
+ 13 2
+ 14 5
v n5
= 15 16
imp 17 9
all 18
imp 19 9
v n3
+ 21 2
+ 22 7
= 23 13
imp 20 24
+ 16 5
= 26 14
imp 27 9
all 28
imp 29 9
= 7 1
imp 30 31
imp 32 9
imp 25 33
imp 34 9
+ 3 5
* 2 0
s 37
= 36 38
imp 39 9
all 40
imp 41 9
* 5 38
+ 43 2
= 7 44
imp 45 9
all 46
imp 47 9
imp 48 9
imp 42 49
imp 50 9
s 7
+ 52 5
v n8
+ 54 3
= 53 55
imp 56 9
all 57
imp 58 9
s 0
+ 60 5
* 52 21
s 62
= 61 63
imp 64 9
all 65
imp 66 9
* 5 63
+ 68 0
= 13 69
imp 70 9
all 71
imp 72 9
imp 73 9
imp 67 74
imp 75 9
v n7
* 0 77
s 78
+ 79 5
s 52
* 81 21
s 82
= 80 83
imp 84 9
all 85
imp 86 9
* 5 83
+ 88 78
= 13 89
imp 90 9
all 91
imp 92 9
imp 93 9
imp 87 94
imp 95 9
imp 76 96
imp 59 97
all 98
all 99
s 13
+ 101 5
v n6
+ 103 3
s 104
* 105 0
s 106
= 102 107
imp 108 9
all 109
imp 110 9
* 5 107
+ 112 13
= 7 113
imp 114 9
all 115
imp 116 9
imp 117 9
imp 111 118
imp 119 9
imp 120 9
imp 100 121
imp 122 9
imp 123 9
imp 51 124
imp 125 9
imp 126 9
all 127
imp 128 9
imp 129 9
all 130
imp 131 9
v n10
+ 133 3
= 53 134
imp 135 9
all 136
imp 137 9
* 52 0
s 139
+ 140 5
= 141 83
imp 142 9
all 143
imp 144 9
+ 88 139
= 13 146
imp 147 9
all 148
imp 149 9
imp 150 9
imp 145 151
imp 152 9
imp 76 153
imp 138 154
all 155
all 156
s 55
* 158 0
s 159
= 102 160
imp 161 9
all 162
imp 163 9
* 5 160
+ 165 13
= 7 166
imp 167 9
all 168
imp 169 9
imp 170 9
imp 164 171
imp 172 9
imp 173 9
imp 157 174
imp 175 9
imp 176 9
imp 51 177
imp 178 9
imp 179 9
all 180
imp 181 9
imp 182 9
all 183
imp 184 9
s 77
+ 186 5
= 187 104
imp 188 9
all 189
imp 190 9
= 5 1
imp 191 192
+ 104 5
= 194 77
imp 195 9
all 196
imp 197 9
v n9
+ 199 3
+ 200 21
= 201 133
v n15
= 53 203
imp 204 9
all 205
imp 206 9
imp 207 154
all 208
all 209
s 16
+ 211 5
v n13
s 213
* 214 0
s 215
= 212 216
imp 217 9
all 218
imp 219 9
* 5 216
+ 221 16
= 7 222
imp 223 9
all 224
imp 225 9
imp 226 9
imp 220 227
imp 228 9
imp 229 9
imp 210 230
imp 231 9
imp 232 9
imp 51 233
imp 234 9
imp 235 9
all 236
imp 237 9
imp 238 9
all 239
imp 240 9
v n14
+ 242 3
= 53 243
imp 244 9
all 245
imp 246 9
imp 247 154
all 248
all 249
v n12
+ 251 3
s 252
* 253 0
s 254
= 102 255
imp 256 9
all 257
imp 258 9
* 5 255
+ 260 13
= 7 261
imp 262 9
all 263
imp 264 9
imp 265 9
imp 259 266
imp 267 9
imp 268 9
imp 250 269
imp 270 9
imp 271 9
imp 51 272
imp 273 9
imp 274 9
all 275
imp 276 9
imp 277 9
all 278
imp 279 9
= 53 54
imp 281 9
all 282
imp 283 9
imp 284 154
all 285
all 286
s 21
+ 288 5
s 103
* 290 0
s 291
= 289 292
imp 293 9
all 294
imp 295 9
* 5 292
+ 297 21
= 7 298
imp 299 9
all 300
imp 301 9
imp 302 9
imp 296 303
imp 304 9
imp 305 9
imp 287 306
imp 307 9
imp 308 9
imp 51 309
imp 310 9
imp 311 9
all 312
imp 313 9
imp 314 9
all 315
imp 316 9
* 0 5
* 318 13
= 319 7
imp 320 9
imp 317 321
imp 322 9
imp 323 9
imp 280 324
imp 325 9
imp 326 9
imp 241 327
imp 328 9
imp 329 9
imp 202 330
imp 331 9
imp 332 9
all 333
imp 334 9
imp 335 9
all 336
imp 337 9
imp 338 9
all 339
imp 340 9
imp 341 9
all 342
imp 343 9
imp 198 344
imp 345 9
imp 193 346
imp 347 9
= 7 318
imp 349 9
imp 348 350
imp 351 9
imp 352 9
imp 185 353
imp 354 9
imp 355 9
all 356
imp 357 9
imp 358 9
all 359
imp 360 9
= 53 0
imp 362 9
all 363
imp 364 9
imp 361 365
imp 132 366
imp 35 367
all 368
all 369
all 370
imp 12 371
all 372
all 373"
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
+ 51 1
= 231 5
imp 232 89
all 233
imp 234 89
imp 235 197
all 236
s 51
+ 238 1
* 51 5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 1 241
+ 246 51
= 17 247
imp 248 89
all 249
imp 250 89
imp 251 89
imp 245 252
imp 253 89
= 169 0
imp 255 89
all 256
imp 257 89
* 168 112
s 259
= 7 260
imp 261 89
all 262
imp 263 89
* 1 260
+ 265 5
= 127 266
imp 267 89
all 268
imp 269 89
imp 270 89
imp 264 271
imp 272 89
v n5
* 5 274
s 275
+ 276 1
s 168
* 278 112
s 279
= 277 280
imp 281 89
all 282
imp 283 89
* 1 280
+ 285 275
= 127 286
imp 287 89
all 288
imp 289 89
imp 290 89
imp 284 291
imp 292 89
imp 273 293
imp 258 294
all 295
all 296
imp 254 89
imp 297 298
imp 299 89
imp 300 89
imp 254 301
imp 302 89
imp 303 89
all 304
imp 305 89
imp 306 89
all 307
imp 308 89
all 309
= 231 6
imp 311 89
all 312
imp 313 89
all 314
= 231 17
imp 316 89
all 317
imp 318 89
= 231 69
imp 320 89
all 321
imp 322 89
imp 235 323
imp 319 324
all 325
all 326
* 112 1
= 328 17
imp 329 89
all 330
imp 331 89
= 328 69
imp 333 89
all 334
imp 335 89
imp 332 336
all 337
all 338
all 339
imp 173 108
all 341
all 342
= 25 69
imp 344 89
all 345
imp 346 89
imp 235 347
all 348
all 349
= 8 112
imp 351 89
all 352
imp 353 89
= 59 17
imp 355 89
all 356
imp 357 89
imp 354 358
imp 235 359
all 360
imp 121 89
imp 361 362
imp 363 89
imp 364 89
imp 235 365
imp 366 89
imp 367 89
all 368
imp 369 89
all 370
all 371
s 112
= 7 373
imp 374 89
all 375
imp 376 89
* 373 1
+ 378 5
= 379 17
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
imp 386 89
all 387
imp 388 89
all 389
all 390
* 260 1
+ 392 5
= 393 127
imp 394 89
all 395
imp 396 89
imp 397 89
imp 264 398
imp 399 89
imp 400 273
all 401
all 402
all 403
all 404
imp 273 89
all 406
imp 407 89
all 408
all 409
all 410
* 5 5
* 5 412
s 413
= 58 414
imp 415 89
all 416
imp 417 89
imp 235 418
all 419
* 112 17
* 421 59
* 148 70
= 422 423
all 424
all 425
all 426
all 427
= 231 127
imp 429 89
all 430
imp 431 89
= 8 127
imp 433 89
all 434
imp 435 89
= 59 274
imp 437 89
all 438
imp 439 89
imp 436 440
imp 235 441
all 442
= 25 112
imp 444 89
all 445
imp 446 89
= 7 17
imp 448 89
all 449
imp 450 89
* 168 274
s 452
* 453 5
* 373 274
s 455
* 456 1
s 457
= 454 458
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 451 465
imp 447 466
imp 443 467
imp 432 468
all 469
all 470
all 471
all 472
s 70
* 5 474
+ 475 1
* 17 476
s 477
s 69
* 479 474
= 478 480
all 481
all 482
all 483
= 59 112
imp 485 89
all 486
imp 487 89
imp 204 488
imp 235 489
all 490
= 7 112
imp 492 89
all 493
imp 494 89
* 6 127
s 496
* 497 1
* 373 127
s 499
* 500 17
s 501
= 498 502
imp 503 89
all 504
imp 505 89
imp 495 506
all 507
imp 508 89
all 509
imp 510 89
imp 491 511
imp 319 512
all 513
all 514
s 378
+ 421 5
* 516 517
+ 17 518
* 1 517
+ 520 17
* 521 373
+ 522 5
= 519 523
all 524
all 525
all 526
all 527
= 169 500
imp 529 89
all 530
imp 531 89
* 1 500
+ 533 17
= 274 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
* 500 1
= 542 5
imp 543 89
all 544
imp 545 89
+ 274 5
= 547 534
imp 548 89
all 549
imp 550 89
imp 551 89
imp 532 552
imp 553 89
imp 546 554
imp 541 555
all 556
all 557
all 558
all 559
all 560
= 231 112
imp 562 89
all 563
imp 564 89
= 59 127
imp 566 89
all 567
imp 568 89
imp 354 569
imp 235 570
all 571
= 5 534
imp 573 89
all 574
imp 575 89
imp 576 89
imp 532 577
imp 578 89
= 169 274
imp 580 89
all 581
imp 582 89
v n6
* 168 584
s 585
= 7 586
imp 587 89
all 588
imp 589 89
v n7
* 1 586
+ 592 5
= 591 593
imp 594 89
all 595
imp 596 89
imp 597 89
imp 590 598
imp 599 89
= 112 593
imp 601 89
all 602
imp 603 89
imp 604 89
imp 590 605
imp 606 89
imp 600 607
imp 583 608
all 609
all 610
imp 611 89
imp 579 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 354 617
imp 572 618
imp 565 619
all 620
all 621
all 622
all 623
imp 273 436
all 625
all 626
all 627
all 628
imp 200 451
all 630
all 631
s 127
+ 633 1
s 274
= 634 635
imp 636 89
all 637
imp 638 89
* 633 5
+ 640 112
= 641 274
* 633 1
+ 643 17
= 644 274
imp 645 204
imp 642 646
imp 639 647
all 648
all 649
all 650
all 651
all 652
all 653
= 169 373
imp 655 89
all 656
imp 657 89
+ 378 17
= 659 127
imp 660 89
all 661
imp 662 89
imp 663 89
imp 658 664
imp 665 89
= 379 127
imp 667 89
all 668
imp 669 89
imp 670 89
imp 377 671
imp 672 89
imp 673 104
imp 666 674
all 675
all 676
all 677
all 678
imp 273 400
all 680
all 681
all 682
all 683
= 7 500
imp 685 89
all 686
imp 687 89
+ 533 5
= 274 689
imp 690 89
all 691
imp 692 89
imp 693 89
imp 688 694
imp 695 89
imp 696 104
imp 541 697
all 698
all 699
all 700
all 701
all 702
= 128 5
imp 704 89
all 705
imp 706 89
* 168 127
s 708
= 7 709
imp 710 89
all 711
imp 712 89
* 1 709
+ 714 5
= 112 715
imp 716 89
all 717
imp 718 89
imp 719 89
imp 713 720
imp 721 89
imp 600 722
imp 583 723
all 724
all 725
imp 726 89
all 727
imp 728 89
imp 707 729
imp 361 730
imp 235 731
all 732
all 733
all 734
all 735
+ 373 1
s 640
= 737 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 112
= 17 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
= 169 584
imp 752 89
all 753
imp 754 89
* 168 591
s 756
= 7 757
imp 758 89
all 759
imp 760 89
v n8
* 1 757
+ 763 5
= 762 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 761 769
imp 770 89
imp 771 273
imp 755 772
all 773
all 774
imp 775 89
imp 751 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
all 782
imp 783 89
all 784
all 785
all 786
all 787
* 168 762
s 789
= 7 790
imp 791 89
all 792
imp 793 89
v n9
* 1 790
+ 796 5
= 795 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 794 802
imp 803 89
imp 804 600
imp 583 805
all 806
all 807
= 169 112
imp 809 89
all 810
imp 811 89
= 274 715
imp 813 89
all 814
imp 815 89
imp 816 89
imp 713 817
imp 818 89
imp 819 600
imp 812 820
imp 808 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
* 5 591
s 830
+ 831 1
= 832 280
imp 833 89
all 834
imp 835 89
+ 285 830
= 127 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 836 842
imp 843 89
imp 273 844
imp 755 845
all 846
all 847
imp 751 89
imp 848 849
imp 850 89
imp 851 89
imp 254 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
s 584
= 169 861
imp 862 89
all 863
imp 864 89
imp 865 845
all 866
all 867
* 112 274
s 869
+ 870 1
s 633
* 872 5
s 873
= 871 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 869
= 17 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 887 89
imp 868 888
imp 889 89
imp 890 89
imp 254 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 860 899
all 900
all 901
all 902
imp 860 89
all 904
imp 905 89
all 906
all 907
* 168 5
s 909
+ 910 1
= 911 280
imp 912 89
all 913
imp 914 89
+ 285 909
= 127 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 273 923
imp 258 924
all 925
all 926
imp 927 298
imp 928 89
imp 929 89
imp 254 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 755 924
all 939
all 940
imp 941 849
imp 942 89
imp 943 89
imp 254 944
imp 945 89
imp 946 89
all 947
imp 948 89
imp 949 89
all 950
imp 951 89
imp 865 924
all 953
all 954
* 633 112
s 956
+ 957 1
= 958 874
imp 959 89
all 960
imp 961 89
+ 879 956
= 17 963
imp 964 89
all 965
imp 966 89
imp 967 89
imp 962 968
imp 969 89
imp 970 89
imp 955 971
imp 972 89
imp 973 89
imp 254 974
imp 975 89
imp 976 89
all 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 952 982
all 983
all 984
imp 952 89
all 986
imp 987 89
all 988
imp 447 201
imp 117 191
imp 991 89
imp 990 992
imp 993 89
imp 994 89
all 995
imp 996 89
all 997
all 998
= 0 0
imp 186 1000
+ 127 112
= 1002 274
v n10
= 169 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 924
all 1009
all 1010
+ 635 1
s 762
* 1013 5
s 1014
= 1012 1015
imp 1016 89
all 1017
imp 1018 89
* 1 1015
+ 1020 274
= 17 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
imp 1019 1026
imp 1027 89
imp 1028 89
imp 1011 1029
imp 1030 89
imp 1031 89
imp 254 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
= 169 795
imp 1041 89
all 1042
imp 1043 89
imp 1044 924
all 1045
all 1046
s 591
* 1048 5
s 1049
= 634 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 127
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1047 1064
imp 1065 89
imp 1066 89
imp 254 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
= 169 762
imp 1076 89
all 1077
imp 1078 89
imp 1079 924
all 1080
all 1081
* 861 5
s 1083
= 737 1084
imp 1085 89
all 1086
imp 1087 89
* 1 1084
+ 1089 112
= 17 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
imp 1088 1095
imp 1096 89
imp 1097 89
imp 1082 1098
imp 1099 89
imp 1100 89
imp 254 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
* 59 0
= 1110 17
imp 1111 89
imp 1109 1112
imp 1113 89
imp 1114 89
imp 1075 1115
imp 1116 89
imp 1117 89
imp 1040 1118
imp 1119 89
imp 1120 89
imp 1003 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 204 1135
imp 1136 89
imp 1001 1137
imp 1138 89
imp 186 1139
all 1140
all 1141
+ 274 112
= 1143 584
v n11
= 169 1145
imp 1146 89
all 1147
imp 1148 89
imp 1149 924
all 1150
all 1151
s 795
* 1153 5
s 1154
= 1012 1155
imp 1156 89
all 1157
imp 1158 89
* 1 1155
+ 1160 274
= 17 1161
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
imp 1159 1166
imp 1167 89
imp 1168 89
imp 1152 1169
imp 1170 89
imp 1171 89
imp 254 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
all 1178
imp 1179 89
= 634 1015
imp 1181 89
all 1182
imp 1183 89
+ 1020 127
= 17 1185
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
imp 1184 1190
imp 1191 89
imp 1192 89
imp 1011 1193
imp 1194 89
imp 1195 89
imp 254 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
* 59 127
= 1205 17
+ 1048 1
= 1207 584
imp 1208 89
all 1209
imp 1210 89
= 127 0
imp 1211 1212
+ 584 1
= 1214 591
imp 1215 89
all 1216
imp 1217 89
+ 795 112
= 1219 1004
v n15
= 169 1221
imp 1222 89
all 1223
imp 1224 89
imp 1225 924
all 1226
all 1227
v n13
s 1229
* 1230 5
s 1231
= 1012 1232
imp 1233 89
all 1234
imp 1235 89
* 1 1232
+ 1237 274
= 17 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1236 1243
imp 1244 89
imp 1245 89
imp 1228 1246
imp 1247 89
imp 1248 89
imp 254 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
v n14
= 169 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 924
all 1263
all 1264
v n12
s 1266
* 1267 5
s 1268
= 634 1269
imp 1270 89
all 1271
imp 1272 89
* 1 1269
+ 1274 127
= 17 1275
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
imp 1273 1280
imp 1281 89
imp 1282 89
imp 1265 1283
imp 1284 89
imp 1285 89
imp 254 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
* 59 762
= 1295 17
imp 1296 89
imp 1109 1297
imp 1298 89
imp 1299 89
imp 1294 1300
imp 1301 89
imp 1302 89
imp 1257 1303
imp 1304 89
imp 1305 89
imp 1220 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1218 1320
imp 1321 89
imp 1213 1322
imp 1323 89
imp 1206 1324
imp 1109 1325
imp 1204 1326
imp 1180 1327
imp 1144 1328
all 1329
all 1330
all 1331
all 1332
all 1333
all 1334
all 1335
= 7 0
imp 1337 89
all 1338
imp 1339 89
= 51 0
imp 1340 1341
+ 0 112
= 1343 127
= 1012 1050
imp 1345 89
all 1346
imp 1347 89
+ 1055 274
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 1047 1357
imp 1358 89
imp 1359 89
imp 254 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 634 241
imp 1369 89
all 1370
imp 1371 89
+ 246 127
= 17 1373
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 927 1381
imp 1382 89
imp 1383 89
imp 254 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
* 59 51
= 1393 17
imp 1394 89
imp 1109 1395
imp 1396 89
imp 1397 89
imp 1392 1398
imp 1399 89
imp 1400 89
imp 1368 1401
imp 1402 89
imp 1403 89
imp 1344 1404
imp 1405 89
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 97 1418
imp 1419 89
imp 1342 1420
imp 1421 89
all 1422
imp 186 89
imp 1424 204
all 1425
all 1426
= 737 241
imp 1428 89
all 1429
imp 1430 89
+ 246 112
= 17 1432
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 1431 1437
imp 1438 89
imp 1439 89
imp 927 1440
imp 1441 89
imp 1442 89
imp 254 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
= 1 51
imp 1451 1452
all 1453
= 737 874
imp 1455 89
all 1456
imp 1457 89
+ 879 112
= 17 1459
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 1458 1464
imp 1465 89
imp 1466 89
imp 955 1467
imp 1468 89
imp 1469 89
imp 254 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
= 169 591
imp 1479 89
all 1480
imp 1481 89
imp 1482 924
all 1483
all 1484
* 635 5
s 1486
= 737 1487
imp 1488 89
all 1489
imp 1490 89
* 1 1487
+ 1492 112
= 17 1493
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
imp 1491 1498
imp 1499 89
imp 1500 89
imp 1485 1501
imp 1502 89
imp 1503 89
imp 254 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
* 168 1
= 5 1513
imp 1514 89
imp 1512 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1478 1520
all 1521
all 1522
= 634 1487
imp 1524 89
all 1525
imp 1526 89
+ 1492 127
= 17 1528
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
imp 1527 1533
imp 1534 89
imp 1535 89
imp 1485 1536
imp 1537 89
imp 1538 89
imp 254 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1512 104
imp 1547 1548
all 1549
all 1550
all 1551
imp 1109 1206
imp 1204 1553
imp 1180 1554
imp 1144 1555
imp 1324 1556
all 1557
all 1558
all 1559
all 1560
all 1561
all 1562
all 1563
+ 373 17
= 1565 127
= 1012 127
imp 1567 89
all 1568
imp 1569 89
= 5 0
imp 1570 1571
= 128 274
imp 1573 89
all 1574
imp 1575 89
+ 591 112
= 1577 762
= 169 1229
imp 1579 89
all 1580
imp 1581 89
imp 1582 924
all 1583
all 1584
s 1145
* 1586 5
s 1587
= 1012 1588
imp 1589 89
all 1590
imp 1591 89
* 1 1588
+ 1593 274
= 17 1594
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
imp 1592 1599
imp 1600 89
imp 1601 89
imp 1585 1602
imp 1603 89
imp 1604 89
imp 254 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
= 169 1266
imp 1614 89
all 1615
imp 1616 89
imp 1617 924
all 1618
all 1619
s 1004
* 1621 5
s 1622
= 634 1623
imp 1624 89
all 1625
imp 1626 89
* 1 1623
+ 1628 127
= 17 1629
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
imp 1627 1634
imp 1635 89
imp 1636 89
imp 1620 1637
imp 1638 89
imp 1639 89
imp 254 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
* 59 274
= 1649 17
imp 1650 89
imp 1109 1651
imp 1652 89
imp 1653 89
imp 1648 1654
imp 1655 89
imp 1656 89
imp 1613 1657
imp 1658 89
imp 1659 89
imp 1578 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1576 1674
imp 1675 89
imp 1572 1676
imp 1677 89
= 1012 633
imp 1679 89
all 1680
imp 1681 89
imp 1682 191
= 634 274
imp 1684 89
all 1685
imp 1686 89
+ 1048 112
= 1688 762
= 169 1267
imp 1690 89
all 1691
imp 1692 89
imp 1693 924
all 1694
all 1695
s 1621
* 1697 5
s 1698
= 634 1699
imp 1700 89
all 1701
imp 1702 89
* 1 1699
+ 1704 127
= 17 1705
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
imp 1703 1710
imp 1711 89
imp 1712 89
imp 1696 1713
imp 1714 89
imp 1715 89
imp 254 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1206 89
imp 1109 1725
imp 1726 89
imp 1727 89
imp 1724 1728
imp 1729 89
imp 1730 89
imp 1613 1731
imp 1732 89
imp 1733 89
imp 1689 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1687 1748
imp 1749 89
imp 1683 1750
imp 1751 89
s 635
+ 1753 1
= 1754 633
imp 1755 89
all 1756
imp 1757 89
imp 1758 216
= 1688 1013
= 169 1230
imp 1761 89
all 1762
imp 1763 89
imp 1764 924
all 1765
all 1766
s 1586
* 1768 5
s 1769
= 1012 1770
imp 1771 89
all 1772
imp 1773 89
* 1 1770
+ 1775 274
= 17 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 1774 1781
imp 1782 89
imp 1783 89
imp 1767 1784
imp 1785 89
imp 1786 89
imp 254 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
+ 274 127
* 59 1796
= 1797 17
imp 1798 89
imp 1109 1799
imp 1800 89
imp 1801 89
imp 1724 1802
imp 1803 89
imp 1804 89
imp 1795 1805
imp 1806 89
imp 1807 89
imp 1760 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 639 1822
imp 1823 89
imp 1759 1824
imp 1825 89
imp 1752 1826
imp 1678 1827
imp 1566 1828
all 1829
all 1830
all 1831
all 1832
all 1833
imp 952 235
all 1835
all 1836
= 737 17
imp 1838 89
all 1839
imp 1840 89
imp 1841 191
imp 1204 1728
imp 1843 89
imp 1844 89
imp 1180 1845
imp 1846 89
imp 1847 89
imp 1144 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 447 1862
imp 1863 89
imp 1842 1864
imp 1865 89
imp 1866 191
imp 1841 1867
all 1868
all 1869
all 1870
= 634 112
imp 1872 89
all 1873
imp 1874 89
imp 1875 1571
= 113 127
imp 1877 89
all 1878
imp 1879 89
+ 584 112
= 1881 591
= 1012 1623
imp 1883 89
all 1884
imp 1885 89
+ 1628 274
= 17 1887
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
imp 1886 1892
imp 1893 89
imp 1894 89
imp 1620 1895
imp 1896 89
imp 1897 89
imp 254 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
= 634 1155
imp 1907 89
all 1908
imp 1909 89
+ 1160 127
= 17 1911
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
imp 1910 1916
imp 1917 89
imp 1918 89
imp 1152 1919
imp 1920 89
imp 1921 89
imp 254 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 1654
imp 1931 89
imp 1932 89
imp 1906 1933
imp 1934 89
imp 1935 89
imp 1882 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1880 1950
imp 1951 89
imp 1876 1952
imp 1953 89
imp 1875 191
imp 1930 1728
imp 1956 89
imp 1957 89
imp 1906 1958
imp 1959 89
imp 1960 89
imp 1882 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1880 1975
imp 1976 89
imp 1955 1977
imp 1978 89
imp 1979 104
imp 1954 1980
all 1981
all 1982
all 1983
all 1984
imp 180 1341
= 1002 127
imp 1075 1398
imp 1988 89
imp 1989 89
imp 1368 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 92 2007
imp 2008 89
imp 1986 2009
imp 2010 89
all 2011
= 634 373
imp 2013 89
all 2014
imp 2015 89
imp 2016 191
= 737 127
imp 2018 89
all 2019
imp 2020 89
+ 861 112
= 2022 591
= 169 1586
imp 2024 89
all 2025
imp 2026 89
imp 2027 924
all 2028
all 2029
s 1153
* 2031 5
s 2032
= 634 2033
imp 2034 89
all 2035
imp 2036 89
* 1 2033
+ 2038 127
= 17 2039
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
imp 2037 2044
imp 2045 89
imp 2046 89
imp 2030 2047
imp 2048 89
imp 2049 89
imp 254 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 2058 1728
imp 2059 89
imp 2060 89
imp 1906 2061
imp 2062 89
imp 2063 89
imp 2023 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2021 2078
imp 2079 89
imp 2017 2080
imp 2081 89
+ 872 1
= 2083 373
imp 2084 89
all 2085
imp 2086 89
imp 2087 216
= 737 633
imp 2089 89
all 2090
imp 2091 89
= 2022 1048
= 1012 1699
imp 2094 89
all 2095
imp 2096 89
+ 1704 274
= 17 2098
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
imp 2097 2103
imp 2104 89
imp 2105 89
imp 1696 2106
imp 2107 89
imp 2108 89
imp 254 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2058 1802
imp 2118 89
imp 2119 89
imp 2117 2120
imp 2121 89
imp 2122 89
imp 2093 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2092 2137
imp 2138 89
imp 2088 2139
imp 2140 89
imp 2082 2141
imp 1954 2142
all 2143
all 2144
all 2145
all 2146
imp 1866 89
all 2148
imp 2149 89
all 2150
all 2151
= 231 1002
imp 2153 89
all 2154
imp 2155 89
+ 112 17
= 231 2157
imp 2156 2158
+ 1002 1
= 2160 51
imp 2161 89
all 2162
imp 2163 89
imp 2164 191
imp 2165 89
imp 2159 2166
imp 2167 89
imp 495 1571
= 1881 127
imp 1368 1933
imp 2171 89
imp 2172 89
imp 2170 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 121 2187
imp 2188 89
imp 2169 2189
imp 2190 89
imp 2191 89
imp 2168 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
all 2200
all 2201
= 634 1084
imp 2203 89
all 2204
imp 2205 89
+ 1089 127
= 17 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 2206 2212
imp 2213 89
imp 2214 89
imp 1082 2215
imp 2216 89
imp 2217 89
imp 254 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
+ 584 274
= 231 2227
imp 2228 89
all 2229
imp 2230 89
= 231 1796
imp 2231 2232
+ 2227 1
= 2234 51
imp 2235 89
all 2236
imp 2237 89
imp 2238 191
imp 2239 89
imp 2233 2240
imp 2241 89
= 7 274
imp 2243 89
all 2244
imp 2245 89
imp 2246 1571
+ 274 1
= 2248 5
imp 2249 89
all 2250
imp 2251 89
+ 762 112
= 2253 127
= 634 1588
imp 2255 89
all 2256
imp 2257 89
+ 1593 127
= 17 2259
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
imp 2258 2264
imp 2265 89
imp 2266 89
imp 1585 2267
imp 2268 89
imp 2269 89
imp 254 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 1654
imp 2279 89
imp 2280 89
imp 1368 2281
imp 2282 89
imp 2283 89
imp 2254 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2252 2298
imp 2299 89
imp 2247 2300
imp 2301 89
imp 2302 89
imp 2242 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
= 17 59
imp 2309 89
imp 2308 2310
imp 2311 89
imp 2312 89
imp 2226 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
all 2324
all 2325
* 5 584
s 2327
+ 2328 1
= 2329 280
imp 2330 89
all 2331
imp 2332 89
+ 285 2327
= 127 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2333 2339
imp 2340 89
imp 273 2341
imp 258 2342
all 2343
all 2344
imp 2345 1440
imp 2346 89
imp 2347 89
imp 254 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 1452
all 2357
all 2358
imp 868 1467
imp 2360 89
imp 2361 89
imp 254 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
* 5 762
s 2371
+ 2372 1
= 2373 280
imp 2374 89
all 2375
imp 2376 89
+ 285 2371
= 127 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2377 2383
imp 2384 89
imp 273 2385
imp 1482 2386
all 2387
all 2388
imp 2389 1501
imp 2390 89
imp 2391 89
imp 254 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
* 1 112
= 5 2401
imp 2402 89
imp 2400 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 2370 2408
all 2409
all 2410
all 2411
imp 2389 1536
imp 2413 89
imp 2414 89
imp 254 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2400 104
imp 2423 2424
all 2425
all 2426
all 2427
all 2428
= 169 1048
imp 2430 89
all 2431
imp 2432 89
imp 2433 2386
all 2434
all 2435
* 1753 5
s 2437
= 737 2438
imp 2439 89
all 2440
imp 2441 89
* 1 2438
+ 2443 112
= 17 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 2442 2449
imp 2450 89
imp 2451 89
imp 2436 2452
imp 2453 89
imp 2454 89
imp 254 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
* 5 112
= 1 2464
imp 2463 2465
imp 2423 2466
all 2467
all 2468
all 2469
all 2470
s 146
+ 2472 1
= 2473 148
imp 2474 89
all 2475
imp 2476 89
imp 108 2477
imp 319 2478
imp 1875 2479
all 2480
all 2481
all 2482
all 2483
s 133
+ 2485 1
= 2486 135
imp 2487 89
all 2488
imp 2489 89
imp 108 2490
imp 1875 2491
all 2492
all 2493
all 2494
all 2495
imp 860 235
all 2497
all 2498
imp 235 2499
all 2500
imp 1211 191
imp 1294 1728
imp 2503 89
imp 2504 89
imp 1257 2505
imp 2506 89
imp 2507 89
imp 1220 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 1218 2522
imp 2523 89
imp 2502 2524
imp 2525 89
= 127 59
imp 2527 89
imp 2526 2528
imp 2529 89
imp 2530 89
imp 1204 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 1570 191
imp 1648 1728
imp 2541 89
imp 2542 89
imp 1613 2543
imp 2544 89
imp 2545 89
imp 1578 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 1576 2560
imp 2561 89
imp 2540 2562
imp 2563 89
imp 2564 2309
imp 2226 2565
imp 2539 2566
all 2567
all 2568
all 2569
all 2570
all 2571
= 634 0
imp 2573 89
all 2574
imp 2575 89
imp 2576 191
= 2 127
imp 2578 89
all 2579
imp 2580 89
= 1343 591
imp 1392 1728
imp 2583 89
imp 2584 89
imp 1906 2585
imp 2586 89
imp 2587 89
imp 2582 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2581 2602
imp 2603 89
imp 2577 2604
imp 2605 89
imp 2606 2310
imp 2607 89
imp 2608 89
imp 1392 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 1452
all 2618
all 2619
= 18 112
imp 1880 2621
imp 132 1571
imp 2623 89
imp 2622 2624
imp 2625 89
imp 1880 444
imp 132 191
imp 2628 89
imp 2627 2629
imp 2630 89
imp 2631 104
imp 2626 2632
all 2633
all 2634
all 2635
all 2636
imp 2232 89
all 2638
imp 2639 89
imp 2640 2153
+ 1796 1
= 2642 51
imp 2643 89
all 2644
imp 2645 89
imp 2646 191
imp 2647 89
imp 2641 2648
imp 2649 89
= 7 127
imp 2651 89
all 2652
imp 2653 89
= 17 0
imp 2654 2655
= 1577 127
* 59 584
= 2658 17
imp 2659 89
imp 1109 2660
imp 2661 89
imp 2662 89
imp 1648 2663
imp 2664 89
imp 2665 89
imp 1368 2666
imp 2667 89
imp 2668 89
imp 2657 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 707 2683
imp 2684 89
imp 2656 2685
imp 2686 89
imp 2687 89
imp 2650 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2168 2191
imp 2693 2694
all 2695
all 2696
all 2697
all 2698
imp 2654 1571
imp 1368 1657
imp 2701 89
imp 2702 89
imp 2657 2703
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
imp 2714 89
all 2715
imp 2716 89
imp 707 2717
imp 2718 89
imp 2700 2719
imp 2720 89
imp 2721 89
imp 2650 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 104
imp 2693 2728
all 2729
all 2730
all 2731
all 2732
+ 762 591
= 231 2734
imp 2735 89
all 2736
imp 2737 89
+ 591 584
= 231 2739
imp 2738 2740
+ 2734 1
= 2742 51
imp 2743 89
all 2744
imp 2745 89
imp 2746 191
imp 2747 89
imp 2741 2748
imp 2749 89
= 7 591
imp 2751 89
all 2752
imp 2753 89
imp 2754 1571
+ 591 1
= 2756 5
imp 2757 89
all 2758
imp 2759 89
+ 1004 112
= 2761 127
= 634 1232
imp 2763 89
all 2764
imp 2765 89
+ 1237 127
= 17 2767
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 2766 2772
imp 2773 89
imp 2774 89
imp 1228 2775
imp 2776 89
imp 2777 89
imp 254 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 1654
imp 2787 89
imp 2788 89
imp 1368 2789
imp 2790 89
imp 2791 89
imp 2762 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2760 2806
imp 2807 89
imp 2755 2808
imp 2809 89
imp 2810 89
imp 2750 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 2528
imp 2817 89
imp 2818 89
imp 1204 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2308 2309
imp 2226 2828
imp 2827 2829
all 2830
all 2831
all 2832
all 2833
all 2834
imp 2740 89
all 2836
imp 2837 89
imp 2838 2228
+ 2739 1
= 2840 51
imp 2841 89
all 2842
imp 2843 89
imp 2844 191
imp 2845 89
imp 2839 2846
imp 2847 89
= 7 584
imp 2849 89
all 2850
imp 2851 89
imp 2852 1571
= 1214 5
imp 2854 89
all 2855
imp 2856 89
= 1219 127
imp 1294 1654
imp 2859 89
imp 2860 89
imp 1368 2861
imp 2862 89
imp 2863 89
imp 2858 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2857 2878
imp 2879 89
imp 2853 2880
imp 2881 89
imp 2882 89
imp 2848 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
= 112 59
imp 2889 89
imp 2888 2890
imp 2891 89
imp 2892 89
imp 1075 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
= 737 274
imp 2902 89
all 2903
imp 2904 89
imp 2905 191
= 2248 112
imp 2907 89
all 2908
imp 2909 89
= 2253 584
imp 2278 1728
imp 2912 89
imp 2913 89
imp 1180 2914
imp 2915 89
imp 2916 89
imp 2911 2917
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
imp 2910 2931
imp 2932 89
imp 2906 2933
imp 2934 89
imp 2935 2890
imp 2936 89
imp 2937 89
imp 1075 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2168 2946
imp 2901 2947
all 2948
all 2949
all 2950
all 2951
+ 274 0
= 231 2953
imp 2954 89
all 2955
imp 2956 89
+ 127 0
= 231 2958
imp 2957 2959
+ 2953 1
= 2961 51
imp 2962 89
all 2963
imp 2964 89
imp 2965 191
imp 2966 89
imp 2960 2967
imp 2968 89
imp 1340 1571
imp 1392 1654
imp 2971 89
imp 2972 89
imp 1368 2973
imp 2974 89
imp 2975 89
imp 1344 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 97 2990
imp 2991 89
imp 2970 2992
imp 2993 89
imp 2994 89
imp 2969 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 3000 2310
imp 3001 89
imp 3002 89
imp 1392 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 3011 1452
all 3012
all 3013
imp 2087 191
imp 2117 2061
imp 3016 89
imp 3017 89
imp 2093 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 2092 3032
imp 3033 89
imp 3015 3034
imp 3035 89
* 373 5
* 1 168
= 3037 3038
imp 3036 3039
imp 1954 3040
all 3041
all 3042
all 3043
all 3044
+ 127 51
s 3046
+ 3047 1
+ 112 51
= 3048 3049
imp 3050 89
all 3051
imp 3052 89
imp 3053 191
+ 3049 1
= 3055 3046
imp 3056 89
all 3057
imp 3058 89
+ 584 51
+ 3060 112
+ 591 51
= 3061 3062
+ 1266 51
= 169 3064
imp 3065 89
all 3066
imp 3067 89
imp 3068 924
all 3069
all 3070
+ 1004 51
s 3072
* 3073 5
s 3074
= 1012 3075
imp 3076 89
all 3077
imp 3078 89
* 1 3075
+ 3080 274
= 17 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 3079 3086
imp 3087 89
imp 3088 89
imp 3071 3089
imp 3090 89
imp 3091 89
imp 254 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
+ 1145 51
= 169 3101
imp 3102 89
all 3103
imp 3104 89
imp 3105 924
all 3106
all 3107
+ 795 51
s 3109
* 3110 5
s 3111
= 634 3112
imp 3113 89
all 3114
imp 3115 89
* 1 3112
+ 3117 127
= 17 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 3116 3123
imp 3124 89
imp 3125 89
imp 3108 3126
imp 3127 89
imp 3128 89
imp 254 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3137 1728
imp 3138 89
imp 3139 89
imp 3100 3140
imp 3141 89
imp 3142 89
imp 3063 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 3059 3157
imp 3158 89
imp 3054 3159
imp 3160 89
* 3049 5
+ 17 51
* 1 3163
= 3162 3164
imp 3161 3165
imp 1954 3166
all 3167
all 3168
all 3169
all 3170
= 169 3109
imp 3172 89
all 3173
imp 3174 89
imp 3175 924
all 3176
all 3177
s 3062
* 3179 5
s 3180
= 634 3181
imp 3182 89
all 3183
imp 3184 89
* 1 3181
+ 3186 127
= 17 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 3185 3192
imp 3193 89
imp 3194 89
imp 3178 3195
imp 3196 89
imp 3197 89
imp 254 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
s 3060
+ 3207 1
+ 274 51
= 3208 3209
imp 3210 89
all 3211
imp 3212 89
imp 3213 191
+ 3209 1
= 3215 3060
imp 3216 89
all 3217
imp 3218 89
+ 762 51
+ 3220 112
= 3221 3109
+ 1258 51
= 169 3223
imp 3224 89
all 3225
imp 3226 89
imp 3227 924
all 3228
all 3229
s 3064
* 3231 5
s 3232
= 1012 3233
imp 3234 89
all 3235
imp 3236 89
* 1 3233
+ 3238 274
= 17 3239
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
imp 3237 3244
imp 3245 89
imp 3246 89
imp 3230 3247
imp 3248 89
imp 3249 89
imp 254 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
+ 1229 51
= 169 3259
imp 3260 89
all 3261
imp 3262 89
imp 3263 924
all 3264
all 3265
s 3101
* 3267 5
s 3268
= 634 3269
imp 3270 89
all 3271
imp 3272 89
* 1 3269
+ 3274 127
= 17 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3273 3280
imp 3281 89
imp 3282 89
imp 3266 3283
imp 3284 89
imp 3285 89
imp 254 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 1728
imp 3295 89
imp 3296 89
imp 3258 3297
imp 3298 89
imp 3299 89
imp 3222 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3219 3314
imp 3315 89
imp 3214 3316
imp 3317 89
imp 3318 2890
imp 3319 89
imp 3320 89
imp 3206 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
+ 861 1
= 3330 274
imp 3331 89
all 3332
imp 3333 89
imp 3334 191
= 2248 584
imp 3336 89
all 3337
imp 3338 89
= 2253 795
= 1012 1269
imp 3341 89
all 3342
imp 3343 89
+ 1274 274
= 17 3345
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
imp 3344 3350
imp 3351 89
imp 3352 89
imp 1265 3353
imp 3354 89
imp 3355 89
imp 254 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 2914
imp 3365 89
imp 3366 89
imp 3340 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3339 3381
imp 3382 89
imp 3335 3383
imp 3384 89
imp 3385 2310
imp 3386 89
imp 3387 89
imp 1075 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
* 3049 1
= 5 3397
imp 3396 3398
imp 3329 3399
all 3400
all 3401
all 3402
all 3403
imp 201 994
all 3405
all 3406
all 3407
imp 2564 2310
imp 3409 89
imp 3410 89
imp 2226 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 191
imp 1841 3420
all 3421
all 3422
all 3423
= 169 1153
imp 3425 89
all 3426
imp 3427 89
imp 3428 924
all 3429
all 3430
s 1048
* 3432 5
s 3433
= 634 3434
imp 3435 89
all 3436
imp 3437 89
* 1 3434
+ 3439 127
= 17 3440
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
imp 3438 3445
imp 3446 89
imp 3447 89
imp 3431 3448
imp 3449 89
imp 3450 89
imp 254 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
+ 591 861
= 231 3460
imp 3461 89
all 3462
imp 3463 89
+ 584 635
= 231 3465
imp 3464 3466
+ 3460 1
= 3468 51
imp 3469 89
all 3470
imp 3471 89
imp 3472 191
imp 3473 89
imp 3467 3474
imp 3475 89
= 7 861
imp 3477 89
all 3478
imp 3479 89
imp 3480 1571
= 3330 5
imp 3482 89
all 3483
imp 3484 89
+ 1153 112
= 3486 127
s 1258
= 169 3488
imp 3489 89
all 3490
imp 3491 89
imp 3492 924
all 3493
all 3494
s 1267
* 3496 5
s 3497
= 634 3498
imp 3499 89
all 3500
imp 3501 89
* 1 3498
+ 3503 127
= 17 3504
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
imp 3502 3509
imp 3510 89
imp 3511 89
imp 3495 3512
imp 3513 89
imp 3514 89
imp 254 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 1654
imp 3524 89
imp 3525 89
imp 1368 3526
imp 3527 89
imp 3528 89
imp 3487 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3485 3543
imp 3544 89
imp 3481 3545
imp 3546 89
imp 3547 89
imp 3476 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 2890
imp 3554 89
imp 3555 89
imp 3459 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 2888 2310
imp 3565 89
imp 3566 89
imp 1075 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
* 2157 1
= 5 3576
imp 3575 3577
imp 3564 3578
all 3579
all 3580
all 3581
all 3582
imp 3575 108
imp 2423 3584
all 3585
all 3586
all 3587
all 3588
= 634 2438
imp 3590 89
all 3591
imp 3592 89
+ 2443 127
= 17 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 3593 3599
imp 3600 89
imp 3601 89
imp 2436 3602
imp 3603 89
imp 3604 89
imp 254 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3553 2310
imp 3614 89
imp 3615 89
imp 3459 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 186
imp 3613 3625
imp 565 3626
imp 432 3627
all 3628
all 3629
all 3630
all 3631
= 239 112
imp 3633 89
all 3634
imp 3635 89
imp 3575 186
imp 2423 3637
imp 3636 3638
imp 432 3639
all 3640
all 3641
all 3642
all 3643
imp 3385 2890
imp 3645 89
imp 3646 89
imp 1075 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3396 104
imp 3655 3656
all 3657
all 3658
all 3659
all 3660
= 113 3046
imp 3662 89
all 3663
imp 3664 89
= 18 3049
imp 3665 3666
+ 3046 1
= 3668 112
imp 3669 89
all 3670
imp 3671 89
imp 3672 1571
imp 3673 89
imp 3667 3674
imp 3675 89
+ 274 584
= 231 3677
imp 3678 89
all 3679
imp 3680 89
+ 127 274
= 231 3682
imp 3681 3683
+ 3677 1
= 3685 51
imp 3686 89
all 3687
imp 3688 89
imp 3689 191
imp 3690 89
imp 3684 3691
imp 3692 89
imp 3693 2883
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 2310
imp 3699 89
imp 3700 89
imp 1075 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3396 3709
imp 3676 3710
imp 1880 3711
all 3712
all 3713
all 3714
all 3715
= 239 127
imp 3717 89
all 3718
imp 3719 89
= 128 3209
imp 3721 89
all 3722
imp 3723 89
= 2157 3046
imp 3724 3725
= 3215 127
imp 3727 89
all 3728
imp 3729 89
imp 3730 2655
imp 3731 89
imp 3726 3732
imp 3733 89
imp 1079 845
all 3735
all 3736
imp 3737 2215
imp 3738 89
imp 3739 89
imp 254 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 2526 2310
imp 3749 89
imp 3750 89
imp 1204 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 186
imp 3748 3760
imp 3734 3761
imp 1576 3762
imp 3720 3763
all 3764
all 3765
all 3766
all 3767
all 3768
+ 1004 238
= 169 3770
imp 3771 89
all 3772
imp 3773 89
imp 3774 924
all 3775
all 3776
+ 762 238
s 3778
* 3779 5
s 3780
= 634 3781
imp 3782 89
all 3783
imp 3784 89
* 1 3781
+ 3786 127
= 17 3787
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
imp 3785 3792
imp 3793 89
imp 3794 89
imp 3777 3795
imp 3796 89
imp 3797 89
imp 254 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
+ 584 238
= 1207 3807
imp 3808 89
all 3809
imp 3810 89
imp 3811 191
+ 3807 1
= 3813 591
imp 3814 89
all 3815
imp 3816 89
+ 795 238
+ 3818 112
= 3819 1004
+ 1258 238
= 169 3821
imp 3822 89
all 3823
imp 3824 89
imp 3825 924
all 3826
all 3827
+ 1266 238
s 3829
* 3830 5
s 3831
= 634 3832
imp 3833 89
all 3834
imp 3835 89
* 1 3832
+ 3837 127
= 17 3838
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
imp 3836 3843
imp 3844 89
imp 3845 89
imp 3828 3846
imp 3847 89
imp 3848 89
imp 254 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 3857 1728
imp 3858 89
imp 3859 89
imp 1257 3860
imp 3861 89
imp 3862 89
imp 3820 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3817 3877
imp 3878 89
imp 3812 3879
imp 3880 89
imp 3881 2310
imp 3882 89
imp 3883 89
imp 3806 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
= 169 3778
imp 3893 89
all 3894
imp 3895 89
imp 3896 845
all 3897
all 3898
s 3807
* 3900 5
s 3901
= 634 3902
imp 3903 89
all 3904
imp 3905 89
* 1 3902
+ 3907 127
= 17 3908
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
imp 3906 3913
imp 3914 89
imp 3915 89
imp 3899 3916
imp 3917 89
imp 3918 89
imp 254 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
+ 127 238
+ 3928 1
= 3929 3209
imp 3930 89
all 3931
imp 3932 89
+ 112 238
+ 3934 17
= 3935 3046
imp 3933 3936
= 3215 3928
imp 3938 89
all 3939
imp 3940 89
imp 3941 2655
imp 3942 89
imp 3937 3943
imp 3944 89
= 3929 274
imp 3946 89
all 3947
imp 3948 89
= 239 3928
imp 3950 89
all 3951
imp 3952 89
+ 274 238
= 239 3954
imp 3955 89
all 3956
imp 3957 89
+ 3954 1
= 3959 584
imp 3960 89
all 3961
imp 3962 89
= 3959 3060
imp 3964 89
all 3965
imp 3966 89
+ 3928 112
= 3968 3209
imp 3967 3969
+ 3060 1
= 3971 3954
imp 3972 89
all 3973
imp 3974 89
= 112 0
imp 3975 3976
imp 3977 89
imp 3970 3978
imp 3979 89
= 169 3818
imp 3981 89
all 3982
imp 3983 89
imp 3984 2386
all 3985
all 3986
+ 591 238
s 3988
* 3989 5
s 3990
= 1012 3991
imp 3992 89
all 3993
imp 3994 89
* 1 3991
+ 3996 274
= 17 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
imp 3995 4002
imp 4003 89
imp 4004 89
imp 3987 4005
imp 4006 89
imp 4007 89
imp 254 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
+ 1145 238
= 169 4017
imp 4018 89
all 4019
imp 4020 89
imp 4021 924
all 4022
all 4023
s 3818
* 4025 5
s 4026
= 634 4027
imp 4028 89
all 4029
imp 4030 89
* 1 4027
+ 4032 127
= 17 4033
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 4031 4038
imp 4039 89
imp 4040 89
imp 4024 4041
imp 4042 89
imp 4043 89
imp 254 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
+ 1013 1
= 4053 3988
imp 4054 89
all 4055
imp 4056 89
imp 4057 191
+ 3988 1
= 4059 762
imp 4060 89
all 4061
imp 4062 89
+ 3770 112
= 4064 1145
v n16
= 169 4066
imp 4067 89
all 4068
imp 4069 89
imp 4070 924
all 4071
all 4072
* 3488 5
s 4074
= 1012 4075
imp 4076 89
all 4077
imp 4078 89
* 1 4075
+ 4080 274
= 17 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4079 4086
imp 4087 89
imp 4088 89
imp 4073 4089
imp 4090 89
imp 4091 89
imp 254 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
+ 1221 238
= 169 4101
imp 4102 89
all 4103
imp 4104 89
imp 4105 924
all 4106
all 4107
+ 1229 238
s 4109
* 4110 5
s 4111
= 634 4112
imp 4113 89
all 4114
imp 4115 89
* 1 4112
+ 4117 127
= 17 4118
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
imp 4116 4123
imp 4124 89
imp 4125 89
imp 4108 4126
imp 4127 89
imp 4128 89
imp 254 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 1728
imp 4138 89
imp 4139 89
imp 4100 4140
imp 4141 89
imp 4142 89
imp 4065 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4063 4157
imp 4158 89
imp 4058 4159
imp 4160 89
imp 4161 2310
imp 4162 89
imp 4163 89
imp 4052 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
= 737 5
imp 4173 89
all 4174
imp 4175 89
imp 4172 4176
imp 4016 4177
imp 3980 4178
imp 3963 4179
imp 3958 4180
= 239 3807
imp 4182 89
all 4183
imp 4184 89
= 3813 3062
imp 4186 89
all 4187
imp 4188 89
+ 3954 127
= 4190 3060
imp 4189 4191
+ 3062 1
= 4193 3807
imp 4194 89
all 4195
imp 4196 89
imp 4197 1212
imp 4198 89
imp 4192 4199
imp 4200 89
* 5 795
s 4202
+ 4203 1
= 4204 280
imp 4205 89
all 4206
imp 4207 89
+ 285 4202
= 127 4209
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
imp 4208 4214
imp 4215 89
imp 273 4216
imp 3774 4217
all 4218
all 4219
imp 4220 3795
imp 4221 89
imp 4222 89
imp 254 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
= 169 3829
imp 4232 89
all 4233
imp 4234 89
imp 4235 924
all 4236
all 4237
s 3770
* 4239 5
s 4240
= 634 4241
imp 4242 89
all 4243
imp 4244 89
* 1 4241
+ 4246 127
= 17 4247
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 4245 4252
imp 4253 89
imp 4254 89
imp 4238 4255
imp 4256 89
imp 4257 89
imp 254 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
+ 1153 1
= 4267 3778
imp 4268 89
all 4269
imp 4270 89
imp 4271 191
+ 3778 1
= 4273 795
imp 4274 89
all 4275
imp 4276 89
+ 4017 112
= 4278 1266
v n17
= 169 4280
imp 4281 89
all 4282
imp 4283 89
imp 4284 924
all 4285
all 4286
s 1221
* 4288 5
s 4289
= 1012 4290
imp 4291 89
all 4292
imp 4293 89
* 1 4290
+ 4295 274
= 17 4296
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
imp 4294 4301
imp 4302 89
imp 4303 89
imp 4287 4304
imp 4305 89
imp 4306 89
imp 254 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
+ 4066 238
= 169 4316
imp 4317 89
all 4318
imp 4319 89
imp 4320 924
all 4321
all 4322
s 3821
* 4324 5
s 4325
= 634 4326
imp 4327 89
all 4328
imp 4329 89
* 1 4326
+ 4331 127
= 17 4332
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
imp 4330 4337
imp 4338 89
imp 4339 89
imp 4323 4340
imp 4341 89
imp 4342 89
imp 254 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 4351 1728
imp 4352 89
imp 4353 89
imp 4315 4354
imp 4355 89
imp 4356 89
imp 4279 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 4277 4371
imp 4372 89
imp 4272 4373
imp 4374 89
imp 4375 2310
imp 4376 89
imp 4377 89
imp 4266 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4386 186
imp 4231 4387
imp 4201 4388
imp 3817 4389
imp 4185 4390
all 4391
= 239 3988
imp 4393 89
all 4394
imp 4395 89
= 4059 3220
imp 4397 89
all 4398
imp 4399 89
+ 3807 17
= 4401 3062
imp 4400 4402
+ 3220 1
= 4404 3988
imp 4405 89
all 4406
imp 4407 89
imp 4408 2655
imp 4409 89
imp 4403 4410
imp 4411 89
imp 4021 845
all 4413
all 4414
imp 4415 4041
imp 4416 89
imp 4417 89
imp 254 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
= 169 4109
imp 4427 89
all 4428
imp 4429 89
imp 4430 924
all 4431
all 4432
s 4017
* 4434 5
s 4435
= 634 4436
imp 4437 89
all 4438
imp 4439 89
* 1 4436
+ 4441 127
= 17 4442
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
imp 4440 4447
imp 4448 89
imp 4449 89
imp 4433 4450
imp 4451 89
imp 4452 89
imp 254 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
+ 1621 1
= 4462 3818
imp 4463 89
all 4464
imp 4465 89
imp 4466 191
+ 3818 1
= 4468 1004
imp 4469 89
all 4470
imp 4471 89
+ 3829 112
= 4473 1229
v n18
= 169 4475
imp 4476 89
all 4477
imp 4478 89
imp 4479 924
all 4480
all 4481
s 4066
* 4483 5
s 4484
= 1012 4485
imp 4486 89
all 4487
imp 4488 89
* 1 4485
+ 4490 274
= 17 4491
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
imp 4489 4496
imp 4497 89
imp 4498 89
imp 4482 4499
imp 4500 89
imp 4501 89
imp 254 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
+ 4280 238
= 169 4511
imp 4512 89
all 4513
imp 4514 89
imp 4515 924
all 4516
all 4517
s 4101
* 4519 5
s 4520
= 634 4521
imp 4522 89
all 4523
imp 4524 89
* 1 4521
+ 4526 127
= 17 4527
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
imp 4525 4532
imp 4533 89
imp 4534 89
imp 4518 4535
imp 4536 89
imp 4537 89
imp 254 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4546 1728
imp 4547 89
imp 4548 89
imp 4510 4549
imp 4550 89
imp 4551 89
imp 4474 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4472 4566
imp 4567 89
imp 4467 4568
imp 4569 89
imp 4570 2310
imp 4571 89
imp 4572 89
imp 4461 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 186
imp 4426 4582
imp 4412 4583
imp 4063 4584
imp 4396 4585
all 4586
all 4587
= 128 795
imp 4589 89
all 4590
imp 4591 89
= 128 3109
imp 4593 89
all 4594
imp 4595 89
= 2157 3220
imp 4596 4597
+ 3109 1
= 4599 127
imp 4600 89
all 4601
imp 4602 89
imp 4603 2655
imp 4604 89
imp 4598 4605
imp 4606 89
+ 1586 1
= 4608 584
imp 4609 89
all 4610
imp 4611 89
imp 4612 191
= 1214 1145
imp 4614 89
all 4615
imp 4616 89
= 1219 1258
v n19
= 169 4619
imp 4620 89
all 4621
imp 4622 89
imp 4623 924
all 4624
all 4625
s 4280
* 4627 5
s 4628
= 1012 4629
imp 4630 89
all 4631
imp 4632 89
* 1 4629
+ 4634 274
= 17 4635
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
imp 4633 4640
imp 4641 89
imp 4642 89
imp 4626 4643
imp 4644 89
imp 4645 89
imp 254 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 4654 2505
imp 4655 89
imp 4656 89
imp 4618 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4617 4671
imp 4672 89
imp 4613 4673
imp 4674 89
imp 4675 2310
imp 4676 89
imp 4677 89
imp 1204 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4686 186
imp 3748 4687
imp 4607 4688
imp 4592 4689
imp 3720 4690
all 4691
all 4692
all 4693
hyp
spec 3768 127 4695
spec 4694 3934 4696
spec 4588 17 4697
spec 4392 5 4698
spec 4181 1 4699
+ 238 112
= 4701 3934
spec 3951 112 4695
+ 238 127
= 4704 1
+ 51 112
+ 51 4706
= 1 3928
= 3928 1
+ 51 51
+ 112 4710
+ 127 4710
= 4712 1
+ 51 3049
+ 51 3046
= 4715 231
+ 1 127
= 128 4717
spec 15 112 4695
spec 4718 51 4719
refl 4714
law 4721
subst 4716 3049 4706 4720 4722
+ 127 231
+ 51 128
= 4724 4725
+ 274 8
+ 5 2248
= 4727 4728
all 4729
spec 34 112 4695
spec 4730 51 4731
spec 4726 51 4732
subst 4713 4714 4707 4723 4733
= 3928 128
= 1 4710
= 4710 1
+ 51 0
s 4738
= 4739 193
add0 51
law 4741
refl 4739
law 4743
subst 4740 4738 51 4742 4744
addS 51 0
law 4746
subst 4737 4739 238 4745 4747
refl 4710
law 4749
subst 4736 4710 238 4748 4750
refl 3934
law 4752
subst 4735 238 4710 4751 4753
subst 4709 4711 4707 4734 4754
subst 4708 3934 4707 4755 4753
+ 4710 112
+ 4710 1
+ 51 231
= 4758 4759
+ 51 5
+ 4761 1
+ 51 8
= 4762 4763
all 4764
spec 23 51 4695
spec 4765 51 4766
spec 4760 112 4767
= 4704 4717
refl 4701
law 4770
subst 4769 238 4710 4751 4771
subst 4705 4757 4707 4768 4772
subst 4705 4707 3934 4756 4773
mp 4702 4703 4774
intro 4775
mp 3953 4700 4776
mp 3949 4777 4695
imp 3967 3930
imp 3975 191
imp 4780 89
imp 4779 4781
imp 4782 89
imp 3930 4783
= 8 3060
= 25 3062
imp 4786 89
all 4787
imp 4788 89
imp 4789 4785
= 4193 17
imp 4791 89
all 4792
imp 4793 89
imp 4794 191
imp 4795 89
imp 4790 4796
imp 4797 89
imp 4785 4798
all 4799
spec 3407 3046 4695
spec 4800 3934 4801
spec 4784 17 4802
= 3968 1
+ 3049 17
+ 4805 51
+ 3046 112
+ 4807 51
+ 1 51
= 4808 4809
= 3668 274
imp 4811 89
all 4812
imp 4813 89
= 4805 127
imp 4814 4815
= 2248 3046
imp 4817 89
all 4818
imp 4819 89
imp 4820 2655
imp 4821 89
imp 4816 4822
mp 4816 4695 4695
intro 4824
intro 4825
mp 4823 4695 4826
intro 4827
dne 4828
= 3668 3928
imp 4830 89
all 4831
imp 4832 89
= 3215 3954
imp 4834 89
all 4835
imp 4836 89
= 3959 5
imp 4838 89
all 4839
imp 4840 89
= 3215 5
imp 4842 89
all 4843
imp 4844 89
imp 4841 4845
imp 4837 4846
= 3971 17
imp 4848 89
all 4849
imp 4850 89
= 3971 5
imp 4852 89
all 4853
imp 4854 89
imp 108 4855
imp 4851 4856
all 4857
spec 125 3049 4695
spec 4858 3934 4859
spec 4847 127 4860
+ 3049 51
= 4862 3934
spec 4831 51 4695
+ 3046 51
= 4865 1
+ 4706 51
+ 51 127
+ 4868 51
= 4869 1
+ 4868 1
= 4871 4725
spec 4765 112 4766
spec 4872 51 4873
subst 4870 4714 4707 4723 4874
= 4865 4809
refl 4862
law 4877
subst 4876 3049 4706 4720 4878
subst 4866 4867 4707 4875 4879
subst 4866 4707 3934 4756 4880
mp 4863 4864 4881
intro 4882
mp 4833 4861 4883
mp 3949 4884 4695
mp 4814 4829 4885
refl 4806
law 4887
subst 4810 4805 127 4886 4888
+ 17 112
+ 51 4890
+ 51 4891
= 1 4808
= 4808 1
+ 4891 51
+ 112 127
+ 51 4896
+ 4897 51
= 4898 1
+ 4890 51
+ 51 4900
+ 4896 51
+ 51 4902
= 4903 231
= 4902 1
+ 17 4706
+ 112 231
+ 51 113
= 4907 4908
+ 127 8
+ 5 128
= 4910 4911
all 4912
spec 34 17 4695
spec 4913 51 4914
spec 4909 112 4915
+ 17 3049
+ 112 3046
= 4918 113
refl 4917
law 4920
subst 4919 3049 4706 4720 4921
+ 4896 1
+ 112 128
= 4923 4924
+ 127 5
+ 4926 1
= 4927 4910
all 4928
spec 23 17 4695
spec 4929 112 4930
spec 4925 51 4931
subst 4905 4917 4906 4922 4932
subst 4905 4906 4891 4916 4933
refl 4901
law 4935
subst 4904 4900 4891 4934 4936
+ 4897 1
+ 51 4923
= 4938 4939
spec 4765 4890 4766
spec 4940 51 4941
subst 4899 4901 4892 4937 4942
= 4807 1
+ 4706 17
+ 4868 112
= 4946 1
+ 51 2157
+ 51 1002
= 4949 231
spec 4718 17 4719
refl 4948
law 4952
subst 4950 2157 4890 4951 4953
spec 4872 17 4873
subst 4947 4948 4891 4954 4955
+ 1 112
= 4807 4957
refl 4805
law 4959
subst 4958 3049 4706 4720 4960
subst 4944 4945 4891 4956 4961
subst 4810 4805 4891 4962 4888
subst 4894 4895 4892 4943 4963
subst 4893 4806 4892 4964 4888
+ 4707 17
+ 51 4868
+ 4967 112
= 4968 1
+ 51 4945
+ 51 4946
= 4971 231
refl 4970
law 4973
subst 4972 4945 4891 4956 4974
+ 4967 1
+ 51 4871
= 4976 4977
spec 4765 4706 4766
spec 4978 17 4979
subst 4969 4970 4892 4975 4980
= 3968 4957
refl 3935
law 4983
subst 4982 3934 4707 4755 4984
subst 4804 4966 4892 4981 4985
subst 4804 4892 4806 4965 4986
subst 4804 4806 3046 4889 4987
mp 3936 4803 4988
mp 3945 4778 4989
mp 3927 4990 4695
mp 3892 4991 4695
intro 4992
intro 4993
intro 4994
gen 4995
gen 4996
gen 4997
intro 4998
gen 4999
gen 5000
intro 5001
+ 584 591
= 231 5003
imp 5004 89
all 5005
imp 5006 89
imp 5007 3678
+ 5003 1
= 5009 51
imp 5010 89
all 5011
imp 5012 89
imp 5013 191
imp 5014 89
imp 5008 5015
imp 5016 89
imp 5017 2811
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5022 2310
imp 5023 89
imp 5024 89
imp 1204 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
= 239 274
imp 5034 89
all 5035
imp 5036 89
imp 1044 2386
all 5038
all 5039
imp 5040 1357
imp 5041 89
imp 5042 89
imp 254 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
+ 591 762
= 231 5052
imp 5053 89
all 5054
imp 5055 89
imp 5056 5004
+ 5052 1
= 5058 51
imp 5059 89
all 5060
imp 5061 89
imp 5062 191
imp 5063 89
imp 5057 5064
imp 5065 89
= 7 762
imp 5067 89
all 5068
imp 5069 89
imp 5070 1571
+ 762 1
= 5072 5
imp 5073 89
all 5074
imp 5075 89
+ 1145 112
= 5077 127
= 634 4075
imp 5079 89
all 5080
imp 5081 89
+ 4080 127
= 17 5083
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
imp 5082 5088
imp 5089 89
imp 5090 89
imp 4073 5091
imp 5092 89
imp 5093 89
imp 254 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 5102 1654
imp 5103 89
imp 5104 89
imp 1368 5105
imp 5106 89
imp 5107 89
imp 5078 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5076 5122
imp 5123 89
imp 5071 5124
imp 5125 89
imp 5126 89
imp 5066 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5132 2310
imp 5133 89
imp 5134 89
imp 1930 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5143 4176
imp 5051 5144
imp 5037 5145
imp 432 5146
= 231 274
imp 5148 89
all 5149
imp 5150 89
= 239 584
imp 5152 89
all 5153
imp 5154 89
imp 1008 4217
all 5156
all 5157
imp 5158 1193
imp 5159 89
imp 5160 89
imp 254 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
+ 762 795
= 231 5170
imp 5171 89
all 5172
imp 5173 89
imp 5174 5053
+ 5170 1
= 5176 51
imp 5177 89
all 5178
imp 5179 89
imp 5180 191
imp 5181 89
imp 5175 5182
imp 5183 89
= 7 795
imp 5185 89
all 5186
imp 5187 89
imp 5188 1571
+ 795 1
= 5190 5
imp 5191 89
all 5192
imp 5193 89
+ 1266 112
= 5195 127
= 634 4290
imp 5197 89
all 5198
imp 5199 89
+ 4295 127
= 17 5201
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
imp 5200 5206
imp 5207 89
imp 5208 89
imp 4287 5209
imp 5210 89
imp 5211 89
imp 254 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 5220 1654
imp 5221 89
imp 5222 89
imp 1368 5223
imp 5224 89
imp 5225 89
imp 5196 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 5194 5240
imp 5241 89
imp 5189 5242
imp 5243 89
imp 5244 89
imp 5184 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 5250 2310
imp 5251 89
imp 5252 89
imp 1648 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5261 186
imp 5169 5262
imp 5155 5263
imp 5151 5264
all 5265
= 231 584
imp 5267 89
all 5268
imp 5269 89
* 5 1004
s 5271
+ 5272 1
= 5273 280
imp 5274 89
all 5275
imp 5276 89
+ 285 5271
= 127 5278
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
imp 5277 5283
imp 5284 89
imp 273 5285
imp 1482 5286
all 5287
all 5288
imp 5289 1536
imp 5290 89
imp 5291 89
imp 254 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
+ 795 584
= 231 5301
imp 5302 89
all 5303
imp 5304 89
+ 762 274
= 231 5306
imp 5305 5307
+ 5301 1
= 5309 51
imp 5310 89
all 5311
imp 5312 89
imp 5313 191
imp 5314 89
imp 5308 5315
imp 5316 89
imp 5317 2883
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 2310
imp 5323 89
imp 5324 89
imp 1075 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 5333 186
imp 5300 5334
imp 3636 5335
imp 5270 5336
all 5337
all 5338
spec 3643 17 4695
spec 5339 112 5340
spec 5266 5 5341
spec 5147 1 5342
= 0 17
imp 5344 89
= 2 112
imp 5346 89
all 5347
imp 5348 89
= 0 1
imp 5350 89
imp 5351 235
imp 97 5352
spec 210 0 4695
spec 5353 17 5354
spec 97 17 4695
mp 5349 5355 5356
= 1012 274
imp 5358 89
all 5359
imp 5360 89
spec 181 127 4695
imp 2252 3485
imp 3334 5363
= 1207 17
imp 5365 89
all 5366
imp 5367 89
= 1207 5
imp 5369 89
all 5370
imp 5371 89
imp 108 5372
imp 5368 5373
all 5374
spec 125 633 4695
spec 5375 112 5376
spec 5364 127 5377
= 633 112
= 635 1
imp 5380 3485
spec 110 633 4695
spec 5381 112 5382
= 3209 1
= 128 127
= 1 112
refl 17
law 5387
subst 5386 17 0 4695 5388
add0 112
law 5390
subst 5385 0 17 5389 5391
= 1 1002
mp 3726 4695 4695
intro 5394
intro 5395
mp 3733 4695 5396
intro 5397
dne 5398
= 2248 3209
imp 5400 89
all 5401
imp 5402 89
imp 2857 2252
imp 3339 5404
= 1214 17
imp 5406 89
all 5407
imp 5408 89
imp 108 2857
imp 5409 5410
all 5411
spec 125 112 4695
spec 5412 127 5413
spec 5405 3046 5414
mp 1576 5415 4695
= 3046 3046
spec 5401 51 4695
refl 3046
law 5419
mp 5417 5418 5420
intro 5421
mp 5403 5416 5422
mp 3724 5399 5423
refl 2157
law 5425
subst 5393 2157 3046 5424 5426
subst 5384 2157 112 5392 5427
= 1 3209
+ 1 274
= 2248 5430
spec 15 127 4695
spec 5431 51 5432
subst 5429 3046 4868 5433 5420
s 2958
s 2953
= 5436 193
add0 127
law 5438
refl 5435
law 5440
subst 5437 2958 127 5439 5441
addS 127 0
law 5443
subst 5384 5435 633 5442 5444
subst 5429 3046 633 5445 5420
subst 5380 3046 4868 5433 5446
subst 5380 4868 3046 5434 5447
subst 5380 3046 112 5428 5448
mp 5379 5383 5449
mp 1570 5378 5450
mp 1576 5451 4695
mp 5361 5362 5452
intro 5453
refl 0
law 5455
subst 191 0 17 4695 5456
mp 2655 5454 5457
intro 5458
mp 5345 5357 5459
mp 565 5343 5460
mp 3720 5461 4695
mp 3748 5462 4695
= 2248 3060
imp 5464 89
all 5465
imp 5466 89
= 1002 3209
imp 5467 5468
= 3971 274
imp 5470 89
all 5471
imp 5472 89
imp 5473 3976
imp 5474 89
imp 5469 5475
imp 5476 89
= 4053 591
imp 5478 89
all 5479
imp 5480 89
imp 5481 191
= 2756 762
imp 5483 89
all 5484
imp 5485 89
= 2761 1145
imp 2786 1728
imp 5488 89
imp 5489 89
imp 4100 5490
imp 5491 89
imp 5492 89
imp 5487 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 5486 5507
imp 5508 89
imp 5482 5509
imp 5510 89
imp 5511 2310
imp 5512 89
imp 5513 89
imp 1930 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
imp 5522 5143
imp 5477 5523
imp 3339 5524
= 1214 3062
imp 5526 89
all 5527
imp 5528 89
= 547 3060
imp 5529 5530
= 4193 584
imp 5532 89
all 5533
imp 5534 89
imp 5535 1571
imp 5536 89
imp 5531 5537
imp 5538 89
= 4267 762
imp 5540 89
all 5541
imp 5542 89
imp 5543 191
= 5072 795
imp 5545 89
all 5546
imp 5547 89
= 5077 1266
imp 5102 1728
imp 5550 89
imp 5551 89
imp 4315 5552
imp 5553 89
imp 5554 89
imp 5549 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
imp 5548 5569
imp 5570 89
imp 5544 5571
imp 5572 89
imp 5573 2310
imp 5574 89
imp 5575 89
imp 1648 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
+ 274 795
= 231 5585
imp 5586 89
all 5587
imp 5588 89
+ 127 762
= 231 5590
imp 5589 5591
+ 5585 1
= 5593 51
imp 5594 89
all 5595
imp 5596 89
imp 5597 191
imp 5598 89
imp 5592 5599
imp 5600 89
imp 5601 5245
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
imp 5606 2310
imp 5607 89
imp 5608 89
imp 1648 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5584 5617
imp 5539 5618
imp 1218 5619
all 5620
= 113 762
imp 5622 89
all 5623
imp 5624 89
= 113 3220
imp 5626 89
all 5627
imp 5628 89
= 18 3062
imp 5629 5630
= 4404 112
imp 5632 89
all 5633
imp 5634 89
imp 5635 1571
imp 5636 89
imp 5631 5637
imp 5638 89
= 4462 274
imp 5640 89
all 5641
imp 5642 89
imp 5643 191
= 2248 1004
imp 5645 89
all 5646
imp 5647 89
= 2253 1229
imp 4510 2914
imp 5650 89
imp 5651 89
imp 5649 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5648 5666
imp 5667 89
imp 5644 5668
imp 5669 89
imp 5670 2310
imp 5671 89
imp 5672 89
imp 1075 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 3709
imp 5639 5682
imp 5625 5683
all 5684
all 5685
spec 3715 127 4695
spec 5686 112 5687
spec 5621 17 5688
spec 5525 1 5689
mp 1576 5690 4695
mp 3734 5691 4695
mp 3759 5692 4695
mp 5033 5463 5693
intro 5694
intro 5695
intro 5696
intro 5697
intro 5698
gen 5699
gen 5700
gen 5701
gen 5702
gen 5703
mp 3769 5002 5704
intro 5705
imp 5033 89
all 5707
+ 591 274
= 231 5709
imp 5710 89
all 5711
imp 5712 89
+ 584 127
= 231 5714
imp 5713 5715
+ 5709 1
= 5717 51
imp 5718 89
all 5719
imp 5720 89
imp 5721 191
imp 5722 89
imp 5716 5723
imp 5724 89
imp 5725 2303
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5730 2310
imp 5731 89
imp 5732 89
imp 2226 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
spec 2325 5 4695
spec 5744 17 5745
imp 5022 2890
imp 5747 89
imp 5748 89
imp 1204 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 2526 2890
imp 5758 89
imp 5759 89
imp 1204 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 5511 2890
imp 5769 89
imp 5770 89
imp 1930 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 5522 104
imp 5779 5780
imp 5573 2890
imp 5782 89
imp 5783 89
imp 1648 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 5584 104
imp 5792 5793
all 5794
imp 5670 2890
imp 5796 89
imp 5797 89
imp 1075 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5681 104
imp 5806 5807
all 5808
all 5809
spec 3660 127 4695
spec 5810 112 5811
spec 5795 1 5812
spec 5781 5 5813
= 231 4896
imp 5815 89
all 5816
imp 5817 89
= 4868 4890
imp 5818 5819
= 4923 51
imp 5821 89
all 5822
imp 5823 89
imp 5824 1212
imp 5825 89
imp 5820 5826
imp 5827 89
imp 5132 2890
imp 5829 89
imp 5830 89
imp 1930 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 3683 89
all 5840
imp 5841 89
imp 5842 5815
+ 3682 1
= 5844 51
imp 5845 89
all 5846
imp 5847 89
imp 5848 191
imp 5849 89
imp 5843 5850
imp 5851 89
= 737 591
imp 5853 89
all 5854
imp 5855 89
imp 5856 191
= 2756 112
imp 5858 89
all 5859
imp 5860 89
= 2761 584
imp 1180 5490
imp 5863 89
imp 5864 89
imp 5862 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5861 5879
imp 5880 89
imp 5857 5881
imp 5882 89
imp 5883 2890
imp 5884 89
imp 5885 89
imp 1930 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5852 5894
imp 5839 5895
imp 5250 2890
imp 5897 89
imp 5898 89
imp 1648 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
= 737 762
imp 5908 89
all 5909
imp 5910 89
imp 5911 191
= 5072 112
imp 5913 89
all 5914
imp 5915 89
= 5077 584
imp 1180 5552
imp 5918 89
imp 5919 89
imp 5917 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5916 5934
imp 5935 89
imp 5912 5936
imp 5937 89
imp 5938 2890
imp 5939 89
imp 5940 89
imp 1648 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 3693 5949
imp 5907 5950
all 5951
imp 5322 2890
imp 5953 89
imp 5954 89
imp 1075 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
= 231 1881
imp 5964 89
all 5965
imp 5966 89
+ 274 17
= 231 5968
imp 5967 5969
+ 1881 1
= 5971 51
imp 5972 89
all 5973
imp 5974 89
imp 5975 191
imp 5976 89
imp 5970 5977
imp 5978 89
imp 5979 2946
imp 5963 5980
all 5981
all 5982
spec 2951 17 4695
spec 5983 112 5984
spec 5952 1 5985
spec 5896 127 5986
mp 5033 5987 4695
imp 5815 5852
= 8 3682
= 25 3677
imp 5991 89
all 5992
imp 5993 89
imp 5994 5990
= 3685 17
imp 5996 89
all 5997
imp 5998 89
imp 5999 191
imp 6000 89
imp 5995 6001
imp 6002 89
imp 5990 6003
all 6004
spec 3407 4890 4695
spec 6005 51 6006
spec 5989 127 6007
+ 51 274
= 6009 1
subst 5384 2157 4890 4951 5427
subst 6010 3046 4890 6011 5434
mp 5819 6008 6012
mp 5828 5988 6013
mp 3759 5814 6014
mp 5768 6015 4695
subst 5143 1 5 6016 4695
mp 5757 4695 6017
intro 6018
gen 6019
mp 5708 5746 6020
intro 6021
dne 6022
intro 6023
intro 6024
intro 6025
gen 6026
gen 6027
gen 6028
gen 6029
mp 3716 5706 6030
intro 6031
imp 1109 89
all 6033
spec 988 17 4695
imp 3385 89
all 6036
imp 5368 191
= 25 591
imp 6039 89
all 6040
imp 6041 89
= 1143 1004
imp 1257 1845
imp 6044 89
imp 6045 89
imp 6043 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 6042 6060
imp 6061 89
imp 6038 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
spec 2151 127 4695
spec 6067 112 6068
= 112 17
= 127 1
imp 5511 2528
imp 6072 89
imp 6073 89
imp 1930 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
= 274 59
imp 6083 89
imp 5573 6084
imp 6085 89
imp 6086 89
imp 1648 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
= 112 70
imp 2526 6096
imp 1040 6097
imp 6095 6098
= 4462 795
imp 6100 89
all 6101
imp 6102 89
imp 6103 191
= 5190 1004
imp 6105 89
all 6106
imp 6107 89
= 5195 1229
imp 5220 1728
imp 6110 89
imp 6111 89
imp 4510 6112
imp 6113 89
imp 6114 89
imp 6109 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6108 6129
imp 6130 89
imp 6104 6131
imp 6132 89
= 584 59
imp 6134 89
imp 6133 6135
imp 6136 89
imp 6137 89
imp 2278 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 5511 2527
imp 1930 6147
imp 6146 6148
all 6149
= 4608 1004
imp 6151 89
all 6152
imp 6153 89
imp 6154 191
+ 1004 1
= 6156 1145
imp 6157 89
all 6158
imp 6159 89
+ 1229 112
= 6161 1258
= 634 4485
imp 6163 89
all 6164
imp 6165 89
+ 4490 127
= 17 6167
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
imp 6166 6172
imp 6173 89
imp 6174 89
imp 4482 6175
imp 6176 89
imp 6177 89
imp 254 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
imp 6186 1728
imp 6187 89
imp 6188 89
imp 4654 6189
imp 6190 89
imp 6191 89
imp 6162 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 6160 6206
imp 6207 89
imp 6155 6208
imp 6209 89
imp 6210 2528
imp 6211 89
imp 6212 89
imp 1294 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 5573 2309
imp 1648 6222
imp 6221 6223
all 6224
all 6225
+ 1267 1
= 6227 584
imp 6228 89
all 6229
imp 6230 89
imp 6231 191
= 1214 1266
imp 6233 89
all 6234
imp 6235 89
= 1219 1221
v n20
= 169 6238
imp 6239 89
all 6240
imp 6241 89
imp 6242 924
all 6243
all 6244
s 4475
* 6246 5
s 6247
= 1012 6248
imp 6249 89
all 6250
imp 6251 89
* 1 6248
+ 6253 274
= 17 6254
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
imp 6252 6259
imp 6260 89
imp 6261 89
imp 6245 6262
imp 6263 89
imp 6264 89
imp 254 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6273 2505
imp 6274 89
imp 6275 89
imp 6237 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 6236 6290
imp 6291 89
imp 6232 6292
imp 6293 89
imp 6294 2528
imp 6295 89
imp 6296 89
imp 1204 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
= 4462 127
imp 6306 89
all 6307
imp 6308 89
imp 6309 191
= 128 1004
imp 6311 89
all 6312
imp 6313 89
= 1577 1229
imp 4510 2543
imp 6316 89
imp 6317 89
imp 6315 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 6314 6332
imp 6333 89
imp 6310 6334
imp 6335 89
imp 6336 2309
imp 2226 6337
imp 6305 6338
all 6339
all 6340
all 6341
spec 2571 274 4695
spec 6342 127 6343
spec 6226 17 6344
spec 6150 5 6345
spec 6099 1 6346
mp 6082 6347 4695
mp 1075 6348 4695
mp 3385 6349 4695
subst 5386 17 59 6350 5388
imp 5511 6084
imp 6352 89
imp 6353 89
imp 1930 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
imp 5573 6135
imp 6363 89
imp 6364 89
imp 1648 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
= 127 70
imp 2526 6374
imp 1040 6375
imp 6373 6376
= 591 59
imp 6378 89
imp 6133 6379
imp 6380 89
imp 6381 89
imp 2278 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 5511 6083
imp 1930 6391
imp 6390 6392
all 6393
spec 6226 112 6344
spec 6394 5 6395
spec 6377 1 6396
mp 6362 6397 4695
mp 1075 6398 4695
mp 3385 6399 4695
subst 6071 59 17 6351 6400
mp 6070 4695 6401
intro 6402
gen 6403
mp 6037 6069 6404
intro 6405
dne 6406
mp 37 4695 6407
intro 6408
gen 6409
mp 6034 6035 6410
intro 6411
dne 6412
intro 6413
intro 6414
gen 6415
gen 6416
gen 6417
gen 6418
mp 3661 6032 6419
intro 6420
= 112 193
imp 6422 89
all 6423
spec 236 17 4695
= 231 238
imp 6426 89
all 6427
imp 6428 89
= 239 5
imp 6430 89
all 6431
imp 6432 89
imp 6433 235
imp 6429 6434
imp 108 235
imp 319 6436
all 6437
spec 125 51 4695
spec 6438 238 6439
spec 6435 17 6440
spec 102 51 4695
mp 6429 6441 6442
mp 3636 6443 4695
mp 565 6425 6444
imp 2433 924
all 6446
all 6447
imp 6448 3602
imp 6449 89
imp 6450 89
imp 254 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
+ 762 633
= 231 6460
imp 6461 89
all 6462
imp 6463 89
+ 591 373
= 231 6465
imp 6464 6466
+ 6460 1
= 6468 51
imp 6469 89
all 6470
imp 6471 89
imp 6472 191
imp 6473 89
imp 6467 6474
imp 6475 89
= 7 633
imp 6477 89
all 6478
imp 6479 89
imp 6480 1571
= 634 5
imp 6482 89
all 6483
imp 6484 89
= 1688 127
imp 1724 1654
imp 6487 89
imp 6488 89
imp 1368 6489
imp 6490 89
imp 6491 89
imp 6486 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
imp 6485 6506
imp 6507 89
imp 6481 6508
imp 6509 89
imp 6510 89
imp 6476 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
imp 6516 2890
imp 6517 89
imp 6518 89
imp 6459 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
= 169 635
imp 6528 89
all 6529
imp 6530 89
imp 6531 4217
all 6532
all 6533
s 373
* 6535 5
s 6536
= 1012 6537
imp 6538 89
all 6539
imp 6540 89
* 1 6537
+ 6542 274
= 17 6543
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
imp 6541 6548
imp 6549 89
imp 6550 89
imp 6534 6551
imp 6552 89
imp 6553 89
imp 254 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
imp 865 5286
all 6563
all 6564
= 3330 874
imp 6566 89
all 6567
imp 6568 89
+ 879 584
= 17 6570
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
imp 6569 6575
imp 6576 89
imp 6577 89
imp 6565 6578
imp 6579 89
imp 6580 89
imp 254 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
= 169 1013
imp 6590 89
all 6591
imp 6592 89
imp 6593 924
all 6594
all 6595
s 861
* 6597 5
s 6598
= 634 6599
imp 6600 89
all 6601
imp 6602 89
* 1 6599
+ 6604 127
= 17 6605
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
imp 6603 6610
imp 6611 89
imp 6612 89
imp 6596 6613
imp 6614 89
imp 6615 89
imp 254 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
+ 795 635
= 231 6625
imp 6626 89
all 6627
imp 6628 89
imp 6629 6461
+ 6625 1
= 6631 51
imp 6632 89
all 6633
imp 6634 89
imp 6635 191
imp 6636 89
imp 6630 6637
imp 6638 89
= 7 635
imp 6640 89
all 6641
imp 6642 89
imp 6643 1571
= 1012 5
imp 6645 89
all 6646
imp 6647 89
+ 1013 112
= 6649 127
= 634 1770
imp 6651 89
all 6652
imp 6653 89
+ 1775 127
= 17 6655
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
imp 6654 6660
imp 6661 89
imp 6662 89
imp 1767 6663
imp 6664 89
imp 6665 89
imp 254 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6674 1654
imp 6675 89
imp 6676 89
imp 1368 6677
imp 6678 89
imp 6679 89
imp 6650 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
imp 6648 6694
imp 6695 89
imp 6644 6696
imp 6697 89
imp 6698 89
imp 6639 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 6704 2310
imp 6705 89
imp 6706 89
imp 6624 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
imp 6715 6485
imp 6589 6716
imp 319 6717
imp 5270 6718
= 231 591
imp 6720 89
all 6721
imp 6722 89
* 5 1145
s 6724
+ 6725 1
= 6726 280
imp 6727 89
all 6728
imp 6729 89
+ 285 6724
= 127 6731
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
imp 6730 6736
imp 6737 89
imp 273 6738
imp 2433 6739
all 6740
all 6741
imp 6742 3602
imp 6743 89
imp 6744 89
imp 254 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
+ 1004 861
= 231 6754
imp 6755 89
all 6756
imp 6757 89
imp 6758 6626
+ 6754 1
= 6760 51
imp 6761 89
all 6762
imp 6763 89
imp 6764 191
imp 6765 89
imp 6759 6766
imp 6767 89
imp 6768 3548
imp 6769 89
imp 6770 89
all 6771
imp 6772 89
imp 6773 2310
imp 6774 89
imp 6775 89
imp 3459 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 6784 186
imp 6753 6785
imp 565 6786
imp 6723 6787
all 6788
= 231 762
imp 6790 89
all 6791
imp 6792 89
* 5 1266
s 6794
+ 6795 1
= 6796 280
imp 6797 89
all 6798
imp 6799 89
+ 285 6794
= 127 6801
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
imp 6800 6806
imp 6807 89
imp 273 6808
imp 2433 6809
all 6810
all 6811
imp 6812 3602
imp 6813 89
imp 6814 89
imp 254 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
+ 1145 861
= 231 6824
imp 6825 89
all 6826
imp 6827 89
+ 1004 635
= 231 6829
imp 6828 6830
+ 6824 1
= 6832 51
imp 6833 89
all 6834
imp 6835 89
imp 6836 191
imp 6837 89
imp 6831 6838
imp 6839 89
imp 6840 3548
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 6845 2310
imp 6846 89
imp 6847 89
imp 3459 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 6856 186
imp 6823 6857
imp 565 6858
imp 6793 6859
all 6860
all 6861
spec 3631 127 4695
spec 6862 1 6863
spec 6789 17 6864
spec 6719 5 6865
mp 5151 6866 4695
= 239 6
imp 6868 89
all 6869
imp 6870 89
imp 6871 235
spec 342 51 4695
spec 6872 1 6873
subst 6433 112 193 4695 4695
mp 6871 6874 6875
mp 235 6867 6876
imp 583 5286
all 6878
all 6879
s 3037
= 3330 6881
imp 6882 89
all 6883
imp 6884 89
* 1 6881
+ 6886 584
= 17 6887
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
imp 6885 6892
imp 6893 89
imp 6894 89
imp 6880 6895
imp 6896 89
imp 6897 89
imp 254 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
subst 6906 112 193 4695 4695
mp 6562 6877 6907
+ 795 127
= 231 6909
imp 6910 89
all 6911
imp 6912 89
= 231 2253
imp 6913 6914
+ 6909 1
= 6916 51
imp 6917 89
all 6918
imp 6919 89
imp 6920 191
imp 6921 89
imp 6915 6922
imp 6923 89
imp 6924 2722
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
imp 6929 2528
imp 6930 89
imp 6931 89
imp 1547 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
subst 6940 112 193 4695 4695
mp 6527 6908 6941
mp 1841 4695 6942
intro 6943
gen 6944
mp 6424 6445 6945
intro 6946
dne 6947
intro 6948
intro 6949
intro 6950
intro 6951
gen 6952
gen 6953
gen 6954
gen 6955
mp 3644 6421 6956
intro 6957
imp 1079 4217
all 6959
all 6960
imp 6961 1098
imp 6962 89
imp 6963 89
imp 254 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
all 6973
imp 755 5286
all 6975
all 6976
imp 6977 849
imp 6978 89
imp 6979 89
imp 254 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
spec 907 112 4695
spec 6991 17 6992
+ 795 762
= 231 6994
imp 6995 89
all 6996
imp 6997 89
imp 6998 2735
+ 6994 1
= 7000 51
imp 7001 89
all 7002
imp 7003 89
imp 7004 191
imp 7005 89
imp 6999 7006
imp 7007 89
imp 7008 5127
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 7013 2310
imp 7014 89
imp 7015 89
imp 1930 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
all 7025
+ 1004 274
= 231 7027
imp 7028 89
all 7029
imp 7030 89
imp 7031 6910
+ 7027 1
= 7033 51
imp 7034 89
all 7035
imp 7036 89
imp 7037 191
imp 7038 89
imp 7032 7039
imp 7040 89
imp 7041 2303
imp 7042 89
imp 7043 89
all 7044
imp 7045 89
imp 7046 2310
imp 7047 89
imp 7048 89
imp 2226 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
spec 2325 127 4695
spec 7060 112 7061
* 584 17
s 7063
+ 7064 1
= 7065 112
imp 7066 89
all 7067
imp 7068 89
= 634 7064
imp 7070 89
all 7071
imp 7072 89
* 591 112
s 7074
= 1012 7075
imp 7076 89
all 7077
imp 7078 89
+ 7075 1
= 7080 5
imp 7081 89
all 7082
imp 7083 89
imp 7084 6648
imp 7079 7085
= 3330 17
imp 7087 89
all 7088
imp 7089 89
imp 108 3485
imp 7090 7091
all 7092
* 274 5
s 7094
spec 125 373 4695
spec 7093 7095 7096
spec 7086 17 7097
= 373 7095
= 633 1
imp 7100 6648
spec 110 373 4695
spec 7101 7095 7102
= 633 193
= 1 7063
* 584 1
* 1 584
= 7106 7107
spec 66 274 4695
spec 7108 5 7109
refl 7094
law 7111
subst 7105 7094 275 7110 7112
imp 3428 5286
all 7114
all 7115
= 3330 3434
imp 7117 89
all 7118
imp 7119 89
+ 3439 584
= 17 7121
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
imp 7120 7126
imp 7127 89
imp 7128 89
imp 7116 7129
imp 7130 89
imp 7131 89
imp 254 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
all 7138
imp 7139 89
imp 1044 5286
all 7141
all 7142
imp 7143 1064
imp 7144 89
imp 7145 89
imp 254 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 1008 6739
all 7155
all 7156
imp 7157 1029
imp 7158 89
imp 7159 89
imp 254 7160
imp 7161 89
imp 7162 89
all 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
= 169 1621
imp 7169 89
all 7170
imp 7171 89
imp 7172 6739
all 7173
all 7174
s 1013
* 7176 5
s 7177
= 737 7178
imp 7179 89
all 7180
imp 7181 89
* 1 7178
+ 7183 112
= 17 7184
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
imp 7182 7189
imp 7190 89
imp 7191 89
imp 7175 7192
imp 7193 89
imp 7194 89
imp 254 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
* 17 584
= 1 7204
imp 7203 7205
imp 7168 7206
imp 1149 6809
all 7208
all 7209
imp 7210 1919
imp 7211 89
imp 7212 89
imp 254 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 2027 6809
all 7222
all 7223
= 737 2033
imp 7225 89
all 7226
imp 7227 89
+ 2038 112
= 17 7229
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 7228 7234
imp 7235 89
imp 7236 89
imp 7224 7237
imp 7238 89
imp 7239 89
imp 254 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
= 1 830
imp 7248 7249
imp 7221 7250
all 7251
* 5 1229
s 7253
+ 7254 1
= 7255 280
imp 7256 89
all 7257
imp 7258 89
+ 285 7253
= 127 7260
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
imp 7259 7265
imp 7266 89
imp 273 7267
imp 1482 7268
all 7269
all 7270
imp 7271 1536
imp 7272 89
imp 7273 89
imp 254 7274
imp 7275 89
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
all 7280
imp 7281 89
imp 2433 7268
all 7283
all 7284
imp 7285 2452
imp 7286 89
imp 7287 89
imp 254 7288
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
= 1 2371
imp 7296 7297
imp 7282 7298
all 7299
all 7300
spec 2470 274 4695
spec 7301 127 7302
spec 7252 5 7303
spec 7207 112 7304
mp 7154 7305 4695
mp 7140 7306 4695
subst 6071 275 7094 7113 7307
refl 373
law 7309
subst 7104 112 7094 7308 7310
mp 7099 7103 7311
mp 7073 7098 7312
* 2227 5
+ 7314 1
= 7315 112
imp 7316 89
all 7317
imp 7318 89
= 7065 7314
imp 7320 89
all 7321
imp 7322 89
* 2739 17
= 7080 7324
imp 7325 89
all 7326
imp 7327 89
+ 7324 1
= 7329 5
imp 7330 89
all 7331
imp 7332 89
imp 7333 7084
imp 7328 7334
* 762 127
s 7336
+ 7337 1
= 7338 17
imp 7339 89
all 7340
imp 7341 89
= 7338 5
imp 7343 89
all 7344
imp 7345 89
imp 108 7346
imp 7342 7347
all 7348
* 1796 1
spec 125 7095 4695
spec 7349 7350 7351
spec 7335 17 7352
= 3330 2227
imp 7354 89
all 7355
imp 7356 89
= 1207 2739
imp 7358 89
all 7359
imp 7360 89
* 2739 5
= 7080 7362
imp 7363 89
all 7364
imp 7365 89
imp 121 7366
imp 565 7367
imp 7361 7368
= 4053 2734
imp 7370 89
all 7371
imp 7372 89
* 762 17
s 7374
+ 7375 1
* 2734 5
= 7376 7377
imp 7378 89
all 7379
imp 7380 89
imp 108 7381
imp 319 7382
imp 7373 7383
all 7384
= 4267 112
imp 7386 89
all 7387
imp 7388 89
* 795 17
s 7390
+ 7391 1
= 7392 148
imp 7393 89
all 7394
imp 7395 89
imp 108 7396
imp 319 7397
imp 7389 7398
all 7399
all 7400
spec 2483 274 4695
spec 7401 1796 7402
spec 7385 5 7403
spec 7369 1 7404
+ 0 584
s 7406
+ 7407 1
= 7408 2227
imp 7409 89
all 7410
imp 7411 89
= 3330 7407
imp 7413 89
all 7414
imp 7415 89
+ 0 591
s 7417
= 1207 7418
imp 7419 89
all 7420
imp 7421 89
+ 7418 1
= 7423 5
imp 7424 89
all 7425
imp 7426 89
imp 7427 5372
imp 7422 7428
= 4053 17
imp 7430 89
all 7431
imp 7432 89
= 4053 5
imp 7434 89
all 7435
imp 7436 89
imp 108 7437
imp 7433 7438
all 7439
+ 0 274
s 7441
spec 125 635 4695
spec 7440 7442 7443
spec 7429 1796 7444
= 635 7442
= 861 1
imp 7447 5372
spec 110 635 4695
spec 7448 7442 7449
= 1 7407
= 7407 1
+ 1 584
= 1214 7453
spec 15 274 4695
spec 7454 51 7455
= 1 3060
= 3060 1
+ 584 0
s 7459
= 7460 193
add0 274
law 7462
refl 5436
law 7464
subst 7461 2953 274 7463 7465
addS 274 0
law 7467
subst 7458 5436 635 7466 7468
refl 3209
law 7470
subst 7457 3209 635 7469 7471
= 7407 193
spec 3 274 4695
refl 7442
law 7475
subst 7473 7441 274 7474 7476
subst 7452 635 3209 7472 7477
subst 7452 3209 6009 7456 7478
subst 7451 7442 6009 7479 7476
subst 7447 3209 6009 7456 7472
subst 7447 6009 7442 7480 7481
mp 7446 7450 7482
mp 7416 7445 7483
= 3685 2227
imp 7485 89
all 7486
imp 7487 89
= 7408 3677
imp 7489 89
all 7490
imp 7491 89
= 7423 5003
imp 7493 89
all 7494
imp 7495 89
= 5009 5
imp 7497 89
all 7498
imp 7499 89
imp 7500 7427
imp 7496 7501
+ 0 762
s 7503
+ 7504 1
= 7505 17
imp 7506 89
all 7507
imp 7508 89
= 7505 5
imp 7510 89
all 7511
imp 7512 89
imp 108 7513
imp 7509 7514
all 7515
spec 125 7442 4695
spec 7516 3682 7517
spec 7502 1796 7518
= 1214 584
imp 7520 89
all 7521
imp 7522 89
+ 584 5
= 7423 7524
imp 7525 89
all 7526
imp 7527 89
imp 2760 7528
imp 5270 7529
+ 0 17
s 7531
+ 7532 1
+ 591 5
= 7533 7534
imp 7535 89
all 7536
imp 7537 89
imp 108 7538
imp 6723 7539
all 7540
= 7533 135
imp 7542 89
all 7543
imp 7544 89
imp 108 7545
imp 565 7546
all 7547
all 7548
spec 2495 0 4695
spec 7549 127 7550
spec 7541 274 7551
spec 7530 274 7552
mp 5151 7553 4695
spec 92 274 4695
mp 7523 7554 7555
mp 7492 7519 7556
= 3682 1796
= 3677 1
imp 7559 7500
spec 110 3682 4695
spec 7560 1796 7561
= 1 2227
spec 7454 127 7455
refl 1796
law 7565
subst 7563 1796 3682 7564 7566
mp 7558 7562 7567
mp 7488 7557 7568
mp 7412 7484 7569
mp 7357 7405 7570
= 737 1015
imp 7572 89
all 7573
imp 7574 89
+ 1020 112
= 17 7576
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
imp 7575 7581
imp 7582 89
imp 7583 89
imp 7157 7584
imp 7585 89
imp 7586 89
imp 254 7587
imp 7588 89
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
all 7593
imp 7594 89
imp 7595 235
imp 755 6809
all 7597
all 7598
imp 7599 849
imp 7600 89
imp 7601 89
imp 254 7602
imp 7603 89
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
imp 7610 235
all 7611
spec 2500 274 4695
mp 5270 7613 4695
spec 7612 127 7614
spec 7596 5 7615
mp 7154 7616 4695
mp 319 7571 7617
+ 1004 795
= 231 7619
imp 7620 89
all 7621
imp 7622 89
imp 7623 6995
+ 7619 1
= 7625 51
imp 7626 89
all 7627
imp 7628 89
imp 7629 191
imp 7630 89
imp 7624 7631
imp 7632 89
imp 7633 5245
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 7638 2310
imp 7639 89
imp 7640 89
imp 1648 7641
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
imp 7649 121
imp 7168 7650
+ 1145 1004
= 231 7652
imp 7653 89
all 7654
imp 7655 89
imp 7656 7620
+ 7652 1
= 7658 51
imp 7659 89
all 7660
imp 7661 89
imp 7662 191
imp 7663 89
imp 7657 7664
imp 7665 89
= 7 1004
imp 7667 89
all 7668
imp 7669 89
imp 7670 1571
= 6156 5
imp 7672 89
all 7673
imp 7674 89
= 6161 127
imp 6186 1654
imp 7677 89
imp 7678 89
imp 1368 7679
imp 7680 89
imp 7681 89
imp 7676 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 7675 7696
imp 7697 89
imp 7671 7698
imp 7699 89
imp 7700 89
imp 7666 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
imp 7706 2310
imp 7707 89
imp 7708 89
imp 2278 7709
imp 7710 89
imp 7711 89
all 7712
imp 7713 89
imp 7714 89
all 7715
imp 7716 89
imp 7717 108
imp 7221 7718
all 7719
+ 1266 584
= 231 7721
imp 7722 89
all 7723
imp 7724 89
+ 1145 274
= 231 7726
imp 7725 7727
+ 7721 1
= 7729 51
imp 7730 89
all 7731
imp 7732 89
imp 7733 191
imp 7734 89
imp 7728 7735
imp 7736 89
imp 7737 2883
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 7742 2310
imp 7743 89
imp 7744 89
imp 1075 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
imp 7753 108
imp 7282 7754
all 7755
all 7756
spec 3588 274 4695
spec 7757 127 7758
spec 7720 5 7759
spec 7651 1 7760
mp 7154 7761 4695
mp 7024 7762 4695
mp 108 7618 7763
mp 7323 7353 7764
= 7350 17
= 7314 1
imp 7767 7333
spec 110 7350 4695
spec 7768 17 7769
+ 795 1013
= 231 7771
imp 7772 89
all 7773
imp 7774 89
+ 762 1048
= 231 7776
imp 7775 7777
+ 7771 1
= 7779 51
imp 7780 89
all 7781
imp 7782 89
imp 7783 191
imp 7784 89
imp 7778 7785
imp 7786 89
= 7 1013
imp 7788 89
all 7789
imp 7790 89
imp 7791 1571
+ 1586 112
= 7793 127
= 169 4483
imp 7795 89
all 7796
imp 7797 89
imp 7798 924
all 7799
all 7800
s 3488
* 7802 5
s 7803
= 634 7804
imp 7805 89
all 7806
imp 7807 89
* 1 7804
+ 7809 127
= 17 7810
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
imp 7808 7815
imp 7816 89
imp 7817 89
imp 7801 7818
imp 7819 89
imp 7820 89
imp 254 7821
imp 7822 89
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
imp 7829 1654
imp 7830 89
imp 7831 89
imp 1368 7832
imp 7833 89
imp 7834 89
imp 7794 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
imp 7437 7849
imp 7850 89
imp 7792 7851
imp 7852 89
imp 7853 89
imp 7787 7854
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
imp 7859 2528
imp 7860 89
imp 7861 89
imp 2058 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
+ 1004 1153
= 231 7871
imp 7872 89
all 7873
imp 7874 89
imp 7875 7772
+ 7871 1
= 7877 51
imp 7878 89
all 7879
imp 7880 89
imp 7881 191
imp 7882 89
imp 7876 7883
imp 7884 89
= 7 1153
imp 7886 89
all 7887
imp 7888 89
imp 7889 1571
= 4267 5
imp 7891 89
all 7892
imp 7893 89
+ 1267 112
= 7895 127
= 169 4627
imp 7897 89
all 7898
imp 7899 89
imp 7900 924
all 7901
all 7902
s 4288
* 7904 5
s 7905
= 634 7906
imp 7907 89
all 7908
imp 7909 89
* 1 7906
+ 7911 127
= 17 7912
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
imp 7910 7917
imp 7918 89
imp 7919 89
imp 7903 7920
imp 7921 89
imp 7922 89
imp 254 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
imp 7931 1654
imp 7932 89
imp 7933 89
imp 1368 7934
imp 7935 89
imp 7936 89
imp 7896 7937
imp 7938 89
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
imp 7894 7951
imp 7952 89
imp 7890 7953
imp 7954 89
imp 7955 89
imp 7885 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 7961 6084
imp 7962 89
imp 7963 89
imp 1724 7964
imp 7965 89
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
* 2227 1
= 112 7973
imp 7649 7974
imp 7972 7975
+ 1145 1621
= 231 7977
imp 7978 89
all 7979
imp 7980 89
imp 7981 7872
+ 7977 1
= 7983 51
imp 7984 89
all 7985
imp 7986 89
imp 7987 191
imp 7988 89
imp 7982 7989
imp 7990 89
= 7 1621
imp 7992 89
all 7993
imp 7994 89
imp 7995 1571
= 4462 5
imp 7997 89
all 7998
imp 7999 89
+ 1230 112
= 8001 127
= 169 6246
imp 8003 89
all 8004
imp 8005 89
imp 8006 924
all 8007
all 8008
s 4483
* 8010 5
s 8011
= 634 8012
imp 8013 89
all 8014
imp 8015 89
* 1 8012
+ 8017 127
= 17 8018
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
imp 8016 8023
imp 8024 89
imp 8025 89
imp 8009 8026
imp 8027 89
imp 8028 89
imp 254 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 8037 1654
imp 8038 89
imp 8039 89
imp 1368 8040
imp 8041 89
imp 8042 89
imp 8002 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
imp 8000 8057
imp 8058 89
imp 7996 8059
imp 8060 89
imp 8061 89
imp 7991 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
imp 8067 2890
imp 8068 89
imp 8069 89
imp 6674 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
* 2739 1
= 5 8079
imp 7717 8080
imp 8078 8081
all 8082
+ 1266 861
= 231 8084
imp 8085 89
all 8086
imp 8087 89
+ 1145 635
= 231 8089
imp 8088 8090
+ 8084 1
= 8092 51
imp 8093 89
all 8094
imp 8095 89
imp 8096 191
imp 8097 89
imp 8091 8098
imp 8099 89
imp 8100 3548
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
imp 8105 2890
imp 8106 89
imp 8107 89
imp 3459 8108
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
+ 762 17
* 8117 1
= 5 8118
imp 7753 8119
imp 8116 8120
all 8121
all 8122
spec 3582 274 4695
spec 8123 127 8124
spec 8083 17 8125
spec 7976 1 8126
mp 7870 8127 4695
mp 7024 8128 4695
subst 5386 17 7350 8129 5388
mp 7766 7770 8130
mp 7319 7765 8131
mp 7069 7313 8132
mp 1875 4695 8133
intro 8134
gen 8135
mp 7026 7062 8136
intro 8137
dne 8138
mp 1841 4695 8139
intro 8140
gen 8141
mp 6974 6993 8142
intro 8143
dne 8144
intro 8145
intro 8146
intro 8147
intro 8148
gen 8149
gen 8150
gen 8151
gen 8152
mp 3632 6958 8153
intro 8154
imp 3624 108
imp 3613 8156
all 8157
all 8158
imp 3587 8159
all 8160
imp 258 845
all 8162
all 8163
imp 8164 1381
imp 8165 89
imp 8166 89
imp 254 8167
imp 8168 89
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
all 8173
imp 8174 89
= 231 7459
imp 8176 89
all 8177
imp 8178 89
imp 8179 2954
+ 7459 1
= 8181 51
imp 8182 89
all 8183
imp 8184 89
imp 8185 191
imp 8186 89
imp 8180 8187
imp 8188 89
imp 8189 2995
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
imp 8194 2310
imp 8195 89
imp 8196 89
imp 1392 8197
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
all 8203
imp 8204 89
imp 8205 108
imp 8175 8206
all 8207
all 8208
ind 3587
= 17 1
imp 8211 121
spec 110 5 4695
spec 8212 1 8213
= 1 5
+ 591 0
= 231 8216
imp 8217 89
all 8218
imp 8219 89
imp 8220 8176
+ 8216 1
= 8222 51
imp 8223 89
all 8224
imp 8225 89
imp 8226 191
imp 8227 89
imp 8221 8228
imp 8229 89
imp 8230 2995
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
imp 8235 2310
imp 8236 89
imp 8237 89
imp 1392 8238
imp 8239 89
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
all 8244
imp 8245 89
imp 8246 1452
spec 3013 17 4695
spec 8247 1 8248
mp 8205 8249 4695
refl 1
law 8251
subst 8215 1 51 8250 8252
imp 258 2386
all 8254
all 8255
imp 8256 1440
imp 8257 89
imp 8258 89
imp 254 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
imp 8267 1452
spec 2358 17 4695
spec 8268 5 8269
mp 8175 8270 4695
subst 8211 51 1 8253 8271
mp 104 8214 8272
intro 8273
intro 8274
gen 8275
gen 8276
mp 8209 8210 8277
+ 7063 1
= 8279 112
imp 8280 89
all 8281
imp 8282 89
= 128 7063
imp 8284 89
all 8285
imp 8286 89
= 2248 7074
imp 8288 89
all 8289
imp 8290 89
+ 7074 1
= 8292 5
imp 8293 89
all 8294
imp 8295 89
imp 8296 2252
imp 8291 8297
spec 5412 7094 5413
spec 8298 17 8299
= 112 7094
imp 6071 2252
spec 110 112 4695
spec 8302 7094 8303
mp 8301 8304 7308
mp 8287 8300 8305
= 8279 7314
imp 8307 89
all 8308
imp 8309 89
= 8292 7324
imp 8311 89
all 8312
imp 8313 89
imp 7333 8296
imp 8314 8315
+ 7336 1
= 8317 17
imp 8318 89
all 8319
imp 8320 89
= 8317 5
imp 8322 89
all 8323
imp 8324 89
imp 108 8325
imp 8321 8326
all 8327
spec 125 7094 4695
spec 8328 7350 8329
spec 8316 17 8330
= 1214 2227
imp 8332 89
all 8333
imp 8334 89
= 2756 2739
imp 8336 89
all 8337
imp 8338 89
= 8292 7362
imp 8340 89
all 8341
imp 8342 89
imp 121 8343
imp 8339 8344
= 5072 2734
imp 8346 89
all 8347
imp 8348 89
+ 7374 1
= 8350 7377
imp 8351 89
all 8352
imp 8353 89
imp 108 8354
imp 8349 8355
all 8356
= 5190 112
imp 8358 89
all 8359
imp 8360 89
+ 7390 1
= 8362 148
imp 8363 89
all 8364
imp 8365 89
imp 108 8366
imp 8361 8367
all 8368
all 8369
spec 157 274 4695
spec 8370 1796 8371
spec 8357 5 8372
spec 8345 1 8373
= 1796 1796
spec 8333 127 4695
mp 8375 8376 7566
intro 8377
mp 8335 8374 8378
spec 7720 5 4695
spec 7651 1 8380
mp 7154 8381 4695
mp 7024 8382 4695
mp 108 8379 8383
mp 8310 8331 8384
mp 7319 8385 8131
mp 8283 8306 8386
mp 132 4695 8387
intro 8388
gen 8389
mp 7026 7062 8390
intro 8391
dne 8392
mp 117 4695 8393
intro 8394
gen 8395
mp 6974 6993 8396
intro 8397
dne 8398
intro 8399
intro 8400
gen 8401
gen 8402
intro 8403
gen 8404
mp 8161 8278 8405
gen 8406
mp 3589 8155 8407
intro 8408
= 2157 0
imp 8410 89
= 1002 193
imp 8412 89
all 8413
spec 198 2157 4695
mp 8411 8415 4695
* 1002 5
= 17 8417
= 112 1
* 4809 5
* 1796 17
= 1 8421
* 1 17
+ 5 51
* 8424 17
= 8423 8425
= 1 1796
refl 1002
law 8428
subst 8427 1002 193 4695 8429
* 6 17
= 8431 1
+ 64 5
= 1 8425
= 8425 1
* 231 5
* 4761 17
= 8437 1
+ 5 64
= 25 42
spec 15 5 4695
spec 8440 64 8441
+ 240 64
* 51 17
* 5 17
+ 8444 8445
+ 1 8445
= 8446 8447
spec 56 5 4695
refl 8443
law 8450
subst 8448 240 5 8449 8451
* 4761 1
+ 55 59
= 8453 8454
all 8455
spec 80 51 4695
spec 8456 1 8457
spec 8455 5 8458
subst 8438 8443 8439 8452 8459
subst 8438 8439 8433 8442 8460
= 8425 8423
spec 15 1 4695
spec 14 51 8463
refl 8420
law 8465
subst 8462 4809 231 8464 8466
subst 8435 8436 8433 8461 8467
subst 8434 8420 8433 8468 8466
= 8431 8423
= 6 1
= 1 8424
= 8424 1
+ 1 0
s 8474
+ 5 0
s 8476
= 8477 193
add0 1
law 8479
refl 8475
law 8481
subst 8478 8474 1 8480 8482
addS 1 0
law 8484
subst 8473 8475 193 8483 8485
refl 4809
law 8487
subst 8472 4809 193 8486 8488
subst 8471 4809 231 8464 8489
* 193 5
refl 8491
law 8492
subst 8470 193 231 8490 8493
subst 8432 8436 8433 8461 8494
subst 8432 8433 8420 8469 8495
subst 8426 193 1002 8430 8496
refl 8417
law 8498
subst 8422 8417 8420 8497 8499
= 737 584
imp 8501 89
all 8502
imp 8503 89
imp 8504 191
= 1214 112
imp 8506 89
all 8507
imp 8508 89
= 1219 584
imp 1180 2505
imp 8511 89
imp 8512 89
imp 8510 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
all 8525
imp 8526 89
imp 8509 8527
imp 8528 89
imp 8505 8529
imp 8530 89
imp 8531 2890
imp 8532 89
imp 8533 89
imp 1204 8534
imp 8535 89
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
all 8540
imp 8541 89
= 169 3072
imp 8543 89
all 8544
imp 8545 89
imp 8546 924
all 8547
all 8548
s 3220
* 8550 5
s 8551
= 634 8552
imp 8553 89
all 8554
imp 8555 89
* 1 8552
+ 8557 127
= 17 8558
imp 8559 89
all 8560
imp 8561 89
imp 8562 89
imp 8556 8563
imp 8564 89
imp 8565 89
imp 8549 8566
imp 8567 89
imp 8568 89
imp 254 8569
imp 8570 89
imp 8571 89
all 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
s 3049
+ 8578 1
= 8579 3060
imp 8580 89
all 8581
imp 8582 89
imp 8583 191
= 3971 3049
imp 8585 89
all 8586
imp 8587 89
+ 3109 112
= 8589 3060
= 1012 3112
imp 8591 89
all 8592
imp 8593 89
+ 3117 274
= 17 8595
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
imp 8594 8600
imp 8601 89
imp 8602 89
imp 3108 8603
imp 8604 89
imp 8605 89
imp 254 8606
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
all 8612
imp 8613 89
= 634 3233
imp 8615 89
all 8616
imp 8617 89
+ 3238 127
= 17 8619
imp 8620 89
all 8621
imp 8622 89
imp 8623 89
imp 8618 8624
imp 8625 89
imp 8626 89
imp 3230 8627
imp 8628 89
imp 8629 89
imp 254 8630
imp 8631 89
imp 8632 89
all 8633
imp 8634 89
imp 8635 89
all 8636
imp 8637 89
imp 8638 1728
imp 8639 89
imp 8640 89
imp 8614 8641
imp 8642 89
imp 8643 89
imp 8590 8644
imp 8645 89
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
imp 8588 8658
imp 8659 89
imp 8584 8660
imp 8661 89
imp 8662 2528
imp 8663 89
imp 8664 89
imp 8577 8665
imp 8666 89
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
all 8671
imp 8672 89
= 3048 3062
imp 8674 89
all 8675
imp 8676 89
imp 8677 191
= 4193 3046
imp 8679 89
all 8680
imp 8681 89
+ 3072 112
= 8683 3062
+ 1221 51
= 169 8685
imp 8686 89
all 8687
imp 8688 89
imp 8689 924
all 8690
all 8691
s 3259
* 8693 5
s 8694
= 634 8695
imp 8696 89
all 8697
imp 8698 89
* 1 8695
+ 8700 127
= 17 8701
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
imp 8699 8706
imp 8707 89
imp 8708 89
imp 8692 8709
imp 8710 89
imp 8711 89
imp 254 8712
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
imp 8717 89
all 8718
imp 8719 89
imp 8720 1728
imp 8721 89
imp 8722 89
imp 3100 8723
imp 8724 89
imp 8725 89
imp 8684 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
imp 8731 89
all 8732
imp 8733 89
imp 8734 89
all 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
imp 8682 8740
imp 8741 89
imp 8678 8742
imp 8743 89
imp 8744 6084
imp 8745 89
imp 8746 89
imp 3137 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
= 634 591
imp 8756 89
all 8757
imp 8758 89
imp 8759 191
= 2756 127
imp 8761 89
all 8762
imp 8763 89
= 2761 591
imp 1906 5490
imp 8766 89
imp 8767 89
imp 8765 8768
imp 8769 89
imp 8770 89
all 8771
imp 8772 89
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
imp 8779 89
all 8780
imp 8781 89
imp 8764 8782
imp 8783 89
imp 8760 8784
imp 8785 89
imp 8786 2310
imp 8787 89
imp 8788 89
imp 1930 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
* 8424 1
= 112 8798
imp 8797 8799
imp 8755 8800
= 634 3075
imp 8802 89
all 8803
imp 8804 89
+ 3080 127
= 17 8806
imp 8807 89
all 8808
imp 8809 89
imp 8810 89
imp 8805 8811
imp 8812 89
imp 8813 89
imp 3071 8814
imp 8815 89
imp 8816 89
imp 254 8817
imp 8818 89
imp 8819 89
all 8820
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
s 3209
+ 8826 1
= 8827 3220
imp 8828 89
all 8829
imp 8830 89
imp 8831 191
= 4404 3209
imp 8833 89
all 8834
imp 8835 89
+ 3101 112
= 8837 3220
= 1012 3269
imp 8839 89
all 8840
imp 8841 89
+ 3274 274
= 17 8843
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
imp 8842 8848
imp 8849 89
imp 8850 89
imp 3266 8851
imp 8852 89
imp 8853 89
imp 254 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 8859 89
all 8860
imp 8861 89
+ 4066 51
= 169 8863
imp 8864 89
all 8865
imp 8866 89
imp 8867 924
all 8868
all 8869
s 3223
* 8871 5
s 8872
= 634 8873
imp 8874 89
all 8875
imp 8876 89
* 1 8873
+ 8878 127
= 17 8879
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
imp 8877 8884
imp 8885 89
imp 8886 89
imp 8870 8887
imp 8888 89
imp 8889 89
imp 254 8890
imp 8891 89
imp 8892 89
all 8893
imp 8894 89
imp 8895 89
all 8896
imp 8897 89
imp 8898 1728
imp 8899 89
imp 8900 89
imp 8862 8901
imp 8902 89
imp 8903 89
imp 8838 8904
imp 8905 89
imp 8906 89
all 8907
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
imp 8836 8918
imp 8919 89
imp 8832 8920
imp 8921 89
imp 8922 2890
imp 8923 89
imp 8924 89
imp 8825 8925
imp 8926 89
imp 8927 89
all 8928
imp 8929 89
imp 8930 89
all 8931
imp 8932 89
= 1012 762
imp 8934 89
all 8935
imp 8936 89
imp 8937 191
= 5072 274
imp 8939 89
all 8940
imp 8941 89
= 5077 762
imp 1613 5552
imp 8944 89
imp 8945 89
imp 8943 8946
imp 8947 89
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
all 8955
imp 8956 89
imp 8957 89
all 8958
imp 8959 89
imp 8942 8960
imp 8961 89
imp 8938 8962
imp 8963 89
imp 8964 2310
imp 8965 89
imp 8966 89
imp 1648 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
* 3163 1
= 5 8976
imp 8975 8977
imp 8933 8978
all 8979
spec 3403 1 4695
spec 3402 112 8981
spec 8980 17 8982
spec 8801 5 8983
= 737 3062
imp 8985 89
all 8986
imp 8987 89
imp 8988 191
= 4193 112
imp 8990 89
all 8991
imp 8992 89
= 8683 584
imp 1180 8723
imp 8995 89
imp 8996 89
imp 8994 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
imp 8993 9011
imp 9012 89
imp 8989 9013
imp 9014 89
imp 9015 6084
imp 9016 89
imp 9017 89
imp 3137 9018
imp 9019 89
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
all 9024
imp 9025 89
subst 8472 4809 231 8464 8488
subst 8471 231 4809 9027 8490
subst 8472 193 1002 8430 9028
s 2734
+ 9030 1
= 9031 112
imp 9032 89
all 9033
imp 9034 89
imp 9035 191
= 113 2734
imp 9037 89
all 9038
imp 9039 89
= 1881 7652
+ 4066 1221
= 169 9042
imp 9043 89
all 9044
imp 9045 89
imp 9046 924
all 9047
all 9048
+ 1258 1229
s 9050
* 9051 5
s 9052
= 1012 9053
imp 9054 89
all 9055
imp 9056 89
* 1 9053
+ 9058 274
= 17 9059
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
imp 9057 9064
imp 9065 89
imp 9066 89
imp 9049 9067
imp 9068 89
imp 9069 89
imp 254 9070
imp 9071 89
imp 9072 89
all 9073
imp 9074 89
imp 9075 89
all 9076
imp 9077 89
imp 9078 1958
imp 9079 89
imp 9080 89
imp 9041 9081
imp 9082 89
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
imp 9089 89
all 9090
imp 9091 89
imp 9092 89
all 9093
imp 9094 89
imp 9040 9095
imp 9096 89
imp 9036 9097
imp 9098 89
imp 9099 6084
imp 9100 89
imp 9101 89
imp 1547 9102
imp 9103 89
imp 9104 89
all 9105
imp 9106 89
imp 9107 89
all 9108
imp 9109 89
= 1 3046
refl 3049
law 9112
subst 9111 3049 4706 4720 9113
= 3046 1
+ 112 0
s 9116
= 5435 193
refl 9117
law 9119
subst 9118 9116 112 5391 9120
addS 112 0
law 9122
subst 9115 9117 373 9121 9123
subst 9111 3049 373 9124 9113
subst 7100 3049 4706 4720 9125
subst 7100 4706 3049 9114 9126
+ 274 633
= 231 9128
imp 9129 89
all 9130
imp 9131 89
+ 127 373
= 4949 9133
imp 9132 9134
+ 9128 1
= 9136 51
imp 9137 89
all 9138
imp 9139 89
= 1002 0
imp 9140 9141
imp 9142 89
imp 9135 9143
imp 9144 89
imp 7172 924
all 9146
all 9147
= 634 7178
imp 9149 89
all 9150
imp 9151 89
+ 7183 127
= 17 9153
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
imp 9152 9158
imp 9159 89
imp 9160 89
imp 9148 9161
imp 9162 89
imp 9163 89
imp 254 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
all 9170
imp 9171 89
imp 7777 89
all 9173
imp 9174 89
imp 9175 3461
+ 7776 1
= 9177 51
imp 9178 89
all 9179
imp 9180 89
imp 9181 191
imp 9182 89
imp 9176 9183
imp 9184 89
= 7 1048
imp 9186 89
all 9187
imp 9188 89
imp 9189 1571
+ 1621 112
= 9191 127
= 169 4288
imp 9193 89
all 9194
imp 9195 89
imp 9196 924
all 9197
all 9198
s 1230
* 9200 5
s 9201
= 634 9202
imp 9203 89
all 9204
imp 9205 89
* 1 9202
+ 9207 127
= 17 9208
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
imp 9206 9213
imp 9214 89
imp 9215 89
imp 9199 9216
imp 9217 89
imp 9218 89
imp 254 9219
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
imp 9224 89
all 9225
imp 9226 89
imp 9227 1654
imp 9228 89
imp 9229 89
imp 1368 9230
imp 9231 89
imp 9232 89
imp 9192 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
imp 9238 89
all 9239
imp 9240 89
imp 9241 89
all 9242
imp 9243 89
imp 9244 89
all 9245
imp 9246 89
imp 5372 9247
imp 9248 89
imp 9190 9249
imp 9250 89
imp 9251 89
imp 9185 9252
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
imp 9257 2528
imp 9258 89
imp 9259 89
imp 9172 9260
imp 9261 89
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
all 9266
imp 9267 89
imp 7859 6084
imp 9269 89
imp 9270 89
imp 2058 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
all 9277
imp 9278 89
imp 3466 89
all 9280
imp 9281 89
imp 9282 9129
+ 3465 1
= 9284 51
imp 9285 89
all 9286
imp 9287 89
imp 9288 191
imp 9289 89
imp 9283 9290
imp 9291 89
= 737 1048
imp 9293 89
all 9294
imp 9295 89
imp 9296 191
= 1207 112
imp 9298 89
all 9299
imp 9300 89
= 9191 584
imp 9227 1728
imp 9303 89
imp 9304 89
imp 1180 9305
imp 9306 89
imp 9307 89
imp 9302 9308
imp 9309 89
imp 9310 89
all 9311
imp 9312 89
imp 9313 89
all 9314
imp 9315 89
imp 9316 89
all 9317
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
imp 9301 9322
imp 9323 89
imp 9297 9324
imp 9325 89
imp 9326 6084
imp 9327 89
imp 9328 89
imp 2058 9329
imp 9330 89
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
imp 9292 9337
imp 9279 9338
imp 7961 2890
imp 9340 89
imp 9341 89
imp 1724 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
all 9348
imp 9349 89
= 737 1013
imp 9351 89
all 9352
imp 9353 89
imp 9354 191
= 4053 112
imp 9356 89
all 9357
imp 9358 89
= 7793 584
imp 7829 1728
imp 9361 89
imp 9362 89
imp 1180 9363
imp 9364 89
imp 9365 89
imp 9360 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
all 9378
imp 9379 89
imp 9359 9380
imp 9381 89
imp 9355 9382
imp 9383 89
imp 9384 2890
imp 9385 89
imp 9386 89
imp 1724 9387
imp 9388 89
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
imp 3476 9395
imp 9350 9396
all 9397
+ 1145 584
= 231 9399
imp 9400 89
all 9401
imp 9402 89
imp 9403 7028
+ 9399 1
= 9405 51
imp 9406 89
all 9407
imp 9408 89
imp 9409 191
imp 9410 89
imp 9404 9411
imp 9412 89
imp 9413 2883
imp 9414 89
imp 9415 89
all 9416
imp 9417 89
imp 9418 2890
imp 9419 89
imp 9420 89
imp 1075 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 6914 89
all 9430
imp 9431 89
+ 591 17
= 231 9433
imp 9432 9434
+ 2253 1
= 9436 51
imp 9437 89
all 9438
imp 9439 89
imp 9440 191
imp 9441 89
imp 9435 9442
imp 9443 89
imp 9444 2946
imp 9429 9445
all 9446
all 9447
spec 2951 127 4695
spec 9448 373 9449
spec 9398 17 9450
spec 9339 1002 9451
mp 9268 9452 4695
imp 9129 9292
= 8 3465
= 25 3460
imp 9456 89
all 9457
imp 9458 89
imp 9459 9455
= 3468 17
imp 9461 89
all 9462
imp 9463 89
imp 9464 191
imp 9465 89
imp 9460 9466
imp 9467 89
imp 9455 9468
all 9469
spec 3407 9133 4695
spec 9470 51 9471
spec 9454 1002 9472
+ 51 1796
= 9474 1
= 1 9128
= 9128 1
+ 127 4706
+ 274 4868
= 9479 1
= 9474 231
spec 5431 112 5432
refl 4949
law 9483
subst 9481 1002 4896 9482 9484
+ 274 231
+ 51 2248
= 9486 9487
+ 584 8
+ 5 1214
= 9489 9490
all 9491
spec 34 127 4695
spec 9492 51 9493
spec 9488 112 9494
subst 9480 4949 4897 9485 9495
= 9128 2248
refl 9133
law 9498
subst 9497 373 4706 9126 9499
subst 9477 9478 4897 9496 9500
subst 9476 9133 4897 9501 9499
subst 9475 4897 9133 9502 9485
mp 9134 9473 9503
mp 9145 9453 9504
subst 9110 373 3049 9127 9505
subst 9026 1002 4809 9029 9506
mp 8673 8984 9507
imp 2816 2890
imp 9509 89
imp 9510 89
imp 1204 9511
imp 9512 89
imp 9513 89
all 9514
imp 9515 89
imp 9516 89
all 9517
imp 9518 89
imp 7013 2528
imp 9520 89
imp 9521 89
imp 1930 9522
imp 9523 89
imp 9524 89
all 9525
imp 9526 89
imp 9527 89
all 9528
imp 9529 89
imp 5883 2528
imp 9531 89
imp 9532 89
imp 1930 9533
imp 9534 89
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
all 9539
imp 9540 89
imp 2242 9541
imp 9530 9542
imp 7638 2890
imp 9544 89
imp 9545 89
imp 1648 9546
imp 9547 89
imp 9548 89
all 9549
imp 9550 89
imp 9551 89
all 9552
imp 9553 89
imp 2848 5949
imp 9554 9555
all 9556
spec 9448 112 9449
spec 9557 5 9558
spec 9543 1 9559
mp 9519 9560 4695
imp 2232 2242
= 8 2227
= 25 2739
imp 9564 89
all 9565
imp 9566 89
imp 9567 9563
= 2840 17
imp 9569 89
all 9570
imp 9571 89
imp 9572 191
imp 9573 89
imp 9568 9574
imp 9575 89
imp 9563 9576
all 9577
spec 3407 1002 4695
spec 9578 51 9579
spec 9562 1 9580
= 4761 1
subst 8427 1002 4809 9029 8429
subst 9582 4809 1002 9583 9027
mp 2153 9581 9584
mp 2650 9561 9585
mp 8542 9508 9586
subst 8419 8420 8417 8500 9587
mp 8418 4695 9588
intro 9589
gen 9590
mp 8414 8416 9591
intro 9592
dne 9593
mp 3577 4695 9594
intro 9595
= 1 8417
= 64 0
subst 5393 2157 0 4695 5426
spec 49 1 4695
subst 9598 0 2157 9599 9600
refl 3576
law 9602
subst 9597 3576 0 9601 9603
s 2227
+ 9605 1
= 9606 635
imp 9607 89
all 9608
imp 9609 89
imp 9610 191
= 1012 2227
imp 9612 89
all 9613
imp 9614 89
= 6649 6994
= 169 9050
imp 9617 89
all 9618
imp 9619 89
imp 9620 924
all 9621
all 9622
+ 1266 1145
s 9624
* 9625 5
s 9626
= 1012 9627
imp 9628 89
all 9629
imp 9630 89
* 1 9627
+ 9632 274
= 17 9633
imp 9634 89
all 9635
imp 9636 89
imp 9637 89
imp 9631 9638
imp 9639 89
imp 9640 89
imp 9623 9641
imp 9642 89
imp 9643 89
imp 254 9644
imp 9645 89
imp 9646 89
all 9647
imp 9648 89
imp 9649 89
all 9650
imp 9651 89
imp 6674 1728
imp 9653 89
imp 9654 89
imp 9652 9655
imp 9656 89
imp 9657 89
imp 9616 9658
imp 9659 89
imp 9660 89
all 9661
imp 9662 89
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
all 9667
imp 9668 89
imp 9669 89
all 9670
imp 9671 89
imp 9615 9672
imp 9673 89
imp 9611 9674
imp 9675 89
imp 9676 2890
imp 9677 89
imp 9678 89
imp 3459 9679
imp 9680 89
imp 9681 89
all 9682
imp 9683 89
imp 9684 89
all 9685
imp 9686 89
s 1002
+ 9688 1
= 9689 373
imp 9690 89
all 9691
imp 9692 89
s 1796
+ 9694 1
= 9695 633
imp 9696 89
all 9697
imp 9698 89
s 2739
+ 9700 1
= 9701 861
imp 9702 89
all 9703
imp 9704 89
imp 9705 191
= 3330 2739
imp 9707 89
all 9708
imp 9709 89
= 3486 7619
+ 1221 1258
= 169 9712
imp 9713 89
all 9714
imp 9715 89
imp 9716 924
all 9717
all 9718
+ 1229 1266
s 9720
* 9721 5
s 9722
= 1012 9723
imp 9724 89
all 9725
imp 9726 89
* 1 9723
+ 9728 274
= 17 9729
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
imp 9727 9734
imp 9735 89
imp 9736 89
imp 9719 9737
imp 9738 89
imp 9739 89
imp 254 9740
imp 9741 89
imp 9742 89
all 9743
imp 9744 89
imp 9745 89
all 9746
imp 9747 89
imp 3523 1728
imp 9749 89
imp 9750 89
imp 9748 9751
imp 9752 89
imp 9753 89
imp 9711 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
all 9760
imp 9761 89
imp 9762 89
all 9763
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
imp 9710 9768
imp 9769 89
imp 9706 9770
imp 9771 89
imp 9772 2310
imp 9773 89
imp 9774 89
imp 9172 9775
imp 9776 89
imp 9777 89
all 9778
imp 9779 89
imp 9780 89
all 9781
imp 9782 89
imp 9783 191
imp 9699 9784
= 9606 17
imp 9786 89
all 9787
imp 9788 89
= 9031 127
imp 9790 89
all 9791
imp 9792 89
imp 9793 191
= 128 2734
imp 9795 89
all 9796
imp 9797 89
= 1577 7652
imp 9078 2543
imp 9800 89
imp 9801 89
imp 9799 9802
imp 9803 89
imp 9804 89
all 9805
imp 9806 89
imp 9807 89
all 9808
imp 9809 89
imp 9810 89
all 9811
imp 9812 89
imp 9813 89
all 9814
imp 9815 89
imp 9798 9816
imp 9817 89
imp 9794 9818
imp 9819 89
imp 9820 2310
imp 9821 89
imp 9822 89
imp 2226 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
imp 9831 191
imp 9789 9832
all 9833
spec 3423 2157 4695
spec 9834 168 9835
spec 9785 5 9836
spec 314 17 4695
subst 6480 0 2157 9599 9838
mp 9693 9837 9839
= 231 9133
imp 9841 89
all 9842
imp 9843 89
+ 112 168
= 4948 9845
imp 9844 9846
+ 9133 1
= 9848 51
imp 9849 89
all 9850
imp 9851 89
imp 9852 8410
imp 9853 89
imp 9847 9854
imp 9855 89
imp 9132 9841
imp 9140 191
imp 9858 89
imp 9857 9859
imp 9860 89
= 737 861
imp 9862 89
all 9863
imp 9864 89
imp 9865 191
= 3330 112
imp 9867 89
all 9868
imp 9869 89
= 3486 584
imp 1180 9751
imp 9872 89
imp 9873 89
imp 9871 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
imp 9885 89
all 9886
imp 9887 89
imp 9870 9888
imp 9889 89
imp 9866 9890
imp 9891 89
imp 9892 2528
imp 9893 89
imp 9894 89
imp 9172 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
imp 9861 9903
imp 9268 9904
imp 7859 2890
imp 9906 89
imp 9907 89
imp 2058 9908
imp 9909 89
imp 9910 89
all 9911
imp 9912 89
imp 9913 89
all 9914
imp 9915 89
imp 9326 2890
imp 9917 89
imp 9918 89
imp 2058 9919
imp 9920 89
imp 9921 89
all 9922
imp 9923 89
imp 9924 89
all 9925
imp 9926 89
imp 9292 9927
imp 9916 9928
all 9929
+ 1004 584
= 231 9931
imp 9932 89
all 9933
imp 9934 89
+ 795 274
= 231 9936
imp 9935 9937
+ 9931 1
= 9939 51
imp 9940 89
all 9941
imp 9942 89
imp 9943 191
imp 9944 89
imp 9938 9945
imp 9946 89
imp 9947 2883
imp 9948 89
imp 9949 89
all 9950
imp 9951 89
imp 9952 2890
imp 9953 89
imp 9954 89
imp 1075 9955
imp 9956 89
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
all 9961
imp 9962 89
= 231 1577
imp 9964 89
all 9965
imp 9966 89
+ 584 17
= 231 9968
imp 9967 9969
+ 1577 1
= 9971 51
imp 9972 89
all 9973
imp 9974 89
imp 9975 191
imp 9976 89
imp 9970 9977
imp 9978 89
imp 9979 2946
imp 9963 9980
all 9981
all 9982
spec 2951 112 4695
spec 9983 168 9984
spec 9930 5 9985
spec 9905 2157 9986
mp 3564 9987 4695
imp 9841 9861
= 8 9128
= 25 3465
imp 9991 89
all 9992
imp 9993 89
imp 9994 9990
= 9284 17
imp 9996 89
all 9997
imp 9998 89
imp 9999 191
imp 10000 89
imp 9995 10001
imp 10002 89
imp 9990 10003
all 10004
spec 3407 9845 4695
spec 10005 51 10006
spec 9989 2157 10007
= 4949 1
= 1 9133
= 9133 1
+ 51 17
+ 112 10012
= 9478 1
spec 4726 17 4732
subst 10014 4948 4891 4954 10015
= 9133 128
= 373 1
= 113 4957
spec 15 17 4695
spec 10019 51 10020
= 1 3049
= 3049 1
+ 17 0
s 10024
= 9117 193
add0 17
law 10027
refl 10025
law 10029
subst 10026 10024 17 10028 10030
addS 17 0
law 10032
subst 10023 10025 168 10031 10033
refl 3163
law 10035
subst 10022 3163 168 10034 10036
subst 10018 3163 10012 10021 10037
refl 9845
law 10039
subst 10017 168 10012 10038 10040
subst 10011 10013 4891 10016 10041
subst 10010 9845 4891 10042 10040
subst 10009 4891 9845 10043 4954
mp 9846 10008 10044
mp 9856 9988 10045
mp 9687 9840 10046
subst 8211 0 3576 9604 10047
mp 3577 4695 10048
intro 10049
mp 8411 9596 10050
intro 10051
dne 10052
intro 10053
intro 10054
gen 10055
gen 10056
gen 10057
gen 10058
mp 3583 8409 10059
intro 10060
imp 1512 89
all 10062
spec 988 5 4695
* 1 0
mul0 1
law 10066
imp 1875 1000
imp 1930 1115
imp 10069 89
imp 10070 89
imp 1906 10071
imp 10072 89
imp 10073 89
imp 1882 10074
imp 10075 89
imp 10076 89
all 10077
imp 10078 89
imp 10079 89
all 10080
imp 10081 89
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
all 10086
imp 10087 89
imp 1880 10088
imp 10089 89
imp 10068 10090
imp 10091 89
imp 3385 2889
imp 1075 10093
imp 6362 10094
all 10095
imp 5573 2528
imp 10097 89
imp 10098 89
imp 1648 10099
imp 10100 89
imp 10101 89
all 10102
imp 10103 89
imp 10104 89
all 10105
imp 10106 89
imp 2526 2309
imp 1204 10108
imp 10107 10109
all 10110
all 10111
= 4462 584
imp 10113 89
all 10114
imp 10115 89
imp 10116 191
= 1214 1004
imp 10118 89
all 10119
imp 10120 89
= 1219 1229
imp 4510 2505
imp 10123 89
imp 10124 89
imp 10122 10125
imp 10126 89
imp 10127 89
all 10128
imp 10129 89
imp 10130 89
all 10131
imp 10132 89
imp 10133 89
all 10134
imp 10135 89
imp 10136 89
all 10137
imp 10138 89
imp 10121 10139
imp 10140 89
imp 10117 10141
imp 10142 89
imp 10143 2528
imp 10144 89
imp 10145 89
imp 1204 10146
imp 10147 89
imp 10148 89
all 10149
imp 10150 89
imp 10151 89
all 10152
imp 10153 89
= 4053 127
imp 10155 89
all 10156
imp 10157 89
imp 10158 191
= 128 762
imp 10160 89
all 10161
imp 10162 89
= 1577 1145
imp 4100 2543
imp 10165 89
imp 10166 89
imp 10164 10167
imp 10168 89
imp 10169 89
all 10170
imp 10171 89
imp 10172 89
all 10173
imp 10174 89
imp 10175 89
all 10176
imp 10177 89
imp 10178 89
all 10179
imp 10180 89
imp 10163 10181
imp 10182 89
imp 10159 10183
imp 10184 89
imp 10185 2309
imp 2226 10186
imp 10154 10187
all 10188
all 10189
all 10190
spec 2571 112 4695
spec 10191 17 10192
spec 10112 5 10193
spec 10096 1 10194
spec 2567 0 10195
mp 3655 10196 4695
mp 1512 10197 4695
imp 6648 1000
= 8 274
imp 10200 89
all 10201
imp 10202 89
= 1002 762
imp 1613 1118
imp 10205 89
imp 10206 89
imp 10204 10207
imp 10208 89
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
all 10213
imp 10214 89
imp 10215 89
all 10216
imp 10217 89
imp 10218 89
all 10219
imp 10220 89
imp 10203 10221
imp 10222 89
imp 10199 10223
imp 10224 89
imp 6648 10225
spec 1141 112 4695
spec 10226 17 10227
mp 1875 10228 4695
mp 10092 10198 10229
subst 8211 10065 0 10067 10230
mp 1571 4695 10231
intro 10232
gen 10233
mp 10063 10064 10234
intro 10235
dne 10236
intro 10237
intro 10238
gen 10239
gen 10240
gen 10241
mp 3424 10061 10242
intro 10243
imp 2631 89
all 10245
= 25 274
imp 10247 89
all 10248
imp 10249 89
imp 10250 433
= 2248 17
imp 10252 89
all 10253
imp 10254 89
imp 10255 191
imp 10256 89
imp 10251 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
spec 998 17 4695
spec 10262 5 10263
imp 1576 1877
= 2248 127
imp 10266 89
all 10267
imp 10268 89
imp 10269 191
imp 10270 89
imp 10265 10271
imp 10272 89
= 25 18
= 13 42
= 5 17
imp 10275 10276
spec 46 1 4695
spec 45 5 10278
spec 10277 17 10279
= 135 1
= 1 2157
refl 18
law 10283
subst 10282 18 112 4695 10284
mp 2627 4695 4695
intro 10286
intro 10287
mp 2630 4695 10288
intro 10289
dne 10290
spec 1878 5 4695
mp 2621 10292 4695
intro 10293
mp 1880 10291 10294
subst 10281 112 18 10285 10295
mp 10274 10280 10296
subst 10273 1 5 10297 4695
mp 2626 4695 10298
intro 10299
gen 10300
mp 10246 10264 10301
intro 10302
dne 10303
intro 10304
gen 10305
gen 10306
gen 10307
mp 3408 10244 10308
intro 10309
* 3046 5
= 17 10311
* 3209 17
= 112 10313
+ 3179 1
= 10315 3060
imp 10316 89
all 10317
imp 10318 89
imp 10319 191
= 3971 3062
imp 10321 89
all 10322
imp 10323 89
= 8589 3072
= 1012 8695
imp 10326 89
all 10327
imp 10328 89
+ 8700 274
= 17 10330
imp 10331 89
all 10332
imp 10333 89
imp 10334 89
imp 10329 10335
imp 10336 89
imp 10337 89
imp 8692 10338
imp 10339 89
imp 10340 89
imp 254 10341
imp 10342 89
imp 10343 89
all 10344
imp 10345 89
imp 10346 89
all 10347
imp 10348 89
imp 10349 8641
imp 10350 89
imp 10351 89
imp 10325 10352
imp 10353 89
imp 10354 89
all 10355
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
imp 10324 10366
imp 10367 89
imp 10320 10368
imp 10369 89
imp 10370 89
all 10371
+ 8550 1
= 10373 17
imp 10374 89
all 10375
imp 10376 89
imp 10377 191
= 25 3220
imp 10379 89
all 10380
imp 10381 89
= 1143 3101
= 1012 8873
imp 10384 89
all 10385
imp 10386 89
+ 8878 274
= 17 10388
imp 10389 89
all 10390
imp 10391 89
imp 10392 89
imp 10387 10393
imp 10394 89
imp 10395 89
imp 8870 10396
imp 10397 89
imp 10398 89
imp 254 10399
imp 10400 89
imp 10401 89
all 10402
imp 10403 89
imp 10404 89
all 10405
imp 10406 89
imp 10407 1845
imp 10408 89
imp 10409 89
imp 10383 10410
imp 10411 89
imp 10412 89
all 10413
imp 10414 89
imp 10415 89
all 10416
imp 10417 89
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
all 10422
imp 10423 89
imp 10382 10424
imp 10425 89
imp 10378 10426
imp 10427 89
imp 10428 89
all 10429
imp 10430 89
spec 2151 3209 4695
spec 10431 3046 10432
* 3060 112
= 127 10434
= 274 1
* 635 17
* 10437 1
* 861 112
* 10439 5
= 10440 1
* 1 635
* 17 10442
* 5 861
* 112 10444
= 10445 1
* 5 3060
* 17 10447
* 3062 127
= 1 10449
* 3062 1
* 17 3062
* 112 10452
= 10451 10453
= 1 127
imp 1211 1571
imp 1257 2861
imp 10457 89
imp 10458 89
imp 1220 10459
imp 10460 89
imp 10461 89
all 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
imp 1218 10473
imp 10474 89
imp 10456 10475
imp 10476 89
= 3330 1155
imp 10478 89
all 10479
imp 10480 89
+ 1160 584
= 17 10482
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
imp 10481 10487
imp 10488 89
imp 10489 89
imp 1152 10490
imp 10491 89
imp 10492 89
imp 254 10493
imp 10494 89
imp 10495 89
all 10496
imp 10497 89
imp 10498 89
all 10499
imp 10500 89
= 127 328
imp 5511 10502
imp 10501 10503
imp 6146 10504
imp 6210 6379
imp 10506 89
imp 10507 89
imp 1294 10508
imp 10509 89
imp 10510 89
all 10511
imp 10512 89
imp 10513 89
all 10514
imp 10515 89
imp 5573 6083
imp 1648 10517
imp 10516 10518
all 10519
= 6227 1145
imp 10521 89
all 10522
imp 10523 89
imp 10524 191
+ 1145 1
= 10526 1266
imp 10527 89
all 10528
imp 10529 89
+ 1258 112
= 10531 1221
= 634 4629
imp 10533 89
all 10534
imp 10535 89
+ 4634 127
= 17 10537
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
imp 10536 10542
imp 10543 89
imp 10544 89
imp 4626 10545
imp 10546 89
imp 10547 89
imp 254 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
all 10554
imp 10555 89
imp 10556 1728
imp 10557 89
imp 10558 89
imp 6273 10559
imp 10560 89
imp 10561 89
imp 10532 10562
imp 10563 89
imp 10564 89
all 10565
imp 10566 89
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
imp 10573 89
all 10574
imp 10575 89
imp 10530 10576
imp 10577 89
imp 10525 10578
imp 10579 89
imp 10580 2528
imp 10581 89
imp 10582 89
imp 2786 10583
imp 10584 89
imp 10585 89
all 10586
imp 10587 89
imp 10588 89
all 10589
imp 10590 89
imp 6133 2309
imp 2278 10592
imp 10591 10593
all 10594
all 10595
+ 1230 1
= 10597 584
imp 10598 89
all 10599
imp 10600 89
imp 10601 191
= 1214 1229
imp 10603 89
all 10604
imp 10605 89
= 1219 4066
v n21
= 169 10608
imp 10609 89
all 10610
imp 10611 89
imp 10612 924
all 10613
all 10614
s 4619
* 10616 5
s 10617
= 1012 10618
imp 10619 89
all 10620
imp 10621 89
* 1 10618
+ 10623 274
= 17 10624
imp 10625 89
all 10626
imp 10627 89
imp 10628 89
imp 10622 10629
imp 10630 89
imp 10631 89
imp 10615 10632
imp 10633 89
imp 10634 89
imp 254 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
all 10641
imp 10642 89
imp 10643 2505
imp 10644 89
imp 10645 89
imp 10607 10646
imp 10647 89
imp 10648 89
all 10649
imp 10650 89
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
all 10658
imp 10659 89
imp 10606 10660
imp 10661 89
imp 10602 10662
imp 10663 89
imp 10664 2528
imp 10665 89
imp 10666 89
imp 1204 10667
imp 10668 89
imp 10669 89
all 10670
imp 10671 89
imp 10672 89
all 10673
imp 10674 89
= 4608 127
imp 10676 89
all 10677
imp 10678 89
imp 10679 191
= 128 1145
imp 10681 89
all 10682
imp 10683 89
= 1577 1258
imp 4654 2543
imp 10686 89
imp 10687 89
imp 10685 10688
imp 10689 89
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
imp 10696 89
all 10697
imp 10698 89
imp 10699 89
all 10700
imp 10701 89
imp 10684 10702
imp 10703 89
imp 10680 10704
imp 10705 89
imp 10706 2309
imp 2226 10707
imp 10675 10708
all 10709
all 10710
all 10711
spec 2571 584 4695
spec 10712 274 10713
spec 10596 112 10714
spec 10520 17 10715
spec 10505 5 10716
mp 6095 10717 4695
mp 1040 10718 4695
mp 10477 10719 4695
refl 112
law 10721
subst 10455 112 69 10720 10722
* 3062 421
= 10724 1
* 5 7204
+ 8445 10726
= 1 10453
= 10453 1
+ 5 2327
* 17 10730
* 17 591
+ 17 10732
* 112 10733
= 10734 1
* 17 2327
+ 69 10736
* 112 10732
+ 421 10738
= 10739 1
+ 8445 10736
* 17 112
+ 10742 10738
+ 10742 1
= 10743 10744
= 10738 1
* 8445 584
* 10742 1
* 17 328
= 10748 10749
* 148 1
* 112 59
= 10751 10752
all 10753
spec 86 5 4695
spec 10754 17 10755
spec 10750 584 10756
* 69 584
* 421 591
* 1 591
= 10759 10760
= 328 2401
spec 66 17 4695
spec 10762 5 10763
refl 10758
law 10765
subst 10761 69 8445 10764 10766
= 1 10759
* 421 1
* 112 70
= 10769 10770
* 127 5
* 10772 1
* 127 59
= 10773 10774
all 10775
spec 86 17 4695
spec 10776 5 10777
spec 10771 584 10778
subst 10768 10758 10736 10779 10766
subst 10746 10758 10747 10767 10780
subst 10746 10747 10726 10757 10781
refl 10741
law 10783
subst 10745 10736 10726 10782 10784
+ 1 10738
= 10739 10786
refl 10737
law 10788
subst 10787 69 8445 10764 10789
subst 10740 10741 10727 10785 10790
* 112 25
+ 421 328
= 10792 10793
* 127 8
* 127 1
+ 10772 10796
= 10795 10797
all 10798
spec 74 17 4695
spec 10799 5 10800
spec 10794 2327 10801
subst 10735 10737 10727 10791 10802
= 10453 328
= 10452 1
+ 51 584
* 5 10806
+ 51 591
* 17 10808
= 10809 1
* 5 51
+ 10811 2327
* 17 51
+ 10813 10732
+ 1 10732
= 10814 10815
spec 53 5 4695
refl 10812
law 10818
subst 10816 10811 5 10817 10819
* 17 231
+ 10813 70
= 10821 10822
* 112 8
+ 148 328
= 10824 10825
all 10826
spec 74 5 4695
spec 10827 51 10828
spec 10823 584 10829
subst 10810 10812 10730 10820 10830
= 10452 70
+ 1 591
= 2756 10833
spec 15 584 4695
spec 10834 51 10835
refl 10447
law 10837
subst 10832 3060 10806 10836 10838
subst 10805 10807 10730 10831 10839
refl 10448
law 10841
subst 10804 10447 10730 10840 10842
subst 10729 10731 10727 10803 10843
subst 10728 10448 10727 10844 10842
* 10806 8445
* 10808 10742
= 10847 1
* 51 8445
* 584 8445
+ 10849 10850
* 51 10742
* 591 10742
+ 10852 10853
= 10854 1
+ 8445 10850
+ 10742 10853
= 10857 10744
= 10853 1
* 5 7063
* 17 7074
= 10861 70
* 591 1
= 10863 10760
spec 66 584 4695
spec 10864 17 10865
refl 10860
law 10867
subst 10862 7063 7204 10866 10868
* 2327 17
* 10732 1
* 17 10863
= 10871 10872
spec 10754 584 10755
spec 10873 17 10874
* 584 5
* 10876 17
* 591 17
* 10878 112
= 10879 2401
spec 10864 5 10865
refl 10877
law 10882
subst 10880 10876 2327 10881 10883
= 1 10879
* 10878 1
* 591 70
= 10886 10887
* 762 5
* 10889 1
* 762 59
= 10890 10891
all 10892
spec 86 584 4695
spec 10893 5 10894
spec 10888 17 10895
subst 10885 10877 10850 10896 10883
subst 10859 10877 10870 10884 10897
subst 10859 10870 10860 10875 10898
subst 10859 10860 10726 10869 10899
refl 10856
law 10901
subst 10858 10850 10726 10900 10902
+ 1 10853
= 10854 10904
spec 56 8445 4695
refl 10851
law 10907
subst 10905 10849 8445 10906 10908
subst 10855 10856 10727 10903 10909
* 10808 1
+ 55 10863
= 10911 10912
spec 8456 584 8457
spec 10913 8445 10914
subst 10848 10851 10727 10910 10915
* 10806 69
* 10808 421
= 10918 10911
refl 10917
law 10920
subst 10919 69 8445 10764 10921
* 1 421
= 10724 10923
* 3060 69
refl 10925
law 10926
subst 10924 3060 10806 10836 10927
subst 10725 10917 10846 10922 10928
subst 10725 10846 10727 10916 10929
subst 10725 10727 10448 10845 10930
subst 10454 69 112 10723 10931
refl 10434
law 10933
subst 10450 10434 10448 10932 10934
= 10445 328
= 10444 1
* 1 3209
= 10447 1
* 3060 5
* 3062 17
= 10941 1
= 1 10452
subst 10943 10447 10730 10840 10838
* 10806 5
* 10808 17
= 10946 1
+ 240 10876
+ 8444 10878
= 10949 1
+ 5 10876
+ 17 10878
= 10952 25
refl 10951
law 10954
subst 10953 10876 2327 10881 10955
+ 1 10878
= 10949 10957
refl 10948
law 10959
subst 10958 240 5 8449 10960
subst 10950 10951 10730 10956 10961
spec 10913 5 10914
subst 10947 10948 10730 10962 10963
= 10941 8423
refl 10940
law 10966
subst 10965 3060 10806 10836 10967
subst 10942 10945 10730 10964 10968
subst 10942 10730 10447 10944 10969
= 1 10941
imp 5481 2655
imp 2786 2663
imp 10973 89
imp 10974 89
imp 4100 10975
imp 10976 89
imp 10977 89
imp 5487 10978
imp 10979 89
imp 10980 89
all 10981
imp 10982 89
imp 10983 89
all 10984
imp 10985 89
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
all 10990
imp 10991 89
imp 5486 10992
imp 10993 89
imp 10972 10994
imp 10995 89
= 10373 3062
imp 10997 89
all 10998
imp 10999 89
imp 11000 191
= 4193 3220
imp 11002 89
all 11003
imp 11004 89
= 8683 3101
imp 10407 8723
imp 11007 89
imp 11008 89
imp 11006 11009
imp 11010 89
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
all 11015
imp 11016 89
imp 11017 89
all 11018
imp 11019 89
imp 11020 89
all 11021
imp 11022 89
imp 11005 11023
imp 11024 89
imp 11001 11025
imp 11026 89
* 1 3060
= 10941 11028
imp 11027 11029
imp 10996 11030
imp 5543 1571
imp 4315 5105
imp 11033 89
imp 11034 89
imp 5549 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
all 11041
imp 11042 89
imp 11043 89
all 11044
imp 11045 89
imp 11046 89
all 11047
imp 11048 89
imp 5548 11049
imp 11050 89
imp 11032 11051
imp 11052 89
+ 3110 1
= 11054 3220
imp 11055 89
all 11056
imp 11057 89
imp 11058 191
= 4404 3109
imp 11060 89
all 11061
imp 11062 89
= 8837 3064
+ 4280 51
= 169 11065
imp 11066 89
all 11067
imp 11068 89
imp 11069 924
all 11070
all 11071
s 8685
* 11073 5
s 11074
= 1012 11075
imp 11076 89
all 11077
imp 11078 89
* 1 11075
+ 11080 274
= 17 11081
imp 11082 89
all 11083
imp 11084 89
imp 11085 89
imp 11079 11086
imp 11087 89
imp 11088 89
imp 11072 11089
imp 11090 89
imp 11091 89
imp 254 11092
imp 11093 89
imp 11094 89
all 11095
imp 11096 89
imp 11097 89
all 11098
imp 11099 89
imp 11100 8901
imp 11101 89
imp 11102 89
imp 11064 11103
imp 11104 89
imp 11105 89
all 11106
imp 11107 89
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
all 11112
imp 11113 89
imp 11114 89
all 11115
imp 11116 89
imp 11063 11117
imp 11118 89
imp 11059 11119
imp 11120 89
* 3220 5
* 1 3062
= 11122 11123
imp 11121 11124
imp 11053 11125
all 11126
= 4462 112
imp 11128 89
all 11129
imp 11130 89
imp 11131 1571
= 113 1004
imp 11133 89
all 11134
imp 11135 89
= 1881 1229
imp 4510 1933
imp 11138 89
imp 11139 89
imp 11137 11140
imp 11141 89
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
all 11149
imp 11150 89
imp 11151 89
all 11152
imp 11153 89
imp 11136 11154
imp 11155 89
imp 11132 11156
imp 11157 89
+ 3073 1
= 11159 3049
imp 11160 89
all 11161
imp 11162 89
imp 11163 191
= 3055 3072
imp 11165 89
all 11166
imp 11167 89
= 3061 3259
+ 4475 51
= 169 11170
imp 11171 89
all 11172
imp 11173 89
imp 11174 924
all 11175
all 11176
s 8863
* 11178 5
s 11179
= 1012 11180
imp 11181 89
all 11182
imp 11183 89
* 1 11180
+ 11185 274
= 17 11186
imp 11187 89
all 11188
imp 11189 89
imp 11190 89
imp 11184 11191
imp 11192 89
imp 11193 89
imp 11177 11194
imp 11195 89
imp 11196 89
imp 254 11197
imp 11198 89
imp 11199 89
all 11200
imp 11201 89
imp 11202 89
all 11203
imp 11204 89
imp 11205 3140
imp 11206 89
imp 11207 89
imp 11169 11208
imp 11209 89
imp 11210 89
all 11211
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
imp 11168 11222
imp 11223 89
imp 11164 11224
imp 11225 89
* 3109 5
= 11227 3164
imp 11226 11228
imp 11158 11229
all 11230
all 11231
spec 3170 584 4695
spec 11232 274 11233
spec 11127 5 11234
spec 11031 1 11235
mp 10477 11236 4695
mp 10370 11237 4695
subst 10971 10940 10938 11238 10967
subst 10939 10940 10447 10970 11239
* 1 274
+ 1 11241
= 1 10447
* 1 6009
= 10807 1
+ 52 11241
+ 1 2327
= 10812 11247
spec 53 1 4695
refl 11246
law 11250
subst 11248 52 1 11249 11251
* 5 231
+ 10811 59
= 11253 11254
spec 74 1 4695
spec 73 51 11256
spec 11255 274 11257
subst 11245 11246 11242 11252 11258
= 10447 59
refl 10938
law 11261
subst 11260 3209 6009 7456 11262
subst 10939 11244 11242 11259 11263
subst 11243 10938 11242 11264 11262
= 10444 59
refl 10442
law 11267
subst 11266 635 6009 7481 11268
subst 10937 11244 11242 11259 11269
subst 10937 11242 10938 11265 11270
subst 10937 10938 10447 11240 11271
refl 10443
law 11273
subst 10936 10442 10447 11272 11274
subst 10446 10448 10434 10935 11275
* 17 274
* 1 11277
+ 8423 11278
= 1 10445
* 17 11242
* 112 10730
= 11282 1
* 17 11241
+ 70 11284
* 112 2327
+ 148 11286
= 11287 1
+ 8423 11284
+ 2464 11286
+ 2464 1
= 11290 11291
= 11286 1
* 8423 274
* 2464 1
* 5 328
= 11295 11296
spec 86 1 4695
spec 85 17 11298
spec 11297 274 11299
* 70 274
* 148 584
= 11302 7107
spec 10762 1 10763
refl 11301
law 11305
subst 11303 70 8423 11304 11306
= 1 11302
spec 10776 1 10777
spec 10753 274 11309
subst 11308 11301 11284 11310 11306
subst 11293 11301 11294 11307 11311
subst 11293 11294 11278 11300 11312
refl 11289
law 11314
subst 11292 11284 11278 11313 11315
+ 1 11286
= 11287 11317
refl 11285
law 11319
subst 11318 70 8423 11304 11320
subst 11288 11289 11279 11316 11321
spec 10799 1 10800
spec 10826 11241 11323
subst 11283 11285 11279 11322 11324
subst 10936 10442 11242 11270 11274
subst 10446 11281 11279 11325 11326
subst 11280 10443 11279 11327 11274
+ 17 11277
* 11329 1
* 112 584
+ 112 11331
* 11332 5
= 11333 1
* 11277 1
+ 70 11335
* 11331 5
+ 148 11337
= 11338 1
+ 8423 11335
+ 2464 11337
= 11341 11291
= 11337 1
* 274 1
* 17 11344
* 112 10876
= 11346 328
spec 7108 1 7109
refl 11345
law 11349
subst 11347 11344 11241 11348 11350
* 11331 1
* 112 7106
= 11352 11353
spec 10776 274 10777
spec 11354 1 11355
subst 11343 11345 11284 11351 11356
subst 11343 11284 11278 11313 11357
refl 11340
law 11359
subst 11342 11335 11278 11358 11360
+ 1 11337
= 11338 11362
refl 11336
law 11364
subst 11363 70 8423 11304 11365
subst 11339 11340 11279 11361 11366
* 11332 1
+ 328 11352
= 11368 11369
* 4926 1
+ 10796 59
= 11371 11372
all 11373
spec 80 17 4695
spec 11374 11277 11375
spec 11370 1 11376
subst 11334 11336 11279 11367 11377
= 10440 64
= 10439 1
* 6009 17
* 10806 112
= 11382 1
* 274 17
+ 8444 11384
* 51 112
* 584 112
+ 11386 11387
= 11388 1
+ 17 11384
+ 112 11387
= 11391 113
spec 7108 17 7109
refl 11390
law 11394
subst 11392 11384 11277 11393 11395
+ 1 11387
= 11388 11397
spec 56 17 4695
refl 11385
law 11400
subst 11398 8444 17 11399 11401
subst 11389 11390 11329 11396 11402
* 10806 1
+ 55 7106
= 11404 11405
spec 8456 274 8457
spec 11406 17 11407
subst 11383 11385 11329 11403 11408
= 10439 2401
refl 10437
law 11411
subst 11410 635 6009 7481 11412
subst 11380 11381 11329 11409 11413
refl 10438
law 11415
subst 11379 10437 11329 11414 11416
subst 10441 11330 11279 11378 11417
subst 10441 11279 10443 11328 11418
subst 10441 10443 10434 11276 11419
* 1013 274
s 11421
+ 11422 1
= 11423 8552
imp 11424 89
all 11425
imp 11426 89
+ 8557 11421
= 17 11428
imp 11429 89
all 11430
imp 11431 89
imp 11432 89
imp 11427 11433
imp 11434 89
imp 11435 89
imp 8549 11436
imp 11437 89
imp 11438 89
imp 254 11439
imp 11440 89
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
imp 11121 6135
imp 11448 89
imp 11449 89
imp 8825 11450
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
all 11456
imp 11457 89
= 11159 3109
imp 11459 89
all 11460
imp 11461 89
imp 11462 191
= 4599 3072
imp 11464 89
all 11465
imp 11466 89
+ 3064 112
= 11468 3259
= 634 11075
imp 11470 89
all 11471
imp 11472 89
+ 11080 127
= 17 11474
imp 11475 89
all 11476
imp 11477 89
imp 11478 89
imp 11473 11479
imp 11480 89
imp 11481 89
imp 11072 11482
imp 11483 89
imp 11484 89
imp 254 11485
imp 11486 89
imp 11487 89
all 11488
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
imp 11493 1728
imp 11494 89
imp 11495 89
imp 11205 11496
imp 11497 89
imp 11498 89
imp 11469 11499
imp 11500 89
imp 11501 89
all 11502
imp 11503 89
imp 11504 89
all 11505
imp 11506 89
imp 11507 89
all 11508
imp 11509 89
imp 11510 89
all 11511
imp 11512 89
imp 11467 11513
imp 11514 89
imp 11463 11515
imp 11516 89
imp 11517 6379
imp 11518 89
imp 11519 89
imp 3294 11520
imp 11521 89
imp 11522 89
all 11523
imp 11524 89
imp 11525 89
all 11526
imp 11527 89
* 1153 584
s 11529
+ 11530 1
= 11531 3112
imp 11532 89
all 11533
imp 11534 89
+ 3117 11529
= 17 11536
imp 11537 89
all 11538
imp 11539 89
imp 11540 89
imp 11535 11541
imp 11542 89
imp 11543 89
imp 3108 11544
imp 11545 89
imp 11546 89
imp 254 11547
imp 11548 89
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
all 11553
imp 11554 89
* 10439 1
= 274 11556
imp 11027 11557
imp 11555 11558
imp 11528 11559
+ 3267 1
= 11561 3072
imp 11562 89
all 11563
imp 11564 89
imp 11565 191
+ 3072 1
= 11567 3101
imp 11568 89
all 11569
imp 11570 89
+ 3259 112
= 11572 3223
+ 4619 51
= 169 11574
imp 11575 89
all 11576
imp 11577 89
imp 11578 924
all 11579
all 11580
s 11065
* 11582 5
s 11583
= 1012 11584
imp 11585 89
all 11586
imp 11587 89
* 1 11584
+ 11589 274
= 17 11590
imp 11591 89
all 11592
imp 11593 89
imp 11594 89
imp 11588 11595
imp 11596 89
imp 11597 89
imp 11581 11598
imp 11599 89
imp 11600 89
imp 254 11601
imp 11602 89
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
all 11607
imp 11608 89
= 634 11180
imp 11610 89
all 11611
imp 11612 89
+ 11185 127
= 17 11614
imp 11615 89
all 11616
imp 11617 89
imp 11618 89
imp 11613 11619
imp 11620 89
imp 11621 89
imp 11177 11622
imp 11623 89
imp 11624 89
imp 254 11625
imp 11626 89
imp 11627 89
all 11628
imp 11629 89
imp 11630 89
all 11631
imp 11632 89
imp 11633 1728
imp 11634 89
imp 11635 89
imp 11609 11636
imp 11637 89
imp 11638 89
imp 11573 11639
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
imp 11571 11653
imp 11654 89
imp 11566 11655
imp 11656 89
= 762 59
imp 11658 89
imp 11657 11659
imp 11660 89
imp 11661 89
imp 8638 11662
imp 11663 89
imp 11664 89
all 11665
imp 11666 89
imp 11667 89
all 11668
imp 11669 89
imp 11121 6134
imp 8825 11671
imp 11670 11672
all 11673
+ 3231 1
= 11675 3101
imp 11676 89
all 11677
imp 11678 89
imp 11679 191
+ 3101 1
= 11681 3064
imp 11682 89
all 11683
imp 11684 89
+ 3223 112
= 11686 8685
+ 6238 51
= 169 11688
imp 11689 89
all 11690
imp 11691 89
imp 11692 924
all 11693
all 11694
s 11170
* 11696 5
s 11697
= 1012 11698
imp 11699 89
all 11700
imp 11701 89
* 1 11698
+ 11703 274
= 17 11704
imp 11705 89
all 11706
imp 11707 89
imp 11708 89
imp 11702 11709
imp 11710 89
imp 11711 89
imp 11695 11712
imp 11713 89
imp 11714 89
imp 254 11715
imp 11716 89
imp 11717 89
all 11718
imp 11719 89
imp 11720 89
all 11721
imp 11722 89
= 634 11584
imp 11724 89
all 11725
imp 11726 89
+ 11589 127
= 17 11728
imp 11729 89
all 11730
imp 11731 89
imp 11732 89
imp 11727 11733
imp 11734 89
imp 11735 89
imp 11581 11736
imp 11737 89
imp 11738 89
imp 254 11739
imp 11740 89
imp 11741 89
all 11742
imp 11743 89
imp 11744 89
all 11745
imp 11746 89
imp 11747 1728
imp 11748 89
imp 11749 89
imp 11723 11750
imp 11751 89
imp 11752 89
imp 11687 11753
imp 11754 89
imp 11755 89
all 11756
imp 11757 89
imp 11758 89
all 11759
imp 11760 89
imp 11761 89
all 11762
imp 11763 89
imp 11764 89
all 11765
imp 11766 89
imp 11685 11767
imp 11768 89
imp 11680 11769
imp 11770 89
imp 11771 2528
imp 11772 89
imp 11773 89
imp 8720 11774
imp 11775 89
imp 11776 89
all 11777
imp 11778 89
imp 11779 89
all 11780
imp 11781 89
imp 11517 2309
imp 3294 11783
imp 11782 11784
all 11785
all 11786
+ 8693 1
= 11788 584
imp 11789 89
all 11790
imp 11791 89
imp 11792 191
= 1214 3259
imp 11794 89
all 11795
imp 11796 89
= 1219 8863
+ 10608 51
= 169 11799
imp 11800 89
all 11801
imp 11802 89
imp 11803 924
all 11804
all 11805
s 11574
* 11807 5
s 11808
= 1012 11809
imp 11810 89
all 11811
imp 11812 89
* 1 11809
+ 11814 274
= 17 11815
imp 11816 89
all 11817
imp 11818 89
imp 11819 89
imp 11813 11820
imp 11821 89
imp 11822 89
imp 11806 11823
imp 11824 89
imp 11825 89
imp 254 11826
imp 11827 89
imp 11828 89
all 11829
imp 11830 89
imp 11831 89
all 11832
imp 11833 89
imp 11834 2505
imp 11835 89
imp 11836 89
imp 11798 11837
imp 11838 89
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
all 11843
imp 11844 89
imp 11845 89
all 11846
imp 11847 89
imp 11848 89
all 11849
imp 11850 89
imp 11797 11851
imp 11852 89
imp 11793 11853
imp 11854 89
imp 11855 2528
imp 11856 89
imp 11857 89
imp 1204 11858
imp 11859 89
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
all 11864
imp 11865 89
= 11561 127
imp 11867 89
all 11868
imp 11869 89
imp 11870 191
= 128 3101
imp 11872 89
all 11873
imp 11874 89
= 1577 3223
imp 11609 2543
imp 11877 89
imp 11878 89
imp 11876 11879
imp 11880 89
imp 11881 89
all 11882
imp 11883 89
imp 11884 89
all 11885
imp 11886 89
imp 11887 89
all 11888
imp 11889 89
imp 11890 89
all 11891
imp 11892 89
imp 11875 11893
imp 11894 89
imp 11871 11895
imp 11896 89
imp 11897 2309
imp 2226 11898
imp 11866 11899
all 11900
all 11901
all 11902
spec 2571 3060 4695
spec 11903 3209 11904
spec 11787 127 11905
spec 11674 10437 11906
spec 11560 1 11907
mp 11458 11908 4695
imp 583 924
all 11910
all 11911
= 11531 6881
imp 11913 89
all 11914
imp 11915 89
+ 6886 11529
= 17 11917
imp 11918 89
all 11919
imp 11920 89
imp 11921 89
imp 11916 11922
imp 11923 89
imp 11924 89
imp 11912 11925
imp 11926 89
imp 11927 89
imp 254 11928
imp 11929 89
imp 11930 89
all 11931
imp 11932 89
imp 11933 89
all 11934
imp 11935 89
subst 7457 3209 6009 7456 7471
subst 7447 6009 3209 11937 7481
= 737 1155
imp 11939 89
all 11940
imp 11941 89
+ 1160 112
= 17 11943
imp 11944 89
all 11945
imp 11946 89
imp 11947 89
imp 11942 11948
imp 11949 89
imp 11950 89
imp 1152 11951
imp 11952 89
imp 11953 89
imp 254 11954
imp 11955 89
imp 11956 89
all 11957
imp 11958 89
imp 11959 89
all 11960
imp 11961 89
* 1153 112
s 11963
+ 11964 1
= 11965 2033
imp 11966 89
all 11967
imp 11968 89
+ 2038 11963
= 17 11970
imp 11971 89
all 11972
imp 11973 89
imp 11974 89
imp 11969 11975
imp 11976 89
imp 11977 89
imp 2030 11978
imp 11979 89
imp 11980 89
imp 254 11981
imp 11982 89
imp 11983 89
all 11984
imp 11985 89
imp 11986 89
all 11987
imp 11988 89
imp 11962 11989
spec 984 274 4695
spec 11990 17 11991
mp 1040 11992 4695
subst 11936 635 3209 11938 11993
mp 11447 11909 11994
mp 10370 11995 4695
subst 10436 10438 10434 11420 11996
mp 10435 4695 11997
intro 11998
gen 11999
mp 10372 10433 12000
intro 12001
dne 12002
mp 10314 4695 12003
intro 12004
gen 12005
mp 6037 6069 12006
intro 12007
dne 12008
mp 10312 4695 12009
intro 12010
gen 12011
mp 6034 6035 12012
intro 12013
dne 12014
intro 12015
intro 12016
gen 12017
gen 12018
gen 12019
gen 12020
mp 3404 10310 12021
intro 12022
* 3046 17
= 12024 1
* 633 17
= 12026 1
* 5 373
= 12028 1
+ 1 8423
* 5 3049
= 1 12031
= 12031 1
* 1 10012
* 5 4706
= 12035 1
+ 52 8423
+ 10811 2464
+ 1 2464
= 12038 12039
refl 12037
law 12041
subst 12040 52 1 11249 12042
spec 11255 17 11257
subst 12036 12037 12030 12043 12044
= 12031 59
refl 3164
law 12047
subst 12046 3163 10012 10021 12048
subst 12033 12034 12030 12045 12049
subst 12032 3164 12030 12050 12048
= 12028 59
refl 3038
law 12053
subst 12052 168 10012 10038 12054
subst 12029 12034 12030 12045 12055
subst 12029 12030 3164 12051 12056
imp 1570 2655
imp 1613 2666
imp 12059 89
imp 12060 89
imp 1578 12061
imp 12062 89
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
all 12067
imp 12068 89
imp 12069 89
all 12070
imp 12071 89
imp 12072 89
all 12073
imp 12074 89
imp 1576 12075
imp 12076 89
imp 12058 12077
imp 12078 89
imp 1758 191
imp 1795 1731
imp 12081 89
imp 12082 89
imp 1760 12083
imp 12084 89
imp 12085 89
all 12086
imp 12087 89
imp 12088 89
all 12089
imp 12090 89
imp 12091 89
all 12092
imp 12093 89
imp 12094 89
all 12095
imp 12096 89
imp 639 12097
imp 12098 89
imp 12080 12099
imp 12100 89
* 1 373
= 12026 12102
imp 12101 12103
imp 12079 12104
imp 3334 1571
imp 3364 2281
imp 12107 89
imp 12108 89
imp 3340 12109
imp 12110 89
imp 12111 89
all 12112
imp 12113 89
imp 12114 89
all 12115
imp 12116 89
imp 12117 89
all 12118
imp 12119 89
imp 12120 89
all 12121
imp 12122 89
imp 3339 12123
imp 12124 89
imp 12106 12125
imp 12126 89
+ 6597 1
= 12128 635
imp 12129 89
all 12130
imp 12131 89
imp 12132 191
= 1012 861
imp 12134 89
all 12135
imp 12136 89
= 6649 1153
= 1012 3498
imp 12139 89
all 12140
imp 12141 89
+ 3503 274
= 17 12143
imp 12144 89
all 12145
imp 12146 89
imp 12147 89
imp 12142 12148
imp 12149 89
imp 12150 89
imp 3495 12151
imp 12152 89
imp 12153 89
imp 254 12154
imp 12155 89
imp 12156 89
all 12157
imp 12158 89
imp 12159 89
all 12160
imp 12161 89
imp 12162 9655
imp 12163 89
imp 12164 89
imp 12138 12165
imp 12166 89
imp 12167 89
all 12168
imp 12169 89
imp 12170 89
all 12171
imp 12172 89
imp 12173 89
all 12174
imp 12175 89
imp 12176 89
all 12177
imp 12178 89
imp 12137 12179
imp 12180 89
imp 12133 12181
imp 12182 89
* 1 633
= 1486 12184
imp 12183 12185
imp 12127 12186
all 12187
imp 9301 1571
= 113 591
imp 12190 89
all 12191
imp 12192 89
= 1881 1004
imp 1257 1933
imp 12195 89
imp 12196 89
imp 12194 12197
imp 12198 89
imp 12199 89
all 12200
imp 12201 89
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
all 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
imp 12193 12211
imp 12212 89
imp 12189 12213
imp 12214 89
+ 3432 1
= 12216 373
imp 12217 89
all 12218
imp 12219 89
imp 12220 191
= 2022 1621
= 1012 9202
imp 12223 89
all 12224
imp 12225 89
+ 9207 274
= 17 12227
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
imp 12226 12232
imp 12233 89
imp 12234 89
imp 9199 12235
imp 12236 89
imp 12237 89
imp 254 12238
imp 12239 89
imp 12240 89
all 12241
imp 12242 89
imp 12243 89
all 12244
imp 12245 89
imp 12246 2061
imp 12247 89
imp 12248 89
imp 12222 12249
imp 12250 89
imp 12251 89
all 12252
imp 12253 89
imp 12254 89
all 12255
imp 12256 89
imp 12257 89
all 12258
imp 12259 89
imp 12260 89
all 12261
imp 12262 89
imp 9296 12263
imp 12264 89
imp 12221 12265
imp 12266 89
= 1083 3038
imp 12267 12268
imp 12215 12269
all 12270
all 12271
spec 3044 112 4695
spec 12272 17 12273
spec 12188 5 12274
spec 12105 1 12275
mp 1954 12276 4695
= 1754 5
imp 12278 89
all 12279
imp 12280 89
imp 12281 1571
= 8 635
imp 12283 89
all 12284
imp 12285 89
= 1002 1013
imp 1075 1654
imp 12288 89
imp 12289 89
imp 1795 12290
imp 12291 89
imp 12292 89
imp 12287 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
all 12299
imp 12300 89
imp 12301 89
all 12302
imp 12303 89
imp 12304 89
all 12305
imp 12306 89
imp 12286 12307
imp 12308 89
imp 12282 12309
imp 12310 89
= 1 373
refl 168
law 12313
subst 12312 168 10012 10038 12314
subst 10023 10012 168 12315 10021
= 7 3046
imp 12317 89
all 12318
imp 12319 89
imp 12320 1571
= 3668 5
imp 12322 89
all 12323
imp 12324 89
+ 3062 112
= 12326 127
imp 8825 1654
imp 12328 89
imp 12329 89
imp 1368 12330
imp 12331 89
imp 12332 89
imp 12327 12333
imp 12334 89
imp 12335 89
all 12336
imp 12337 89
imp 12338 89
all 12339
imp 12340 89
imp 12341 89
all 12342
imp 12343 89
imp 12344 89
all 12345
imp 12346 89
imp 12325 12347
imp 12348 89
imp 12321 12349
imp 12350 89
= 1 633
subst 12352 373 4706 9126 7310
subst 9115 4706 373 12353 4720
subst 12351 3049 373 12354 4695
subst 12311 3163 168 12316 12355
mp 3036 12277 12356
subst 12027 3038 3164 12057 12357
+ 5 2464
= 1 12026
* 4706 5
* 4868 17
= 12362 1
+ 240 148
+ 8444 146
= 12365 1
+ 5 148
+ 17 146
= 12368 25
* 1 127
= 10796 12370
spec 66 112 4695
spec 12371 5 12372
refl 12367
law 12374
subst 12369 148 2464 12373 12375
+ 1 146
= 12365 12377
refl 12364
law 12379
subst 12378 240 5 8449 12380
subst 12366 12367 12359 12376 12381
* 4868 1
+ 55 10796
= 12383 12384
spec 8456 112 8457
spec 12385 5 12386
subst 12363 12364 12359 12382 12387
= 12026 8423
refl 3037
law 12390
subst 12389 373 4706 9126 12391
subst 12027 12361 12359 12388 12392
subst 12360 3037 12359 12393 12391
= 12024 8423
refl 3162
law 12396
subst 12395 3049 4706 4720 12397
subst 12025 12361 12359 12388 12398
subst 12025 12359 3037 12394 12399
subst 12025 3037 3164 12358 12400
intro 12401
intro 12402
gen 12403
gen 12404
gen 12405
gen 12406
mp 3171 12023 12407
intro 12408
imp 1875 89
imp 6648 89
imp 12411 10203
spec 1426 112 4695
spec 12412 17 12413
mp 12410 12414 4695
= 12026 12028
imp 1011 7584
imp 12417 89
imp 12418 89
imp 254 12419
imp 12420 89
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
all 12425
imp 12426 89
imp 12427 89
all 12428
spec 988 127 4695
* 635 112
* 17 633
= 12431 12432
* 861 127
* 112 635
= 12434 12435
* 1048 274
* 127 861
= 12437 12438
= 69 193
imp 12440 89
all 12441
= 59 0
imp 12443 89
spec 198 59 4695
= 0 59
imp 235 5351
spec 189 0 4695
spec 12447 59 12448
= 231 148
imp 12450 89
all 12451
imp 12452 89
imp 235 12453
imp 565 12454
spec 326 5 4695
spec 12455 1 12456
= 737 1623
imp 12458 89
all 12459
imp 12460 89
+ 1628 112
= 17 12462
imp 12463 89
all 12464
imp 12465 89
imp 12466 89
imp 12461 12467
imp 12468 89
imp 12469 89
imp 1620 12470
imp 12471 89
imp 12472 89
imp 254 12473
imp 12474 89
imp 12475 89
all 12476
imp 12477 89
imp 12478 89
all 12479
imp 12480 89
imp 12481 235
spec 1836 584 4695
spec 12482 5 12483
mp 1930 12484 4695
mp 319 12457 12485
= 737 1050
imp 12487 89
all 12488
imp 12489 89
+ 1055 112
= 17 12491
imp 12492 89
all 12493
imp 12494 89
imp 12495 89
imp 12490 12496
imp 12497 89
imp 12498 89
imp 1047 12499
imp 12500 89
imp 12501 89
imp 254 12502
imp 12503 89
imp 12504 89
all 12505
imp 12506 89
imp 12507 89
all 12508
imp 12509 89
imp 12510 235
spec 1836 112 4695
spec 12511 1 12512
mp 1109 12513 4695
mp 235 12486 12514
mp 323 12449 12515
= 1 69
refl 59
law 12518
subst 12517 59 0 4695 12519
mp 12446 12516 12520
intro 12521
mp 12444 12445 12522
* 1013 584
* 274 1048
= 12524 12525
* 12524 193
* 12525 193
= 12527 12528
* 1153 591
* 12530 193
* 584 1013
* 12532 193
= 12531 12533
= 12530 12532
imp 12534 12535
* 1621 762
* 12537 193
= 12538 221
= 12537 5
imp 12539 12540
all 12541
spec 229 12524 4695
spec 12542 12525 12543
spec 12536 1 12544
* 12530 1
* 12532 1
= 12546 12547
* 12530 421
= 12549 1
* 1013 10758
* 12525 69
* 1153 10759
= 12553 1
* 1013 112
* 1153 127
= 12556 1
* 1048 17
* 12558 5
* 12559 274
* 12555 17
* 12561 584
= 12562 1
* 5 11277
* 274 591
* 17 12565
* 5 12566
+ 12564 12567
* 12532 421
= 1 12569
= 12569 1
+ 274 12565
* 12572 8445
* 584 762
+ 584 12574
* 12575 10742
= 12576 1
* 274 8445
* 12565 8445
+ 12578 12579
* 584 10742
* 12574 10742
+ 12581 12582
= 12583 1
+ 12564 12579
* 17 11331
+ 12586 12582
+ 12586 1
= 12587 12588
= 12582 1
* 5 10732
* 274 12591
* 112 762
* 17 12593
* 584 12594
= 12595 1
* 274 10732
* 5 12597
* 584 12593
* 17 12599
= 12600 70
= 12599 1
* 11277 591
spec 11354 591 11355
* 11384 591
* 11387 762
* 1 762
= 12606 12607
refl 12605
law 12609
subst 12608 11384 11277 11393 12610
= 1 12606
* 11387 1
* 584 328
= 12613 12614
* 591 5
* 12616 1
* 591 59
= 12617 12618
all 12619
spec 86 274 4695
spec 12620 17 12621
spec 12615 591 12622
subst 12612 12605 12597 12623 12610
subst 12602 12605 12603 12611 12624
subst 12602 12603 12566 12604 12625
refl 12598
law 12627
subst 12601 12597 12566 12626 12628
* 275 10732
* 7204 1
* 17 7106
= 12631 12632
spec 10754 274 10755
spec 12633 10732 12634
* 7094 10732
* 7063 12593
* 1 12593
= 12637 12638
refl 12636
law 12640
subst 12639 7094 275 7110 12641
= 1 12637
* 7063 1
* 584 70
= 12644 12645
spec 12620 5 12621
spec 12646 10732 12647
subst 12643 12636 12592 12648 12641
subst 12596 12636 12630 12642 12649
subst 12596 12630 12598 12635 12650
subst 12596 12598 12567 12629 12651
* 591 8445
* 274 12653
* 762 10742
* 584 12655
= 12656 7106
= 12655 1
* 5 10878
* 762 112
* 17 12660
= 12661 70
* 762 1
= 12663 12607
spec 66 591 4695
spec 12664 17 12665
refl 12659
law 12667
subst 12662 10878 10732 12666 12668
* 830 17
* 17 762
* 12671 1
* 17 12663
= 12672 12673
spec 10754 591 10755
spec 12674 17 12675
* 12616 17
* 7374 112
= 12678 2401
spec 12664 5 12665
refl 12677
law 12681
subst 12679 12616 830 12680 12682
= 1 12678
* 7374 1
* 762 70
= 12685 12686
* 795 5
* 12688 1
* 795 59
= 12689 12690
all 12691
spec 86 591 4695
spec 12692 5 12693
spec 12687 17 12694
subst 12684 12677 12653 12695 12682
subst 12658 12677 12670 12683 12696
subst 12658 12670 12659 12676 12697
subst 12658 12659 12591 12669 12698
refl 12654
law 12700
subst 12657 12653 12591 12699 12701
* 12574 1
* 584 12663
= 12703 12704
spec 12620 591 12621
spec 12705 8445 12706
subst 12590 12654 12592 12702 12707
subst 12590 12592 12567 12652 12708
refl 12585
law 12710
subst 12589 12579 12567 12709 12711
+ 1 12582
= 12583 12713
= 12581 1
* 5 11384
* 17 11387
= 12717 70
refl 12716
law 12719
subst 12718 11384 11277 11393 12720
* 275 17
spec 12633 17 12634
* 7094 17
* 7063 112
= 12725 2401
refl 12724
law 12727
subst 12726 7094 275 7110 12728
= 1 12725
spec 12646 17 12647
subst 12730 12724 12578 12731 12728
subst 12715 12724 12722 12729 12732
subst 12715 12722 12716 12723 12733
subst 12715 12716 12564 12721 12734
refl 12580
law 12736
subst 12714 12578 12564 12735 12737
subst 12584 12585 12568 12712 12738
* 12575 1
+ 7106 12703
= 12740 12741
* 7534 1
+ 10863 59
= 12743 12744
all 12745
spec 80 274 4695
spec 12746 12565 12747
spec 12742 8445 12748
subst 12577 12580 12568 12739 12749
* 12572 69
* 12575 421
= 12752 12740
refl 12751
law 12754
subst 12753 69 8445 10764 12755
= 12569 10923
= 12532 1
* 274 10808
+ 51 762
* 584 12760
= 12761 1
* 274 51
+ 12763 12565
* 584 51
+ 12765 12574
+ 1 12574
= 12766 12767
spec 53 274 4695
refl 12764
law 12770
subst 12768 12763 274 12769 12771
* 584 231
+ 12765 7106
= 12773 12774
* 591 8
+ 12616 10863
= 12776 12777
all 12778
spec 74 274 4695
spec 12779 51 12780
spec 12775 591 12781
subst 12762 12764 12572 12772 12782
= 12532 7106
= 1013 1
+ 1 762
= 5072 12786
spec 15 591 4695
spec 12787 51 12788
= 1 3220
= 3220 1
s 8216
+ 762 0
s 12793
= 12794 193
add0 591
law 12796
refl 12792
law 12798
subst 12795 8216 591 12797 12799
addS 591 0
law 12801
subst 12791 12792 1048 12800 12802
refl 3062
law 12804
subst 12790 3062 1048 12803 12805
subst 12785 3062 10808 12789 12806
refl 12525
law 12808
subst 12784 1048 10808 12807 12809
subst 12758 12759 12572 12783 12810
refl 12552
law 12812
subst 12757 12525 12572 12811 12813
subst 12571 12751 12573 12756 12814
subst 12571 12573 12568 12750 12815
subst 12570 12552 12568 12816 12813
+ 8445 12591
* 12818 274
+ 10742 12594
* 12820 584
= 12821 1
* 8445 274
* 12591 274
+ 12823 12824
* 10742 584
* 12594 584
+ 12826 12827
= 12828 1
+ 12564 12824
+ 12586 12827
= 12831 12588
= 12827 1
* 10732 274
* 5 12834
* 12593 584
* 17 12836
= 12837 70
= 12836 1
* 591 274
* 17 12840
* 762 584
* 112 12842
= 12843 328
spec 12664 274 12665
refl 12841
law 12846
subst 12844 12840 12565 12845 12847
* 12593 1
* 112 12663
= 12849 12850
spec 10776 591 10777
spec 12851 274 12852
subst 12839 12841 12566 12848 12853
refl 12835
law 12855
subst 12838 12834 12566 12854 12856
* 12594 1
* 17 12849
= 12858 12859
spec 10754 10732 10755
spec 12860 274 12861
subst 12833 12835 12567 12857 12862
refl 12830
law 12864
subst 12832 12824 12567 12863 12865
+ 1 12827
= 12828 12867
spec 10750 274 10756
refl 12825
law 12870
subst 12868 12823 12564 12869 12871
subst 12829 12830 12568 12866 12872
* 12820 1
+ 10748 12858
= 12874 12875
* 112 127
+ 12877 5
* 12878 1
* 12877 1
+ 12880 59
= 12879 12881
all 12882
spec 80 8445 4695
spec 12883 12591 12884
spec 12876 274 12885
subst 12822 12825 12568 12873 12886
= 12562 7107
= 12561 1
* 10733 5
+ 112 12593
* 12891 17
= 12892 1
* 10732 5
+ 69 12894
* 12593 17
+ 421 12896
= 12897 1
+ 8445 12894
+ 10742 12896
= 12900 10744
= 12896 1
* 17 830
* 112 12671
= 12904 1
* 8445 591
spec 10750 591 10756
* 69 591
* 421 762
= 12909 12607
refl 12908
law 12911
subst 12910 69 8445 10764 12912
= 1 12909
spec 10771 591 10778
subst 12914 12908 12903 12915 12912
subst 12905 12908 12906 12913 12916
subst 12905 12906 12591 12907 12917
* 17 12616
* 112 7374
= 12920 328
refl 12919
law 12922
subst 12921 12616 830 12680 12923
spec 12851 5 12852
subst 12902 12919 12903 12924 12925
subst 12902 12903 12591 12918 12926
refl 12899
law 12928
subst 12901 12894 12591 12927 12929
+ 1 12896
= 12897 12931
refl 12895
law 12933
subst 12932 69 8445 10764 12934
subst 12898 12899 12818 12930 12935
* 12891 1
+ 328 12849
= 12937 12938
spec 11374 10732 11375
spec 12939 5 12940
subst 12893 12895 12818 12936 12941
= 12561 8423
= 12555 1
* 12760 112
= 12945 1
+ 11386 12660
= 12947 1
+ 112 12660
= 12949 113
refl 10952
law 12951
subst 12950 10878 10732 12666 12952
+ 1 12660
= 12947 12954
refl 10949
law 12956
subst 12955 8444 17 11399 12957
subst 12948 10952 10733 12953 12958
* 12760 1
+ 55 12663
= 12960 12961
spec 8456 591 8457
spec 12962 17 12963
subst 12946 10949 10733 12959 12964
= 12555 2401
refl 12558
law 12967
subst 12966 1048 10808 12807 12968
subst 12944 10946 10733 12965 12969
refl 12559
law 12971
subst 12943 12558 10733 12970 12972
subst 12889 12890 12818 12942 12973
refl 12560
law 12975
subst 12888 12559 12818 12974 12976
subst 12563 12819 12568 12887 12977
subst 12563 12568 12552 12817 12978
= 1 12562
* 1621 274
s 12981
+ 12982 1
= 12983 1699
imp 12984 89
all 12985
imp 12986 89
+ 1704 12981
= 17 12988
imp 12989 89
all 12990
imp 12991 89
imp 12992 89
imp 12987 12993
imp 12994 89
imp 12995 89
imp 1696 12996
imp 12997 89
imp 12998 89
imp 254 12999
imp 13000 89
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
all 13005
imp 13006 89
* 1586 584
s 13008
+ 13009 1
= 13010 1770
imp 13011 89
all 13012
imp 13013 89
+ 1775 13008
= 17 13015
imp 13016 89
all 13017
imp 13018 89
imp 13019 89
imp 13014 13020
imp 13021 89
imp 13022 89
imp 1767 13023
imp 13024 89
imp 13025 89
imp 254 13026
imp 13027 89
imp 13028 89
all 13029
imp 13030 89
imp 13031 89
all 13032
imp 13033 89
+ 1048 127
= 13035 1013
+ 2031 1
= 13037 1013
imp 13038 89
all 13039
imp 13040 89
= 274 0
imp 13041 13042
= 4053 1153
imp 13044 89
all 13045
imp 13046 89
= 7793 1267
= 1012 7906
imp 13049 89
all 13050
imp 13051 89
+ 7911 274
= 17 13053
imp 13054 89
all 13055
imp 13056 89
imp 13057 89
imp 13052 13058
imp 13059 89
imp 13060 89
imp 7903 13061
imp 13062 89
imp 13063 89
imp 254 13064
imp 13065 89
imp 13066 89
all 13067
imp 13068 89
imp 13069 89
all 13070
imp 13071 89
* 59 795
= 13073 17
imp 13074 89
imp 1109 13075
imp 13076 89
imp 13077 89
imp 7829 13078
imp 13079 89
imp 13080 89
imp 13072 13081
imp 13082 89
imp 13083 89
imp 13048 13084
imp 13085 89
imp 13086 89
all 13087
imp 13088 89
imp 13089 89
all 13090
imp 13091 89
imp 13092 89
all 13093
imp 13094 89
imp 13095 89
all 13096
imp 13097 89
imp 13047 13098
imp 13099 89
imp 13043 13100
imp 13101 89
+ 1697 1
= 13103 1153
imp 13104 89
all 13105
imp 13106 89
= 584 0
imp 13107 13108
= 4267 1621
imp 13110 89
all 13111
imp 13112 89
= 7895 1230
= 1012 8012
imp 13115 89
all 13116
imp 13117 89
+ 8017 274
= 17 13119
imp 13120 89
all 13121
imp 13122 89
imp 13123 89
imp 13118 13124
imp 13125 89
imp 13126 89
imp 8009 13127
imp 13128 89
imp 13129 89
imp 254 13130
imp 13131 89
imp 13132 89
all 13133
imp 13134 89
imp 13135 89
all 13136
imp 13137 89
* 59 1004
= 13139 17
imp 13140 89
imp 1109 13141
imp 13142 89
imp 13143 89
imp 7931 13144
imp 13145 89
imp 13146 89
imp 13138 13147
imp 13148 89
imp 13149 89
imp 13114 13150
imp 13151 89
imp 13152 89
all 13153
imp 13154 89
imp 13155 89
all 13156
imp 13157 89
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
all 13162
imp 13163 89
imp 13113 13164
imp 13165 89
imp 13109 13166
imp 13167 89
+ 1013 274
= 13169 1153
* 1267 591
s 13171
+ 13172 1
= 13173 3498
imp 13174 89
all 13175
imp 13176 89
+ 3503 13171
= 17 13178
imp 13179 89
all 13180
imp 13181 89
imp 13182 89
imp 13177 13183
imp 13184 89
imp 13185 89
imp 3495 13186
imp 13187 89
imp 13188 89
imp 254 13189
imp 13190 89
imp 13191 89
all 13192
imp 13193 89
imp 13194 89
all 13195
imp 13196 89
* 12555 1
* 13198 584
= 13199 12556
imp 12427 13200
imp 13034 13201
imp 13197 13202
imp 13170 13203
imp 13168 13204
+ 1768 1
= 13206 1621
imp 13207 89
all 13208
imp 13209 89
= 591 0
imp 13210 13211
= 4462 1586
imp 13213 89
all 13214
imp 13215 89
= 8001 3488
= 169 10616
imp 13218 89
all 13219
imp 13220 89
imp 13221 924
all 13222
all 13223
s 4627
* 13225 5
s 13226
= 1012 13227
imp 13228 89
all 13229
imp 13230 89
* 1 13227
+ 13232 274
= 17 13233
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
imp 13231 13238
imp 13239 89
imp 13240 89
imp 13224 13241
imp 13242 89
imp 13243 89
imp 254 13244
imp 13245 89
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
all 13250
imp 13251 89
* 59 1145
= 13253 17
imp 13254 89
imp 1109 13255
imp 13256 89
imp 13257 89
imp 8037 13258
imp 13259 89
imp 13260 89
imp 13252 13261
imp 13262 89
imp 13263 89
imp 13217 13264
imp 13265 89
imp 13266 89
all 13267
imp 13268 89
imp 13269 89
all 13270
imp 13271 89
imp 13272 89
all 13273
imp 13274 89
imp 13275 89
all 13276
imp 13277 89
imp 13216 13278
imp 13279 89
imp 13212 13280
imp 13281 89
+ 1153 584
= 13283 1621
* 1230 762
s 13285
+ 13286 1
= 13287 9202
imp 13288 89
all 13289
imp 13290 89
+ 9207 13285
= 17 13292
imp 13293 89
all 13294
imp 13295 89
imp 13296 89
imp 13291 13297
imp 13298 89
imp 13299 89
imp 9199 13300
imp 13301 89
imp 13302 89
imp 254 13303
imp 13304 89
imp 13305 89
all 13306
imp 13307 89
imp 13308 89
all 13309
imp 13310 89
* 59 591
= 13312 12981
imp 11962 13313
imp 3523 13314
imp 13311 13315
imp 13284 13316
imp 13282 13317
all 13318
+ 3496 1
= 13320 1586
imp 13321 89
all 13322
imp 13323 89
= 762 0
imp 13324 13325
= 4608 1267
imp 13327 89
all 13328
imp 13329 89
+ 3488 112
= 13331 4288
s 6238
= 169 13333
imp 13334 89
all 13335
imp 13336 89
imp 13337 924
all 13338
all 13339
s 6246
* 13341 5
s 13342
= 1012 13343
imp 13344 89
all 13345
imp 13346 89
* 1 13343
+ 13348 274
= 17 13349
imp 13350 89
all 13351
imp 13352 89
imp 13353 89
imp 13347 13354
imp 13355 89
imp 13356 89
imp 13340 13357
imp 13358 89
imp 13359 89
imp 254 13360
imp 13361 89
imp 13362 89
all 13363
imp 13364 89
imp 13365 89
all 13366
imp 13367 89
= 634 13227
imp 13369 89
all 13370
imp 13371 89
+ 13232 127
= 17 13373
imp 13374 89
all 13375
imp 13376 89
imp 13377 89
imp 13372 13378
imp 13379 89
imp 13380 89
imp 13224 13381
imp 13382 89
imp 13383 89
imp 254 13384
imp 13385 89
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
all 13390
imp 13391 89
* 59 1266
= 13393 17
imp 13394 89
imp 1109 13395
imp 13396 89
imp 13397 89
imp 13392 13398
imp 13399 89
imp 13400 89
imp 13368 13401
imp 13402 89
imp 13403 89
imp 13332 13404
imp 13405 89
imp 13406 89
all 13407
imp 13408 89
imp 13409 89
all 13410
imp 13411 89
imp 13412 89
all 13413
imp 13414 89
imp 13415 89
all 13416
imp 13417 89
imp 13330 13418
imp 13419 89
imp 13326 13420
imp 13421 89
+ 1621 591
= 13423 1586
= 1012 7804
imp 13425 89
all 13426
imp 13427 89
+ 7809 274
= 17 13429
imp 13430 89
all 13431
imp 13432 89
imp 13433 89
imp 13428 13434
imp 13435 89
imp 13436 89
imp 7801 13437
imp 13438 89
imp 13439 89
imp 254 13440
imp 13441 89
imp 13442 89
all 13443
imp 13444 89
imp 13445 89
all 13446
imp 13447 89
imp 12481 1296
imp 9227 13449
imp 13448 13450
imp 13424 13451
imp 13422 13452
all 13453
all 13454
+ 9200 1
= 13456 1267
imp 13457 89
all 13458
imp 13459 89
= 795 0
imp 13460 13461
= 6227 1230
imp 13463 89
all 13464
imp 13465 89
+ 4288 112
= 13467 4483
s 10608
= 169 13469
imp 13470 89
all 13471
imp 13472 89
imp 13473 924
all 13474
all 13475
s 10616
* 13477 5
s 13478
= 1012 13479
imp 13480 89
all 13481
imp 13482 89
* 1 13479
+ 13484 274
= 17 13485
imp 13486 89
all 13487
imp 13488 89
imp 13489 89
imp 13483 13490
imp 13491 89
imp 13492 89
imp 13476 13493
imp 13494 89
imp 13495 89
imp 254 13496
imp 13497 89
imp 13498 89
all 13499
imp 13500 89
imp 13501 89
all 13502
imp 13503 89
= 634 13343
imp 13505 89
all 13506
imp 13507 89
+ 13348 127
= 17 13509
imp 13510 89
all 13511
imp 13512 89
imp 13513 89
imp 13508 13514
imp 13515 89
imp 13516 89
imp 13340 13517
imp 13518 89
imp 13519 89
imp 254 13520
imp 13521 89
imp 13522 89
all 13523
imp 13524 89
imp 13525 89
all 13526
imp 13527 89
* 59 1229
= 13529 17
imp 13530 89
imp 1109 13531
imp 13532 89
imp 13533 89
imp 13528 13534
imp 13535 89
imp 13536 89
imp 13504 13537
imp 13538 89
imp 13539 89
imp 13468 13540
imp 13541 89
imp 13542 89
all 13543
imp 13544 89
imp 13545 89
all 13546
imp 13547 89
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
all 13552
imp 13553 89
imp 13466 13554
imp 13555 89
imp 13462 13556
imp 13557 89
imp 1109 13074
imp 7829 13559
imp 13072 13560
imp 13048 13561
imp 13558 13562
all 13563
all 13564
all 13565
+ 7802 1
= 13567 1230
imp 13568 89
all 13569
imp 13570 89
imp 13571 1212
= 10597 3488
imp 13573 89
all 13574
imp 13575 89
+ 4483 112
= 13577 4627
v n22
s 13579
= 169 13580
imp 13581 89
all 13582
imp 13583 89
imp 13584 924
all 13585
all 13586
s 13333
* 13588 5
s 13589
= 1012 13590
imp 13591 89
all 13592
imp 13593 89
* 1 13590
+ 13595 274
= 17 13596
imp 13597 89
all 13598
imp 13599 89
imp 13600 89
imp 13594 13601
imp 13602 89
imp 13603 89
imp 13587 13604
imp 13605 89
imp 13606 89
imp 254 13607
imp 13608 89
imp 13609 89
all 13610
imp 13611 89
imp 13612 89
all 13613
imp 13614 89
= 634 13479
imp 13616 89
all 13617
imp 13618 89
+ 13484 127
= 17 13620
imp 13621 89
all 13622
imp 13623 89
imp 13624 89
imp 13619 13625
imp 13626 89
imp 13627 89
imp 13476 13628
imp 13629 89
imp 13630 89
imp 254 13631
imp 13632 89
imp 13633 89
all 13634
imp 13635 89
imp 13636 89
all 13637
imp 13638 89
imp 13639 1300
imp 13640 89
imp 13641 89
imp 13615 13642
imp 13643 89
imp 13644 89
imp 13578 13645
imp 13646 89
imp 13647 89
all 13648
imp 13649 89
imp 13650 89
all 13651
imp 13652 89
imp 13653 89
all 13654
imp 13655 89
imp 13656 89
all 13657
imp 13658 89
imp 13576 13659
imp 13660 89
imp 13572 13661
imp 13662 89
imp 7931 1553
imp 13138 13664
imp 13114 13665
imp 13663 13666
all 13667
all 13668
all 13669
all 13670
+ 7904 1
= 13672 584
imp 13673 89
all 13674
imp 13675 89
imp 13676 1212
= 1214 4288
imp 13678 89
all 13679
imp 13680 89
= 1219 6246
v n23
s 13683
= 169 13684
imp 13685 89
all 13686
imp 13687 89
imp 13688 924
all 13689
all 13690
s 13469
* 13692 5
s 13693
= 1012 13694
imp 13695 89
all 13696
imp 13697 89
* 1 13694
+ 13699 274
= 17 13700
imp 13701 89
all 13702
imp 13703 89
imp 13704 89
imp 13698 13705
imp 13706 89
imp 13707 89
imp 13691 13708
imp 13709 89
imp 13710 89
imp 254 13711
imp 13712 89
imp 13713 89
all 13714
imp 13715 89
imp 13716 89
all 13717
imp 13718 89
imp 13719 1303
imp 13720 89
imp 13721 89
imp 13682 13722
imp 13723 89
imp 13724 89
all 13725
imp 13726 89
imp 13727 89
all 13728
imp 13729 89
imp 13730 89
all 13731
imp 13732 89
imp 13733 89
all 13734
imp 13735 89
imp 13681 13736
imp 13737 89
imp 13677 13738
imp 13739 89
= 1143 3488
imp 13252 1554
imp 13741 13742
imp 13740 13743
all 13744
all 13745
all 13746
all 13747
all 13748
spec 1563 1013 4695
spec 13749 1048 13750
spec 13671 274 13751
spec 13566 127 13752
spec 13455 12555 13753
spec 13319 12558 13754
spec 13205 5 13755
mp 13102 13756 4695
= 13169 1
+ 591 127
s 13759
s 5306
= 13761 193
refl 13760
law 13763
subst 13762 13759 762 4695 13764
+ 127 591
+ 51 13766
= 1 13761
= 13761 1
+ 13766 51
+ 274 762
+ 13771 51
= 13772 1
+ 127 10808
spec 9488 591 9494
+ 127 3062
+ 274 3220
= 13777 2248
refl 13776
law 13779
subst 13778 3062 10808 12789 13780
+ 13771 1
+ 274 5072
= 13782 13783
+ 7524 1
= 13785 9489
all 13786
spec 23 127 4695
spec 13787 591 13788
spec 13784 51 13789
subst 13773 13776 13774 13781 13790
subst 13773 13774 13767 13775 13791
s 13766
= 1 13772
+ 13766 0
s 13795
+ 13771 0
s 13797
= 13798 193
add0 13766
law 13800
refl 13796
law 13802
subst 13799 13795 13766 13801 13803
addS 13766 0
law 13805
subst 13773 13796 13793 13804 13806
refl 13770
law 13808
subst 13794 13770 13793 13807 13809
spec 12787 127 12788
subst 13762 13759 13766 13811 13764
subst 13769 13793 13770 13810 13812
subst 13769 13770 13767 13792 13813
subst 13768 13760 13767 13814 13764
+ 10808 127
+ 12760 274
= 13817 1
+ 51 13759
+ 51 5306
= 13820 231
refl 13819
law 13822
subst 13821 13759 13766 13811 13823
+ 12760 1
+ 51 5072
= 13825 13826
spec 4765 591 4766
spec 13827 127 13828
subst 13818 13819 13767 13824 13829
= 13169 5430
refl 13035
law 13832
subst 13831 1048 10808 12807 13833
subst 13758 13816 13767 13830 13834
subst 13758 13767 13760 13815 13835
subst 13758 13760 1013 13765 13836
mp 13036 13757 13837
= 3330 1588
imp 13839 89
all 13840
imp 13841 89
+ 1593 584
= 17 13843
imp 13844 89
all 13845
imp 13846 89
imp 13847 89
imp 13842 13848
imp 13849 89
imp 13850 89
imp 1585 13851
imp 13852 89
imp 13853 89
imp 254 13854
imp 13855 89
imp 13856 89
all 13857
imp 13858 89
imp 13859 89
all 13860
imp 13861 89
= 737 1269
imp 13863 89
all 13864
imp 13865 89
+ 1274 112
= 17 13867
imp 13868 89
all 13869
imp 13870 89
imp 13871 89
imp 13866 13872
imp 13873 89
imp 13874 89
imp 1265 13875
imp 13876 89
imp 13877 89
imp 254 13878
imp 13879 89
imp 13880 89
all 13881
imp 13882 89
imp 13883 89
all 13884
imp 13885 89
* 1267 112
s 13887
+ 13888 1
= 13889 3498
imp 13890 89
all 13891
imp 13892 89
+ 3503 13887
= 17 13894
imp 13895 89
all 13896
imp 13897 89
imp 13898 89
imp 13893 13899
imp 13900 89
imp 13901 89
imp 3495 13902
imp 13903 89
imp 13904 89
imp 254 13905
imp 13906 89
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
all 13911
imp 13912 89
imp 13886 13913
spec 984 762 4695
spec 13914 112 13915
mp 13862 13916 4695
mp 13034 13838 13917
= 737 1588
imp 13919 89
all 13920
imp 13921 89
+ 1593 112
= 17 13923
imp 13924 89
all 13925
imp 13926 89
imp 13927 89
imp 13922 13928
imp 13929 89
imp 13930 89
imp 1585 13931
imp 13932 89
imp 13933 89
imp 254 13934
imp 13935 89
imp 13936 89
all 13937
imp 13938 89
imp 13939 89
all 13940
imp 13941 89
* 1586 112
s 13943
+ 13944 1
= 13945 1770
imp 13946 89
all 13947
imp 13948 89
+ 1775 13943
= 17 13950
imp 13951 89
all 13952
imp 13953 89
imp 13954 89
imp 13949 13955
imp 13956 89
imp 13957 89
imp 1767 13958
imp 13959 89
imp 13960 89
imp 254 13961
imp 13962 89
imp 13963 89
all 13964
imp 13965 89
imp 13966 89
all 13967
imp 13968 89
imp 13942 13969
spec 984 591 4695
spec 13970 17 13971
mp 1906 13972 4695
mp 13007 13918 13973
mp 1075 13974 4695
subst 12980 12560 12555 13975 12976
subst 12557 12560 12552 12979 13976
* 1153 1
= 12553 13978
= 13759 762
imp 5543 13108
imp 5102 13144
imp 13982 89
imp 13983 89
imp 4315 13984
imp 13985 89
imp 13986 89
imp 5549 13987
imp 13988 89
imp 13989 89
all 13990
imp 13991 89
imp 13992 89
all 13993
imp 13994 89
imp 13995 89
all 13996
imp 13997 89
imp 13998 89
all 13999
imp 14000 89
imp 5548 14001
imp 14002 89
imp 13981 14003
imp 14004 89
imp 6103 13211
imp 5220 13258
imp 14007 89
imp 14008 89
imp 4510 14009
imp 14010 89
imp 14011 89
imp 6109 14012
imp 14013 89
imp 14014 89
all 14015
imp 14016 89
imp 14017 89
all 14018
imp 14019 89
imp 14020 89
all 14021
imp 14022 89
imp 14023 89
all 14024
imp 14025 89
imp 6108 14026
imp 14027 89
imp 14006 14028
imp 14029 89
= 5306 795
= 1207 1269
imp 14032 89
all 14033
imp 14034 89
+ 1274 591
= 17 14036
imp 14037 89
all 14038
imp 14039 89
imp 14040 89
imp 14035 14041
imp 14042 89
imp 14043 89
imp 1265 14044
imp 14045 89
imp 14046 89
imp 254 14047
imp 14048 89
imp 14049 89
all 14050
imp 14051 89
imp 14052 89
all 14053
imp 14054 89
* 328 591
= 14056 127
imp 12427 14057
imp 13862 14058
imp 14055 14059
imp 14031 14060
imp 14030 14061
imp 6154 13325
imp 6186 13398
imp 14064 89
imp 14065 89
imp 4654 14066
imp 14067 89
imp 14068 89
imp 6162 14069
imp 14070 89
imp 14071 89
all 14072
imp 14073 89
imp 14074 89
all 14075
imp 14076 89
imp 14077 89
all 14078
imp 14079 89
imp 14080 89
all 14081
imp 14082 89
imp 6160 14083
imp 14084 89
imp 14063 14085
imp 14086 89
= 5301 1004
= 4053 1232
imp 14089 89
all 14090
imp 14091 89
+ 1237 762
= 17 14093
imp 14094 89
all 14095
imp 14096 89
imp 14097 89
imp 14092 14098
imp 14099 89
imp 14100 89
imp 1228 14101
imp 14102 89
imp 14103 89
imp 254 14104
imp 14105 89
imp 14106 89
all 14107
imp 14108 89
imp 14109 89
all 14110
imp 14111 89
= 1295 274
imp 11962 14113
imp 1294 14114
imp 14112 14115
imp 14088 14116
imp 14087 14117
all 14118
imp 10524 13461
imp 10556 13534
imp 14121 89
imp 14122 89
imp 6273 14123
imp 14124 89
imp 14125 89
imp 10532 14126
imp 14127 89
imp 14128 89
all 14129
imp 14130 89
imp 14131 89
all 14132
imp 14133 89
imp 14134 89
all 14135
imp 14136 89
imp 14137 89
all 14138
imp 14139 89
imp 10530 14140
imp 14141 89
imp 14120 14142
imp 14143 89
+ 1004 591
= 14145 1145
imp 12481 13074
imp 2786 14147
imp 4100 14148
imp 14146 14149
imp 14144 14150
all 14151
all 14152
= 10597 1266
imp 14154 89
all 14155
imp 14156 89
= 1004 0
imp 14157 14158
+ 1266 1
= 14160 1229
imp 14161 89
all 14162
imp 14163 89
+ 1221 112
= 14165 4066
= 634 6248
imp 14167 89
all 14168
imp 14169 89
+ 6253 127
= 17 14171
imp 14172 89
all 14173
imp 14174 89
imp 14175 89
imp 14170 14176
imp 14177 89
imp 14178 89
imp 6245 14179
imp 14180 89
imp 14181 89
imp 254 14182
imp 14183 89
imp 14184 89
all 14185
imp 14186 89
imp 14187 89
all 14188
imp 14189 89
* 59 1258
= 14191 17
imp 14192 89
imp 1109 14193
imp 14194 89
imp 14195 89
imp 14190 14196
imp 14197 89
imp 14198 89
imp 10643 14199
imp 14200 89
imp 14201 89
imp 14166 14202
imp 14203 89
imp 14204 89
all 14205
imp 14206 89
imp 14207 89
all 14208
imp 14209 89
imp 14210 89
all 14211
imp 14212 89
imp 14213 89
all 14214
imp 14215 89
imp 14164 14216
imp 14217 89
imp 14159 14218
imp 14219 89
imp 1109 13140
imp 5102 14221
imp 4315 14222
imp 5549 14223
imp 14220 14224
all 14225
all 14226
all 14227
+ 3488 1
= 14229 1229
imp 14230 89
all 14231
imp 14232 89
imp 14233 1212
+ 1229 1
= 14235 1258
imp 14236 89
all 14237
imp 14238 89
+ 4066 112
= 14240 4280
= 169 13579
imp 14242 89
all 14243
imp 14244 89
imp 14245 924
all 14246
all 14247
* 13333 5
s 14249
= 1012 14250
imp 14251 89
all 14252
imp 14253 89
* 1 14250
+ 14255 274
= 17 14256
imp 14257 89
all 14258
imp 14259 89
imp 14260 89
imp 14254 14261
imp 14262 89
imp 14263 89
imp 14248 14264
imp 14265 89
imp 14266 89
imp 254 14267
imp 14268 89
imp 14269 89
all 14270
imp 14271 89
imp 14272 89
all 14273
imp 14274 89
= 634 10618
imp 14276 89
all 14277
imp 14278 89
+ 10623 127
= 17 14280
imp 14281 89
all 14282
imp 14283 89
imp 14284 89
imp 14279 14285
imp 14286 89
imp 14287 89
imp 10615 14288
imp 14289 89
imp 14290 89
imp 254 14291
imp 14292 89
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
all 14297
imp 14298 89
imp 14299 1300
imp 14300 89
imp 14301 89
imp 14275 14302
imp 14303 89
imp 14304 89
imp 14241 14305
imp 14306 89
imp 14307 89
all 14308
imp 14309 89
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
all 14314
imp 14315 89
imp 14316 89
all 14317
imp 14318 89
imp 14239 14319
imp 14320 89
imp 14234 14321
imp 14322 89
imp 5220 1553
imp 4510 14324
imp 6109 14325
imp 14323 14326
all 14327
all 14328
all 14329
all 14330
+ 4288 1
= 14332 584
imp 14333 89
all 14334
imp 14335 89
imp 14336 1212
= 1214 1221
imp 14338 89
all 14339
imp 14340 89
= 1219 4475
= 169 13683
imp 14343 89
all 14344
imp 14345 89
imp 14346 924
all 14347
all 14348
* 13469 5
s 14350
= 1012 14351
imp 14352 89
all 14353
imp 14354 89
* 1 14351
+ 14356 274
= 17 14357
imp 14358 89
all 14359
imp 14360 89
imp 14361 89
imp 14355 14362
imp 14363 89
imp 14364 89
imp 14349 14365
imp 14366 89
imp 14367 89
imp 254 14368
imp 14369 89
imp 14370 89
all 14371
imp 14372 89
imp 14373 89
all 14374
imp 14375 89
imp 14376 1303
imp 14377 89
imp 14378 89
imp 14342 14379
imp 14380 89
imp 14381 89
all 14382
imp 14383 89
imp 14384 89
all 14385
imp 14386 89
imp 14387 89
all 14388
imp 14389 89
imp 14390 89
all 14391
imp 14392 89
imp 14341 14393
imp 14394 89
imp 14337 14395
imp 14396 89
= 1143 1258
imp 4654 1554
imp 14398 14399
imp 14397 14400
all 14401
all 14402
all 14403
all 14404
all 14405
spec 1563 762 4695
spec 14406 591 14407
spec 14331 584 14408
spec 14228 127 14409
spec 14153 112 14410
spec 14119 17 14411
spec 14062 5 14412
mp 14005 14413 4695
mp 13980 14414 4695
mp 13862 14415 4695
mp 1906 14416 4695
mp 1075 14417 4695
refl 12551
law 14419
subst 13979 10758 112 14418 14420
subst 12554 12555 12552 13977 14421
* 17 12574
* 5 14423
+ 10726 14424
= 1 12553
* 12760 10726
+ 51 795
* 112 591
* 17 14429
* 14428 14430
= 14431 1
* 51 10726
* 762 10726
+ 14433 14434
* 51 14430
* 795 14430
+ 14436 14437
= 14438 1
+ 10726 14434
+ 14430 14437
+ 14430 1
= 14441 14442
= 14437 1
* 762 7204
* 5 14445
* 795 14429
* 17 14447
= 14448 70
= 14447 1
* 17 12842
* 795 591
* 112 14452
= 14453 328
* 795 1
* 1 795
= 14455 14456
spec 66 762 4695
spec 14457 584 14458
refl 14451
law 14460
subst 14454 12842 12574 14459 14461
* 12671 584
* 112 795
* 14464 1
* 112 14455
= 14465 14466
spec 10776 762 10777
spec 14467 584 14468
* 7374 584
* 795 112
* 14471 591
= 14472 10760
spec 14457 17 14458
refl 14470
law 14475
subst 14473 7374 12671 14474 14476
= 1 14472
* 14471 1
* 795 328
= 14479 14480
* 1004 5
* 14482 1
* 1004 59
= 14483 14484
all 14485
spec 86 762 4695
spec 14486 17 14487
spec 14481 584 14488
subst 14478 14470 14445 14489 14476
subst 14450 14470 14463 14477 14490
subst 14450 14463 14451 14469 14491
subst 14450 14451 14423 14462 14492
refl 14446
law 14494
subst 14449 14445 14423 14493 14495
* 2371 7204
* 17 795
* 14498 1
* 17 14455
= 14499 14500
spec 10754 762 10755
spec 14501 7204 14502
* 10889 7204
* 7390 14429
* 1 14429
= 14505 14506
spec 14457 5 14458
refl 14504
law 14509
subst 14507 10889 2371 14508 14510
= 1 14505
* 7390 1
* 795 70
= 14513 14514
spec 14486 5 14487
spec 14515 7204 14516
subst 14512 14504 14434 14517 14510
subst 14444 14504 14497 14511 14518
subst 14444 14497 14446 14503 14519
subst 14444 14446 14424 14496 14520
refl 14440
law 14522
subst 14443 14434 14424 14521 14523
+ 1 14437
= 14438 14525
spec 56 10726 4695
refl 14435
law 14528
subst 14526 14433 10726 14527 14529
subst 14439 14440 14425 14524 14530
* 14428 1
+ 55 14455
= 14532 14533
spec 8456 762 8457
spec 14534 10726 14535
subst 14432 14435 14425 14531 14536
* 12760 10758
* 14428 10759
= 14539 14532
= 10759 1
subst 14541 10747 10726 10757 10767
refl 14538
law 14543
subst 14540 10758 10726 14542 14544
* 1 10759
= 12553 14546
= 1153 1
+ 1 795
= 5190 14549
spec 15 762 4695
spec 14550 51 14551
= 1 3109
= 3109 1
+ 795 0
s 14555
= 14556 193
add0 762
law 14558
refl 12794
law 14560
subst 14557 12793 762 14559 14561
addS 762 0
law 14563
subst 14554 12794 1013 14562 14564
refl 3220
law 14566
subst 14553 3220 1013 14565 14567
subst 14548 3220 12760 14552 14568
subst 14547 1013 12760 14569 14420
subst 12554 14538 14427 14545 14570
subst 12554 14427 14425 14537 14571
subst 14426 12551 14425 14572 14420
* 12575 8445
* 591 795
+ 591 14575
* 14576 10742
= 14577 1
* 12574 8445
+ 10850 14579
* 14575 10742
+ 10853 14581
= 14582 1
+ 10726 14579
+ 14430 14581
= 14585 14442
= 14581 1
* 5 12671
* 584 14588
* 17 14464
* 591 14590
= 14591 1
* 584 12671
* 5 14593
* 591 14464
* 17 14595
= 14596 70
= 14595 1
* 7204 762
* 14429 1
* 112 10863
= 14600 14601
spec 10776 584 10777
spec 14602 762 14603
* 7063 762
* 7074 795
= 14606 14456
refl 14605
law 14608
subst 14607 7063 7204 10866 14609
= 1 14606
* 7074 1
* 591 328
= 14612 14613
spec 10893 17 10894
spec 14614 762 14615
subst 14611 14605 14593 14616 14609
subst 14598 14605 14599 14610 14617
subst 14598 14599 14423 14604 14618
refl 14594
law 14620
subst 14597 14593 14423 14619 14621
* 2327 12671
spec 10873 12671 10874
* 10876 12671
* 10878 14464
* 1 14464
= 14626 14627
refl 14625
law 14629
subst 14628 10876 2327 10881 14630
= 1 14626
spec 10888 12671 10895
subst 14632 14625 14589 14633 14630
subst 14592 14625 14623 14631 14634
subst 14592 14623 14594 14624 14635
subst 14592 14594 14424 14622 14636
* 762 8445
* 584 14638
* 795 10742
* 591 14640
= 14641 10863
= 14640 1
* 5 7374
* 17 14471
= 14645 70
refl 14644
law 14647
subst 14646 7374 12671 14474 14648
* 2371 17
spec 14501 17 14502
* 10889 17
* 7390 112
= 14653 2401
refl 14652
law 14655
subst 14654 10889 2371 14508 14656
= 1 14653
spec 14515 17 14516
subst 14658 14652 14638 14659 14656
subst 14643 14652 14650 14657 14660
subst 14643 14650 14644 14651 14661
subst 14643 14644 14588 14649 14662
refl 14639
law 14664
subst 14642 14638 14588 14663 14665
* 14575 1
* 591 14455
= 14667 14668
spec 10893 762 10894
spec 14669 8445 14670
subst 14587 14639 14589 14666 14671
subst 14587 14589 14424 14637 14672
refl 14584
law 14674
subst 14586 14579 14424 14673 14675
+ 1 14581
= 14582 14677
refl 14580
law 14679
subst 14678 10850 10726 10900 14680
subst 14583 14584 14425 14676 14681
* 14576 1
+ 10863 14667
= 14683 14684
+ 762 5
* 14686 1
+ 12663 59
= 14687 14688
all 14689
spec 80 584 4695
spec 14690 12574 14691
spec 14685 8445 14692
subst 14578 14580 14425 14682 14693
* 12575 69
* 14576 421
= 14696 14683
refl 14695
law 14698
subst 14697 69 8445 10764 14699
= 12549 10923
= 12530 1
* 12760 584
* 14428 591
= 14704 1
* 51 584
+ 14706 12842
* 51 591
+ 14708 14452
= 14709 1
+ 584 12842
+ 591 14452
= 14712 2756
refl 14711
law 14714
subst 14713 12842 12574 14459 14715
+ 1 14452
= 14709 14717
spec 56 584 4695
refl 14707
law 14720
subst 14718 14706 584 14719 14721
subst 14710 14711 12575 14716 14722
spec 14534 584 14535
subst 14705 14707 12575 14723 14724
= 12530 10760
refl 12524
law 14727
subst 14726 1013 12760 14569 14728
subst 14702 14703 12575 14725 14729
* 12524 69
refl 14731
law 14732
subst 14701 12524 12575 14730 14733
subst 12550 14695 14574 14700 14734
subst 12550 14574 14425 14694 14735
subst 12550 14425 12551 14573 14736
subst 12550 12551 12552 14422 14737
subst 12548 69 193 4695 14738
mp 12529 12545 14739
mp 12526 4695 14740
intro 14741
gen 14742
mp 12442 12523 14743
intro 14744
dne 14745
mp 12439 4695 14746
intro 14747
gen 14748
mp 6034 6035 14749
intro 14750
dne 14751
mp 12436 4695 14752
intro 14753
gen 14754
mp 12429 12430 14755
intro 14756
dne 14757
mp 12433 4695 14758
intro 14759
gen 14760
mp 12429 12430 14761
intro 14762
dne 14763
mp 12416 4695 14764
intro 14765
gen 14766
mp 1879 12415 14767
intro 14768
dne 14769
mp 3039 4695 14770
intro 14771
= 643 12028
= 1 17
imp 2564 191
imp 1570 14775
imp 7090 191
= 25 584
imp 14778 89
all 14779
imp 14780 89
= 1143 795
imp 3364 1845
imp 14783 89
imp 14784 89
imp 14782 14785
imp 14786 89
imp 14787 89
all 14788
imp 14789 89
imp 14790 89
all 14791
imp 14792 89
imp 14793 89
all 14794
imp 14795 89
imp 14796 89
all 14797
imp 14798 89
imp 14781 14799
imp 14800 89
imp 14777 14801
imp 14802 89
imp 14803 191
imp 7090 14804
all 14805
spec 1870 112 4695
spec 14806 17 14807
spec 14776 5 14808
mp 1875 14809 4695
mp 1954 14810 4695
refl 5
law 14812
subst 14774 5 0 14811 14813
* 633 0
= 14815 12102
imp 12101 191
imp 1758 14817
= 12128 17
imp 14819 89
all 14820
imp 14821 89
imp 14822 191
= 25 861
imp 14824 89
all 14825
imp 14826 89
= 1143 1153
imp 12162 1845
imp 14829 89
imp 14830 89
imp 14828 14831
imp 14832 89
imp 14833 89
all 14834
imp 14835 89
imp 14836 89
all 14837
imp 14838 89
imp 14839 89
all 14840
imp 14841 89
imp 14842 89
all 14843
imp 14844 89
imp 14827 14845
imp 14846 89
imp 14823 14847
imp 14848 89
imp 14849 191
imp 14822 14850
all 14851
spec 1870 373 4695
spec 14852 168 14853
spec 14818 1 14854
= 1754 6
imp 14856 89
all 14857
imp 14858 89
imp 6648 14859
spec 175 373 4695
spec 14860 17 14861
mp 1875 14862 4695
mp 2087 14855 14863
mp 3036 14864 4695
subst 8215 1 0 14865 8252
= 14815 1
* 0 168
* 0 373
= 1 14869
= 14869 1
* 0 10012
spec 49 10012 4695
= 14869 48
refl 14868
law 14875
subst 14874 168 10012 10038 14876
subst 14871 14872 0 14873 14877
subst 14870 14868 0 14878 14876
* 4706 0
mul0 4706
law 14881
= 14815 10065
* 373 0
refl 14884
law 14885
subst 14883 373 4706 9126 14886
subst 14867 14880 0 14882 14887
subst 14867 0 14868 14879 14888
subst 14816 0 1 14866 14889
subst 14773 0 5 14814 14890
mp 3039 4695 14891
intro 14892
mp 12410 14772 14893
intro 14894
dne 14895
intro 14896
intro 14897
gen 14898
gen 14899
gen 14900
gen 14901
mp 3045 12409 14902
intro 14903
imp 565 316
= 113 51
imp 14906 89
all 14907
imp 14908 89
imp 14909 191
imp 14910 89
imp 14905 14911
imp 14912 89
imp 14913 89
all 14914
= 25 127
imp 14916 89
all 14917
imp 14918 89
imp 14919 351
= 128 17
imp 14921 89
all 14922
imp 14923 89
imp 14924 191
imp 14925 89
imp 14920 14926
imp 14927 89
imp 14928 89
all 14929
imp 14930 89
spec 998 5 4695
spec 14931 51 14932
= 5 51
= 737 0
imp 14935 89
all 14936
imp 14937 89
imp 14938 191
= 1343 584
imp 1180 2585
imp 14941 89
imp 14942 89
imp 14940 14943
imp 14944 89
imp 14945 89
all 14946
imp 14947 89
imp 14948 89
all 14949
imp 14950 89
imp 14951 89
all 14952
imp 14953 89
imp 14954 89
all 14955
imp 14956 89
imp 5349 14957
imp 14958 89
imp 14939 14959
imp 14960 89
imp 14961 2890
imp 14962 89
imp 14963 89
imp 1392 14964
imp 14965 89
imp 14966 89
all 14967
imp 14968 89
imp 14969 89
all 14970
imp 14971 89
spec 2619 1 4695
spec 2618 5 14973
= 231 9116
imp 14975 89
all 14976
imp 14977 89
= 231 10024
imp 14978 14979
+ 9116 1
= 14981 51
imp 14982 89
all 14983
imp 14984 89
imp 14985 191
imp 14986 89
imp 14980 14987
imp 14988 89
imp 8194 2890
imp 14990 89
imp 14991 89
imp 1392 14992
imp 14993 89
imp 14994 89
all 14995
imp 14996 89
imp 14997 89
all 14998
imp 14999 89
imp 8235 2528
imp 15001 89
imp 15002 89
imp 1392 15003
imp 15004 89
imp 15005 89
all 15006
imp 15007 89
imp 15008 89
all 15009
imp 15010 89
imp 2959 89
all 15012
imp 15013 89
imp 15014 14975
+ 2958 1
= 15016 51
imp 15017 89
all 15018
imp 15019 89
imp 15020 191
imp 15021 89
imp 15015 15022
imp 15023 89
imp 14961 2528
imp 15025 89
imp 15026 89
imp 1392 15027
imp 15028 89
imp 15029 89
all 15030
imp 15031 89
imp 15032 89
all 15033
imp 15034 89
imp 15024 15035
imp 15011 15036
= 231 12793
imp 15038 89
all 15039
imp 15040 89
imp 15041 8217
+ 12793 1
= 15043 51
imp 15044 89
all 15045
imp 15046 89
imp 15047 191
imp 15048 89
imp 15042 15049
imp 15050 89
imp 15051 2995
imp 15052 89
imp 15053 89
all 15054
imp 15055 89
imp 15056 2890
imp 15057 89
imp 15058 89
imp 1392 15059
imp 15060 89
imp 15061 89
all 15062
imp 15063 89
imp 15064 89
all 15065
imp 15066 89
imp 2969 14972
imp 15067 15068
all 15069
spec 5983 0 5984
spec 15070 5 15071
spec 15037 1 15072
mp 15000 15073 4695
imp 235 9582
= 8 51
imp 15076 89
all 15077
imp 15078 89
imp 15079 1571
imp 15080 89
imp 15075 15081
imp 15082 89
= 1 9116
refl 10024
law 15085
subst 15084 10024 17 10028 15086
subst 15083 17 10024 15087 4695
mp 14989 15074 15088
mp 14972 14974 15089
mp 14934 4695 15090
intro 15091
gen 15092
mp 14915 14933 15093
intro 15094
dne 15095
intro 15096
gen 15097
gen 15098
mp 3014 14904 15099
intro 15100
= 634 584
imp 15102 89
all 15103
imp 15104 89
imp 15105 191
= 1214 127
imp 15107 89
all 15108
imp 15109 89
= 1219 591
imp 1906 2505
imp 15112 89
imp 15113 89
imp 15111 15114
imp 15115 89
imp 15116 89
all 15117
imp 15118 89
imp 15119 89
all 15120
imp 15121 89
imp 15122 89
all 15123
imp 15124 89
imp 15125 89
all 15126
imp 15127 89
imp 15110 15128
imp 15129 89
imp 15106 15130
imp 15131 89
imp 15132 2528
imp 15133 89
imp 15134 89
imp 1204 15135
imp 15136 89
imp 15137 89
all 15138
imp 15139 89
imp 15140 89
all 15141
imp 15142 89
imp 2888 89
all 15144
imp 9444 2192
imp 15146 89
imp 15147 89
all 15148
imp 15149 89
imp 15150 89
all 15151
imp 15152 89
spec 2201 127 4695
spec 15153 112 15154
= 1012 591
imp 15156 89
all 15157
imp 15158 89
imp 15159 191
= 2756 274
imp 15161 89
all 15162
imp 15163 89
= 2761 762
imp 1613 5490
imp 15166 89
imp 15167 89
imp 15165 15168
imp 15169 89
imp 15170 89
all 15171
imp 15172 89
imp 15173 89
all 15174
imp 15175 89
imp 15176 89
all 15177
imp 15178 89
imp 15179 89
all 15180
imp 15181 89
imp 15164 15182
imp 15183 89
imp 15160 15184
imp 15185 89
imp 15186 6084
imp 15187 89
imp 15188 89
imp 1930 15189
imp 15190 89
imp 15191 89
all 15192
imp 15193 89
imp 15194 89
all 15195
imp 15196 89
imp 6374 89
imp 15132 15198
imp 15199 89
imp 15200 89
imp 1040 15201
imp 15202 89
imp 15203 89
all 15204
imp 15205 89
spec 15195 5 4695
spec 15204 1 4695
mp 1075 4695 4695
= 10012 1796
imp 2231 15210
imp 2238 2655
imp 15212 89
imp 15211 15213
imp 15214 89
imp 2754 2655
imp 1368 10975
imp 15217 89
imp 15218 89
imp 2762 15219
imp 15220 89
imp 15221 89
all 15222
imp 15223 89
imp 15224 89
all 15225
imp 15226 89
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
all 15231
imp 15232 89
imp 2760 15233
imp 15234 89
imp 15216 15235
imp 15236 89
imp 15237 89
imp 2750 15238
imp 15239 89
imp 15240 89
all 15241
imp 15242 89
imp 2848 2882
imp 15243 15244
imp 5070 2655
imp 5102 2663
imp 15247 89
imp 15248 89
imp 1368 15249
imp 15250 89
imp 15251 89
imp 5078 15252
imp 15253 89
imp 15254 89
all 15255
imp 15256 89
imp 15257 89
all 15258
imp 15259 89
imp 15260 89
all 15261
imp 15262 89
imp 15263 89
all 15264
imp 15265 89
imp 5076 15266
imp 15267 89
imp 15246 15268
imp 15269 89
imp 15270 89
imp 7008 15271
imp 15272 89
imp 15273 89
all 15274
imp 15275 89
imp 2750 2810
imp 15276 15277
all 15278
+ 1004 127
= 231 15280
imp 15281 89
all 15282
imp 15283 89
= 231 1219
imp 15284 15285
+ 15280 1
= 15287 51
imp 15288 89
all 15289
imp 15290 89
imp 15291 191
imp 15292 89
imp 15286 15293
imp 15294 89
imp 15295 2688
imp 15296 89
imp 15297 89
all 15298
imp 15299 89
imp 15285 89
all 15301
imp 15302 89
= 231 8117
imp 15303 15304
+ 1219 1
= 15306 51
imp 15307 89
all 15308
imp 15309 89
imp 15310 191
imp 15311 89
imp 15305 15312
imp 15313 89
imp 15314 2191
imp 15300 15315
all 15316
all 15317
spec 2698 274 4695
spec 15318 127 15319
spec 15279 1 15320
spec 15245 17 15321
mp 2888 15322 4695
mp 15215 15323 4695
mp 2935 4695 15324
imp 7013 6084
imp 15326 89
imp 15327 89
imp 1930 15328
imp 15329 89
imp 15330 89
all 15331
imp 15332 89
imp 15333 89
all 15334
imp 15335 89
imp 7638 6135
imp 15337 89
imp 15338 89
imp 1648 15339
imp 15340 89
imp 15341 89
all 15342
imp 15343 89
imp 15344 89
all 15345
imp 15346 89
imp 2816 6374
imp 1040 15348
imp 15347 15349
imp 7706 6379
imp 15351 89
imp 15352 89
imp 2278 15353
imp 15354 89
imp 15355 89
all 15356
imp 15357 89
imp 15358 89
all 15359
imp 15360 89
imp 7013 6083
imp 1930 15362
imp 15361 15363
all 15364
= 231 9624
imp 15366 89
all 15367
imp 15368 89
imp 15369 7653
+ 9624 1
= 15371 51
imp 15372 89
all 15373
imp 15374 89
imp 15375 191
imp 15376 89
imp 15370 15377
imp 15378 89
= 7 1145
imp 15380 89
all 15381
imp 15382 89
imp 15383 1571
= 10526 5
imp 15385 89
all 15386
imp 15387 89
= 10531 127
imp 10556 1654
imp 15390 89
imp 15391 89
imp 1368 15392
imp 15393 89
imp 15394 89
imp 15389 15395
imp 15396 89
imp 15397 89
all 15398
imp 15399 89
imp 15400 89
all 15401
imp 15402 89
imp 15403 89
all 15404
imp 15405 89
imp 15406 89
all 15407
imp 15408 89
imp 15388 15409
imp 15410 89
imp 15384 15411
imp 15412 89
imp 15413 89
imp 15379 15414
imp 15415 89
imp 15416 89
all 15417
imp 15418 89
imp 15419 2528
imp 15420 89
imp 15421 89
imp 1294 15422
imp 15423 89
imp 15424 89
all 15425
imp 15426 89
imp 15427 89
all 15428
imp 15429 89
imp 7638 2309
imp 1648 15431
imp 15430 15432
all 15433
all 15434
+ 1229 591
= 231 15436
imp 15437 89
all 15438
imp 15439 89
imp 15440 7722
+ 15436 1
= 15442 51
imp 15443 89
all 15444
imp 15445 89
imp 15446 191
imp 15447 89
imp 15441 15448
imp 15449 89
imp 15450 2811
imp 15451 89
imp 15452 89
all 15453
imp 15454 89
imp 15455 2528
imp 15456 89
imp 15457 89
imp 1204 15458
imp 15459 89
imp 15460 89
all 15461
imp 15462 89
imp 15463 89
all 15464
imp 15465 89
imp 7727 89
all 15467
imp 15468 89
imp 15469 15281
+ 7726 1
= 15471 51
imp 15472 89
all 15473
imp 15474 89
imp 15475 191
imp 15476 89
imp 15470 15477
imp 15478 89
imp 15479 2303
imp 15480 89
imp 15481 89
all 15482
imp 15483 89
imp 15484 2309
imp 2226 15485
imp 15466 15486
all 15487
all 15488
all 15489
spec 2834 274 4695
spec 15490 127 15491
spec 15435 112 15492
spec 15365 5 15493
spec 15350 1 15494
mp 15336 15495 4695
mp 1075 15496 4695
mp 2888 15497 4695
mp 2889 15325 15498
intro 15499
mp 2937 15209 15500
intro 15501
mp 2940 15208 15502
intro 15503
mp 15206 15207 15504
intro 15505
mp 15197 4695 15506
intro 15507
gen 15508
mp 15145 15155 15509
intro 15510
dne 15511
mp 15143 4695 15512
intro 15513
gen 15514
mp 6034 6035 15515
intro 15516
dne 15517
intro 15518
intro 15519
gen 15520
gen 15521
gen 15522
gen 15523
mp 2952 15101 15524
intro 15525
= 112 69
= 127 421
* 127 112
= 64 15529
= 3330 1015
imp 15531 89
all 15532
imp 15533 89
+ 1020 584
= 17 15535
imp 15536 89
all 15537
imp 15538 89
imp 15539 89
imp 15534 15540
imp 15541 89
imp 15542 89
imp 1011 15543
imp 15544 89
imp 15545 89
imp 254 15546
imp 15547 89
imp 15548 89
all 15549
imp 15550 89
imp 15551 89
all 15552
imp 15553 89
imp 11962 8211
imp 1180 15555
imp 12481 104
imp 1648 15557
all 15558
spec 1551 274 4695
spec 15559 5 15560
spec 15556 112 15561
mp 1204 15562 4695
mp 15554 15563 4695
subst 14774 5 112 15564 14813
= 10796 15529
imp 2754 3976
= 13312 17
imp 15568 89
imp 1109 15569
imp 15570 89
imp 15571 89
imp 2786 15572
imp 15573 89
imp 15574 89
imp 1368 15575
imp 15576 89
imp 15577 89
imp 2762 15578
imp 15579 89
imp 15580 89
all 15581
imp 15582 89
imp 15583 89
all 15584
imp 15585 89
imp 15586 89
all 15587
imp 15588 89
imp 15589 89
all 15590
imp 15591 89
imp 2760 15592
imp 15593 89
imp 15567 15594
imp 15595 89
imp 15596 89
imp 2750 15597
imp 15598 89
imp 15599 89
all 15600
imp 15601 89
imp 7013 104
imp 15276 15603
imp 5188 2655
imp 5220 2663
imp 15606 89
imp 15607 89
imp 1368 15608
imp 15609 89
imp 15610 89
imp 5196 15611
imp 15612 89
imp 15613 89
all 15614
imp 15615 89
imp 15616 89
all 15617
imp 15618 89
imp 15619 89
all 15620
imp 15621 89
imp 15622 89
all 15623
imp 15624 89
imp 5194 15625
imp 15626 89
imp 15605 15627
imp 15628 89
imp 15629 89
imp 7633 15630
imp 15631 89
imp 15632 89
all 15633
imp 15634 89
imp 7638 104
imp 15635 15636
all 15637
+ 1145 127
= 231 15639
imp 15640 89
all 15641
imp 15642 89
= 231 2761
imp 15643 15644
+ 15639 1
= 15646 51
imp 15647 89
all 15648
imp 15649 89
imp 15650 191
imp 15651 89
imp 15645 15652
imp 15653 89
imp 15654 2688
imp 15655 89
imp 15656 89
all 15657
imp 15658 89
imp 15654 2722
imp 15660 89
imp 15661 89
all 15662
imp 15663 89
imp 15664 104
imp 15659 15665
all 15666
all 15667
spec 2732 584 4695
spec 15668 274 15669
spec 15638 1 15670
spec 15604 17 15671
mp 2816 15672 4695
mp 15602 15673 4695
subst 8215 1 17 15674 8252
refl 421
law 15676
subst 15566 17 1 15675 15677
subst 15530 112 5 15565 15678
subst 10436 59 421 15679 4695
intro 15680
mp 2527 4695 4695
intro 15682
intro 15683
mp 2817 4695 15684
intro 15685
dne 15686
mp 2527 15681 15687
intro 15688
mp 2816 4695 4695
intro 15690
intro 15691
mp 2817 4695 15692
intro 15693
dne 15694
mp 2816 15689 15695
intro 15696
mp 2818 4695 4695
intro 15698
intro 15699
mp 2820 4695 15700
intro 15701
dne 15702
mp 2818 15697 15703
intro 15704
mp 1204 4695 4695
intro 15706
intro 15707
mp 2820 4695 15708
intro 15709
dne 15710
mp 1204 15705 15711
intro 15712
mp 2821 15713 4695
mp 15528 4695 15714
intro 15715
gen 15716
mp 2823 4695 15717
intro 15718
dne 15719
mp 15527 4695 15720
intro 15721
gen 15722
mp 2826 4695 15723
intro 15724
dne 15725
intro 15726
intro 15727
intro 15728
gen 15729
gen 15730
gen 15731
gen 15732
gen 15733
mp 2835 15526 15734
intro 15735
imp 583 3976
= 2253 274
imp 2278 15572
imp 15739 89
imp 15740 89
imp 1040 15741
imp 15742 89
imp 15743 89
imp 15738 15744
imp 15745 89
imp 15746 89
all 15747
imp 15748 89
imp 15749 89
all 15750
imp 15751 89
imp 15752 89
all 15753
imp 15754 89
imp 15755 89
all 15756
imp 15757 89
imp 10255 15758
imp 15759 89
imp 15737 15760
imp 15761 89
imp 583 191
imp 1040 2914
imp 15764 89
imp 15765 89
imp 15738 15766
imp 15767 89
imp 15768 89
all 15769
imp 15770 89
imp 15771 89
all 15772
imp 15773 89
imp 15774 89
all 15775
imp 15776 89
imp 15777 89
all 15778
imp 15779 89
imp 10255 15780
imp 15781 89
imp 15763 15782
imp 15783 89
imp 15784 8419
imp 15762 15785
imp 8504 1571
imp 1180 2861
imp 15788 89
imp 15789 89
imp 8510 15790
imp 15791 89
imp 15792 89
all 15793
imp 15794 89
imp 15795 89
all 15796
imp 15797 89
imp 15798 89
all 15799
imp 15800 89
imp 15801 89
all 15802
imp 15803 89
imp 8509 15804
imp 15805 89
imp 15787 15806
imp 15807 89
imp 8531 104
imp 15808 15809
all 15810
spec 1984 1 4695
spec 1983 112 15812
spec 15811 17 15813
spec 15786 5 15814
mp 2687 15815 4695
imp 2246 2655
imp 2278 2663
imp 15818 89
imp 15819 89
imp 1368 15820
imp 15821 89
imp 15822 89
imp 2254 15823
imp 15824 89
imp 15825 89
all 15826
imp 15827 89
imp 15828 89
all 15829
imp 15830 89
imp 15831 89
all 15832
imp 15833 89
imp 15834 89
all 15835
imp 15836 89
imp 2252 15837
imp 15838 89
imp 15817 15839
imp 15840 89
imp 15841 89
imp 2242 15842
imp 15843 89
imp 15844 89
all 15845
imp 15846 89
imp 2852 3976
imp 1294 15572
imp 15849 89
imp 15850 89
imp 1368 15851
imp 15852 89
imp 15853 89
imp 2858 15854
imp 15855 89
imp 15856 89
all 15857
imp 15858 89
imp 15859 89
all 15860
imp 15861 89
imp 15862 89
all 15863
imp 15864 89
imp 15865 89
all 15866
imp 15867 89
imp 2857 15868
imp 15869 89
imp 15848 15870
imp 15871 89
imp 15872 89
imp 2848 15873
imp 15874 89
imp 15875 89
all 15876
imp 15877 89
imp 2242 15841
imp 15878 15879
all 15245
imp 6924 2688
imp 15882 89
imp 15883 89
all 15884
imp 15885 89
imp 9444 2191
imp 15886 15887
all 15888
all 15889
spec 2698 127 4695
spec 15890 112 15891
spec 15881 5 15892
spec 15880 1 15893
mp 15847 15894 4695
mp 2650 15895 4695
mp 2721 15816 15896
intro 15897
mp 2687 4695 4695
intro 15899
intro 15900
mp 2689 4695 15901
intro 15902
dne 15903
mp 2687 15898 15904
intro 15905
mp 2650 4695 4695
intro 15907
intro 15908
mp 2689 4695 15909
intro 15910
dne 15911
mp 2650 15906 15912
intro 15913
mp 2690 15914 4695
mp 37 4695 15915
intro 15916
gen 15917
mp 2692 4695 15918
intro 15919
dne 15920
intro 15921
intro 15922
gen 15923
gen 15924
gen 15925
gen 15926
mp 2733 15736 15927
intro 15928
= 169 127
imp 15930 89
all 15931
imp 15932 89
imp 15933 2655
= 1577 274
imp 1040 2666
imp 15936 89
imp 15937 89
imp 15935 15938
imp 15939 89
imp 15940 89
all 15941
imp 15942 89
imp 15943 89
all 15944
imp 15945 89
imp 15946 89
all 15947
imp 15948 89
imp 15949 89
all 15950
imp 15951 89
imp 14924 15952
imp 15953 89
imp 15934 15954
imp 15955 89
imp 2246 3976
imp 1368 15741
imp 15958 89
imp 15959 89
imp 2254 15960
imp 15961 89
imp 15962 89
all 15963
imp 15964 89
imp 15965 89
all 15966
imp 15967 89
imp 15968 89
all 15969
imp 15970 89
imp 15971 89
all 15972
imp 15973 89
imp 2252 15974
imp 15975 89
imp 15957 15976
imp 15977 89
= 4761 1002
imp 2640 15979
imp 2646 1571
imp 15981 89
imp 15980 15982
imp 15983 89
= 4761 1796
imp 2231 15985
imp 2238 1571
imp 15987 89
imp 15986 15988
imp 15989 89
imp 2242 104
imp 15990 15991
= 4761 2227
imp 2838 15993
imp 2844 1571
imp 15995 89
imp 15994 15996
imp 15997 89
imp 2848 104
imp 15998 15999
all 16000
= 18 2739
imp 9040 16002
= 2742 112
imp 16004 89
all 16005
imp 16006 89
imp 16007 1571
imp 16008 89
imp 16003 16009
imp 16010 89
imp 9040 9564
imp 16007 191
imp 16013 89
imp 16012 16014
imp 16015 89
imp 16016 104
imp 16011 16017
all 16018
all 16019
spec 2636 1002 4695
spec 16020 51 16021
spec 16001 1 16022
spec 15992 5 16023
mp 2650 16024 4695
mp 15984 16025 4695
subst 15978 1 5 16026 4695
intro 16027
mp 2687 16028 15904
intro 16029
mp 2650 16030 15912
intro 16031
mp 2690 16032 4695
mp 15956 4695 16033
intro 16034
gen 16035
mp 2692 4695 16036
intro 16037
dne 16038
intro 16039
intro 16040
gen 16041
gen 16042
gen 16043
gen 16044
mp 2699 15929 16045
intro 16046
imp 132 89
= 18 25
= 4957 13
= 112 5
imp 16050 16051
all 16052
spec 46 5 4695
spec 16053 1 16054
spec 44 17 16055
= 2157 1
= 1 135
imp 2252 89
imp 16059 10203
spec 206 112 4695
spec 16060 17 16061
mp 16048 16062 4695
mp 1880 10291 16063
refl 25
law 16065
subst 16058 25 112 16064 16066
mp 2622 4695 4695
intro 16068
intro 16069
mp 2625 4695 16070
intro 16071
dne 16072
mp 1880 16073 16063
subst 16057 112 25 16067 16074
mp 16049 16056 16075
mp 104 4695 16076
intro 16077
mp 2628 4695 4695
intro 16079
intro 16080
mp 2630 4695 16081
intro 16082
dne 16083
mp 132 16084 4695
subst 8215 1 0 16085 8252
mp 2623 4695 4695
intro 16087
intro 16088
mp 2625 4695 16089
intro 16090
dne 16091
mp 132 16092 4695
subst 8211 0 1 16086 16093
mp 104 4695 16094
intro 16095
mp 16048 16078 16096
intro 16097
dne 16098
intro 16099
intro 16100
gen 16101
gen 16102
gen 16103
gen 16104
mp 2637 16047 16105
intro 16106
* 51 51
spec 56 51 4695
imp 258 1341
= 2 17
imp 16111 89
all 16112
imp 16113 89
= 1343 274
imp 1040 1401
imp 16116 89
imp 16117 89
imp 16115 16118
imp 16119 89
imp 16120 89
all 16121
imp 16122 89
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
all 16127
imp 16128 89
imp 16129 89
all 16130
imp 16131 89
imp 16114 16132
imp 16133 89
imp 16110 16134
imp 16135 89
= 1012 0
imp 16137 89
all 16138
imp 16139 89
imp 16140 191
= 2 274
imp 16142 89
all 16143
imp 16144 89
= 1343 762
imp 1613 2585
imp 16147 89
imp 16148 89
imp 16146 16149
imp 16150 89
imp 16151 89
all 16152
imp 16153 89
imp 16154 89
all 16155
imp 16156 89
imp 16157 89
all 16158
imp 16159 89
imp 16160 89
all 16161
imp 16162 89
imp 16145 16163
imp 16164 89
imp 16141 16165
imp 16166 89
imp 16167 2890
imp 16168 89
imp 16169 89
imp 1392 16170
imp 16171 89
imp 16172 89
all 16173
imp 16174 89
imp 16175 89
all 16176
imp 16177 89
= 5 55
imp 14961 16179
imp 938 16180
imp 16178 16181
= 3330 0
imp 16183 89
all 16184
imp 16185 89
imp 16186 191
= 2 584
imp 16188 89
all 16189
imp 16190 89
= 1343 795
imp 3364 2585
imp 16193 89
imp 16194 89
imp 16192 16195
imp 16196 89
imp 16197 89
all 16198
imp 16199 89
imp 16200 89
all 16201
imp 16202 89
imp 16203 89
all 16204
imp 16205 89
imp 16206 89
all 16207
imp 16208 89
imp 16191 16209
imp 16210 89
imp 16187 16211
imp 16212 89
imp 16213 2528
imp 16214 89
imp 16215 89
imp 1392 16216
imp 16217 89
imp 16218 89
all 16219
imp 16220 89
imp 16221 89
all 16222
imp 16223 89
imp 2606 2309
imp 1392 16225
imp 16224 16226
all 16227
= 1207 0
imp 16229 89
all 16230
imp 16231 89
imp 16232 191
= 2 591
imp 16234 89
all 16235
imp 16236 89
= 1343 1004
imp 1257 2585
imp 16239 89
imp 16240 89
imp 16238 16241
imp 16242 89
imp 16243 89
all 16244
imp 16245 89
imp 16246 89
all 16247
imp 16248 89
imp 16249 89
all 16250
imp 16251 89
imp 16252 89
all 16253
imp 16254 89
imp 16237 16255
imp 16256 89
imp 16233 16257
imp 16258 89
imp 16259 2528
imp 16260 89
imp 16261 89
imp 1392 16262
imp 16263 89
imp 16264 89
all 16265
imp 16266 89
imp 16267 89
all 16268
imp 16269 89
imp 16167 2309
imp 1392 16271
imp 16270 16272
all 16273
all 16274
= 4053 584
imp 16276 89
all 16277
imp 16278 89
imp 16279 191
= 1214 762
imp 16281 89
all 16282
imp 16283 89
= 1219 1145
imp 4100 2505
imp 16286 89
imp 16287 89
imp 16285 16288
imp 16289 89
imp 16290 89
all 16291
imp 16292 89
imp 16293 89
all 16294
imp 16295 89
imp 16296 89
all 16297
imp 16298 89
imp 16299 89
all 16300
imp 16301 89
imp 16284 16302
imp 16303 89
imp 16280 16304
imp 16305 89
imp 16306 2528
imp 16307 89
imp 16308 89
imp 1204 16309
imp 16310 89
imp 16311 89
all 16312
imp 16313 89
imp 16314 89
all 16315
imp 16316 89
= 3330 127
imp 16318 89
all 16319
imp 16320 89
imp 16321 191
= 128 584
imp 16323 89
all 16324
imp 16325 89
= 1577 795
imp 3364 2543
imp 16328 89
imp 16329 89
imp 16327 16330
imp 16331 89
imp 16332 89
all 16333
imp 16334 89
imp 16335 89
all 16336
imp 16337 89
imp 16338 89
all 16339
imp 16340 89
imp 16341 89
all 16342
imp 16343 89
imp 16326 16344
imp 16345 89
imp 16322 16346
imp 16347 89
imp 16348 2309
imp 2226 16349
imp 16317 16350
all 16351
all 16352
all 16353
spec 2571 5 4695
spec 16354 0 16355
spec 16275 1 16356
spec 16228 51 16357
spec 16182 51 16358
mp 2617 16359 4695
mp 938 16360 4695
spec 1422 5 4695
mp 16136 16361 16362
subst 104 16108 51 16109 16363
intro 16364
gen 16365
gen 16366
mp 2620 16107 16367
intro 16368
imp 1211 2655
imp 1294 2663
imp 16371 89
imp 16372 89
imp 1257 16373
imp 16374 89
imp 16375 89
imp 1220 16376
imp 16377 89
imp 16378 89
all 16379
imp 16380 89
imp 16381 89
all 16382
imp 16383 89
imp 16384 89
all 16385
imp 16386 89
imp 16387 89
all 16388
imp 16389 89
imp 1218 16390
imp 16391 89
imp 16370 16392
imp 16393 89
imp 5481 1571
imp 4100 2789
imp 16396 89
imp 16397 89
imp 5487 16398
imp 16399 89
imp 16400 89
all 16401
imp 16402 89
imp 16403 89
all 16404
imp 16405 89
imp 16406 89
all 16407
imp 16408 89
imp 16409 89
all 16410
imp 16411 89
imp 5486 16412
imp 16413 89
imp 16395 16414
imp 16415 89
imp 5511 104
imp 16416 16417
imp 5573 104
imp 11053 16419
all 16420
imp 11131 191
imp 4510 1958
imp 16423 89
imp 16424 89
imp 11137 16425
imp 16426 89
imp 16427 89
all 16428
imp 16429 89
imp 16430 89
all 16431
imp 16432 89
imp 16433 89
all 16434
imp 16435 89
imp 16436 89
all 16437
imp 16438 89
imp 11136 16439
imp 16440 89
imp 16422 16441
imp 16442 89
imp 16443 104
imp 11158 16444
all 16445
all 16446
spec 1984 584 4695
spec 16447 274 16448
spec 16421 1 16449
spec 16418 17 16450
mp 2526 16451 4695
mp 16394 16452 4695
subst 8215 1 17 16453 8252
subst 15566 17 1 16454 15677
subst 15530 112 5 15565 16455
subst 10436 59 421 16456 4695
intro 16457
mp 2529 4695 15684
intro 16459
dne 16460
mp 2527 16458 16461
intro 16462
mp 2526 4695 4695
intro 16464
intro 16465
mp 2529 4695 16466
intro 16467
dne 16468
mp 2526 16463 16469
intro 16470
mp 2530 4695 4695
intro 16472
intro 16473
mp 2532 4695 16474
intro 16475
dne 16476
mp 2530 16471 16477
intro 16478
mp 2532 4695 15708
intro 16480
dne 16481
mp 1204 16479 16482
intro 16483
mp 2533 16484 4695
mp 15528 4695 16485
intro 16486
gen 16487
mp 2535 4695 16488
intro 16489
dne 16490
mp 15527 4695 16491
intro 16492
gen 16493
mp 2538 4695 16494
intro 16495
dne 16496
intro 16497
intro 16498
intro 16499
gen 16500
gen 16501
gen 16502
gen 16503
gen 16504
mp 2572 16369 16505
intro 16506
imp 2370 235
all 16508
imp 2498 16509
all 16510
imp 2356 235
all 16512
ind 2498
imp 8164 1440
imp 16515 89
imp 16516 89
imp 254 16517
imp 16518 89
imp 16519 89
all 16520
imp 16521 89
imp 16522 89
all 16523
imp 16524 89
imp 16525 1452
spec 2358 5 4695
spec 16526 1 16527
mp 2356 16528 4695
subst 8215 1 51 16529 8252
spec 92 51 4695
subst 235 51 1 16530 16531
intro 16532
gen 16533
mp 16513 16514 16534
= 5 12370
imp 16536 89
imp 6972 16537
imp 16538 89
imp 16539 89
all 16540
imp 16541 89
imp 2463 16542
imp 865 4217
all 16544
all 16545
imp 16546 1467
imp 16547 89
imp 16548 89
imp 254 16549
imp 16550 89
imp 16551 89
all 16552
imp 16553 89
imp 16554 89
all 16555
imp 16556 89
imp 5289 1501
imp 16558 89
imp 16559 89
imp 254 16560
imp 16561 89
imp 16562 89
all 16563
imp 16564 89
imp 16565 89
all 16566
imp 16567 89
= 5 11241
imp 16569 89
imp 16568 16570
imp 16571 89
imp 16572 89
all 16573
imp 16574 89
imp 16557 16575
all 16576
spec 2411 17 4695
spec 16577 5 16578
spec 16543 1 16579
mp 2370 16580 4695
mp 2402 4695 4695
intro 16582
intro 16583
mp 2404 4695 16584
intro 16585
dne 16586
subst 14774 5 2401 16587 14813
spec 326 1 4695
spec 325 112 16589
imp 6972 235
spec 16591 1 4695
mp 2400 4695 4695
intro 16593
intro 16594
mp 2404 4695 16595
intro 16596
dne 16597
mp 2400 16592 16598
mp 235 16590 16599
mp 432 16600 4695
subst 235 2401 5 16588 16601
mp 319 4695 16602
intro 16603
gen 16604
mp 2407 16581 16605
intro 16606
dne 16607
intro 16608
gen 16609
intro 16610
gen 16611
mp 16511 16535 16612
intro 16613
gen 16614
mp 2501 16507 16615
intro 16616
+ 633 17
+ 16618 1
= 16619 135
imp 16620 89
all 16621
imp 16622 89
= 2486 16618
imp 16624 89
all 16625
imp 16626 89
s 1143
+ 16628 1
+ 635 112
= 16629 16630
imp 16631 89
all 16632
imp 16633 89
+ 16630 1
= 16635 5
imp 16636 89
all 16637
imp 16638 89
= 16629 5
imp 16640 89
all 16641
imp 16642 89
imp 16639 16643
imp 16634 16644
s 5714
+ 16646 1
= 16647 17
imp 16648 89
all 16649
imp 16650 89
= 16647 5
imp 16652 89
all 16653
imp 16654 89
imp 108 16655
imp 16651 16656
all 16657
+ 373 5
s 135
spec 125 16660 4695
spec 16658 16659 16661
spec 16645 25 16662
= 16660 16659
= 2485 1
imp 16665 16643
spec 110 16660 4695
spec 16666 16659 16667
= 1 16618
s 128
= 634 16670
spec 11 112 4695
spec 16671 5 16672
refl 16659
law 16674
subst 16669 16659 16660 16673 16675
mp 16664 16668 16676
mp 16627 16663 16677
= 16635 4926
imp 16679 89
all 16680
imp 16681 89
imp 121 16682
imp 1570 16683
+ 861 17
+ 16685 1
= 16686 547
imp 16687 89
all 16688
imp 16689 89
imp 108 16690
imp 3334 16691
all 16692
+ 1048 17
+ 16694 1
= 16695 135
imp 16696 89
all 16697
imp 16698 89
imp 108 16699
imp 9301 16700
all 16701
all 16702
spec 144 373 4695
spec 16703 17 16704
spec 16693 5 16705
spec 16684 1 16706
mp 1875 16707 4695
mp 108 16708 4695
mp 16623 16678 16709
intro 16710
intro 16711
gen 16712
gen 16713
gen 16714
gen 16715
mp 2496 16617 16716
intro 16717
+ 12026 1
= 16719 148
imp 16720 89
all 16721
imp 16722 89
= 2473 12026
imp 16724 89
all 16725
imp 16726 89
* 274 112
s 16728
+ 16729 1
= 16730 12431
imp 16731 89
all 16732
imp 16733 89
+ 12431 1
= 16735 5
imp 16736 89
all 16737
imp 16738 89
= 16730 5
imp 16740 89
all 16741
imp 16742 89
imp 16739 16743
imp 16734 16744
* 584 127
s 16746
+ 16747 1
= 16748 17
imp 16749 89
all 16750
imp 16751 89
= 16748 5
imp 16753 89
all 16754
imp 16755 89
imp 108 16756
imp 16752 16757
all 16758
s 148
spec 125 16760 4695
spec 16759 3037 16761
spec 16745 70 16762
+ 146 51
+ 16764 1
= 16765 12026
imp 16766 89
all 16767
imp 16768 89
= 2473 16764
imp 16770 89
all 16771
imp 16772 89
+ 16728 51
= 16730 16774
imp 16775 89
all 16776
imp 16777 89
+ 16774 1
= 16779 5
imp 16780 89
all 16781
imp 16782 89
imp 16783 16743
imp 16778 16784
+ 148 51
spec 16759 16786 16761
spec 16785 3037 16787
= 16760 16786
= 2472 1
imp 16790 16743
spec 110 16760 4695
spec 16791 16786 16792
+ 51 2464
= 1 16764
= 16764 1
+ 2464 51
* 17 127
+ 16798 1
+ 1 16798
= 16799 16800
spec 15 2464 4695
spec 16801 51 16802
= 16764 4809
refl 16786
law 16805
subst 16804 148 2464 12373 16806
subst 16796 16797 16794 16803 16807
subst 16795 16786 16794 16808 16806
s 2464
+ 16798 51
= 1 16811
= 16811 1
+ 2464 0
s 16814
+ 16798 0
s 16816
= 16817 193
add0 2464
law 16819
refl 16815
law 16821
subst 16818 16814 2464 16820 16822
addS 2464 0
law 16824
subst 16813 16815 16810 16823 16825
refl 16797
law 16827
subst 16812 16797 16810 16826 16828
= 2472 193
refl 16760
law 16831
subst 16830 148 2464 12373 16832
subst 16790 16810 16797 16829 16833
subst 16790 16797 16794 16803 16834
subst 16790 16794 16786 16809 16835
mp 16789 16793 16836
mp 16773 16788 16837
+ 146 17
+ 16839 1
= 16840 12026
imp 16841 89
all 16842
imp 16843 89
= 16765 16839
imp 16845 89
all 16846
imp 16847 89
+ 16728 112
= 16779 16849
imp 16850 89
all 16851
imp 16852 89
+ 16849 1
= 16854 5
imp 16855 89
all 16856
imp 16857 89
imp 16858 16783
imp 16853 16859
+ 16746 51
+ 16861 1
= 16862 17
imp 16863 89
all 16864
imp 16865 89
= 16862 5
imp 16867 89
all 16868
imp 16869 89
imp 108 16870
imp 16866 16871
all 16872
+ 148 5
spec 125 16786 4695
spec 16873 16874 16875
spec 16860 3037 16876
= 147 146
imp 16878 89
all 16879
imp 16880 89
+ 16728 1
= 16882 16728
imp 16883 89
all 16884
imp 16885 89
+ 16728 5
= 16779 16887
imp 16888 89
all 16889
imp 16890 89
imp 235 16891
imp 16886 16892
+ 16746 1
= 16894 16746
imp 16895 89
all 16896
imp 16897 89
+ 16746 17
+ 16899 1
+ 16746 5
= 16900 16901
imp 16902 89
all 16903
imp 16904 89
imp 108 16905
imp 16898 16906
all 16907
+ 12840 1
= 16909 112
imp 16910 89
all 16911
imp 16912 89
+ 12840 17
+ 16914 1
= 16915 135
imp 16916 89
all 16917
imp 16918 89
imp 108 16919
imp 16913 16920
all 16921
all 16922
spec 144 148 4695
spec 16923 148 16924
spec 16908 51 16925
spec 16893 5 16926
spec 92 148 4695
mp 16881 16927 16928
mp 319 16929 4695
mp 16848 16877 16930
= 16874 3037
= 16839 1
imp 16933 16858
spec 110 16874 4695
spec 16934 3037 16935
+ 2464 5
spec 16801 5 16802
= 16839 42
refl 16874
law 16940
subst 16939 148 2464 12373 16941
subst 16933 16937 12359 16938 16942
subst 16933 12359 3037 12394 16943
mp 16932 16936 16944
mp 16844 16931 16945
mp 16769 16838 16946
mp 16727 16763 16947
= 16735 10772
imp 16949 89
all 16950
imp 16951 89
imp 121 16952
imp 1570 16953
* 861 17
+ 16955 1
= 16956 7094
imp 16957 89
all 16958
imp 16959 89
imp 108 16960
imp 3334 16961
all 16962
+ 12558 1
= 16964 148
imp 16965 89
all 16966
imp 16967 89
imp 108 16968
imp 9301 16969
all 16970
all 16971
spec 157 373 4695
spec 16972 17 16973
spec 16963 5 16974
spec 16954 1 16975
mp 1875 16976 4695
mp 108 16977 4695
mp 16723 16948 16978
intro 16979
intro 16980
intro 16981
gen 16982
gen 16983
gen 16984
gen 16985
mp 2484 16718 16986
intro 16987
* 127 584
s 16989
+ 16990 1
= 16991 2438
imp 16992 89
all 16993
imp 16994 89
+ 2443 16989
= 17 16996
imp 16997 89
all 16998
imp 16999 89
imp 17000 89
imp 16995 17001
imp 17002 89
imp 17003 89
imp 2436 17004
imp 17005 89
imp 17006 89
imp 254 17007
imp 17008 89
imp 17009 89
all 17010
imp 17011 89
imp 17012 89
all 17013
imp 17014 89
imp 6593 4217
all 17016
all 17017
imp 17018 6613
imp 17019 89
imp 17020 89
imp 254 17021
imp 17022 89
imp 17023 89
all 17024
imp 17025 89
imp 17026 89
all 17027
imp 17028 89
= 737 6599
imp 17030 89
all 17031
imp 17032 89
+ 6604 112
= 17 17034
imp 17035 89
all 17036
imp 17037 89
imp 17038 89
imp 17033 17039
imp 17040 89
imp 17041 89
imp 17018 17042
imp 17043 89
imp 17044 89
imp 254 17045
imp 17046 89
imp 17047 89
all 17048
imp 17049 89
imp 17050 89
all 17051
imp 17052 89
imp 17053 104
imp 17029 17054
imp 7116 3448
imp 17056 89
imp 17057 89
imp 254 17058
imp 17059 89
imp 17060 89
all 17061
imp 17062 89
imp 17063 89
all 17064
imp 17065 89
= 737 3434
imp 17067 89
all 17068
imp 17069 89
+ 3439 112
= 17 17071
imp 17072 89
all 17073
imp 17074 89
imp 17075 89
imp 17070 17076
imp 17077 89
imp 17078 89
imp 7116 17079
imp 17080 89
imp 17081 89
imp 254 17082
imp 17083 89
imp 17084 89
all 17085
imp 17086 89
imp 17087 89
all 17088
imp 17089 89
imp 17090 104
imp 17066 17091
all 17092
imp 1482 6739
all 17094
all 17095
imp 17096 1536
imp 17097 89
imp 17098 89
imp 254 17099
imp 17100 89
imp 17101 89
all 17102
imp 17103 89
imp 17104 89
all 17105
imp 17106 89
imp 17096 1501
imp 17108 89
imp 17109 89
imp 254 17110
imp 17111 89
imp 17112 89
all 17113
imp 17114 89
imp 17115 89
all 17116
imp 17117 89
imp 17118 104
imp 17107 17119
all 17120
all 17121
spec 2428 112 4695
spec 17122 168 17123
spec 17093 1 17124
spec 17055 2464 17125
mp 2463 17126 4695
s 14429
+ 17128 1
= 17129 6599
imp 17130 89
all 17131
imp 17132 89
+ 6604 14429
= 17 17134
imp 17135 89
all 17136
imp 17137 89
imp 17138 89
imp 17133 17139
imp 17140 89
imp 17141 89
imp 17018 17142
imp 17143 89
imp 17144 89
imp 254 17145
imp 17146 89
imp 17147 89
all 17148
imp 17149 89
imp 17150 89
all 17151
imp 17152 89
imp 6972 17153
s 12593
+ 17155 1
= 17156 874
imp 17157 89
all 17158
imp 17159 89
+ 879 12593
= 17 17161
imp 17162 89
all 17163
imp 17164 89
imp 17165 89
imp 17160 17166
imp 17167 89
imp 17168 89
imp 6565 17169
imp 17170 89
imp 17171 89
imp 254 17172
imp 17173 89
imp 17174 89
all 17175
imp 17176 89
imp 17177 89
all 17178
imp 17179 89
imp 6988 17180
all 17181
spec 902 112 4695
spec 17182 17 17183
spec 17154 5 17184
mp 2423 17185 4695
mp 17015 17127 17186
intro 17187
intro 17188
gen 17189
gen 17190
gen 17191
gen 17192
mp 2471 16988 17193
intro 17194
imp 2463 104
imp 3613 17196
all 17197
all 17198
imp 2427 17199
all 17200
imp 16525 104
imp 8175 17202
all 17203
all 17204
ind 2427
spec 8268 1 8269
mp 16525 17207 4695
subst 8215 1 51 17208 8252
subst 8211 51 1 17209 8271
intro 17210
intro 17211
gen 17212
gen 17213
mp 17205 17206 17214
= 17 12370
imp 17216 89
imp 6972 17217
imp 17218 89
imp 17219 89
all 17220
imp 7143 12499
imp 17222 89
imp 17223 89
imp 254 17224
imp 17225 89
imp 17226 89
all 17227
imp 17228 89
imp 17229 89
all 17230
imp 17231 89
imp 17232 16570
imp 17233 89
imp 17234 89
all 17235
imp 17236 89
imp 17053 17237
imp 6565 1467
imp 17239 89
imp 17240 89
imp 254 17241
imp 17242 89
imp 17243 89
all 17244
imp 17245 89
imp 17246 89
all 17247
imp 17248 89
= 5 7107
imp 17250 89
imp 17118 17251
imp 17252 89
imp 17253 89
all 17254
imp 17255 89
imp 17249 17256
all 17257
spec 2411 112 4695
spec 17258 17 17259
spec 17238 5 17260
mp 3613 17261 4695
= 17 11241
imp 17263 89
imp 17232 17264
imp 17265 89
imp 17266 89
all 17267
imp 7595 17251
imp 17269 89
imp 17270 89
all 17271
imp 17272 89
imp 17090 17273
imp 865 6739
all 17275
all 17276
imp 17277 1467
imp 17278 89
imp 17279 89
imp 254 17280
imp 17281 89
imp 17282 89
all 17283
imp 17284 89
imp 17285 89
all 17286
imp 17287 89
imp 1482 6809
all 17289
all 17290
imp 17291 1501
imp 17292 89
imp 17293 89
imp 254 17294
imp 17295 89
imp 17296 89
all 17297
imp 17298 89
imp 17299 89
all 17300
imp 17301 89
= 5 10760
imp 17303 89
imp 17302 17304
imp 17305 89
imp 17306 89
all 17307
imp 17308 89
imp 17288 17309
all 17310
spec 2411 127 4695
spec 17311 112 17312
spec 17274 5 17313
mp 17029 17314 4695
= 7204 1
mp 17263 4695 4695
intro 17317
intro 17318
mp 17265 4695 17319
intro 17320
dne 17321
subst 5386 17 11241 17322 5388
= 7204 7107
imp 7595 8211
imp 7168 17325
imp 7210 11951
imp 17327 89
imp 17328 89
imp 254 17329
imp 17330 89
imp 17331 89
all 17332
imp 17333 89
imp 17334 89
all 17335
imp 17336 89
imp 17337 104
imp 7221 17338
all 17339
spec 17340 5 4695
spec 17326 1 17341
= 112 275
imp 17343 89
imp 7154 17344
mp 7154 4695 4695
intro 17346
intro 17347
mp 17345 4695 17348
intro 17349
dne 17350
mp 7154 17342 17351
mp 17232 4695 4695
intro 17353
intro 17354
mp 17265 4695 17355
intro 17356
dne 17357
mp 17232 17352 17358
refl 275
law 17360
subst 17324 5 1 17359 17361
subst 17316 11241 17 17323 17362
mp 17343 4695 4695
intro 17364
intro 17365
mp 17345 4695 17366
intro 17367
dne 17368
subst 6071 275 17 17363 17369
mp 6070 4695 17370
intro 17371
gen 17372
mp 17268 17315 17373
intro 17374
dne 17375
mp 37 4695 17376
intro 17377
gen 17378
mp 17221 17262 17379
intro 17380
dne 17381
intro 17382
intro 17383
gen 17384
gen 17385
intro 17386
gen 17387
mp 17201 17215 17388
gen 17389
mp 2429 17195 17390
intro 17391
imp 17221 89
= 112 11241
imp 17394 89
imp 17232 17395
imp 17396 89
imp 17397 89
all 17398
imp 17399 89
s 10437
= 7 17401
imp 17402 89
all 17403
imp 17404 89
* 1 17401
+ 17406 5
= 112 17407
imp 17408 89
all 17409
imp 17410 89
imp 17411 89
imp 17405 17412
imp 17413 89
imp 17414 89
all 17415
= 274 266
imp 17417 89
all 17418
imp 17419 89
imp 17420 89
imp 264 17421
imp 17422 89
imp 17423 89
all 17424
imp 17425 89
all 17426
spec 410 5 4695
spec 17427 1 17428
spec 408 112 17429
= 127 7107
imp 17431 89
imp 7595 17432
imp 17433 89
imp 17434 89
all 17435
imp 17436 89
spec 17435 1 4695
= 127 247
imp 17439 89
all 17440
imp 17441 89
imp 17442 89
imp 245 17443
imp 17444 89
= 584 266
imp 17446 89
all 17447
imp 17448 89
imp 17449 89
imp 264 17450
imp 17451 89
= 584 4209
imp 17453 89
all 17454
imp 17455 89
imp 17456 89
imp 4208 17457
imp 17458 89
imp 17452 17459
imp 1079 17460
all 17461
all 17462
= 169 1084
imp 17464 89
all 17465
imp 17466 89
+ 1089 17
= 127 17468
imp 17469 89
all 17470
imp 17471 89
imp 17472 89
imp 17467 17473
imp 17474 89
imp 17475 89
imp 17463 17476
imp 17477 89
imp 17478 89
imp 17445 17479
imp 17480 89
imp 17481 89
all 17482
imp 17483 89
spec 17230 17 4695
s 8444
= 239 17486
imp 17487 89
all 17488
imp 17489 89
* 1 17486
+ 17491 51
= 112 17492
imp 17493 89
all 17494
imp 17495 89
imp 17496 89
imp 17490 17497
imp 17498 89
* 278 127
s 17500
= 2373 17501
imp 17502 89
all 17503
imp 17504 89
* 1 17501
+ 17506 2371
= 274 17507
imp 17508 89
all 17509
imp 17510 89
imp 17511 89
imp 17505 17512
imp 17513 89
imp 819 17514
imp 1482 17515
all 17516
all 17517
imp 17518 17415
imp 17519 89
imp 17520 89
imp 17499 17521
imp 17522 89
spec 17482 5 4695
mp 17499 4695 4695
= 7 456
imp 17526 89
all 17527
imp 17528 89
* 1 456
+ 17530 5
= 584 17531
imp 17532 89
all 17533
imp 17534 89
imp 17535 89
imp 17529 17536
imp 17537 89
* 6535 274
s 17539
= 4204 17540
imp 17541 89
all 17542
imp 17543 89
* 1 17540
+ 17545 4202
= 584 17546
imp 17547 89
all 17548
imp 17549 89
imp 17550 89
imp 17544 17551
imp 17552 89
imp 17538 17553
imp 9354 17554
* 278 584
s 17556
= 5273 17557
imp 17558 89
all 17559
imp 17560 89
* 1 17557
+ 17562 5271
= 591 17563
imp 17564 89
all 17565
imp 17566 89
imp 17567 89
imp 17561 17568
imp 17569 89
imp 600 17570
imp 3428 17571
all 17572
spec 17573 5 4695
spec 17555 1 17574
= 2756 1048
imp 17576 89
all 17577
imp 17578 89
imp 5076 4176
imp 5911 17580
= 634 17
imp 17582 89
all 17583
imp 17584 89
imp 108 6485
imp 17585 17586
all 17587
spec 125 6 4695
spec 17588 584 17589
spec 17581 861 17590
mp 1482 17591 4695
spec 102 584 4695
mp 17579 17592 17593
mp 2433 17575 17594
mp 819 17595 4695
intro 17596
intro 17597
gen 17598
gen 17599
mp 17518 4695 17600
mp 17414 17601 4695
intro 17602
mp 17520 17525 17603
intro 17604
mp 17523 17524 17605
intro 17606
mp 17484 17485 17607
intro 17608
mp 17232 4695 17609
* 1753 17
s 17611
= 2329 17612
imp 17613 89
all 17614
imp 17615 89
* 1 17612
+ 17617 2327
= 112 17618
imp 17619 89
all 17620
imp 17621 89
imp 17622 89
imp 17616 17623
imp 17624 89
= 634 17612
imp 17626 89
all 17627
imp 17628 89
+ 17617 127
= 112 17630
imp 17631 89
all 17632
imp 17633 89
imp 17634 89
imp 17629 17635
imp 17636 89
* 6597 112
s 17638
= 1012 17639
imp 17640 89
all 17641
imp 17642 89
* 1 17639
+ 17644 274
= 127 17645
imp 17646 89
all 17647
imp 17648 89
imp 17649 89
imp 17643 17650
imp 17651 89
= 7 17639
imp 17653 89
all 17654
imp 17655 89
+ 17644 5
= 127 17657
imp 17658 89
all 17659
imp 17660 89
imp 17661 89
imp 17656 17662
imp 17663 89
imp 17664 6071
imp 17652 17665
* 3432 127
s 17667
= 169 17668
imp 17669 89
all 17670
imp 17671 89
* 1 17668
+ 17673 17
= 274 17674
imp 17675 89
all 17676
imp 17677 89
imp 17678 89
imp 17672 17679
imp 17680 89
= 7 17668
imp 17682 89
all 17683
imp 17684 89
+ 17673 5
= 274 17686
imp 17687 89
all 17688
imp 17689 89
imp 17690 89
imp 17685 17691
imp 17692 89
imp 17693 104
imp 17681 17694
all 17695
= 169 456
imp 17697 89
all 17698
imp 17699 89
+ 17530 17
= 584 17701
imp 17702 89
all 17703
imp 17704 89
imp 17705 89
imp 17700 17706
imp 17707 89
imp 17538 104
imp 17708 17709
all 17710
all 17711
= 591 534
imp 17713 89
all 17714
imp 17715 89
imp 17716 89
imp 532 17717
imp 17718 89
= 591 689
imp 17720 89
all 17721
imp 17722 89
imp 17723 89
imp 688 17724
imp 17725 89
imp 17726 104
imp 17719 17727
all 17728
all 17729
all 17730
spec 702 17 4695
spec 17731 5 17732
spec 17712 633 17733
spec 17696 112 17734
spec 17666 11241 17735
mp 17637 17736 4695
= 1012 635
imp 17738 89
all 17739
imp 17740 89
= 3330 861
imp 17742 89
all 17743
imp 17744 89
s 10439
= 7 17746
imp 17747 89
all 17748
imp 17749 89
* 1 17746
+ 17751 5
= 127 17752
imp 17753 89
all 17754
imp 17755 89
imp 17756 89
imp 17750 17757
imp 17758 89
= 832 17639
imp 17760 89
all 17761
imp 17762 89
+ 17644 830
= 127 17764
imp 17765 89
all 17766
imp 17767 89
imp 17768 89
imp 17763 17769
imp 17770 89
imp 17759 17771
imp 17745 17772
imp 2433 17515
all 17774
spec 17775 127 4695
spec 17773 1 17776
spec 92 633 4695
mp 17741 17777 17778
mp 17414 17779 4695
mp 17625 17737 17780
mp 17394 17610 17781
intro 17782
mp 17397 17438 17783
intro 17784
mp 17437 4695 17785
intro 17786
gen 17787
mp 17416 17430 17788
intro 17789
dne 17790
intro 17791
mp 1466 4695 4695
intro 17793
intro 17794
mp 2360 4695 17795
intro 17796
dne 17797
mp 1466 17792 17798
intro 17799
mp 868 4695 4695
intro 17801
intro 17802
mp 2360 4695 17803
intro 17804
dne 17805
mp 868 17800 17806
intro 17807
mp 2361 4695 4695
intro 17809
intro 17810
mp 2363 4695 17811
intro 17812
dne 17813
mp 2361 17808 17814
intro 17815
mp 254 4695 4695
intro 17817
intro 17818
mp 2363 4695 17819
intro 17820
dne 17821
mp 254 17816 17822
intro 17823
mp 2364 17824 4695
mp 17400 4695 17825
intro 17826
gen 17827
mp 2366 4695 17828
intro 17829
dne 17830
mp 17393 4695 17831
intro 17832
gen 17833
mp 2369 4695 17834
intro 17835
dne 17836
intro 17837
gen 17838
gen 17839
gen 17840
mp 2412 17392 17841
intro 17842
= 17 51
= 634 17486
imp 17845 89
all 17846
imp 17847 89
+ 17491 127
= 112 17849
imp 17850 89
all 17851
imp 17852 89
imp 17853 89
imp 17848 17854
imp 17855 89
= 7 17486
imp 17857 89
all 17858
imp 17859 89
+ 17491 5
= 112 17861
imp 17862 89
all 17863
imp 17864 89
imp 17865 89
imp 17860 17866
imp 17867 89
imp 17868 8419
imp 17856 17869
s 11386
= 169 17871
imp 17872 89
all 17873
imp 17874 89
* 1 17871
+ 17876 17
= 127 17877
imp 17878 89
all 17879
imp 17880 89
imp 17881 89
imp 17875 17882
imp 17883 89
= 7 17871
imp 17885 89
all 17886
imp 17887 89
+ 17876 5
= 127 17889
imp 17890 89
all 17891
imp 17892 89
imp 17893 89
imp 17888 17894
imp 17895 89
imp 17896 104
imp 17884 17897
all 17898
= 584 534
imp 17900 89
all 17901
imp 17902 89
imp 17903 89
imp 532 17904
imp 17905 89
= 584 689
imp 17907 89
all 17908
imp 17909 89
imp 17910 89
imp 688 17911
imp 17912 89
imp 17913 104
imp 17906 17914
all 17915
all 17916
all 17917
spec 702 5 4695
spec 17918 1 17919
spec 700 0 17920
spec 17899 17 17921
spec 17870 51 17922
mp 1439 17923 4695
mp 254 17924 4695
intro 17925
mp 1439 4695 4695
intro 17927
intro 17928
mp 2346 4695 17929
intro 17930
dne 17931
mp 1439 17926 17932
intro 17933
mp 2345 4695 4695
intro 17935
intro 17936
mp 2346 4695 17937
intro 17938
dne 17939
mp 2345 17934 17940
intro 17941
mp 2347 4695 4695
intro 17943
intro 17944
mp 2349 4695 17945
intro 17946
dne 17947
mp 2347 17942 17948
intro 17949
mp 2349 4695 17819
intro 17951
dne 17952
mp 254 17950 17953
intro 17954
mp 2350 17955 4695
mp 17844 4695 17956
intro 17957
gen 17958
mp 2352 4695 17959
intro 17960
dne 17961
mp 14934 4695 17962
intro 17963
gen 17964
mp 2355 4695 17965
intro 17966
dne 17967
intro 17968
gen 17969
gen 17970
mp 2359 17843 17971
intro 17972
spec 988 1 4695
imp 3575 89
all 17975
imp 17976 89
imp 2727 89
all 17978
imp 5979 2192
imp 17980 89
imp 17981 89
all 17982
imp 17983 89
imp 17984 89
all 17985
imp 17986 89
spec 2201 17 4695
spec 17987 5 17988
imp 2816 2310
imp 17990 89
imp 17991 89
imp 1204 17992
imp 17993 89
imp 17994 89
all 17995
imp 17996 89
imp 17997 89
all 17998
imp 17999 89
imp 18000 89
all 18001
imp 18002 89
= 421 59
imp 18004 89
imp 2888 18005
imp 18006 89
imp 18007 89
imp 1075 18008
imp 18009 89
imp 18010 89
all 18011
imp 18012 89
imp 18013 89
all 18014
imp 18015 89
spec 18001 59 4695
= 1012 1084
imp 18018 89
all 18019
imp 18020 89
+ 1089 274
= 17 18022
imp 18023 89
all 18024
imp 18025 89
imp 18026 89
imp 18021 18027
imp 18028 89
imp 18029 89
imp 1082 18030
imp 18031 89
imp 18032 89
imp 254 18033
imp 18034 89
imp 18035 89
all 18036
imp 18037 89
imp 18038 89
all 18039
imp 18040 89
= 69 70
imp 18042 89
imp 2308 18043
imp 18044 89
imp 18045 89
imp 18041 18046
imp 18047 89
imp 18048 89
all 18049
imp 18050 89
spec 18014 5 4695
= 59 59
imp 18053 89
imp 2727 18054
imp 18055 89
imp 18056 89
imp 1547 18057
imp 18058 89
spec 18049 1 4695
mp 1547 4695 4695
mp 2727 4695 4695
mp 18053 18062 12519
intro 18063
mp 18056 18061 18064
intro 18065
mp 18059 18060 18066
intro 18067
mp 18051 18052 18068
intro 18069
mp 18016 18017 18070
intro 18071
mp 18003 4695 18072
intro 18073
gen 18074
mp 17979 17989 18075
intro 18076
dne 18077
mp 17977 4695 18078
intro 18079
gen 18080
mp 987 17974 18081
intro 18082
dne 18083
gen 18084
gen 18085
mp 2326 17973 18086
intro 18087
imp 2158 89
all 18089
imp 18090 89
= 231 18
imp 18091 18092
+ 2157 1
= 18094 51
imp 18095 89
all 18096
imp 18097 89
imp 18098 191
imp 18099 89
imp 18093 18100
imp 18101 89
imp 18102 89
all 18103
= 25 1002
imp 18105 89
all 18106
imp 18107 89
= 8 2157
imp 18108 18109
= 2160 17
imp 18111 89
all 18112
imp 18113 89
imp 18114 191
imp 18115 89
imp 18110 18116
imp 18117 89
imp 18118 89
all 18119
imp 18120 89
spec 998 8 4695
spec 18121 51 18122
imp 17979 89
imp 812 191
= 1881 274
imp 1040 1958
imp 18127 89
imp 18128 89
imp 18126 18129
imp 18130 89
imp 18131 89
all 18132
imp 18133 89
imp 18134 89
all 18135
imp 18136 89
imp 18137 89
all 18138
imp 18139 89
imp 18140 89
all 18141
imp 18142 89
imp 117 18143
imp 18144 89
imp 18125 18145
imp 18146 89
imp 18147 89
all 18148
spec 2151 1 4695
spec 2150 5 18150
imp 2308 89
all 18152
imp 18153 89
spec 18152 1 4695
= 4761 2157
imp 2156 18156
imp 2164 1571
imp 18158 89
imp 18157 18159
imp 18160 89
imp 18161 18148
imp 18162 89
spec 2725 5 4695
mp 18161 4695 4695
mp 18147 18165 4695
intro 18166
mp 18163 18164 18167
intro 18168
mp 2727 18155 18169
intro 18170
mp 18154 4695 18171
intro 18172
gen 18173
mp 18149 18151 18174
intro 18175
dne 18176
mp 18124 4695 18177
intro 18178
gen 18179
mp 18104 18123 18180
intro 18181
dne 18182
gen 18183
gen 18184
mp 2202 18088 18185
intro 18186
+ 6535 1
= 18188 17
imp 18189 89
all 18190
imp 18191 89
imp 18192 191
= 25 373
imp 18194 89
all 18195
imp 18196 89
= 1143 861
= 1012 2033
imp 18199 89
all 18200
imp 18201 89
+ 2038 274
= 17 18203
imp 18204 89
all 18205
imp 18206 89
imp 18207 89
imp 18202 18208
imp 18209 89
imp 18210 89
imp 2030 18211
imp 18212 89
imp 18213 89
imp 254 18214
imp 18215 89
imp 18216 89
all 18217
imp 18218 89
imp 18219 89
all 18220
imp 18221 89
imp 18222 1845
imp 18223 89
imp 18224 89
imp 18198 18225
imp 18226 89
imp 18227 89
all 18228
imp 18229 89
imp 18230 89
all 18231
imp 18232 89
imp 18233 89
all 18234
imp 18235 89
imp 18236 89
all 18237
imp 18238 89
imp 18197 18239
imp 18240 89
imp 18193 18241
imp 18242 89
imp 18243 89
all 18244
imp 18245 89
all 18246
imp 2151 18247
all 18248
imp 319 191
= 25 0
imp 18251 89
all 18252
imp 18253 89
= 1143 0
= 1012 241
imp 18256 89
all 18257
imp 18258 89
+ 246 274
= 17 18260
imp 18261 89
all 18262
imp 18263 89
imp 18264 89
imp 18259 18265
imp 18266 89
imp 18267 89
imp 927 18268
imp 18269 89
imp 18270 89
imp 254 18271
imp 18272 89
imp 18273 89
all 18274
imp 18275 89
imp 18276 89
all 18277
imp 18278 89
imp 18279 1845
imp 18280 89
imp 18281 89
imp 18255 18282
imp 18283 89
imp 18284 89
all 18285
imp 18286 89
imp 18287 89
all 18288
imp 18289 89
imp 18290 89
all 18291
imp 18292 89
imp 18293 89
all 18294
imp 18295 89
imp 18254 18296
imp 18297 89
imp 18250 18298
imp 18299 89
imp 18300 89
all 18301
imp 18302 89
all 18303
ind 2151
imp 235 1000
imp 216 89
all 18307
imp 18308 89
imp 18279 1118
imp 18310 89
imp 18311 89
imp 9141 18312
imp 18313 89
imp 18314 89
all 18315
imp 18316 89
imp 18317 89
all 18318
imp 18319 89
imp 18320 89
all 18321
imp 18322 89
imp 18323 89
all 18324
imp 18325 89
imp 18309 18326
imp 18327 89
imp 18306 18328
imp 18329 89
spec 18301 0 4695
imp 235 18330
spec 1141 0 4695
spec 18332 1 18333
spec 5353 1 5354
spec 97 1 4695
mp 97 18335 18336
subst 191 0 1 4695 5456
mp 191 4695 18338
intro 18339
mp 5351 18337 18340
mp 235 18334 18341
mp 18330 18331 18342
intro 18343
mp 18303 4695 18344
intro 18345
imp 235 1341
imp 18279 1990
imp 18348 89
imp 18349 89
imp 9141 18350
imp 18351 89
imp 18352 89
all 18353
imp 18354 89
imp 18355 89
all 18356
imp 18357 89
imp 18358 89
all 18359
imp 18360 89
imp 18361 89
all 18362
imp 18363 89
imp 18309 18364
imp 18365 89
imp 18347 18366
imp 18367 89
spec 18301 51 4695
subst 8215 1 0 4695 8252
spec 1422 0 4695
subst 18368 0 1 18370 18371
mp 18368 18369 18372
intro 18373
mp 18303 4695 18374
intro 18375
mp 192 18346 18376
intro 18377
dne 18378
gen 18379
mp 18304 18305 18380
spec 198 1 4695
mp 192 18382 4695
= 2083 112
imp 18384 89
all 18385
imp 18386 89
imp 18387 191
= 113 633
imp 18389 89
all 18390
imp 18391 89
= 1881 1048
imp 2117 1958
imp 18394 89
imp 18395 89
imp 18393 18396
imp 18397 89
imp 18398 89
all 18399
imp 18400 89
imp 18401 89
all 18402
imp 18403 89
imp 18404 89
all 18405
imp 18406 89
imp 18407 89
all 18408
imp 18409 89
imp 18392 18410
imp 18411 89
imp 18388 18412
imp 18413 89
imp 18414 89
all 18415
imp 18416 89
imp 17585 191
= 1143 591
imp 1906 1845
imp 18420 89
imp 18421 89
imp 18419 18422
imp 18423 89
imp 18424 89
all 18425
imp 18426 89
imp 18427 89
all 18428
imp 18429 89
imp 18430 89
all 18431
imp 18432 89
imp 18433 89
all 18434
imp 18435 89
imp 14919 18436
imp 18437 89
imp 18418 18438
imp 18439 89
imp 18440 89
all 18441
= 1012 17
imp 18443 89
all 18444
imp 18445 89
imp 18446 191
= 1143 762
imp 1613 1845
imp 18449 89
imp 18450 89
imp 18448 18451
imp 18452 89
imp 18453 89
all 18454
imp 18455 89
imp 18456 89
all 18457
imp 18458 89
imp 18459 89
all 18460
imp 18461 89
imp 18462 89
all 18463
imp 18464 89
imp 10250 18465
imp 18466 89
imp 18447 18467
imp 18468 89
imp 18469 89
all 18470
imp 18471 89
spec 18472 1 4695
= 1754 127
imp 18474 89
all 18475
imp 18476 89
imp 18477 191
= 128 635
imp 18479 89
all 18480
imp 18481 89
= 1577 1013
imp 1795 2543
imp 18484 89
imp 18485 89
imp 18483 18486
imp 18487 89
imp 18488 89
all 18489
imp 18490 89
imp 18491 89
all 18492
imp 18493 89
imp 18494 89
all 18495
imp 18496 89
imp 18497 89
all 18498
imp 18499 89
imp 18482 18500
imp 18501 89
imp 18478 18502
imp 18503 89
imp 18504 89
all 18505
imp 18506 89
= 1012 373
imp 18508 89
all 18509
imp 18510 89
imp 18511 191
= 2022 762
imp 1613 2061
imp 18514 89
imp 18515 89
imp 18513 18516
imp 18517 89
imp 18518 89
all 18519
imp 18520 89
imp 18521 89
all 18522
imp 18523 89
imp 18524 89
all 18525
imp 18526 89
imp 18527 89
all 18528
imp 18529 89
imp 2905 18530
imp 18531 89
imp 18512 18532
imp 18533 89
imp 18534 89
all 18535
imp 14803 89
all 18537
imp 18538 89
spec 18539 6 4695
= 12128 274
imp 18541 89
all 18542
imp 18543 89
imp 18544 191
= 2248 861
imp 18546 89
all 18547
imp 18548 89
= 2253 1153
imp 12162 2914
imp 18551 89
imp 18552 89
imp 18550 18553
imp 18554 89
imp 18555 89
all 18556
imp 18557 89
imp 18558 89
all 18559
imp 18560 89
imp 18561 89
all 18562
imp 18563 89
imp 18564 89
all 18565
imp 18566 89
imp 18549 18567
imp 18568 89
imp 18545 18569
imp 18570 89
imp 18571 89
all 18572
imp 18573 89
imp 18477 216
imp 1648 1802
imp 18576 89
imp 18577 89
imp 1795 18578
imp 18579 89
imp 18580 89
imp 18483 18581
imp 18582 89
imp 18583 89
all 18584
imp 18585 89
imp 18586 89
all 18587
imp 18588 89
imp 18589 89
all 18590
imp 18591 89
imp 18592 89
all 18593
imp 18594 89
imp 18482 18595
imp 18596 89
imp 18575 18597
imp 18598 89
spec 18572 8 4695
= 12128 5
imp 18601 89
all 18602
imp 18603 89
= 18 0
imp 18604 18605
= 8 861
imp 18607 89
all 18608
imp 18609 89
= 1002 1153
* 59 2227
= 18612 17
imp 18613 89
imp 1109 18614
imp 18615 89
imp 18616 89
imp 1075 18617
imp 18618 89
imp 18619 89
imp 12162 18620
imp 18621 89
imp 18622 89
imp 18611 18623
imp 18624 89
imp 18625 89
all 18626
imp 18627 89
imp 18628 89
all 18629
imp 18630 89
imp 18631 89
all 18632
imp 18633 89
imp 18634 89
all 18635
imp 18636 89
imp 18610 18637
imp 18638 89
imp 18606 18639
imp 18640 89
subst 10455 112 168 4695 10722
= 1012 112
imp 18643 89
all 18644
imp 18645 89
imp 18646 1571
= 113 274
imp 18648 89
all 18649
imp 18650 89
= 1881 762
imp 1613 1933
imp 18653 89
imp 18654 89
imp 18652 18655
imp 18656 89
imp 18657 89
all 18658
imp 18659 89
imp 18660 89
all 18661
imp 18662 89
imp 18663 89
all 18664
imp 18665 89
imp 18666 89
all 18667
imp 18668 89
imp 18651 18669
imp 18670 89
imp 18647 18671
imp 18672 89
imp 16321 2655
imp 3364 2666
imp 18675 89
imp 18676 89
imp 16327 18677
imp 18678 89
imp 18679 89
all 18680
imp 18681 89
imp 18682 89
all 18683
imp 18684 89
imp 18685 89
all 18686
imp 18687 89
imp 18688 89
all 18689
imp 18690 89
imp 16326 18691
imp 18692 89
imp 18674 18693
imp 18694 89
= 3330 633
imp 18696 89
all 18697
imp 18698 89
imp 18699 191
= 1688 795
imp 3364 1731
imp 18702 89
imp 18703 89
imp 18701 18704
imp 18705 89
imp 18706 89
all 18707
imp 18708 89
imp 18709 89
all 18710
imp 18711 89
imp 18712 89
all 18713
imp 18714 89
imp 18715 89
all 18716
imp 18717 89
imp 15105 18718
imp 18719 89
imp 18700 18720
imp 18721 89
= 12128 633
imp 18723 89
all 18724
imp 18725 89
imp 18726 18251
= 634 861
imp 18728 89
all 18729
imp 18730 89
= 1688 1153
* 59 5714
= 18733 17
imp 18734 89
imp 1109 18735
imp 18736 89
imp 18737 89
imp 1724 18738
imp 18739 89
imp 18740 89
imp 12162 18741
imp 18742 89
imp 18743 89
imp 18732 18744
imp 18745 89
imp 18746 89
all 18747
imp 18748 89
imp 18749 89
all 18750
imp 18751 89
imp 18752 89
all 18753
imp 18754 89
imp 18755 89
all 18756
imp 18757 89
imp 18731 18758
imp 18759 89
imp 18727 18760
imp 18761 89
imp 18722 18762
imp 18695 18763
= 1207 274
imp 18765 89
all 18766
imp 18767 89
imp 18768 1571
= 2248 591
imp 18770 89
all 18771
imp 18772 89
= 2253 1004
imp 1257 2281
imp 18775 89
imp 18776 89
imp 18774 18777
imp 18778 89
imp 18779 89
all 18780
imp 18781 89
imp 18782 89
all 18783
imp 18784 89
imp 18785 89
all 18786
imp 18787 89
imp 18788 89
all 18789
imp 18790 89
imp 18773 18791
imp 18792 89
imp 18769 18793
imp 18794 89
= 1207 635
imp 18796 89
all 18797
imp 18798 89
imp 18799 191
= 6649 1004
imp 1257 9655
imp 18802 89
imp 18803 89
imp 18801 18804
imp 18805 89
imp 18806 89
all 18807
imp 18808 89
imp 18809 89
all 18810
imp 18811 89
imp 18812 89
all 18813
imp 18814 89
imp 18815 89
all 18816
imp 18817 89
imp 15159 18818
imp 18819 89
imp 18800 18820
imp 18821 89
= 12216 635
imp 18823 89
all 18824
imp 18825 89
imp 18826 216
= 1012 1048
imp 18828 89
all 18829
imp 18830 89
= 6649 1621
imp 6674 1802
imp 18833 89
imp 18834 89
imp 12246 18835
imp 18836 89
imp 18837 89
imp 18832 18838
imp 18839 89
imp 18840 89
all 18841
imp 18842 89
imp 18843 89
all 18844
imp 18845 89
imp 18846 89
all 18847
imp 18848 89
imp 18849 89
all 18850
imp 18851 89
imp 18831 18852
imp 18853 89
imp 18827 18854
imp 18855 89
imp 18822 18856
imp 18795 18857
all 18858
imp 9359 1571
= 1881 1145
imp 4100 1933
imp 18862 89
imp 18863 89
imp 18861 18864
imp 18865 89
imp 18866 89
all 18867
imp 18868 89
imp 18869 89
all 18870
imp 18871 89
imp 18872 89
all 18873
imp 18874 89
imp 18875 89
all 18876
imp 18877 89
imp 5625 18878
imp 18879 89
imp 18860 18880
imp 18881 89
= 4053 373
imp 18883 89
all 18884
imp 18885 89
imp 18886 191
= 2022 1145
imp 4100 2061
imp 18889 89
imp 18890 89
imp 18888 18891
imp 18892 89
imp 18893 89
all 18894
imp 18895 89
imp 18896 89
all 18897
imp 18898 89
imp 18899 89
all 18900
imp 18901 89
imp 18902 89
all 18903
imp 18904 89
imp 5911 18905
imp 18906 89
imp 18887 18907
imp 18908 89
+ 7176 1
= 18910 373
imp 18911 89
all 18912
imp 18913 89
imp 18914 216
= 2022 1586
imp 13448 2120
imp 18917 89
imp 18918 89
imp 18916 18919
imp 18920 89
imp 18921 89
all 18922
imp 18923 89
imp 18924 89
all 18925
imp 18926 89
imp 18927 89
all 18928
imp 18929 89
imp 18930 89
all 18931
imp 18932 89
imp 9354 18933
imp 18934 89
imp 18915 18935
imp 18936 89
imp 18909 18937
imp 18882 18938
all 18939
all 18940
spec 2146 127 4695
spec 18941 17 18942
spec 18859 5 18943
spec 18764 1 18944
mp 18673 18945 4695
mp 18534 18946 4695
subst 18641 168 112 18642 18947
mp 18599 18600 18948
intro 18949
mp 18574 4695 18950
intro 18951
gen 18952
mp 18536 18540 18953
intro 18954
dne 18955
mp 18507 4695 18956
intro 18957
gen 18958
mp 18442 18473 18959
intro 18960
dne 18961
mp 18417 4695 18962
intro 18963
gen 18964
mp 196 18383 18965
intro 18966
dne 18967
mp 18246 4695 18968
intro 18969
+ 278 1
= 18971 5
imp 18972 89
all 18973
imp 18974 89
imp 18975 1341
= 8 168
imp 18977 89
all 18978
imp 18979 89
= 1002 635
= 1012 7178
imp 18982 89
all 18983
imp 18984 89
+ 7183 274
= 17 18986
imp 18987 89
all 18988
imp 18989 89
imp 18990 89
imp 18985 18991
imp 18992 89
imp 18993 89
imp 9148 18994
imp 18995 89
imp 18996 89
imp 254 18997
imp 18998 89
imp 18999 89
all 19000
imp 19001 89
imp 19002 89
all 19003
imp 19004 89
imp 19005 1990
imp 19006 89
imp 19007 89
imp 18981 19008
imp 19009 89
imp 19010 89
all 19011
imp 19012 89
imp 19013 89
all 19014
imp 19015 89
imp 19016 89
all 19017
imp 19018 89
imp 19019 89
all 19020
imp 19021 89
imp 18980 19022
imp 19023 89
imp 18976 19024
imp 19025 89
spec 18244 51 4695
= 18188 5
imp 19028 89
all 19029
imp 19030 89
imp 19031 1341
= 8 373
imp 19033 89
all 19034
imp 19035 89
= 1002 861
imp 18222 1990
imp 19038 89
imp 19039 89
imp 19037 19040
imp 19041 89
imp 19042 89
all 19043
imp 19044 89
imp 19045 89
all 19046
imp 19047 89
imp 19048 89
all 19049
imp 19050 89
imp 19051 89
all 19052
imp 19053 89
imp 19036 19054
imp 19055 89
imp 19032 19056
imp 19057 89
spec 1422 6 4695
subst 19058 0 1 18370 19059
mp 19026 19027 19060
intro 19061
mp 18246 4695 19062
intro 19063
mp 192 18970 19064
intro 19065
dne 19066
gen 19067
intro 19068
gen 19069
mp 18249 18381 19070
mp 2152 18187 19071
intro 19072
imp 6070 89
= 17 112
imp 19075 89
imp 8419 89
imp 19077 6485
imp 707 19078
spec 210 17 4695
spec 19079 112 19080
mp 1880 19081 12415
subst 5386 17 112 4695 5388
mp 6070 4695 19083
intro 19084
mp 19076 19082 19085
imp 1758 18605
imp 1724 18617
imp 19088 89
imp 19089 89
imp 1795 19090
imp 19091 89
imp 19092 89
imp 1760 19093
imp 19094 89
imp 19095 89
all 19096
imp 19097 89
imp 19098 89
all 19099
imp 19100 89
imp 19101 89
all 19102
imp 19103 89
imp 19104 89
all 19105
imp 19106 89
imp 639 19107
imp 19108 89
imp 19087 19109
imp 19110 89
imp 1682 1571
imp 1613 6489
imp 19113 89
imp 19114 89
imp 1689 19115
imp 19116 89
imp 19117 89
all 19118
imp 19119 89
imp 19120 89
all 19121
imp 19122 89
imp 19123 89
all 19124
imp 19125 89
imp 19126 89
all 19127
imp 19128 89
imp 1687 19129
imp 19130 89
imp 19112 19131
imp 19132 89
+ 633 5
= 19134 274
imp 3334 3976
imp 3364 15741
imp 19137 89
imp 19138 89
imp 3340 19139
imp 19140 89
imp 19141 89
all 19142
imp 19143 89
imp 19144 89
all 19145
imp 19146 89
imp 19147 89
all 19148
imp 19149 89
imp 19150 89
all 19151
imp 19152 89
imp 3339 19153
imp 19154 89
imp 19136 19155
imp 19156 89
= 3330 635
imp 19158 89
all 19159
imp 19160 89
imp 19161 191
= 1012 584
imp 19163 89
all 19164
imp 19165 89
= 6649 795
imp 3364 9655
imp 19168 89
imp 19169 89
imp 19167 19170
imp 19171 89
imp 19172 89
all 19173
imp 19174 89
imp 19175 89
all 19176
imp 19177 89
imp 19178 89
all 19179
imp 19180 89
imp 19181 89
all 19182
imp 19183 89
imp 19166 19184
imp 19185 89
imp 19162 19186
imp 19187 89
= 113 0
imp 12132 19189
* 59 13759
= 19191 17
imp 19192 89
imp 1109 19193
imp 19194 89
imp 19195 89
imp 6674 19196
imp 19197 89
imp 19198 89
imp 12162 19199
imp 19200 89
imp 19201 89
imp 12138 19202
imp 19203 89
imp 19204 89
all 19205
imp 19206 89
imp 19207 89
all 19208
imp 19209 89
imp 19210 89
all 19211
imp 19212 89
imp 19213 89
all 19214
imp 19215 89
imp 12137 19216
imp 19217 89
imp 19190 19218
imp 19219 89
imp 19188 19220
imp 19157 19221
imp 19135 19222
+ 635 17
= 19224 584
= 1207 861
imp 19226 89
all 19227
imp 19228 89
imp 19229 191
= 3330 591
imp 19231 89
all 19232
imp 19233 89
= 3486 1004
imp 1257 9751
imp 19236 89
imp 19237 89
imp 19235 19238
imp 19239 89
imp 19240 89
all 19241
imp 19242 89
imp 19243 89
all 19244
imp 19245 89
imp 19246 89
all 19247
imp 19248 89
imp 19249 89
all 19250
imp 19251 89
imp 19234 19252
imp 19253 89
imp 19230 19254
imp 19255 89
= 12216 861
imp 19257 89
all 19258
imp 19259 89
imp 19260 216
= 3330 1048
imp 19262 89
all 19263
imp 19264 89
= 3486 1621
imp 3523 1802
imp 19267 89
imp 19268 89
imp 12246 19269
imp 19270 89
imp 19271 89
imp 19266 19272
imp 19273 89
imp 19274 89
all 19275
imp 19276 89
imp 19277 89
all 19278
imp 19279 89
imp 19280 89
all 19281
imp 19282 89
imp 19283 89
all 19284
imp 19285 89
imp 19265 19286
imp 19287 89
imp 19261 19288
imp 19289 89
imp 19256 19290
imp 10477 19291
imp 19225 19292
all 19293
= 16685 591
= 4053 1048
imp 19296 89
all 19297
imp 19298 89
imp 19299 191
= 1207 762
imp 19301 89
all 19302
imp 19303 89
= 9191 1145
imp 4100 9305
imp 19306 89
imp 19307 89
imp 19305 19308
imp 19309 89
imp 19310 89
all 19311
imp 19312 89
imp 19313 89
all 19314
imp 19315 89
imp 19316 89
all 19317
imp 19318 89
imp 19319 89
all 19320
imp 19321 89
imp 19304 19322
imp 19323 89
imp 19300 19324
imp 19325 89
= 18910 1048
imp 19327 89
all 19328
imp 19329 89
imp 19330 216
= 1207 1013
imp 19332 89
all 19333
imp 19334 89
= 9191 1586
imp 9227 1802
imp 19337 89
imp 19338 89
imp 13448 19339
imp 19340 89
imp 19341 89
imp 19336 19342
imp 19343 89
imp 19344 89
all 19345
imp 19346 89
imp 19347 89
all 19348
imp 19349 89
imp 19350 89
all 19351
imp 19352 89
imp 19353 89
all 19354
imp 19355 89
imp 19335 19356
imp 19357 89
imp 19331 19358
imp 19359 89
imp 19326 19360
imp 16416 19361
imp 19295 19362
all 19363
all 19364
= 1565 762
= 4267 127
imp 19367 89
all 19368
imp 19369 89
imp 19370 1571
= 1577 1266
imp 4315 1657
imp 19373 89
imp 19374 89
imp 19372 19375
imp 19376 89
imp 19377 89
all 19378
imp 19379 89
imp 19380 89
all 19381
imp 19382 89
imp 19383 89
all 19384
imp 19385 89
imp 19386 89
all 19387
imp 19388 89
imp 4592 19389
imp 19390 89
imp 19371 19391
imp 19392 89
= 4267 633
imp 19394 89
all 19395
imp 19396 89
imp 19397 191
= 634 795
imp 19399 89
all 19400
imp 19401 89
= 1688 1266
imp 4315 1731
imp 19404 89
imp 19405 89
imp 19403 19406
imp 19407 89
imp 19408 89
all 19409
imp 19410 89
imp 19411 89
all 19412
imp 19413 89
imp 19414 89
all 19415
imp 19416 89
imp 19417 89
all 19418
imp 19419 89
imp 19402 19420
imp 19421 89
imp 19398 19422
imp 19423 89
= 13037 633
imp 19425 89
all 19426
imp 19427 89
imp 19428 216
= 634 1153
imp 19430 89
all 19431
imp 19432 89
= 1688 1267
imp 13072 1805
imp 19435 89
imp 19436 89
imp 19434 19437
imp 19438 89
imp 19439 89
all 19440
imp 19441 89
imp 19442 89
all 19443
imp 19444 89
imp 19445 89
all 19446
imp 19447 89
imp 19448 89
all 19449
imp 19450 89
imp 19433 19451
imp 19452 89
imp 19429 19453
imp 19454 89
imp 19424 19455
imp 19393 19456
imp 19366 19457
all 19458
all 19459
all 19460
spec 1833 127 4695
spec 19461 112 19462
spec 19365 1 19463
spec 19294 17 19464
spec 19223 5 19465
mp 2018 19466 4695
mp 12079 19467 4695
mp 19133 19468 4695
mp 19111 4695 19469
intro 19470
gen 19471
mp 2020 19086 19472
intro 19473
dne 19474
mp 2141 4695 19475
intro 19476
= 1 18
= 13 51
= 737 112
imp 19480 89
all 19481
imp 19482 89
imp 19483 1341
= 113 112
imp 19485 89
all 19486
imp 19487 89
= 1881 584
imp 1930 1398
imp 19490 89
imp 19491 89
imp 1180 19492
imp 19493 89
imp 19494 89
imp 19489 19495
imp 19496 89
imp 19497 89
all 19498
imp 19499 89
imp 19500 89
all 19501
imp 19502 89
imp 19503 89
all 19504
imp 19505 89
imp 19506 89
all 19507
imp 19508 89
imp 19488 19509
imp 19510 89
imp 19484 19511
imp 19512 89
imp 19483 1571
imp 1180 1933
imp 19515 89
imp 19516 89
imp 19489 19517
imp 19518 89
imp 19519 89
all 19520
imp 19521 89
imp 19522 89
all 19523
imp 19524 89
imp 19525 89
all 19526
imp 19527 89
imp 19528 89
all 19529
imp 19530 89
imp 19488 19531
imp 19532 89
imp 19514 19533
imp 19534 89
= 634 127
imp 19536 89
all 19537
imp 19538 89
imp 19539 2655
imp 5385 89
all 19541
imp 19542 89
= 1577 591
imp 1906 2666
imp 19545 89
imp 19546 89
imp 19544 19547
imp 19548 89
imp 19549 89
all 19550
imp 19551 89
imp 19552 89
all 19553
imp 19554 89
imp 19555 89
all 19556
imp 19557 89
imp 19558 89
all 19559
imp 19560 89
imp 19543 19561
imp 19562 89
imp 19540 19563
imp 19564 89
imp 19539 191
imp 1906 2543
imp 19567 89
imp 19568 89
imp 19544 19569
imp 19570 89
imp 19571 89
all 19572
imp 19573 89
imp 19574 89
all 19575
imp 19576 89
imp 19577 89
all 19578
imp 19579 89
imp 19580 89
all 19581
imp 19582 89
imp 19543 19583
imp 19584 89
imp 19566 19585
imp 19586 89
imp 19587 8211
imp 19565 19588
imp 5361 1571
= 2248 274
imp 19591 89
all 19592
imp 19593 89
= 2253 762
imp 1613 2281
imp 19596 89
imp 19597 89
imp 19595 19598
imp 19599 89
imp 19600 89
all 19601
imp 19602 89
imp 19603 89
all 19604
imp 19605 89
imp 19606 89
all 19607
imp 19608 89
imp 19609 89
all 19610
imp 19611 89
imp 19594 19612
imp 19613 89
imp 19590 19614
imp 19615 89
imp 5361 191
imp 1613 2914
imp 19618 89
imp 19619 89
imp 19595 19620
imp 19621 89
imp 19622 89
all 19623
imp 19624 89
imp 19625 89
all 19626
imp 19627 89
imp 19628 89
all 19629
imp 19630 89
imp 19631 89
all 19632
imp 19633 89
imp 19594 19634
imp 19635 89
imp 19617 19636
imp 19637 89
imp 19638 104
imp 19616 19639
all 19640
imp 9870 1571
= 113 584
imp 19643 89
all 19644
imp 19645 89
= 1881 795
imp 3364 1933
imp 19648 89
imp 19649 89
imp 19647 19650
imp 19651 89
imp 19652 89
all 19653
imp 19654 89
imp 19655 89
all 19656
imp 19657 89
imp 19658 89
all 19659
imp 19660 89
imp 19661 89
all 19662
imp 19663 89
imp 19646 19664
imp 19665 89
imp 19642 19666
imp 19667 89
imp 9870 191
imp 3364 1958
imp 19670 89
imp 19671 89
imp 19647 19672
imp 19673 89
imp 19674 89
all 19675
imp 19676 89
imp 19677 89
all 19678
imp 19679 89
imp 19680 89
all 19681
imp 19682 89
imp 19683 89
all 19684
imp 19685 89
imp 19646 19686
imp 19687 89
imp 19669 19688
imp 19689 89
imp 19690 104
imp 19668 19691
all 19692
all 19693
spec 1984 17 4695
spec 19694 17 19695
spec 19641 5 19696
spec 19589 51 19697
subst 2687 112 17 4695 4695
mp 19535 19698 19699
spec 2011 17 4695
mp 19513 19700 19701
subst 14774 5 51 19702 14813
= 231 51
imp 1752 191
imp 1682 19705
spec 14806 168 14807
spec 19706 1 19707
subst 10455 112 17 4695 10722
spec 92 168 4695
subst 6480 17 112 19709 19710
mp 2016 19708 19711
mp 2082 19712 4695
subst 8215 1 0 19713 8252
subst 19704 0 1 19714 4742
subst 19479 51 5 19703 19715
refl 8
law 19717
subst 19478 8 51 19716 19718
imp 6480 1341
imp 1724 1398
imp 19721 89
imp 19722 89
imp 1368 19723
imp 19724 89
imp 19725 89
imp 6486 19726
imp 19727 89
imp 19728 89
all 19729
imp 19730 89
imp 19731 89
all 19732
imp 19733 89
imp 19734 89
all 19735
imp 19736 89
imp 19737 89
all 19738
imp 19739 89
imp 6485 19740
imp 19741 89
imp 19720 19742
imp 19743 89
= 373 193
subst 19745 17 112 19709 12314
spec 2011 168 4695
subst 19744 168 373 19746 19747
subst 12101 51 8 19719 19748
mp 2141 4695 19749
intro 19750
mp 19074 19477 19751
intro 19752
dne 19753
mp 2141 4695 19754
intro 19755
= 13 0
= 2 0
= 113 373
imp 19759 89
all 19760
imp 19761 89
imp 707 6648
imp 1570 19763
spec 7093 17 7096
spec 19764 168 19765
mp 1875 19766 4695
spec 102 17 4695
mp 19762 19767 19768
mp 2016 19708 19769
mp 2082 19770 4695
subst 8215 1 0 19771 8252
add0 0
law 19773
subst 19758 0 1 19772 19774
subst 19757 0 5 14814 19775
subst 19478 8 0 19776 19718
imp 12281 1000
imp 1795 1118
imp 19779 89
imp 19780 89
imp 12287 19781
imp 19782 89
imp 19783 89
all 19784
imp 19785 89
imp 19786 89
all 19787
imp 19788 89
imp 19789 89
all 19790
imp 19791 89
imp 19792 89
all 19793
imp 19794 89
imp 12286 19795
imp 19796 89
imp 19778 19797
imp 19798 89
imp 12281 19799
spec 1141 373 4695
spec 19800 168 19801
mp 2087 19802 14863
subst 12101 0 8 19777 19803
mp 2141 4695 19804
intro 19805
mp 12410 19756 19806
intro 19807
dne 19808
intro 19809
intro 19810
gen 19811
gen 19812
gen 19813
gen 19814
mp 2147 19073 19815
intro 19816
= 169 17
imp 19818 89
all 19819
imp 19820 89
imp 19821 1341
= 25 17
imp 19823 89
all 19824
imp 19825 89
= 1143 274
imp 1204 1398
imp 19828 89
imp 19829 89
imp 1040 19830
imp 19831 89
imp 19832 89
imp 19827 19833
imp 19834 89
imp 19835 89
all 19836
imp 19837 89
imp 19838 89
all 19839
imp 19840 89
imp 19841 89
all 19842
imp 19843 89
imp 19844 89
all 19845
imp 19846 89
imp 19826 19847
imp 19848 89
imp 19822 19849
imp 19850 89
* 52 51
= 19852 1
= 8476 5
= 10024 17
= 1393 5
imp 19856 19513
imp 1451 19857
imp 1547 19858
imp 1547 19859
imp 19855 19860
= 9116 112
imp 19539 1341
imp 1648 1398
imp 19864 89
imp 19865 89
imp 1906 19866
imp 19867 89
imp 19868 89
imp 19544 19869
imp 19870 89
imp 19871 89
all 19872
imp 19873 89
imp 19874 89
all 19875
imp 19876 89
imp 19877 89
all 19878
imp 19879 89
imp 19880 89
all 19881
imp 19882 89
imp 19543 19883
imp 19884 89
imp 19863 19885
imp 19886 89
imp 1394 19887
imp 1451 19888
imp 2226 19889
imp 18041 19890
imp 19862 19891
all 19892
= 2958 127
imp 5361 1341
imp 2278 1398
imp 19896 89
imp 19897 89
imp 1613 19898
imp 19899 89
imp 19900 89
imp 19595 19901
imp 19902 89
imp 19903 89
all 19904
imp 19905 89
imp 19906 89
all 19907
imp 19908 89
imp 19909 89
all 19910
imp 19911 89
imp 19912 89
all 19913
imp 19914 89
imp 19594 19915
imp 19916 89
imp 19895 19917
imp 19918 89
imp 1394 19919
imp 1451 19920
imp 1075 19921
imp 1368 19922
imp 19894 19923
all 19924
all 19925
= 3330 584
imp 19927 89
all 19928
imp 19929 89
imp 19930 1341
= 1219 795
imp 1294 1398
imp 19933 89
imp 19934 89
imp 3364 19935
imp 19936 89
imp 19937 89
imp 19932 19938
imp 19939 89
imp 19940 89
all 19941
imp 19942 89
imp 19943 89
all 19944
imp 19945 89
imp 19946 89
all 19947
imp 19948 89
imp 19949 89
all 19950
imp 19951 89
imp 7523 19952
imp 19953 89
imp 19931 19954
imp 19955 89
imp 1394 19956
imp 1109 19957
imp 1204 19958
imp 1040 19959
imp 19827 19960
all 19961
all 19962
all 19963
= 1207 591
imp 19965 89
all 19966
imp 19967 89
imp 19968 1212
= 2756 591
imp 19970 89
all 19971
imp 19972 89
= 2761 1004
imp 2786 1300
imp 19975 89
imp 19976 89
imp 1257 19977
imp 19978 89
imp 19979 89
imp 19974 19980
imp 19981 89
imp 19982 89
all 19983
imp 19984 89
imp 19985 89
all 19986
imp 19987 89
imp 19988 89
all 19989
imp 19990 89
imp 19991 89
all 19992
imp 19993 89
imp 19973 19994
imp 19995 89
imp 19969 19996
imp 19997 89
imp 1206 19998
imp 1109 19999
imp 1930 20000
imp 1180 20001
imp 19489 20002
all 20003
all 20004
all 20005
all 20006
imp 16279 1212
imp 4100 1303
imp 20009 89
imp 20010 89
imp 16285 20011
imp 20012 89
imp 20013 89
all 20014
imp 20015 89
imp 20016 89
all 20017
imp 20018 89
imp 20019 89
all 20020
imp 20021 89
imp 20022 89
all 20023
imp 20024 89
imp 16284 20025
imp 20026 89
imp 20008 20027
imp 20028 89
imp 1206 20029
imp 1109 20030
imp 1204 20031
imp 1906 20032
imp 18419 20033
all 20034
all 20035
all 20036
all 20037
all 20038
spec 1335 5 4695
spec 20039 5 20040
spec 20007 51 20041
spec 19964 0 20042
spec 19926 1 20043
spec 19893 1 20044
spec 19861 51 20045
add0 5
law 20047
mp 19854 20046 20048
mp 952 20049 4695
mp 952 20050 4695
mp 938 20051 4695
* 10811 51
= 20053 1
= 20053 52
refl 19852
law 20056
subst 20055 52 1 11249 20057
subst 20054 52 1 11249 20058
mp 19853 20052 20059
mp 19851 4695 20060
intro 20061
gen 20062
mp 987 17974 20063
intro 20064
dne 20065
gen 20066
mp 2012 19817 20067
intro 20068
= 127 112
= 274 127
= 584 274
* 584 193
* 274 193
= 20073 20074
* 591 193
= 20076 20073
= 591 584
imp 20077 20078
* 762 193
= 20080 221
= 762 5
imp 20081 20082
all 20083
spec 229 584 4695
spec 20084 274 20085
spec 20079 1 20086
= 10863 7106
* 591 421
= 20089 1
* 274 69
* 69 274
* 421 584
= 20093 1
* 584 421
= 1 20095
= 20095 1
= 20095 7106
refl 20091
law 20099
subst 20098 69 8445 10764 20100
subst 20097 12578 12564 12735 20101
subst 20096 20091 12564 20102 20100
= 20093 7107
refl 20092
law 20105
subst 20104 69 8445 10764 20106
subst 20094 12823 12564 12869 20107
subst 20094 12564 20091 20103 20108
= 1 20093
imp 5543 13042
imp 5102 13078
imp 20112 89
imp 20113 89
imp 4315 20114
imp 20115 89
imp 20116 89
imp 5549 20117
imp 20118 89
imp 20119 89
all 20120
imp 20121 89
imp 20122 89
all 20123
imp 20124 89
imp 20125 89
all 20126
imp 20127 89
imp 20128 89
all 20129
imp 20130 89
imp 5548 20131
imp 20132 89
imp 20111 20133
imp 20134 89
imp 6103 13108
imp 5220 13144
imp 20137 89
imp 20138 89
imp 4510 20139
imp 20140 89
imp 20141 89
imp 6109 20142
imp 20143 89
imp 20144 89
all 20145
imp 20146 89
imp 20147 89
all 20148
imp 20149 89
imp 20150 89
all 20151
imp 20152 89
imp 20153 89
all 20154
imp 20155 89
imp 6108 20156
imp 20157 89
imp 20136 20158
imp 20159 89
* 328 584
= 20161 127
imp 12427 20162
imp 13862 20163
imp 14055 20164
imp 14031 20165
imp 20160 20166
imp 6154 13211
imp 6186 13258
imp 20169 89
imp 20170 89
imp 4654 20171
imp 20172 89
imp 20173 89
imp 6162 20174
imp 20175 89
imp 20176 89
all 20177
imp 20178 89
imp 20179 89
all 20180
imp 20181 89
imp 20182 89
all 20183
imp 20184 89
imp 20185 89
all 20186
imp 20187 89
imp 6160 20188
imp 20189 89
imp 20168 20190
imp 20191 89
= 13312 274
imp 11962 20193
imp 1294 20194
imp 14112 20195
imp 14088 20196
imp 20192 20197
all 20198
imp 10524 13325
imp 10556 13398
imp 20201 89
imp 20202 89
imp 6273 20203
imp 20204 89
imp 20205 89
imp 10532 20206
imp 20207 89
imp 20208 89
all 20209
imp 20210 89
imp 20211 89
all 20212
imp 20213 89
imp 20214 89
all 20215
imp 20216 89
imp 20217 89
all 20218
imp 20219 89
imp 10530 20220
imp 20221 89
imp 20200 20222
imp 20223 89
imp 2786 13449
imp 4100 20225
imp 14146 20226
imp 20224 20227
all 20228
all 20229
imp 14157 13461
imp 14190 13534
imp 20232 89
imp 20233 89
imp 10643 20234
imp 20235 89
imp 20236 89
imp 14166 20237
imp 20238 89
imp 20239 89
all 20240
imp 20241 89
imp 20242 89
all 20243
imp 20244 89
imp 20245 89
all 20246
imp 20247 89
imp 20248 89
all 20249
imp 20250 89
imp 14164 20251
imp 20252 89
imp 20231 20253
imp 20254 89
imp 5102 13559
imp 4315 20256
imp 5549 20257
imp 20255 20258
all 20259
all 20260
all 20261
spec 14331 274 14408
spec 20262 127 20263
spec 20230 112 20264
spec 20199 17 20265
spec 20167 5 20266
mp 20135 20267 4695
mp 13980 20268 4695
mp 13862 20269 4695
mp 1906 20270 4695
mp 1075 20271 4695
subst 20110 20092 112 20272 20106
subst 6071 20092 20091 20109 20273
subst 14541 112 20091 20274 14418
subst 10768 10758 10726 14542 10766
= 20089 10863
* 584 69
refl 20278
law 20279
subst 20277 69 8445 10764 20280
subst 20090 10850 10726 10900 20281
subst 20090 10726 10758 20276 20282
subst 20090 10758 20091 20275 20283
subst 20088 69 193 4695 20284
mp 20075 20087 20285
mp 20072 4695 20286
intro 20287
gen 20288
mp 12442 12523 20289
intro 20290
dne 20291
mp 20071 4695 20292
intro 20293
gen 20294
mp 6034 6035 20295
intro 20296
dne 20297
mp 20070 4695 20298
intro 20299
gen 20300
mp 12429 12430 20301
intro 20302
dne 20303
mp 6070 4695 20304
intro 20305
gen 20306
mp 12429 12430 20307
intro 20308
dne 20309
mp 37 4695 20310
intro 20311
gen 20312
mp 1879 12415 20313
intro 20314
dne 20315
mp 104 4695 20316
intro 20317
spec 14776 1 14808
mp 1875 20319 4695
mp 1979 20320 4695
subst 8215 1 0 20321 8252
subst 8211 0 1 20322 14811
mp 104 4695 20323
intro 20324
mp 12410 20318 20325
intro 20326
dne 20327
intro 20328
intro 20329
gen 20330
gen 20331
gen 20332
gen 20333
mp 1985 20069 20334
intro 20335
mp 1842 4695 4695
intro 20337
intro 20338
mp 1865 4695 20339
intro 20340
dne 20341
mp 1841 20342 4695
intro 20343
intro 20344
gen 20345
gen 20346
gen 20347
mp 1871 20336 20348
intro 20349
imp 1478 235
all 20351
imp 1836 20352
all 20353
imp 1451 235
all 20355
ind 1836
spec 1453 1 4695
mp 1451 20358 4695
subst 8215 1 51 20359 8252
spec 314 0 4695
subst 235 51 1 20360 20361
intro 20362
gen 20363
mp 20356 20357 20364
imp 6448 2452
imp 20366 89
imp 20367 89
imp 254 20368
imp 20369 89
imp 20370 89
all 20371
imp 20372 89
imp 20373 89
all 20374
imp 20375 89
= 5 378
imp 20377 89
imp 1109 20378
imp 20379 89
imp 20380 89
all 20381
imp 20382 89
imp 20376 20383
spec 1522 5 4695
spec 20384 1 20385
mp 1478 20386 4695
subst 14774 5 1513 4695 14813
= 231 373
imp 20389 89
all 20390
imp 20391 89
= 231 633
imp 20393 89
all 20394
imp 20395 89
= 231 640
imp 20397 89
all 20398
imp 20399 89
imp 235 20400
imp 20396 20401
spec 326 168 4695
spec 20402 1 20403
mp 20392 20404 9838
imp 1109 235
spec 20406 1 4695
mp 1512 20407 4695
mp 235 20405 20408
subst 235 1513 5 20388 20409
intro 20410
mp 1514 4695 4695
intro 20412
intro 20413
mp 1516 4695 20414
intro 20415
dne 20416
mp 1514 20411 20417
intro 20418
mp 1512 4695 4695
intro 20420
intro 20421
mp 1516 4695 20422
intro 20423
dne 20424
mp 1512 20419 20425
intro 20426
mp 1517 20427 4695
mp 319 4695 20428
intro 20429
gen 20430
mp 1519 20387 20431
intro 20432
dne 20433
intro 20434
gen 20435
intro 20436
gen 20437
mp 20354 20365 20438
mp 1837 20350 20439
intro 20440
imp 12132 18605
imp 6674 18617
imp 20443 89
imp 20444 89
imp 12162 20445
imp 20446 89
imp 20447 89
imp 12138 20448
imp 20449 89
imp 20450 89
all 20451
imp 20452 89
imp 20453 89
all 20454
imp 20455 89
imp 20456 89
all 20457
imp 20458 89
imp 20459 89
all 20460
imp 20461 89
imp 12137 20462
imp 20463 89
imp 20442 20464
imp 20465 89
imp 19260 8410
* 59 2739
= 20468 17
imp 20469 89
imp 1109 20470
imp 20471 89
imp 20472 89
imp 3523 20473
imp 20474 89
imp 20475 89
imp 12246 20476
imp 20477 89
imp 20478 89
imp 19266 20479
imp 20480 89
imp 20481 89
all 20482
imp 20483 89
imp 20484 89
all 20485
imp 20486 89
imp 20487 89
all 20488
imp 20489 89
imp 20490 89
all 20491
imp 20492 89
imp 19265 20493
imp 20494 89
imp 20467 20495
imp 20496 89
imp 19330 9141
* 59 2734
= 20499 17
imp 20500 89
imp 1109 20501
imp 20502 89
imp 20503 89
imp 9227 20504
imp 20505 89
imp 20506 89
imp 13448 20507
imp 20508 89
imp 20509 89
imp 19336 20510
imp 20511 89
imp 20512 89
all 20513
imp 20514 89
imp 20515 89
all 20516
imp 20517 89
imp 20518 89
all 20519
imp 20520 89
imp 20521 89
all 20522
imp 20523 89
imp 19335 20524
imp 20525 89
imp 20498 20526
imp 20527 89
* 635 1
* 1083 20529
* 20530 1002
= 20531 12558
s 12555
+ 20533 1
= 20534 7178
imp 20535 89
all 20536
imp 20537 89
+ 7183 12555
= 17 20539
imp 20540 89
all 20541
imp 20542 89
imp 20543 89
imp 20538 20544
imp 20545 89
imp 20546 89
imp 9148 20547
imp 20548 89
imp 20549 89
imp 254 20550
imp 20551 89
imp 20552 89
all 20553
imp 20554 89
imp 20555 89
all 20556
imp 20557 89
s 12556
+ 20559 1
= 20560 2033
imp 20561 89
all 20562
imp 20563 89
+ 2038 12556
= 17 20565
imp 20566 89
all 20567
imp 20568 89
imp 20569 89
imp 20564 20570
imp 20571 89
imp 20572 89
imp 2030 20573
imp 20574 89
imp 20575 89
imp 254 20576
imp 20577 89
imp 20578 89
all 20579
imp 20580 89
imp 20581 89
all 20582
imp 20583 89
+ 861 635
= 20585 1048
+ 1048 861
= 20587 1013
imp 2030 7237
imp 20589 89
imp 20590 89
imp 254 20591
imp 20592 89
imp 20593 89
all 20594
imp 20595 89
imp 20596 89
all 20597
imp 20598 89
* 12558 1
* 20600 1796
= 20601 12555
= 1796 0
imp 13041 20603
* 59 6994
= 20605 17
imp 20606 89
imp 1109 20607
imp 20608 89
imp 20609 89
imp 7829 20610
imp 20611 89
imp 20612 89
imp 13072 20613
imp 20614 89
imp 20615 89
imp 13048 20616
imp 20617 89
imp 20618 89
all 20619
imp 20620 89
imp 20621 89
all 20622
imp 20623 89
imp 20624 89
all 20625
imp 20626 89
imp 20627 89
all 20628
imp 20629 89
imp 13047 20630
imp 20631 89
imp 20604 20632
imp 20633 89
imp 20602 20634
imp 20599 20635
imp 13007 20636
imp 13034 20637
imp 20588 20638
+ 1013 1048
= 20640 1153
= 737 1699
imp 20642 89
all 20643
imp 20644 89
+ 1704 112
= 17 20646
imp 20647 89
all 20648
imp 20649 89
imp 20650 89
imp 20645 20651
imp 20652 89
imp 20653 89
imp 1696 20654
imp 20655 89
imp 20656 89
imp 254 20657
imp 20658 89
imp 20659 89
all 20660
imp 20661 89
imp 20662 89
all 20663
imp 20664 89
= 18612 12556
= 2227 0
imp 13107 20667
* 59 7619
= 20669 17
imp 20670 89
imp 1109 20671
imp 20672 89
imp 20673 89
imp 7931 20674
imp 20675 89
imp 20676 89
imp 13138 20677
imp 20678 89
imp 20679 89
imp 13114 20680
imp 20681 89
imp 20682 89
all 20683
imp 20684 89
imp 20685 89
all 20686
imp 20687 89
imp 20688 89
all 20689
imp 20690 89
imp 20691 89
all 20692
imp 20693 89
imp 13113 20694
imp 20695 89
imp 20668 20696
imp 20697 89
imp 20666 20698
imp 20665 20699
imp 6674 20700
imp 13197 20701
imp 20641 20702
all 20703
+ 1153 1013
= 20705 1621
= 737 1770
imp 20707 89
all 20708
imp 20709 89
+ 1775 112
= 17 20711
imp 20712 89
all 20713
imp 20714 89
imp 20715 89
imp 20710 20716
imp 20717 89
imp 20718 89
imp 1767 20719
imp 20720 89
imp 20721 89
imp 254 20722
imp 20723 89
imp 20724 89
all 20725
imp 20726 89
imp 20727 89
all 20728
imp 20729 89
= 2739 0
imp 13210 20731
* 59 7652
= 20733 17
imp 20734 89
imp 1109 20735
imp 20736 89
imp 20737 89
imp 8037 20738
imp 20739 89
imp 20740 89
imp 13252 20741
imp 20742 89
imp 20743 89
imp 13217 20744
imp 20745 89
imp 20746 89
all 20747
imp 20748 89
imp 20749 89
all 20750
imp 20751 89
imp 20752 89
all 20753
imp 20754 89
imp 20755 89
all 20756
imp 20757 89
imp 13216 20758
imp 20759 89
imp 20732 20760
imp 20761 89
imp 20469 20762
imp 20730 20763
imp 3523 20764
imp 12246 20765
imp 20706 20766
all 20767
all 20768
= 2734 0
imp 13324 20770
* 59 9624
= 20772 17
imp 20773 89
imp 1109 20774
imp 20775 89
imp 20776 89
imp 13392 20777
imp 20778 89
imp 20779 89
imp 13368 20780
imp 20781 89
imp 20782 89
imp 13332 20783
imp 20784 89
imp 20785 89
all 20786
imp 20787 89
imp 20788 89
all 20789
imp 20790 89
imp 20791 89
all 20792
imp 20793 89
imp 20794 89
all 20795
imp 20796 89
imp 13330 20797
imp 20798 89
imp 20771 20799
imp 20800 89
imp 20500 20801
imp 1109 20802
imp 9227 20803
imp 13448 20804
imp 19336 20805
all 20806
all 20807
all 20808
imp 13460 1212
imp 13528 1300
imp 20811 89
imp 20812 89
imp 13504 20813
imp 20814 89
imp 20815 89
imp 13468 20816
imp 20817 89
imp 20818 89
all 20819
imp 20820 89
imp 20821 89
all 20822
imp 20823 89
imp 20824 89
all 20825
imp 20826 89
imp 20827 89
all 20828
imp 20829 89
imp 13466 20830
imp 20831 89
imp 20810 20832
imp 20833 89
imp 1206 20834
imp 1109 20835
imp 7829 20836
imp 13072 20837
imp 13048 20838
all 20839
all 20840
all 20841
all 20842
= 1143 1230
= 13567 584
imp 20845 89
all 20846
imp 20847 89
imp 20848 1212
= 1214 3488
imp 20850 89
all 20851
imp 20852 89
= 1219 4627
imp 13615 1303
imp 20855 89
imp 20856 89
imp 20854 20857
imp 20858 89
imp 20859 89
all 20860
imp 20861 89
imp 20862 89
all 20863
imp 20864 89
imp 20865 89
all 20866
imp 20867 89
imp 20868 89
all 20869
imp 20870 89
imp 20853 20871
imp 20872 89
imp 20849 20873
imp 20874 89
imp 1206 20875
imp 1109 20876
imp 1204 20877
imp 13138 20878
imp 20844 20879
all 20880
all 20881
all 20882
all 20883
all 20884
spec 1335 1048 4695
spec 20885 861 20886
spec 20843 1002 20887
spec 20809 635 20888
spec 20769 12558 20889
spec 20704 1083 20890
spec 20639 20529 20891
= 20587 1
+ 861 274
s 20894
+ 1048 584
s 20896
= 20897 193
refl 20895
law 20899
subst 20898 20894 591 4695 20900
+ 51 3677
+ 51 20902
= 1 20897
= 20897 1
+ 20902 51
+ 51 5003
+ 20907 51
= 20908 1
+ 3677 51
+ 51 20910
+ 5003 51
+ 51 20912
= 20913 231
= 20912 1
+ 274 10806
+ 584 231
+ 51 1214
= 20917 20918
+ 591 8
+ 5 2756
= 20920 20921
all 20922
spec 34 274 4695
spec 20923 51 20924
spec 20919 584 20925
+ 274 3060
+ 584 3062
= 20928 1214
refl 20927
law 20930
subst 20929 3060 10806 10836 20931
+ 584 2756
= 5009 20933
+ 7534 1
= 20935 20920
all 20936
spec 23 274 4695
spec 20937 584 20938
spec 20934 51 20939
subst 20915 20927 20916 20932 20940
subst 20915 20916 20902 20926 20941
refl 20911
law 20943
subst 20914 20910 20902 20942 20944
+ 20907 1
+ 51 5009
= 20946 20947
spec 4765 3677 4766
spec 20948 51 20949
subst 20909 20911 20903 20945 20950
s 20902
= 1 20908
+ 20902 0
s 20954
+ 20907 0
s 20956
= 20957 193
add0 20902
law 20959
refl 20955
law 20961
subst 20958 20954 20902 20960 20962
addS 20902 0
law 20964
subst 20909 20955 20952 20963 20965
refl 20906
law 20967
subst 20953 20906 20952 20966 20968
= 20896 1
+ 10806 274
+ 10808 584
= 20972 1
+ 51 2227
+ 51 2739
= 20975 231
spec 10834 274 10835
refl 20974
law 20978
subst 20976 2227 3677 20977 20979
+ 10808 1
+ 51 2756
= 20981 20982
spec 4765 584 4766
spec 20983 274 20984
subst 20973 20974 20902 20980 20985
= 20896 7453
= 1048 1
= 1 3062
= 3062 1
= 12792 193
add0 584
law 20992
refl 7460
law 20994
subst 20991 7459 584 20993 20995
addS 584 0
law 20997
subst 20990 7460 861 20996 20998
refl 3060
law 21000
subst 20989 3060 861 20999 21001
subst 20988 3060 10806 10836 21002
refl 20894
law 21004
subst 20987 861 10806 21003 21005
subst 20970 20971 20902 20986 21006
subst 20898 20894 20902 21007 20900
subst 20905 20952 20906 20969 21008
subst 20905 20906 20903 20951 21009
subst 20904 20895 20903 21010 20900
+ 10806 6009
+ 10808 10806
= 21013 1
+ 584 6009
+ 51 21015
+ 591 10806
+ 51 21017
= 21018 231
= 21017 1
+ 591 231
= 21021 20982
+ 762 8
+ 5 5072
= 21023 21024
all 21025
spec 34 584 4695
spec 21026 51 21027
spec 21022 274 21028
subst 21020 20974 20902 20980 21029
refl 21016
law 21031
subst 21019 21015 20902 21030 21032
spec 20983 6009 20984
subst 21014 21016 20903 21033 21034
+ 10806 635
+ 10808 861
= 21037 20981
refl 21036
law 21039
subst 21038 635 6009 7481 21040
+ 1 861
= 20587 21042
refl 20585
law 21044
subst 21043 861 10806 21003 21045
subst 20893 21036 21012 21041 21046
subst 20893 21012 20903 21035 21047
subst 20893 20903 20895 21011 21048
subst 20893 20895 1048 20901 21049
mp 20586 20892 21050
mp 13007 21051 13973
* 1621 112
s 21053
+ 21054 1
= 21055 1699
imp 21056 89
all 21057
imp 21058 89
+ 1704 21053
= 17 21060
imp 21061 89
all 21062
imp 21063 89
imp 21064 89
imp 21059 21065
imp 21066 89
imp 21067 89
imp 1696 21068
imp 21069 89
imp 21070 89
imp 254 21071
imp 21072 89
imp 21073 89
all 21074
imp 21075 89
imp 21076 89
all 21077
imp 21078 89
imp 12481 21079
spec 984 584 4695
spec 21080 5 21081
mp 1930 21082 4695
mp 20584 21052 21083
spec 11990 1 11991
mp 12427 21085 4695
mp 20558 21084 21086
* 12558 1083
* 21088 1796
= 21089 1
* 5 20529
* 21091 127
* 861 21092
* 1083 1
* 21094 112
* 635 21095
+ 21093 21096
* 17 1083
* 21098 274
* 1048 21099
* 12559 127
* 861 21101
+ 21100 21102
= 21103 1
+ 16955 10437
* 1048 112
+ 21106 10439
* 193 112
= 21107 21108
= 1 762
= 1 20896
subst 21111 20894 591 4695 21005
refl 591
law 21113
subst 21110 591 20894 21112 21114
= 21107 1
+ 11277 7204
+ 17 21117
+ 17 21118
* 20895 17
* 20897 112
= 1 21121
= 21121 1
* 20903 17
+ 51 20907
* 21125 112
= 21126 1
* 20902 17
+ 8444 21128
* 20907 112
+ 11386 21130
= 21131 1
+ 17 21128
+ 112 21130
= 21134 113
= 21130 1
* 3677 17
+ 8444 21137
* 5003 112
+ 11386 21139
= 21140 1
+ 17 21137
+ 112 21139
= 21143 113
= 21139 1
+ 11384 7063
+ 11387 7074
= 21147 1
+ 11277 7063
+ 11331 7074
+ 11331 1
= 21150 21151
refl 21149
law 21153
subst 21152 7063 7204 10866 21154
+ 1 7074
= 21147 21156
refl 21146
law 21158
subst 21157 11384 11277 11393 21159
subst 21148 21149 21117 21155 21160
* 5003 1
+ 7106 10863
= 21162 21163
spec 12746 584 12747
spec 21164 17 21165
subst 21145 21146 21117 21161 21166
refl 21142
law 21168
subst 21144 21137 21117 21167 21169
+ 1 21139
= 21140 21171
refl 21138
law 21173
subst 21172 8444 17 11399 21174
subst 21141 21142 21118 21170 21175
* 20907 1
+ 55 21162
= 21177 21178
spec 8456 3677 8457
spec 21179 17 21180
subst 21136 21138 21118 21176 21181
refl 21133
law 21183
subst 21135 21128 21118 21182 21184
+ 1 21130
= 21131 21186
refl 21129
law 21188
subst 21187 8444 17 11399 21189
subst 21132 21133 21119 21185 21190
* 21125 1
+ 55 21177
= 21192 21193
spec 8456 20902 8457
spec 21194 17 21195
subst 21127 21129 21119 21191 21196
= 21121 2401
refl 21120
law 21199
subst 21198 20895 20903 21010 21200
subst 21123 21124 21119 21197 21201
subst 21122 21120 21119 21202 21200
+ 17 7204
+ 21204 11329
+ 112 14429
+ 21206 11332
= 21207 1
+ 7204 11329
+ 17 21209
+ 14429 11332
+ 112 21211
= 21212 113
= 21211 1
+ 7204 11277
+ 17 21215
+ 14429 11331
+ 112 21217
= 21218 113
+ 14429 1
+ 1 14429
= 21220 21221
spec 15 7204 4695
spec 21222 11277 21223
refl 21216
law 21225
subst 21219 21215 21117 21224 21226
+ 14429 113
+ 112 21220
= 21228 21229
* 127 762
+ 21231 8
+ 21231 1
+ 5 21233
= 21232 21234
all 21235
spec 34 7204 4695
spec 21236 17 21237
spec 21230 11277 21238
subst 21214 21216 21118 21227 21239
refl 21210
law 21241
subst 21213 21209 21118 21240 21242
+ 21206 1
= 21244 21229
spec 4929 7204 4930
spec 21245 11329 21246
subst 21208 21210 21119 21243 21247
+ 21204 10437
+ 21206 10439
= 21250 21244
refl 21249
law 21252
subst 21251 10437 11329 11414 21253
+ 1 10439
= 21107 21255
= 21106 1
* 10806 17
* 10808 112
= 21259 1
+ 8444 7063
+ 11386 7074
= 21262 1
+ 17 7063
+ 112 7074
= 21265 113
refl 21264
law 21267
subst 21266 7063 7204 10866 21268
= 21262 21156
refl 21261
law 21271
subst 21270 8444 17 11399 21272
subst 21263 21264 21204 21269 21273
spec 10913 17 10914
subst 21260 21261 21204 21274 21275
= 21106 2401
refl 16955
law 21278
subst 21277 861 10806 21003 21279
subst 21257 21258 21204 21276 21280
refl 21105
law 21282
subst 21256 16955 21204 21281 21283
subst 21116 21249 21205 21254 21284
subst 21116 21205 21119 21248 21285
subst 21116 21119 21120 21203 21286
subst 21109 20894 591 21115 21287
* 1048 1
+ 21289 21102
= 21290 21107
= 1 21099
= 3465 591
imp 5481 1212
imp 4100 19977
imp 21295 89
imp 21296 89
imp 5487 21297
imp 21298 89
imp 21299 89
all 21300
imp 21301 89
imp 21302 89
all 21303
imp 21304 89
imp 21305 89
all 21306
imp 21307 89
imp 21308 89
all 21309
imp 21310 89
imp 5486 21311
imp 21312 89
imp 21294 21313
imp 21314 89
= 3460 762
= 11301 112
imp 20599 21317
imp 1906 21318
imp 13862 21319
imp 21316 21320
imp 20135 21321
= 7776 795
= 2658 127
imp 20665 21324
imp 2278 21325
imp 14055 21326
imp 21323 21327
imp 20160 21328
all 21329
= 7771 1004
imp 20730 15568
imp 1294 21332
imp 1257 21333
imp 21331 21334
imp 20192 21335
all 21336
all 21337
imp 1109 1296
imp 2786 21339
imp 4100 21340
imp 5487 21341
imp 20224 21342
all 21343
all 21344
all 21345
imp 14157 1212
imp 14190 1300
imp 21348 89
imp 21349 89
imp 10643 21350
imp 21351 89
imp 21352 89
imp 14166 21353
imp 21354 89
imp 21355 89
all 21356
imp 21357 89
imp 21358 89
all 21359
imp 21360 89
imp 21361 89
all 21362
imp 21363 89
imp 21364 89
all 21365
imp 21366 89
imp 14164 21367
imp 21368 89
imp 21347 21369
imp 21370 89
imp 5102 1553
imp 4315 21372
imp 5549 21373
imp 21371 21374
all 21375
all 21376
all 21377
all 21378
= 14229 584
imp 21380 89
all 21381
imp 21382 89
imp 21383 1212
= 1214 1258
imp 21385 89
all 21386
imp 21387 89
= 1219 4280
imp 14275 1303
imp 21390 89
imp 21391 89
imp 21389 21392
imp 21393 89
imp 21394 89
all 21395
imp 21396 89
imp 21397 89
all 21398
imp 21399 89
imp 21400 89
all 21401
imp 21402 89
imp 21403 89
all 21404
imp 21405 89
imp 21388 21406
imp 21407 89
imp 21384 21408
imp 21409 89
= 1143 1229
imp 4510 1554
imp 21411 21412
imp 21410 21413
all 21414
all 21415
all 21416
all 21417
all 21418
spec 1563 591 4695
spec 21419 584 21420
spec 21379 127 21421
spec 21346 635 21422
spec 21338 17 21423
spec 21330 5 21424
spec 21322 20529 21425
mp 21315 21426 4695
= 3460 1
subst 21111 20894 20902 21007 21005
= 3460 2756
refl 3465
law 21431
subst 21430 635 6009 7481 21432
subst 21428 21015 20902 21030 21433
subst 21428 20902 20894 21429 21434
subst 21428 20894 591 4695 21435
mp 21293 21427 21436
mp 1906 21437 4695
mp 1930 21438 4695
mp 20558 21439 21086
refl 21092
law 21441
subst 21292 21092 17 21440 21442
* 861 1
+ 21106 21444
= 21445 21107
= 1 21101
= 20894 591
imp 19299 3976
imp 9227 15572
imp 21450 89
imp 21451 89
imp 4100 21452
imp 21453 89
imp 21454 89
imp 19305 21455
imp 21456 89
imp 21457 89
all 21458
imp 21459 89
imp 21460 89
all 21461
imp 21462 89
imp 21463 89
all 21464
imp 21465 89
imp 21466 89
all 21467
imp 21468 89
imp 19304 21469
imp 21470 89
imp 21449 21471
imp 21472 89
= 4267 1013
imp 21474 89
all 21475
imp 21476 89
imp 21477 1212
= 4053 795
imp 21479 89
all 21480
imp 21481 89
= 7793 1266
imp 7829 1300
imp 21484 89
imp 21485 89
imp 4315 21486
imp 21487 89
imp 21488 89
imp 21483 21489
imp 21490 89
imp 21491 89
all 21492
imp 21493 89
imp 21494 89
all 21495
imp 21496 89
imp 21497 89
all 21498
imp 21499 89
imp 21500 89
all 21501
imp 21502 89
imp 21482 21503
imp 21504 89
imp 21478 21505
imp 21506 89
= 20896 762
* 20600 127
= 21509 112
imp 11962 21510
imp 13007 21511
imp 13862 21512
imp 21508 21513
imp 21507 21514
= 4462 1153
imp 21516 89
all 21517
imp 21518 89
imp 21519 13042
= 4267 1004
imp 21521 89
all 21522
imp 21523 89
= 7895 1229
imp 7931 13078
imp 21526 89
imp 21527 89
imp 4510 21528
imp 21529 89
imp 21530 89
imp 21525 21531
imp 21532 89
imp 21533 89
all 21534
imp 21535 89
imp 21536 89
all 21537
imp 21538 89
imp 21539 89
all 21540
imp 21541 89
imp 21542 89
all 21543
imp 21544 89
imp 21524 21545
imp 21546 89
imp 21520 21547
imp 21548 89
+ 1013 591
= 21550 795
= 1649 127
imp 12481 21552
imp 6674 21553
imp 14055 21554
imp 21551 21555
imp 21549 21556
all 21557
= 4608 1621
imp 21559 89
all 21560
imp 21561 89
imp 21562 13108
= 4462 1145
imp 21564 89
all 21565
imp 21566 89
= 8001 1258
imp 8037 13144
imp 21569 89
imp 21570 89
imp 4654 21571
imp 21572 89
imp 21573 89
imp 21568 21574
imp 21575 89
imp 21576 89
all 21577
imp 21578 89
imp 21579 89
all 21580
imp 21581 89
imp 21582 89
all 21583
imp 21584 89
imp 21585 89
all 21586
imp 21587 89
imp 21567 21588
imp 21589 89
imp 21563 21590
imp 21591 89
+ 1153 762
= 21593 1004
imp 13942 2659
imp 3523 21595
imp 1257 21596
imp 21594 21597
imp 21592 21598
all 21599
all 21600
= 6227 1586
imp 21602 89
all 21603
imp 21604 89
imp 21605 13211
= 4608 1266
imp 21607 89
all 21608
imp 21609 89
= 13331 1221
imp 13392 13258
imp 21612 89
imp 21613 89
imp 6273 21614
imp 21615 89
imp 21616 89
imp 21611 21617
imp 21618 89
imp 21619 89
all 21620
imp 21621 89
imp 21622 89
all 21623
imp 21624 89
imp 21625 89
all 21626
imp 21627 89
imp 21628 89
all 21629
imp 21630 89
imp 21610 21631
imp 21632 89
imp 21606 21633
imp 21634 89
imp 1109 15568
imp 9227 21636
imp 4100 21637
imp 19305 21638
imp 21635 21639
all 21640
all 21641
all 21642
= 10597 1267
imp 21644 89
all 21645
imp 21646 89
imp 21647 1212
= 6227 1229
imp 21649 89
all 21650
imp 21651 89
= 13467 4066
imp 10643 20813
imp 21654 89
imp 21655 89
imp 21653 21656
imp 21657 89
imp 21658 89
all 21659
imp 21660 89
imp 21661 89
all 21662
imp 21663 89
imp 21664 89
all 21665
imp 21666 89
imp 21667 89
all 21668
imp 21669 89
imp 21652 21670
imp 21671 89
imp 21648 21672
imp 21673 89
imp 7829 1553
imp 4315 21675
imp 21483 21676
imp 21674 21677
all 21678
all 21679
all 21680
all 21681
spec 21419 861 21420
spec 21682 112 21683
spec 21643 274 21684
spec 21601 17 21685
spec 21558 1083 21686
spec 21515 1 21687
mp 21473 21688 4695
mp 21448 21689 4695
mp 1906 21690 4695
mp 20584 21691 21083
mp 12427 21692 4695
refl 21095
law 21694
subst 21447 21095 17 21693 21695
subst 21446 17 21095 21696 21283
subst 21291 17 21092 21443 21697
subst 21104 21105 12558 21288 21698
* 1 2464
* 5 869
* 1 21701
* 274 584
* 112 21703
* 5 21704
* 1 21705
* 5 11331
* 1 21707
* 5 127
* 1 21709
* 127 274
* 5 21711
* 1 21712
* 127 21703
* 5 21714
* 1 21715
* 5 16989
* 1 21717
+ 21716 21718
+ 21713 21719
+ 21710 21720
+ 21708 21721
+ 21706 21722
+ 21702 21723
+ 21700 21724
= 1 21103
+ 21706 21708
+ 21702 21727
+ 21700 21728
+ 21721 21729
* 17 21703
* 5 21731
* 584 591
* 274 21733
* 17 21734
* 5 21735
+ 21736 12567
+ 21732 21737
+ 12564 21738
* 5 16798
* 17 16989
* 5 21741
* 127 21733
* 17 21743
* 5 21744
* 127 591
* 17 21746
* 5 21747
+ 21745 21748
+ 21742 21749
+ 21740 21750
+ 21739 21751
= 21752 1
+ 21708 21720
+ 21706 21754
+ 21702 21755
+ 21700 21756
+ 21710 21757
+ 21748 21738
+ 21745 21759
+ 21742 21760
+ 21740 21761
+ 12564 21762
= 21763 1
+ 21710 21756
+ 21700 21765
+ 12564 21761
+ 21740 21767
+ 21740 1
= 21768 21769
= 21767 1
+ 21710 21755
+ 21702 21772
+ 12564 21760
+ 21742 21774
+ 21742 1
= 21775 21776
= 21774 1
+ 21710 21754
+ 21706 21779
+ 12564 21759
+ 21745 21781
+ 21745 1
= 21782 21783
+ 21748 1
+ 12564 21785
+ 12564 1
+ 21748 21787
= 21786 21788
+ 12586 8
+ 5 12588
= 21790 21791
all 21792
spec 34 21710 4695
spec 21793 21708 21794
spec 21789 21720 21795
refl 21780
law 21797
subst 21784 21779 21722 21796 21798
+ 12564 21783
+ 21745 21787
= 21800 21801
spec 21793 21706 21794
spec 21802 21754 21803
subst 21778 21780 21723 21799 21804
refl 21773
law 21806
subst 21777 21772 21723 21805 21807
+ 12564 21776
+ 21742 21787
= 21809 21810
spec 21793 21702 21794
spec 21811 21755 21812
subst 21771 21773 21724 21808 21813
refl 21766
law 21815
subst 21770 21765 21724 21814 21816
+ 12564 21769
+ 21740 21787
= 21818 21819
spec 21793 21700 21794
spec 21820 21756 21821
subst 21764 21766 21725 21817 21822
+ 21720 21729
+ 21710 21824
+ 21738 21751
+ 12564 21826
= 21827 21787
= 21826 1
+ 21708 21719
+ 21706 21830
+ 21702 21831
+ 21700 21832
+ 21713 21833
+ 21748 21737
+ 21745 21835
+ 21742 21836
+ 21740 21837
+ 21732 21838
= 21839 1
+ 21713 21832
+ 21700 21841
+ 21732 21837
+ 21740 21843
= 21844 21769
= 21843 1
+ 21713 21831
+ 21702 21847
+ 21732 21836
+ 21742 21849
= 21850 21776
= 21849 1
+ 21713 21830
+ 21706 21853
+ 21732 21835
+ 21745 21855
= 21856 21783
+ 21732 21785
+ 21732 1
+ 21748 21859
= 21858 21860
* 112 21733
* 17 21862
+ 21863 8
+ 21863 1
+ 5 21865
= 21864 21866
all 21867
spec 34 21713 4695
spec 21868 21708 21869
spec 21861 21719 21870
refl 21854
law 21872
subst 21857 21853 21754 21871 21873
+ 21732 21783
+ 21745 21859
= 21875 21876
spec 21868 21706 21869
spec 21877 21830 21878
subst 21852 21854 21755 21874 21879
refl 21848
law 21881
subst 21851 21847 21755 21880 21882
+ 21732 21776
+ 21742 21859
= 21884 21885
spec 21868 21702 21869
spec 21886 21831 21887
subst 21846 21848 21756 21883 21888
refl 21842
law 21890
subst 21845 21841 21756 21889 21891
+ 21732 21769
+ 21740 21859
= 21893 21894
spec 21868 21700 21869
spec 21895 21832 21896
subst 21840 21842 21757 21892 21897
+ 21719 21729
+ 21713 21899
+ 21737 21751
+ 21732 21901
= 21902 21859
= 21901 1
+ 21708 21718
+ 21706 21905
+ 21702 21906
+ 21700 21907
+ 21716 21908
+ 21748 12567
+ 21745 21910
+ 21742 21911
+ 21740 21912
+ 21736 21913
= 21914 1
+ 21716 21907
+ 21700 21916
+ 21736 21912
+ 21740 21918
= 21919 21769
= 21918 1
+ 21716 21906
+ 21702 21922
+ 21736 21911
+ 21742 21924
= 21925 21776
= 21924 1
+ 21716 21905
+ 21706 21928
+ 21736 21910
+ 21745 21930
= 21931 21783
+ 21736 21785
+ 21736 1
+ 21748 21934
= 21933 21935
* 591 762
* 584 21937
* 112 21938
* 17 21939
+ 21940 8
+ 21940 1
+ 5 21942
= 21941 21943
all 21944
spec 34 21716 4695
spec 21945 21708 21946
spec 21936 21718 21947
refl 21929
law 21949
subst 21932 21928 21830 21948 21950
+ 21736 21783
+ 21745 21934
= 21952 21953
spec 21945 21706 21946
spec 21954 21905 21955
subst 21927 21929 21831 21951 21956
refl 21923
law 21958
subst 21926 21922 21831 21957 21959
+ 21736 21776
+ 21742 21934
= 21961 21962
spec 21945 21702 21946
spec 21963 21906 21964
subst 21921 21923 21832 21960 21965
refl 21917
law 21967
subst 21920 21916 21832 21966 21968
+ 21736 21769
+ 21740 21934
= 21970 21971
spec 21945 21700 21946
spec 21972 21907 21973
subst 21915 21917 21833 21969 21974
+ 21718 21729
+ 21716 21976
+ 12567 21751
+ 21736 21978
= 21979 21934
= 21978 1
+ 21718 21728
+ 21700 21982
+ 12567 21750
+ 21740 21984
= 21985 21769
= 21984 1
+ 21718 21727
+ 21702 21988
+ 12567 21749
+ 21742 21990
= 21991 21776
= 21990 1
+ 21718 21708
+ 21706 21994
+ 12567 21748
+ 21745 21996
= 21997 21783
+ 12567 1
+ 1 12567
= 21999 22000
spec 15 21718 4695
spec 22001 21708 22002
refl 21995
law 22004
subst 21998 21994 21905 22003 22005
+ 12567 21783
+ 21745 21999
= 22007 22008
* 112 12574
* 17 22010
+ 22011 8
+ 22011 1
+ 5 22013
= 22012 22014
all 22015
spec 34 21718 4695
spec 22016 21706 22017
spec 22009 21708 22018
subst 21993 21995 21906 22006 22019
refl 21989
law 22021
subst 21992 21988 21906 22020 22022
+ 12567 21776
+ 21742 21999
= 22024 22025
spec 22016 21702 22017
spec 22026 21727 22027
subst 21987 21989 21907 22023 22028
refl 21983
law 22030
subst 21986 21982 21907 22029 22031
+ 12567 21769
+ 21740 21999
= 22033 22034
spec 22016 21700 22017
spec 22035 21728 22036
subst 21981 21983 21908 22032 22037
refl 21977
law 22039
subst 21980 21976 21908 22038 22040
+ 21737 1
+ 21736 21999
= 22042 22043
+ 21940 5
+ 22045 1
= 22046 21941
all 22047
spec 23 21716 4695
spec 22048 21718 22049
spec 22044 21729 22050
subst 21904 21977 21909 22041 22051
subst 21904 21909 21833 21975 22052
refl 21900
law 22054
subst 21903 21899 21833 22053 22055
+ 21738 1
+ 21732 22042
= 22057 22058
+ 21863 5
+ 22060 1
= 22061 21864
all 22062
spec 23 21713 4695
spec 22063 21719 22064
spec 22059 21729 22065
subst 21829 21900 21834 22056 22066
subst 21829 21834 21757 21898 22067
refl 21825
law 22069
subst 21828 21824 21757 22068 22070
+ 21739 1
+ 12564 22057
= 22072 22073
+ 12586 5
+ 22075 1
= 22076 21790
all 22077
spec 23 21710 4695
spec 22078 21720 22079
spec 22074 21729 22080
subst 21753 21825 21758 22071 22081
subst 21753 21758 21725 21823 22082
+ 21721 21096
+ 21739 21102
= 22085 22072
= 21102 1
+ 21700 21708
* 6009 22088
+ 21740 21748
* 10806 22090
= 22091 1
+ 21702 21706
+ 22088 22093
+ 21742 21745
+ 22090 22095
= 22096 1
+ 21708 22093
+ 21700 22098
+ 21748 22095
+ 21740 22100
= 22101 21769
= 22100 1
+ 21708 21706
+ 21702 22104
+ 21748 21745
+ 21742 22106
= 22107 21776
+ 1 21748
= 21785 22109
spec 15 21708 4695
spec 22110 21706 22111
refl 22105
law 22113
subst 22108 22104 21727 22112 22114
+ 21748 21776
+ 21742 21785
= 22116 22117
* 274 762
* 112 22119
* 17 22120
+ 22121 8
+ 22121 1
+ 5 22123
= 22122 22124
all 22125
spec 34 21708 4695
spec 22126 21702 22127
spec 22118 21706 22128
subst 22103 22105 21728 22115 22129
refl 22099
law 22131
subst 22102 22098 21728 22130 22132
+ 22090 1
+ 21740 21785
= 22134 22135
* 17 869
+ 22137 5
+ 22138 1
+ 22137 8
= 22139 22140
all 22141
spec 23 21700 4695
spec 22142 21708 22143
spec 22136 22093 22144
subst 22097 22099 21729 22133 22145
* 51 22088
* 274 22088
+ 22147 22148
* 51 22090
* 584 22090
+ 22150 22151
= 22152 1
+ 22088 22148
+ 22090 22151
= 22155 22134
= 22151 1
* 274 21700
* 274 21708
+ 22158 22159
* 584 21740
* 584 21748
+ 22161 22162
= 22163 1
+ 21702 22159
+ 21742 22162
= 22166 21776
= 22162 1
* 274 21707
* 1 22169
* 584 21747
* 5 22171
= 22172 59
= 22171 1
* 274 11331
* 5 22175
* 584 21746
* 17 22177
= 22178 70
= 22177 1
* 869 584
* 16989 1
* 127 7106
= 22182 22183
* 7094 1
* 274 59
= 22185 22186
all 22187
spec 86 112 4695
spec 22188 274 22189
spec 22184 584 22190
* 16728 584
* 16746 591
= 22193 10760
spec 7108 112 7109
refl 22192
law 22196
subst 22194 16728 869 22195 22197
= 1 22193
* 16746 1
* 584 10796
= 22200 22201
spec 12620 112 12621
spec 22202 584 22203
subst 22199 22192 22175 22204 22197
subst 22180 22192 22181 22198 22205
subst 22180 22181 21704 22191 22206
refl 22176
law 22208
subst 22179 22175 21704 22207 22209
* 275 11331
spec 12633 11331 12634
* 7094 11331
* 7063 21746
* 1 21746
= 22214 22215
refl 22213
law 22217
subst 22216 7094 275 7110 22218
= 1 22214
spec 12646 11331 12647
subst 22220 22213 22169 22221 22218
subst 22174 22213 22211 22219 22222
subst 22174 22211 22176 22212 22223
subst 22174 22176 21705 22210 22224
refl 22170
law 22226
subst 22173 22169 21705 22225 22227
* 11241 21707
* 2327 1
* 5 7106
= 22230 22231
spec 85 274 11298
spec 22232 21707 22233
* 11344 21707
* 10876 21747
* 1 21747
= 22236 22237
refl 22235
law 22239
subst 22238 11344 11241 11348 22240
= 1 22236
* 10876 1
* 584 59
= 22243 22244
spec 12620 1 12621
spec 22245 21707 22246
subst 22242 22235 22159 22247 22240
subst 22168 22235 22229 22241 22248
subst 22168 22229 22170 22234 22249
subst 22168 22170 21706 22228 22250
refl 22165
law 22252
subst 22167 22159 21706 22251 22253
+ 1 22162
= 22163 22255
= 22161 1
* 274 2464
* 1 22258
* 584 16798
* 5 22260
= 22261 59
= 22260 1
* 5 16728
* 17 16746
= 22265 70
refl 22264
law 22267
subst 22266 16728 869 22195 22268
* 275 112
spec 12633 112 12634
* 7094 112
* 7063 127
= 22273 12370
refl 22272
law 22275
subst 22274 7094 275 7110 22276
= 1 22273
spec 12646 112 12647
subst 22278 22272 22258 22279 22276
subst 22263 22272 22270 22277 22280
subst 22263 22270 22264 22271 22281
subst 22263 22264 21701 22269 22282
refl 22259
law 22284
subst 22262 22258 21701 22283 22285
* 11241 2464
spec 22232 2464 22233
* 11344 2464
* 10876 16798
* 1 16798
= 22290 22291
refl 22289
law 22293
subst 22292 11344 11241 11348 22294
= 1 22290
spec 22245 2464 22246
subst 22296 22289 22158 22297 22294
subst 22257 22289 22287 22295 22298
subst 22257 22287 22259 22288 22299
subst 22257 22259 21702 22286 22300
refl 22160
law 22302
subst 22256 22158 21702 22301 22303
subst 22164 22165 22093 22254 22304
* 584 21769
+ 22161 7106
= 22306 22307
spec 12779 21700 12780
spec 22308 21708 22309
subst 22157 22160 22093 22305 22310
refl 22154
law 22312
subst 22156 22148 22093 22311 22313
+ 1 22151
= 22152 22315
= 22150 1
* 51 21700
* 51 21708
+ 22318 22319
* 51 21740
* 51 21748
+ 22321 22322
= 22323 1
+ 21700 22319
+ 21740 22322
= 22326 21769
spec 56 21708 4695
refl 22325
law 22329
subst 22327 22319 21708 22328 22330
+ 1 22322
= 22323 22332
spec 56 21700 4695
refl 22320
law 22335
subst 22333 22318 21700 22334 22336
subst 22324 22325 22088 22331 22337
* 51 21769
+ 22321 55
= 22339 22340
* 51 8
+ 240 55
= 22342 22343
all 22344
spec 74 51 4695
spec 22345 21700 22346
spec 22341 21708 22347
subst 22317 22320 22088 22338 22348
refl 22149
law 22350
subst 22316 22147 22088 22349 22351
subst 22153 22154 22094 22314 22352
spec 11406 22088 11407
subst 22092 22149 22094 22353 22354
subst 22092 22094 21729 22146 22355
* 6009 21095
* 10806 21101
= 22358 11404
= 21101 1
* 1 2327
+ 64 22361
* 22362 112
* 12818 127
= 22364 1
* 64 112
* 22361 112
+ 22366 22367
* 8445 127
* 12591 127
+ 22369 22370
= 22371 1
+ 21700 22367
+ 21740 22370
= 22374 21769
= 22370 1
* 2327 112
* 1 22377
* 10732 127
* 5 22379
= 22380 59
= 22379 1
* 5 11387
* 591 127
* 17 22384
= 22385 70
spec 10864 112 10865
refl 22383
law 22388
subst 22386 11387 11331 22387 22389
spec 10873 112 10874
subst 22382 22383 21707 22390 22391
refl 22378
law 22393
subst 22381 22377 21707 22392 22394
* 12591 1
* 5 10871
= 22396 22397
spec 85 2327 11298
spec 22398 112 22399
subst 22376 22378 21708 22395 22400
refl 22373
law 22402
subst 22375 22367 21708 22401 22403
+ 1 22370
= 22371 22405
* 8445 1
* 5 70
= 22407 22408
spec 85 5 11298
spec 22409 112 22410
refl 22368
law 22412
subst 22406 22366 21700 22411 22413
subst 22372 22373 22088 22404 22414
* 12818 1
+ 22407 22396
= 22416 22417
+ 10742 5
* 22419 1
+ 10748 59
= 22420 22421
all 22422
spec 80 64 4695
spec 22423 22361 22424
spec 22418 112 22425
subst 22365 22368 22088 22415 22426
= 21101 12370
= 12559 1
* 10730 1
= 12890 1
+ 59 22230
= 12895 1
+ 64 22230
+ 8445 1
= 12899 22435
= 12894 1
* 5 7107
= 12903 1
* 64 584
spec 22409 584 22410
= 12908 10760
= 70 8423
spec 66 5 4695
spec 22443 1 22444
refl 2658
law 22446
subst 22442 59 64 22445 22447
= 1 12908
spec 10754 1 10755
spec 84 584 22450
subst 22449 2658 22438 22451 22447
subst 22439 2658 22440 22448 22452
subst 22439 22440 22361 22441 22453
= 12919 70
spec 10864 1 10865
refl 22231
law 22457
subst 22455 7106 7107 22456 22458
spec 10873 1 10874
subst 22437 22231 22438 22459 22460
subst 22437 22438 22361 22454 22461
refl 22434
law 22463
subst 22436 22230 22361 22462 22464
+ 1 12894
= 12895 22466
refl 22432
law 22468
subst 22467 59 64 22445 22469
subst 22433 22434 22362 22465 22470
* 10733 1
+ 70 10871
= 22472 22473
* 135 1
+ 328 59
= 22475 22476
all 22477
spec 80 5 4695
spec 22478 2327 22479
spec 22474 1 22480
subst 22431 22432 22362 22471 22481
= 12559 64
= 12558 1
= 12558 8423
refl 1083
law 22486
subst 22485 861 10806 21003 22487
subst 22484 10945 10730 10964 22488
refl 21094
law 22490
subst 22483 1083 10730 22489 22491
subst 22429 22430 22362 22482 22492
subst 22428 21094 22362 22493 21695
subst 22360 22363 22088 22427 22494
refl 22357
law 22496
subst 22359 21095 22088 22495 22497
* 1 21101
= 21102 22499
refl 21096
law 22501
subst 22500 635 6009 7481 22502
subst 22087 22357 22089 22498 22503
subst 22087 22089 21729 22356 22504
refl 22084
law 22506
subst 22086 21096 21729 22505 22507
+ 1 21102
= 21103 22509
= 21100 1
+ 21710 21713
* 10806 22512
+ 12564 21732
* 10808 22514
= 22515 1
+ 22512 21719
+ 22514 1
+ 12564 21859
= 22518 22519
spec 22078 21713 22079
spec 22520 21719 22521
* 51 22512
* 584 22512
+ 22523 22524
* 51 22514
* 591 22514
+ 22526 22527
= 22528 1
+ 22512 22524
+ 22514 22527
= 22531 22518
= 22527 1
+ 21718 21716
spec 22001 21716 22002
* 584 21710
* 584 21713
+ 22536 22537
* 591 12564
* 591 21732
+ 22539 22540
= 22541 1
+ 21718 22537
+ 12567 22540
= 22544 21999
= 22540 1
* 584 21712
* 1 22547
* 591 21731
* 5 22549
= 22550 59
= 22549 1
* 584 21711
* 5 22553
* 591 21703
* 17 22555
= 22556 70
= 22555 1
* 584 274
* 127 22559
* 591 584
* 274 22561
= 22562 11344
spec 10864 274 10865
refl 22560
law 22565
subst 22563 22559 21703 22564 22566
* 16989 274
* 12565 1
* 274 10863
= 22569 22570
all 22245
spec 86 127 4695
spec 22572 584 22573
spec 22571 274 22574
* 16746 274
* 12840 584
= 22577 7107
spec 10864 127 10865
refl 22576
law 22580
subst 22578 16746 16989 22579 22581
= 1 22577
* 12840 1
* 591 11344
= 22584 22585
spec 10893 127 10894
spec 22586 274 22587
subst 22583 22576 22553 22588 22581
subst 22558 22576 22568 22582 22589
subst 22558 22568 22560 22575 22590
subst 22558 22560 21714 22567 22591
refl 22554
law 22593
subst 22557 22553 21714 22592 22594
* 2327 21711
spec 10873 21711 10874
* 10876 21711
* 10878 21703
* 1 21703
= 22599 22600
refl 22598
law 22602
subst 22601 10876 2327 10881 22603
= 1 22599
spec 10888 21711 10895
subst 22605 22598 22547 22606 22603
subst 22552 22598 22596 22604 22607
subst 22552 22596 22554 22597 22608
subst 22552 22554 21715 22595 22609
refl 22548
law 22611
subst 22551 22547 21715 22610 22612
* 7107 21712
* 830 1
* 5 10863
= 22615 22616
spec 85 584 11298
spec 22617 21712 22618
* 7106 21712
* 12616 21731
* 1 21731
= 22621 22622
refl 22620
law 22624
subst 22623 7106 7107 22456 22625
= 1 22621
spec 10893 1 10894
spec 12619 21712 22628
subst 22627 22620 22537 22629 22625
subst 22546 22620 22614 22626 22630
subst 22546 22614 22548 22619 22631
subst 22546 22548 21716 22613 22632
refl 22543
law 22634
subst 22545 22537 21716 22633 22635
+ 1 22540
= 22541 22637
= 22539 1
* 584 21709
* 1 22640
* 591 11277
* 5 22642
= 22643 59
= 22642 1
* 5 16746
= 12841 70
refl 22646
law 22648
subst 22647 16746 16989 22579 22649
* 2327 127
spec 10873 127 10874
* 10876 127
* 10878 274
= 22654 11241
refl 22653
law 22656
subst 22655 10876 2327 10881 22657
= 1 22654
spec 10888 127 10895
subst 22659 22653 22640 22660 22657
subst 22645 22653 22651 22658 22661
subst 22645 22651 22646 22652 22662
subst 22645 22646 21717 22650 22663
refl 22641
law 22665
subst 22644 22640 21717 22664 22666
* 7107 21709
spec 22617 21709 22618
* 7106 21709
* 12616 11277
= 22671 11278
refl 22670
law 22673
subst 22672 7106 7107 22456 22674
= 1 22671
spec 12619 21709 22628
subst 22676 22670 22536 22677 22674
subst 22639 22670 22668 22675 22678
subst 22639 22668 22641 22669 22679
subst 22639 22641 21718 22667 22680
refl 22538
law 22682
subst 22638 22536 21718 22681 22683
subst 22542 22543 22534 22636 22684
* 591 21787
+ 22539 10863
= 22686 22687
* 762 8
+ 10889 12663
= 22689 22690
all 22691
spec 74 584 4695
spec 22692 21710 22693
spec 22688 21713 22694
subst 22533 22538 22534 22685 22695
subst 22533 22534 21719 22535 22696
refl 22530
law 22698
subst 22532 22524 21719 22697 22699
+ 1 22527
= 22528 22701
= 22526 1
* 51 21710
* 51 21713
+ 22704 22705
* 51 12564
* 51 21732
+ 22707 22708
= 22709 1
+ 21710 22705
+ 12564 22708
= 22712 21787
spec 56 21713 4695
refl 22711
law 22715
subst 22713 22705 21713 22714 22716
+ 1 22708
= 22709 22718
spec 56 21710 4695
refl 22706
law 22721
subst 22719 22704 21710 22720 22722
subst 22710 22711 22512 22717 22723
* 51 21787
+ 22707 55
= 22725 22726
spec 22345 21710 22346
spec 22727 21713 22728
subst 22703 22706 22512 22724 22729
refl 22525
law 22731
subst 22702 22523 22512 22730 22732
subst 22529 22530 22517 22700 22733
spec 10913 22512 10914
subst 22516 22525 22517 22734 22735
subst 22516 22517 21721 22522 22736
* 10806 21092
* 10808 21099
= 22739 10911
= 21099 1
* 1 275
+ 64 22742
* 22743 127
* 10727 274
= 22745 1
* 64 127
* 22742 127
+ 22747 22748
* 10726 274
+ 12823 22750
= 22751 1
+ 21710 22748
+ 12564 22750
= 22754 21787
= 22750 1
* 275 127
* 1 22757
* 7204 274
* 5 22759
= 22760 59
= 22759 1
* 274 127
* 5 22763
* 17 22559
= 22765 70
spec 7108 127 7109
refl 22764
law 22768
subst 22766 22763 21711 22767 22769
spec 12633 127 12634
subst 22762 22764 21712 22770 22771
refl 22758
law 22773
subst 22761 22757 21712 22772 22774
* 10726 1
* 5 12631
= 22776 22777
spec 85 275 11298
spec 22778 127 22779
subst 22756 22758 21713 22775 22780
refl 22753
law 22782
subst 22755 22748 21713 22781 22783
+ 1 22750
= 22751 22785
spec 22409 127 22410
refl 22749
law 22788
subst 22786 22747 21710 22787 22789
subst 22752 22753 22512 22784 22790
* 10727 1
+ 22407 22776
= 22792 22793
spec 22423 22742 22424
spec 22794 127 22795
subst 22746 22749 22512 22791 22796
= 21099 11241
= 21098 1
* 5 11242
= 10731 1
* 5 11241
+ 59 22802
= 10737 1
+ 64 22802
= 10741 22435
= 10736 1
* 64 274
spec 22409 274 22410
= 10758 7107
refl 1649
law 22811
subst 22810 59 64 22445 22812
= 1 10758
spec 84 274 22450
subst 22814 1649 22802 22815 22812
subst 22807 1649 22808 22813 22816
subst 22807 22808 22742 22809 22817
refl 22805
law 22819
subst 22806 22802 22742 22818 22820
+ 1 10736
= 10737 22822
refl 22803
law 22824
subst 22823 59 64 22445 22825
subst 22804 22805 22743 22821 22826
spec 10827 1 10828
spec 72 11241 22828
subst 22801 22803 22743 22827 22829
= 21098 70
= 1083 1
* 6009 1
= 10945 1
+ 55 11344
= 10948 1
+ 1 11344
= 10951 8
refl 22837
law 22839
subst 22838 11344 11241 11348 22840
+ 1 10876
= 10948 22842
spec 56 1 4695
refl 22835
law 22845
subst 22843 55 1 22844 22846
subst 22836 22837 11242 22841 22847
spec 11406 1 11407
subst 22834 22835 11242 22848 22849
= 1083 64
refl 20529
law 22852
subst 22851 635 6009 7481 22853
subst 22832 22833 11242 22850 22854
refl 21091
law 22856
subst 22831 20529 11242 22855 22857
subst 22799 22800 22743 22830 22858
subst 22798 21091 22743 22859 21442
subst 22741 22744 22512 22797 22860
refl 22738
law 22862
subst 22740 21092 22512 22861 22863
* 1 21099
= 21100 22865
refl 21093
law 22867
subst 22866 861 10806 21003 22868
subst 22511 22738 22513 22864 22869
subst 22511 22513 21721 22737 22870
refl 21097
law 22872
subst 22510 21093 21721 22871 22873
subst 21104 22084 21730 22508 22874
subst 21104 21730 21725 22083 22875
subst 21726 21097 21725 22876 22873
* 5 21703
* 1 22878
+ 22879 22361
+ 22742 22880
+ 64 22881
* 22882 4896
* 17 21733
* 5 22884
+ 22885 12591
+ 10726 22886
+ 8445 22887
* 22888 3682
= 22889 1
+ 21700 21710
+ 22891 21756
+ 21740 12564
+ 22893 21761
= 22894 1
+ 22893 1
= 22896 21819
spec 22142 21710 22143
spec 22897 21756 22898
subst 22895 21766 21725 21817 22899
* 64 4896
* 22881 4896
+ 22901 22902
* 8445 3682
* 22887 3682
+ 22904 22905
= 22906 1
+ 22891 22902
+ 22893 22905
= 22909 22896
= 22905 1
+ 21702 21713
+ 22912 21831
+ 21742 21732
+ 22914 21836
= 22915 1
+ 22914 1
= 22917 21885
* 112 12565
* 17 22919
+ 22920 5
+ 22921 1
+ 22920 8
= 22922 22923
all 22924
spec 23 21702 4695
spec 22925 21713 22926
spec 22918 21831 22927
subst 22916 21848 21756 21883 22928
* 22742 4896
* 22880 4896
+ 22930 22931
* 10726 3682
* 22886 3682
+ 22933 22934
= 22935 1
+ 22912 22931
+ 22914 22934
= 22938 22917
= 22934 1
+ 21706 21716
+ 22941 21905
+ 21745 21736
+ 22943 21910
= 22944 1
+ 22943 1
= 22946 21953
* 274 21937
* 112 22948
* 17 22949
+ 22950 5
+ 22951 1
+ 22950 8
= 22952 22953
all 22954
spec 23 21706 4695
spec 22955 21716 22956
spec 22947 21905 22957
subst 22945 21929 21831 21951 22958
* 22879 4896
* 22361 4896
+ 22960 22961
* 22885 3682
* 12591 3682
+ 22963 22964
= 22965 1
+ 22941 22961
+ 22943 22964
= 22968 22946
= 22964 1
* 22361 127
+ 22367 22971
+ 22370 12824
= 22973 1
+ 21708 22971
+ 21748 12824
= 22976 21785
= 12824 1
* 1 22651
= 12835 59
= 12834 1
subst 22981 22646 21717 22650 22652
refl 22979
law 22983
subst 22980 22651 21717 22982 22984
spec 22398 127 22399
subst 22978 22979 21718 22985 22986
refl 22975
law 22988
subst 22977 22971 21718 22987 22989
+ 1 12824
= 22973 22991
refl 22972
law 22993
subst 22992 22367 21708 22401 22994
subst 22974 22975 21905 22990 22995
* 12591 128
+ 22370 22396
= 22997 22998
* 12594 8
* 12594 5
+ 23001 12858
= 23000 23002
all 23003
spec 74 22361 4695
spec 23004 112 23005
spec 22999 127 23006
subst 22970 22972 21905 22996 23007
refl 22967
law 23009
subst 22969 22961 21905 23008 23010
+ 1 22964
= 22965 23012
= 22963 1
* 22879 112
* 22879 127
+ 23015 23016
* 22885 127
* 22885 274
+ 23018 23019
= 23020 1
+ 21706 23016
+ 21745 23019
= 23023 21783
= 23019 1
* 22878 127
* 1 23026
* 22884 274
* 5 23028
= 23029 59
= 23028 1
* 21703 127
* 5 23032
* 21733 274
* 17 23034
= 23035 70
= 23034 1
* 274 16989
* 584 12565
= 23039 1
* 21711 584
* 21703 1
* 274 7106
= 23042 23043
spec 22572 274 22573
spec 23044 584 23045
* 22763 584
* 22559 591
= 23048 10760
refl 23047
law 23050
subst 23049 22763 21711 22767 23051
= 1 23048
* 22559 1
* 584 11344
= 23054 23055
spec 12620 127 12621
spec 23056 584 23057
subst 23053 23047 23038 23058 23051
subst 23040 23047 23041 23052 23059
subst 23040 23041 21714 23046 23060
* 274 16746
* 584 12840
= 23063 7106
refl 23062
law 23065
subst 23064 16746 16989 22579 23066
* 21733 1
* 584 10863
= 23068 23069
spec 12620 584 12621
spec 23070 127 23071
subst 23037 23062 23038 23067 23072
subst 23037 23038 21714 23061 23073
refl 23033
law 23075
subst 23036 23032 21714 23074 23076
* 22884 1
* 17 23068
= 23078 23079
spec 10754 21703 10755
spec 23080 127 23081
subst 23031 23033 21715 23077 23082
refl 23027
law 23084
subst 23030 23026 21715 23083 23085
* 22885 1
* 5 23078
= 23087 23088
spec 85 22878 11298
spec 23089 127 23090
subst 23025 23027 21716 23086 23091
refl 23022
law 23093
subst 23024 23016 21716 23092 23094
+ 1 23019
= 23020 23096
= 23018 1
* 22878 112
* 1 23099
* 22884 127
* 5 23101
= 23102 59
= 23101 1
* 21703 112
* 5 23105
* 21733 127
* 17 23107
= 23108 70
= 23107 1
* 274 11387
* 584 22384
= 23112 7106
refl 23111
law 23114
subst 23113 11387 11331 22387 23115
spec 23070 112 23071
subst 23110 23111 22175 23116 23117
subst 23110 22175 21704 22207 23118
refl 23106
law 23120
subst 23109 23105 21704 23119 23121
spec 23080 112 23081
subst 23104 23106 21705 23122 23123
refl 23100
law 23125
subst 23103 23099 21705 23124 23126
spec 23089 112 23090
subst 23098 23100 21706 23127 23128
refl 23017
law 23130
subst 23097 23015 21706 23129 23131
subst 23021 23022 22941 23095 23132
* 22885 128
+ 23018 23087
= 23134 23135
* 112 21937
* 17 23137
* 23138 8
* 23138 5
* 23138 1
+ 23140 23141
= 23139 23142
all 23143
spec 74 22879 4695
spec 23144 112 23145
spec 23136 127 23146
subst 23014 23017 22941 23133 23147
refl 22962
law 23149
subst 23013 22960 22941 23148 23150
subst 22966 22967 22942 23011 23151
* 22886 1
+ 23087 22396
= 23153 23154
+ 23138 5
* 23156 1
+ 23141 59
= 23157 23158
all 23159
spec 80 22879 4695
spec 23160 22361 23161
spec 23155 4896 23162
subst 22940 22962 22942 23152 23163
subst 22940 22942 21831 22959 23164
refl 22937
law 23166
subst 22939 22931 21831 23165 23167
+ 1 22934
= 22935 23169
= 22933 1
* 22742 112
+ 23172 22748
* 10726 127
+ 23174 22750
= 23175 1
+ 21702 22748
+ 21742 22750
= 23178 21776
refl 23177
law 23180
subst 23179 22748 21713 22781 23181
= 23175 22785
= 23174 1
* 1 22270
* 7204 127
* 5 23186
= 23187 59
= 23186 1
subst 23189 22264 21701 22269 22271
refl 23185
law 23191
subst 23188 22270 21701 23190 23192
spec 22778 112 22779
subst 23184 23185 21702 23193 23194
refl 23173
law 23196
subst 23183 23172 21702 23195 23197
subst 23176 23177 22912 23182 23198
* 10726 128
+ 23174 22776
= 23200 23201
* 14430 8
* 14430 5
* 14430 1
+ 23204 23205
= 23203 23206
all 23207
spec 74 22742 4695
spec 23208 112 23209
spec 23202 127 23210
subst 23171 23173 22912 23199 23211
refl 22932
law 23213
subst 23170 22930 22912 23212 23214
subst 22936 22937 22913 23168 23215
* 22887 1
+ 22776 23153
= 23217 23218
+ 14430 5
* 23220 1
+ 23205 59
= 23221 23222
all 23223
spec 80 22742 4695
spec 23224 22880 23225
spec 23219 4896 23226
subst 22911 22932 22913 23216 23227
subst 22911 22913 21756 22929 23228
refl 22908
law 23230
subst 22910 22902 21756 23229 23231
+ 1 22905
= 22906 23233
= 22904 1
+ 22366 22747
+ 22369 12823
= 23237 1
+ 21700 22747
+ 21740 12823
= 23240 21769
refl 23239
law 23242
subst 23241 22747 21710 22787 23243
+ 1 12823
= 23237 23245
refl 23236
law 23247
subst 23246 22366 21700 22411 23248
subst 23238 23239 22891 23244 23249
* 8445 128
+ 22369 22407
= 23251 23252
* 10742 8
* 10742 5
+ 23255 10748
= 23254 23256
all 23257
spec 74 64 4695
spec 23258 112 23259
spec 23253 127 23260
subst 23235 23236 22891 23250 23261
refl 22903
law 23263
subst 23234 22901 22891 23262 23264
subst 22907 22908 22892 23232 23265
* 22888 1
+ 22407 23217
= 23267 23268
spec 22423 22881 22424
spec 23269 4896 23270
subst 22890 22903 22892 23266 23271
subst 22890 22892 21725 22900 23272
* 22882 1002
* 22888 1796
= 23275 23267
refl 23274
law 23277
subst 23276 1002 4896 9482 23278
* 1 1796
= 21089 23280
= 21088 1
* 10730 11242
* 10733 10730
= 23284 1
+ 22743 22880
+ 10727 1
+ 10726 1
+ 8445 23288
= 23287 23289
+ 22419 1
+ 10742 8
= 23291 23292
all 23293
spec 23 64 4695
spec 23294 22742 23295
spec 23290 22880 23296
* 2327 11242
+ 22800 23298
* 10732 10730
+ 10731 23300
= 23301 1
+ 22743 23298
+ 10727 23300
= 23304 23287
= 23300 1
+ 22361 22879
+ 12591 1
+ 1 12591
= 23308 23309
spec 15 22361 4695
spec 23310 22879 23311
* 2327 11241
+ 22230 23313
* 10732 2327
+ 12894 23315
= 23316 1
+ 22361 23313
+ 12591 23315
= 23319 23308
= 23315 1
* 5 22600
* 5 21733
* 17 23323
= 23324 1
* 64 21703
spec 22409 21703 22410
* 59 21703
* 69 21733
* 1 21733
= 23329 23330
refl 23328
law 23332
subst 23331 59 64 22445 23333
= 1 23329
spec 84 21703 22450
subst 23335 23328 23322 23336 23333
subst 23325 23328 23326 23334 23337
subst 23325 23326 22879 23327 23338
* 584 11241
* 5 23340
* 591 2327
* 17 23342
= 23343 70
= 23342 1
* 1 22559
* 5 22561
= 23347 59
refl 23346
law 23349
subst 23348 22559 21703 22564 23350
* 7107 274
spec 22617 274 22618
* 7106 274
* 12616 584
= 23355 7107
refl 23354
law 23357
subst 23356 7106 7107 22456 23358
= 1 23355
spec 12619 274 22628
subst 23360 23354 23340 23361 23358
subst 23345 23354 23352 23359 23362
subst 23345 23352 23346 23353 23363
subst 23345 23346 22600 23351 23364
refl 23341
law 23366
subst 23344 23340 22600 23365 23367
spec 10873 11241 10874
subst 23321 23341 23322 23368 23369
subst 23321 23322 22879 23339 23370
refl 23318
law 23372
subst 23320 23313 22879 23371 23373
+ 1 23315
= 23316 23375
refl 23314
law 23377
subst 23376 22230 22361 22462 23378
subst 23317 23318 23307 23374 23379
* 10732 8
+ 12894 10871
= 23381 23382
* 12593 8
* 12593 5
+ 23385 12849
= 23384 23386
all 23387
spec 74 2327 4695
spec 23388 1 23389
spec 23383 11241 23390
subst 23306 23314 23307 23380 23391
subst 23306 23307 22880 23312 23392
refl 23303
law 23394
subst 23305 23298 22880 23393 23395
+ 1 23300
= 23301 23397
refl 23299
law 23399
subst 23398 22800 22743 22830 23400
subst 23302 23303 23286 23396 23401
spec 22474 11242 22480
subst 23285 23299 23286 23402 23403
subst 23285 23286 22882 23297 23404
* 10730 20529
* 10733 1083
= 23407 22472
refl 23406
law 23409
subst 23408 20529 11242 22855 23410
* 1 1083
= 21088 23412
refl 20530
law 23414
subst 23413 1083 10730 22489 23415
subst 23282 23406 23283 23411 23416
subst 23282 23283 22882 23405 23417
refl 20531
law 23419
subst 23281 20530 22882 23418 23420
subst 21090 23274 22883 23279 23421
subst 21090 22883 21725 23273 23422
subst 21090 21725 21097 22877 23423
subst 21090 21097 12558 21699 23424
mp 20532 21087 23425
mp 20528 4695 23426
intro 23427
gen 23428
mp 12429 12430 23429
intro 23430
dne 23431
mp 20497 4695 23432
intro 23433
gen 23434
mp 12429 12430 23435
intro 23436
dne 23437
mp 20466 4695 23438
intro 23439
gen 23440
mp 12429 12430 23441
intro 23442
dne 23443
intro 23444
intro 23445
intro 23446
gen 23447
gen 23448
gen 23449
gen 23450
gen 23451
mp 1834 20441 23452
intro 23453
mp 1321 4695 4695
intro 23455
intro 23456
mp 1323 4695 23457
intro 23458
dne 23459
spec 1216 112 4695
mp 1144 23461 4695
intro 23462
mp 1218 23460 23463
= 20092 112
= 20093 127
* 15529 591
= 23467 274
* 22763 762
= 23469 584
* 22559 795
= 23471 1
= 1 591
= 4267 1232
imp 23474 89
all 23475
imp 23476 89
+ 1237 795
= 17 23478
imp 23479 89
all 23480
imp 23481 89
imp 23482 89
imp 23477 23483
imp 23484 89
imp 23485 89
imp 1228 23486
imp 23487 89
imp 23488 89
imp 254 23489
imp 23490 89
imp 23491 89
all 23492
imp 23493 89
imp 23494 89
all 23495
imp 23496 89
= 4462 4075
imp 23498 89
all 23499
imp 23500 89
+ 4080 1004
= 17 23502
imp 23503 89
all 23504
imp 23505 89
imp 23506 89
imp 23501 23507
imp 23508 89
imp 23509 89
imp 4073 23510
imp 23511 89
imp 23512 89
imp 254 23513
imp 23514 89
imp 23515 89
all 23516
imp 23517 89
imp 23518 89
all 23519
imp 23520 89
= 737 4075
imp 23522 89
all 23523
imp 23524 89
+ 4080 112
= 17 23526
imp 23527 89
all 23528
imp 23529 89
imp 23530 89
imp 23525 23531
imp 23532 89
imp 23533 89
imp 4073 23534
imp 23535 89
imp 23536 89
imp 254 23537
imp 23538 89
imp 23539 89
all 23540
imp 23541 89
imp 23542 89
all 23543
imp 23544 89
= 591 1
imp 23545 23546
imp 23521 23547
= 737 4290
imp 23549 89
all 23550
imp 23551 89
+ 4295 112
= 17 23553
imp 23554 89
all 23555
imp 23556 89
imp 23557 89
imp 23552 23558
imp 23559 89
imp 23560 89
imp 4287 23561
imp 23562 89
imp 23563 89
imp 254 23564
imp 23565 89
imp 23566 89
all 23567
imp 23568 89
imp 23569 89
all 23570
imp 23571 89
imp 23572 104
imp 5220 23573
all 23574
spec 1551 1004 4695
spec 23575 584 23576
spec 23548 17 23577
mp 23497 23578 4695
mp 1257 23579 4695
refl 584
law 23581
subst 23473 584 17 23580 23582
* 11241 795
= 23584 112
= 1 584
= 4053 1269
imp 23587 89
all 23588
imp 23589 89
+ 1274 762
= 17 23591
imp 23592 89
all 23593
imp 23594 89
imp 23595 89
imp 23590 23596
imp 23597 89
imp 23598 89
imp 1265 23599
imp 23600 89
imp 23601 89
imp 254 23602
imp 23603 89
imp 23604 89
all 23605
imp 23606 89
imp 23607 89
all 23608
imp 23609 89
= 737 1232
imp 23611 89
all 23612
imp 23613 89
+ 1237 112
= 17 23615
imp 23616 89
all 23617
imp 23618 89
imp 23619 89
imp 23614 23620
imp 23621 89
imp 23622 89
imp 1228 23623
imp 23624 89
imp 23625 89
imp 254 23626
imp 23627 89
imp 23628 89
all 23629
imp 23630 89
imp 23631 89
all 23632
imp 23633 89
= 584 1
imp 23634 23635
imp 23497 23636
imp 23545 104
imp 5102 23638
all 23639
spec 1551 795 4695
spec 23640 274 23641
spec 23637 5 23642
mp 23610 23643 4695
mp 1294 23644 4695
refl 274
law 23646
subst 23586 274 5 23645 23647
* 70 795
= 23649 112
= 1 274
= 1207 1623
imp 23652 89
all 23653
imp 23654 89
+ 1628 591
= 17 23656
imp 23657 89
all 23658
imp 23659 89
imp 23660 89
imp 23655 23661
imp 23662 89
imp 23663 89
imp 1620 23664
imp 23665 89
imp 23666 89
imp 254 23667
imp 23668 89
imp 23669 89
all 23670
imp 23671 89
imp 23672 89
all 23673
imp 23674 89
= 4053 1588
imp 23676 89
all 23677
imp 23678 89
+ 1593 762
= 17 23680
imp 23681 89
all 23682
imp 23683 89
imp 23684 89
imp 23679 23685
imp 23686 89
imp 23687 89
imp 1585 23688
imp 23689 89
imp 23690 89
imp 254 23691
imp 23692 89
imp 23693 89
all 23694
imp 23695 89
imp 23696 89
all 23697
imp 23698 89
imp 13942 10436
imp 23699 23700
imp 13886 104
imp 1294 23702
all 23703
spec 1551 591 4695
spec 23704 127 23705
spec 23701 1 23706
mp 23675 23707 4695
= 634 6881
imp 23709 89
all 23710
imp 23711 89
+ 6886 127
= 17 23713
imp 23714 89
all 23715
imp 23716 89
imp 23717 89
imp 23712 23718
imp 23719 89
imp 23720 89
imp 11912 23721
imp 23722 89
imp 23723 89
imp 254 23724
imp 23725 89
imp 23726 89
all 23727
imp 23728 89
imp 23729 89
all 23730
imp 23731 89
+ 795 591
= 1219 23733
= 4717 12786
= 127 762
imp 23735 23736
= 5430 13
= 274 5
imp 23738 23739
all 23740
spec 46 112 4695
spec 23741 591 23742
spec 23737 795 23743
= 15280 1
+ 1004 762
= 1 23746
refl 23733
law 23748
subst 23747 23733 1004 4695 23749
subst 23745 1004 23733 23750 4695
mp 23734 23744 23751
subst 23732 112 591 23752 4695
mp 12481 23708 23753
refl 127
law 23755
subst 23651 127 1 23754 23756
subst 23650 1 127 23757 4695
subst 23585 5 274 23648 23758
subst 23472 17 584 23583 23759
intro 23760
mp 1296 4695 4695
intro 23762
intro 23763
mp 1298 4695 23764
intro 23765
dne 23766
mp 1296 23761 23767
intro 23768
mp 1109 4695 4695
intro 23770
intro 23771
mp 1298 4695 23772
intro 23773
dne 23774
mp 1109 23769 23775
intro 23776
mp 1299 4695 4695
intro 23778
intro 23779
mp 1301 4695 23780
intro 23781
dne 23782
mp 1299 23777 23783
intro 23784
mp 1294 4695 4695
intro 23786
intro 23787
mp 1301 4695 23788
intro 23789
dne 23790
mp 1294 23785 23791
intro 23792
mp 1302 4695 4695
intro 23794
intro 23795
mp 1304 4695 23796
intro 23797
dne 23798
mp 1302 23793 23799
intro 23800
mp 1257 4695 4695
intro 23802
intro 23803
mp 1304 4695 23804
intro 23805
dne 23806
mp 1257 23801 23807
intro 23808
mp 1305 4695 4695
intro 23810
intro 23811
mp 1307 4695 23812
intro 23813
dne 23814
mp 1305 23809 23815
intro 23816
mp 1220 4695 4695
intro 23818
intro 23819
mp 1307 4695 23820
intro 23821
dne 23822
mp 1220 23817 23823
intro 23824
mp 1308 23825 4695
mp 23470 4695 23826
intro 23827
gen 23828
mp 1310 4695 23829
intro 23830
dne 23831
mp 23468 4695 23832
intro 23833
gen 23834
mp 1313 4695 23835
intro 23836
dne 23837
mp 23466 4695 23838
intro 23839
gen 23840
mp 1316 4695 23841
intro 23842
dne 23843
mp 23465 4695 23844
intro 23845
gen 23846
mp 1319 23464 23847
intro 23848
dne 23849
intro 23850
intro 23851
intro 23852
intro 23853
intro 23854
gen 23855
gen 23856
gen 23857
gen 23858
gen 23859
gen 23860
gen 23861
mp 1564 23454 23862
intro 23863
imp 20376 104
imp 6459 23865
all 23866
all 23867
imp 1551 23868
all 23869
imp 1451 104
imp 1392 23871
all 23872
all 23873
ind 1551
spec 1453 5 4695
mp 1392 23876 4695
subst 8211 51 1 20360 23877
intro 23878
intro 23879
gen 23880
gen 23881
mp 23874 23875 23882
= 17 378
imp 23884 89
imp 1109 23885
imp 23886 89
imp 23887 89
all 23888
imp 6596 17042
imp 23890 89
imp 23891 89
imp 254 23892
imp 23893 89
imp 23894 89
all 23895
imp 23896 89
imp 23897 89
all 23898
imp 23899 89
= 5 643
imp 23901 89
imp 12510 23902
imp 23903 89
imp 23904 89
all 23905
imp 23906 89
imp 23900 23907
spec 1522 17 4695
spec 23908 5 23909
mp 6459 23910 4695
= 17 643
imp 23912 89
imp 12510 23913
imp 23914 89
imp 23915 89
all 23916
imp 3431 17079
imp 23918 89
imp 23919 89
imp 254 23920
imp 23921 89
imp 23922 89
all 23923
imp 23924 89
imp 23925 89
all 23926
imp 23927 89
= 5 20529
imp 23929 89
imp 12427 23930
imp 23931 89
imp 23932 89
all 23933
imp 23934 89
imp 23928 23935
spec 1522 112 4695
spec 23936 5 23937
mp 6624 23938 4695
= 10437 1
mp 23912 4695 4695
intro 23941
intro 23942
mp 23914 4695 23943
intro 23944
dne 23945
subst 5386 17 643 23946 5388
= 10437 20529
imp 12427 8211
imp 1040 23949
imp 11962 104
imp 1930 23951
all 23952
spec 23953 5 4695
spec 23950 1 23954
= 112 640
imp 23956 89
imp 1075 23957
intro 15209
intro 23959
mp 23958 4695 23960
intro 23961
dne 23962
mp 1075 23955 23963
mp 12510 4695 4695
intro 23965
intro 23966
mp 23914 4695 23967
intro 23968
dne 23969
mp 12510 23964 23970
refl 640
law 23972
subst 23948 5 1 23971 23973
subst 23940 643 17 23947 23974
mp 23956 4695 4695
intro 23976
intro 23977
mp 23958 4695 23978
intro 23979
dne 23980
subst 6071 640 17 23975 23981
mp 6070 4695 23982
intro 23983
gen 23984
mp 23917 23939 23985
intro 23986
dne 23987
mp 37 4695 23988
intro 23989
gen 23990
mp 23889 23911 23991
intro 23992
dne 23993
intro 23994
intro 23995
gen 23996
gen 23997
intro 23998
gen 23999
mp 23870 23883 24000
mp 1552 23864 24001
intro 24002
imp 23889 89
= 112 643
imp 24005 89
imp 12510 24006
imp 24007 89
imp 24008 89
all 24009
imp 24010 89
= 127 20529
imp 24012 89
imp 12427 24013
imp 24014 89
imp 24015 89
all 24016
imp 24017 89
spec 24016 1 4695
= 584 916
imp 24020 89
all 24021
imp 24022 89
imp 24023 89
imp 915 24024
imp 24025 89
imp 17452 24026
imp 1079 24027
all 24028
all 24029
imp 24030 17476
imp 24031 89
imp 24032 89
imp 17445 24033
imp 24034 89
imp 24035 89
all 24036
imp 24037 89
spec 12508 17 4695
= 911 17501
imp 24040 89
all 24041
imp 24042 89
+ 17506 909
= 274 24044
imp 24045 89
all 24046
imp 24047 89
imp 24048 89
imp 24043 24049
imp 24050 89
imp 819 24051
imp 1482 24052
all 24053
all 24054
imp 24055 17415
imp 24056 89
imp 24057 89
imp 17499 24058
imp 24059 89
spec 24036 5 4695
+ 6881 1
= 24062 17540
imp 24063 89
all 24064
imp 24065 89
+ 17545 3037
= 584 24067
imp 24068 89
all 24069
imp 24070 89
imp 24071 89
imp 24066 24072
imp 24073 89
imp 17538 24074
imp 9354 24075
= 911 17557
imp 24077 89
all 24078
imp 24079 89
+ 17562 909
= 591 24081
imp 24082 89
all 24083
imp 24084 89
imp 24085 89
imp 24080 24086
imp 24087 89
imp 600 24088
imp 3428 24089
all 24090
spec 24091 5 4695
spec 24076 1 24092
mp 2433 24093 17594
mp 819 24094 4695
intro 24095
intro 24096
gen 24097
gen 24098
mp 24055 4695 24099
mp 17414 24100 4695
intro 24101
mp 24057 17525 24102
intro 24103
mp 24060 24061 24104
intro 24105
mp 24038 24039 24106
intro 24107
mp 12510 4695 24108
+ 1487 1
= 24110 17612
imp 24111 89
all 24112
imp 24113 89
+ 17617 1486
= 112 24115
imp 24116 89
all 24117
imp 24118 89
imp 24119 89
imp 24114 24120
imp 24121 89
spec 17666 643 17735
mp 17637 24123 4695
+ 1084 1
= 24125 17639
imp 24126 89
all 24127
imp 24128 89
+ 17644 1083
= 127 24130
imp 24131 89
all 24132
imp 24133 89
imp 24134 89
imp 24129 24135
imp 24136 89
imp 17759 24137
imp 17745 24138
imp 2433 24052
all 24140
spec 24141 127 4695
spec 24139 1 24142
mp 17741 24143 17778
mp 17414 24144 4695
mp 24122 24124 24145
mp 24005 24109 24146
intro 24147
mp 24008 24019 24148
intro 24149
mp 24018 4695 24150
intro 24151
gen 24152
mp 17416 17430 24153
intro 24154
dne 24155
intro 24156
mp 1468 4695 17795
intro 24158
dne 24159
mp 1466 24157 24160
intro 24161
mp 955 4695 4695
intro 24163
intro 24164
mp 1468 4695 24165
intro 24166
dne 24167
mp 955 24162 24168
intro 24169
mp 1469 4695 4695
intro 24171
intro 24172
mp 1471 4695 24173
intro 24174
dne 24175
mp 1469 24170 24176
intro 24177
mp 1471 4695 17819
intro 24179
dne 24180
mp 254 24178 24181
intro 24182
mp 1472 24183 4695
mp 24011 4695 24184
intro 24185
gen 24186
mp 1474 4695 24187
intro 24188
dne 24189
mp 24004 4695 24190
intro 24191
gen 24192
mp 1477 4695 24193
intro 24194
dne 24195
intro 24196
gen 24197
gen 24198
mp 1523 24003 24199
intro 24200
mp 1441 4695 17929
intro 24202
dne 24203
mp 1439 17926 24204
intro 24205
mp 927 4695 4695
intro 24207
intro 24208
mp 1441 4695 24209
intro 24210
dne 24211
mp 927 24206 24212
intro 24213
mp 1442 4695 4695
intro 24215
intro 24216
mp 1444 4695 24217
intro 24218
dne 24219
mp 1442 24214 24220
intro 24221
mp 1444 4695 17819
intro 24223
dne 24224
mp 254 24222 24225
intro 24226
mp 1445 24227 4695
mp 17844 4695 24228
intro 24229
gen 24230
mp 1447 4695 24231
intro 24232
dne 24233
mp 14934 4695 24234
intro 24235
gen 24236
mp 1450 4695 24237
intro 24238
dne 24239
intro 24240
gen 24241
mp 1454 24201 24242
intro 24243
imp 204 89
spec 631 1 4695
spec 630 5 24246
mp 24245 24247 4695
mp 186 4695 24248
intro 24249
dne 24250
intro 24251
gen 24252
gen 24253
mp 1427 24244 24254
intro 24255
* 55 51
= 24257 1
+ 0 5
= 24259 5
= 7531 17
= 24257 5
imp 14938 1341
imp 1180 1401
imp 24264 89
imp 24265 89
imp 14940 24266
imp 24267 89
imp 24268 89
all 24269
imp 24270 89
imp 24271 89
all 24272
imp 24273 89
imp 24274 89
all 24275
imp 24276 89
imp 24277 89
all 24278
imp 24279 89
imp 5349 24280
imp 24281 89
imp 24263 24282
imp 24283 89
imp 24262 24284
imp 1512 24285
imp 938 24286
imp 1547 24287
imp 24261 24288
= 1343 112
imp 2576 1341
imp 1906 1401
imp 24292 89
imp 24293 89
imp 2582 24294
imp 24295 89
imp 24296 89
all 24297
imp 24298 89
imp 24299 89
all 24300
imp 24301 89
imp 24302 89
all 24303
imp 24304 89
imp 24305 89
all 24306
imp 24307 89
imp 2581 24308
imp 24309 89
imp 24291 24310
imp 24311 89
imp 1394 24312
imp 1109 24313
imp 1392 24314
imp 18041 24315
imp 24290 24316
all 24317
+ 0 127
= 24319 127
imp 16140 1341
imp 1613 1401
imp 24322 89
imp 24323 89
imp 16146 24324
imp 24325 89
imp 24326 89
all 24327
imp 24328 89
imp 24329 89
all 24330
imp 24331 89
imp 24332 89
all 24333
imp 24334 89
imp 24335 89
all 24336
imp 24337 89
imp 16145 24338
imp 24339 89
imp 24321 24340
imp 24341 89
imp 1394 24342
imp 12510 24343
imp 1392 24344
imp 1368 24345
imp 24320 24346
all 24347
all 24348
imp 16186 1341
imp 3364 1401
imp 24351 89
imp 24352 89
imp 16192 24353
imp 24354 89
imp 24355 89
all 24356
imp 24357 89
imp 24358 89
all 24359
imp 24360 89
imp 24361 89
all 24362
imp 24363 89
imp 24364 89
all 24365
imp 24366 89
imp 16191 24367
imp 24368 89
imp 24350 24369
imp 24370 89
imp 1394 24371
imp 1109 24372
imp 1392 24373
imp 1040 24374
imp 16115 24375
all 24376
all 24377
all 24378
imp 16232 1212
imp 1392 1300
imp 24381 89
imp 24382 89
imp 1257 24383
imp 24384 89
imp 24385 89
imp 16238 24386
imp 24387 89
imp 24388 89
all 24389
imp 24390 89
imp 24391 89
all 24392
imp 24393 89
imp 24394 89
all 24395
imp 24396 89
imp 24397 89
all 24398
imp 24399 89
imp 16237 24400
imp 24401 89
imp 24380 24402
imp 24403 89
imp 1206 24404
imp 1109 24405
imp 1392 24406
imp 1180 24407
imp 14940 24408
all 24409
all 24410
all 24411
all 24412
spec 20039 0 20040
spec 24413 51 24414
spec 24379 5 24415
spec 24349 1 24416
spec 24318 51 24417
spec 24289 1 24418
spec 3 5 4695
mp 24260 24419 24420
mp 952 24421 4695
mp 938 24422 4695
mp 952 24423 4695
* 240 51
= 24425 1
= 24425 52
refl 24257
law 24428
subst 24427 55 1 22844 24429
subst 24426 52 1 11249 24430
mp 24258 24424 24431
mp 16136 4695 24432
intro 24433
gen 24434
mp 987 17974 24435
intro 24436
dne 24437
gen 24438
mp 1423 24256 24439
intro 24440
spec 181 584 4695
imp 2760 7437
imp 5481 24443
= 4267 17
imp 24445 89
all 24446
imp 24447 89
imp 108 7894
imp 24448 24449
all 24450
spec 125 861 4695
spec 24451 274 24452
spec 24444 584 24453
mp 1211 24454 4695
mp 1218 24455 23463
mp 19968 24442 24456
intro 24457
dne 24458
intro 24459
mp 1213 4695 24460
+ 762 584
= 24462 795
imp 11962 15569
imp 24464 89
imp 24465 89
imp 2278 24466
imp 24467 89
imp 24468 89
imp 3364 24469
imp 24470 89
imp 24471 89
imp 24463 24472
imp 24473 89
imp 24474 89
all 24475
imp 24476 89
imp 24477 89
all 24478
imp 24479 89
imp 24480 89
all 24481
imp 24482 89
spec 1318 112 4695
= 5709 762
= 1207 1588
imp 24486 89
all 24487
imp 24488 89
+ 1593 591
= 17 24490
imp 24491 89
all 24492
imp 24493 89
imp 24494 89
imp 24489 24495
imp 24496 89
imp 24497 89
imp 1585 24498
imp 24499 89
imp 24500 89
imp 254 24501
imp 24502 89
imp 24503 89
all 24504
imp 24505 89
imp 24506 89
all 24507
imp 24508 89
imp 21324 89
imp 12427 24510
imp 24511 89
imp 24512 89
imp 1648 24513
imp 24514 89
imp 24515 89
imp 24509 24516
imp 24517 89
imp 24518 89
imp 24485 24519
imp 24520 89
imp 24521 89
all 24522
imp 24523 89
imp 24524 89
all 24525
imp 24526 89
spec 24481 17 4695
= 5714 591
= 3330 1623
imp 24530 89
all 24531
imp 24532 89
+ 1628 584
= 17 24534
imp 24535 89
all 24536
imp 24537 89
imp 24538 89
imp 24533 24539
imp 24540 89
imp 24541 89
imp 1620 24542
imp 24543 89
imp 24544 89
imp 254 24545
imp 24546 89
imp 24547 89
all 24548
imp 24549 89
imp 24550 89
all 24551
imp 24552 89
imp 21317 89
imp 12510 24554
imp 24555 89
imp 24556 89
imp 1180 24557
imp 24558 89
imp 24559 89
imp 24553 24560
imp 24561 89
imp 24562 89
imp 24529 24563
imp 24564 89
imp 24565 89
all 24566
imp 24567 89
spec 24525 5 4695
spec 24566 1 4695
mp 1144 4695 4695
mp 1180 4695 4695
mp 1206 23770 4695
intro 24573
mp 1727 15706 24574
intro 24575
mp 1844 24572 24576
intro 24577
mp 1847 24571 24578
intro 24579
mp 1850 24570 24580
intro 24581
mp 24568 24569 24582
intro 24583
mp 24527 24528 24584
intro 24585
mp 24483 24484 24586
intro 24587
intro 24588
mp 1321 24461 24589
intro 24590
intro 24591
intro 24592
intro 24593
intro 24594
intro 24595
gen 24596
gen 24597
gen 24598
gen 24599
gen 24600
gen 24601
gen 24602
mp 1336 24441 24603
intro 24604
intro 5456
mp 1001 4695 24606
spec 181 5 4695
imp 108 4176
imp 1841 24609
spec 17588 1 17589
spec 24610 5 24611
mp 186 24612 4695
mp 204 24613 4695
mp 19821 24608 24614
intro 24615
dne 24616
intro 24617
mp 1136 24607 24618
intro 24619
intro 24620
gen 24621
gen 24622
mp 1142 24605 24623
intro 24624
imp 362 354
spec 206 5 4695
spec 24626 1 24627
mp 200 24628 4695
imp 10246 89
spec 10245 1 4695
intro 4695
mp 990 4695 24632
mp 117 4695 4695
intro 24634
dne 24635
intro 24636
mp 991 24633 24637
intro 24638
mp 994 24631 24639
intro 24640
mp 24630 4695 24641
intro 24642
gen 24643
mp 203 24629 24644
intro 24645
dne 24646
mp 997 4695 24647
intro 24648
= 8474 5
imp 204 24650
imp 108 1000
imp 24652 89
imp 24651 24653
imp 24654 89
spec 995 0 4695
= 8476 1
spec 214 1 4695
spec 213 5 24658
mp 204 24659 4695
mp 108 24660 4695
subst 24657 1 5 24661 8480
intro 24662
mp 24651 4695 24663
mp 24652 24664 24606
intro 24665
mp 24655 24656 24666
intro 24667
mp 997 4695 24668
intro 24669
mp 200 24649 24670
intro 24671
dne 24672
gen 24673
gen 24674
mp 999 24625 24675
intro 24676
imp 1478 89
all 24678
imp 24679 89
imp 988 24680
all 24681
imp 1451 89
all 24683
imp 24684 89
ind 988
spec 24683 51 4695
mp 938 24687 4695
intro 24688
mp 24685 24686 24689
imp 20376 89
all 24691
imp 24692 89
spec 24691 58 4695
s 12431
+ 24695 1
= 24696 2438
imp 24697 89
all 24698
imp 24699 89
+ 2443 12431
= 17 24701
imp 24702 89
all 24703
imp 24704 89
imp 24705 89
imp 24700 24706
imp 24707 89
imp 24708 89
imp 6448 24709
imp 24710 89
imp 24711 89
imp 254 24712
imp 24713 89
imp 24714 89
all 24715
imp 24716 89
imp 24717 89
all 24718
imp 24719 89
imp 1512 24720
spec 984 5 4695
spec 24721 1 24722
mp 952 24723 4695
mp 982 24694 24724
intro 24725
mp 24693 4695 24726
intro 24727
gen 24728
mp 987 4695 24729
intro 24730
dne 24731
intro 24732
gen 24733
mp 24682 24690 24734
mp 989 24677 24735
intro 24736
* 635 127
s 24738
+ 24739 1
= 24740 2438
imp 24741 89
all 24742
imp 24743 89
+ 2443 24738
= 17 24745
imp 24746 89
all 24747
imp 24748 89
imp 24749 89
imp 24744 24750
imp 24751 89
imp 24752 89
imp 6448 24753
imp 24754 89
imp 24755 89
imp 254 24756
imp 24757 89
imp 24758 89
all 24759
imp 24760 89
imp 24761 89
all 24762
imp 24763 89
* 861 274
s 24765
+ 24766 1
= 24767 6599
imp 24768 89
all 24769
imp 24770 89
+ 6604 24765
= 17 24772
imp 24773 89
all 24774
imp 24775 89
imp 24776 89
imp 24771 24777
imp 24778 89
imp 24779 89
imp 6596 24780
imp 24781 89
imp 24782 89
imp 254 24783
imp 24784 89
imp 24785 89
all 24786
imp 24787 89
imp 24788 89
all 24789
imp 24790 89
= 7 453
imp 24792 89
all 24793
imp 24794 89
* 1 453
+ 24796 5
= 584 24797
imp 24798 89
all 24799
imp 24800 89
imp 24801 89
imp 24795 24802
imp 24803 89
imp 24804 273
imp 6593 24805
all 24806
all 24807
imp 24808 89
imp 24779 24809
imp 24810 89
imp 24811 89
all 24812
imp 24813 89
imp 24814 89
all 24815
imp 600 273
imp 3428 24817
all 24818
all 24819
imp 24820 89
imp 17078 24821
imp 24822 89
imp 24823 89
all 24824
imp 24825 89
imp 24826 89
all 24827
imp 24828 89
* 373 17
= 795 764
imp 24831 89
all 24832
imp 24833 89
imp 24834 89
imp 761 24835
imp 24836 89
imp 24837 273
imp 755 24838
all 24839
all 24840
imp 24841 89
imp 751 24842
imp 24843 89
imp 24844 89
all 24845
imp 24846 89
imp 24847 89
all 24848
imp 24849 89
all 24850
all 24851
spec 787 5 4695
spec 24852 1 24853
spec 785 373 24854
spec 24829 24830 24855
* 1048 584
s 24857
+ 24858 1
= 24859 3434
imp 24860 89
all 24861
imp 24862 89
+ 3439 24857
= 17 24864
imp 24865 89
all 24866
imp 24867 89
imp 24868 89
imp 24863 24869
imp 24870 89
imp 24871 89
imp 3431 24872
imp 24873 89
imp 24874 89
imp 254 24875
imp 24876 89
imp 24877 89
all 24878
imp 24879 89
imp 24880 89
all 24881
imp 24882 89
* 1013 591
s 24884
+ 24885 1
= 24886 7178
imp 24887 89
all 24888
imp 24889 89
+ 7183 24884
= 17 24891
imp 24892 89
all 24893
imp 24894 89
imp 24895 89
imp 24890 24896
imp 24897 89
imp 24898 89
imp 9148 24899
imp 24900 89
imp 24901 89
imp 254 24902
imp 24903 89
imp 24904 89
all 24905
imp 24906 89
imp 24907 89
all 24908
imp 24909 89
= 112 247
imp 24911 89
all 24912
imp 24913 89
imp 24914 89
imp 245 24915
imp 24916 89
= 274 916
imp 24918 89
all 24919
imp 24920 89
imp 24921 89
imp 915 24922
imp 24923 89
imp 17423 24924
imp 3428 24925
all 24926
all 24927
= 112 24864
imp 24929 89
all 24930
imp 24931 89
imp 24932 89
imp 24863 24933
imp 24934 89
imp 24935 89
imp 24928 24936
imp 24937 89
imp 24938 89
imp 24917 24939
imp 24940 89
imp 24941 89
all 24942
imp 24943 89
spec 24908 5 4695
spec 24942 1 4695
= 239 17871
imp 24947 89
all 24948
imp 24949 89
+ 17876 51
= 127 24951
imp 24952 89
all 24953
imp 24954 89
imp 24955 89
imp 24950 24956
imp 24957 89
= 231 861
imp 24959 89
all 24960
imp 24961 89
= 231 1048
imp 24963 89
all 24964
imp 24965 89
* 51 127
s 24967
= 7 24968
imp 24969 89
all 24970
imp 24971 89
* 1 24968
+ 24973 5
= 274 24974
imp 24975 89
all 24976
imp 24977 89
imp 24978 89
imp 24972 24979
imp 24980 89
imp 24981 17868
imp 24966 24982
spec 24807 0 4695
spec 24983 51 24984
spec 314 274 4695
mp 24962 24985 24986
mp 24958 24987 4695
mp 254 4695 24988
= 5 591
imp 24990 89
* 278 274
s 24992
= 911 24993
imp 24994 89
all 24995
imp 24996 89
* 1 24993
+ 24998 909
= 584 24999
imp 25000 89
all 25001
imp 25002 89
imp 25003 89
imp 24997 25004
imp 25005 89
= 18971 1013
imp 25007 89
all 25008
imp 25009 89
= 18188 1153
imp 25011 89
all 25012
imp 25013 89
* 6535 584
s 25015
= 7 25016
imp 25017 89
all 25018
imp 25019 89
* 1 25016
+ 25021 5
= 591 25022
imp 25023 89
all 25024
imp 25025 89
imp 25026 89
imp 25020 25027
imp 25028 89
* 6535 127
s 25030
= 7 25031
imp 25032 89
all 25033
imp 25034 89
* 1 25031
+ 25036 5
= 274 25037
imp 25038 89
all 25039
imp 25040 89
imp 25041 89
imp 25035 25042
imp 25043 89
imp 25029 25044
imp 25014 25045
imp 771 24804
imp 7172 25047
all 25048
spec 25049 6 4695
spec 25046 58 25050
= 18188 6
imp 25052 89
all 25053
imp 25054 89
imp 4176 25055
spec 175 6 4695
spec 25056 591 25057
mp 1079 25058 4695
mp 25010 25051 25059
= 737 795
imp 25061 89
all 25062
imp 25063 89
* 373 584
s 25065
= 7 25066
imp 25067 89
all 25068
imp 25069 89
* 1 25066
+ 25071 5
= 591 25072
imp 25073 89
all 25074
imp 25075 89
imp 25076 89
imp 25070 25077
imp 25078 89
= 24062 25016
imp 25080 89
all 25081
imp 25082 89
+ 25021 3037
= 591 25084
imp 25085 89
all 25086
imp 25087 89
imp 25088 89
imp 25083 25089
imp 25090 89
imp 25079 25091
imp 25064 25092
* 278 591
s 25094
= 911 25095
imp 25096 89
all 25097
imp 25098 89
* 1 25095
+ 25100 909
= 762 25101
imp 25102 89
all 25103
imp 25104 89
imp 25105 89
imp 25099 25106
imp 25107 89
imp 771 25108
imp 1008 25109
all 25110
spec 25111 5 4695
spec 25093 1 25112
mp 1079 25113 4695
all 25049
imp 2027 805
all 25116
all 25117
= 737 1153
imp 25119 89
all 25120
imp 25121 89
imp 696 25079
imp 25122 25123
imp 25118 25124
* 168 795
s 25126
= 7 25127
imp 25128 89
all 25129
imp 25130 89
* 1 25127
+ 25132 5
= 1004 25133
imp 25134 89
all 25135
imp 25136 89
imp 25137 89
imp 25131 25138
imp 25139 89
imp 25140 771
imp 1693 25141
all 25142
all 25143
imp 24804 771
imp 7172 25145
imp 25144 25146
all 25147
* 168 1004
s 25149
= 7 25150
imp 25151 89
all 25152
imp 25153 89
* 1 25150
+ 25155 5
= 1145 25156
imp 25157 89
all 25158
imp 25159 89
imp 25160 89
imp 25154 25161
imp 25162 89
imp 25163 804
imp 583 25164
all 25165
all 25166
imp 600 804
imp 812 25168
imp 25167 25169
all 25170
all 25171
* 168 1145
s 25173
= 7 25174
imp 25175 89
all 25176
imp 25177 89
* 1 25174
+ 25179 5
= 1266 25180
imp 25181 89
all 25182
imp 25183 89
imp 25184 89
imp 25178 25185
imp 25186 89
= 1004 593
imp 25188 89
all 25189
imp 25190 89
imp 25191 89
imp 590 25192
imp 25193 89
imp 25187 25194
imp 583 25195
all 25196
all 25197
= 762 715
imp 25199 89
all 25200
imp 25201 89
imp 25202 89
imp 713 25203
imp 25204 89
imp 25205 25140
imp 812 25206
imp 25198 25207
all 25208
all 25209
all 25210
* 168 1266
s 25212
= 7 25213
imp 25214 89
all 25215
imp 25216 89
* 1 25213
+ 25218 5
= 1229 25219
imp 25220 89
all 25221
imp 25222 89
imp 25223 89
imp 25217 25224
imp 25225 89
imp 25226 600
imp 583 25227
all 25228
all 25229
imp 819 25163
imp 812 25231
imp 25230 25232
all 25233
all 25234
all 25235
all 25236
= 1258 797
imp 25238 89
all 25239
imp 25240 89
imp 25241 89
imp 794 25242
imp 25243 89
imp 25244 600
imp 583 25245
all 25246
all 25247
= 1266 593
imp 25249 89
all 25250
imp 25251 89
imp 25252 89
imp 590 25253
imp 25254 89
imp 819 25255
imp 812 25256
imp 25248 25257
all 25258
all 25259
all 25260
all 25261
all 25262
spec 828 274 4695
spec 25263 127 25264
spec 25237 112 25265
spec 25211 17 25266
spec 25172 1048 25267
spec 25148 5 25268
spec 25125 1 25269
mp 25115 25270 4695
mp 6593 25271 4695
mp 273 25272 4695
mp 24804 25114 25273
mp 25006 25060 25274
intro 25275
= 25 762
imp 25277 89
all 25278
imp 25279 89
imp 8211 89
imp 25281 4176
imp 121 25282
spec 210 5 4695
spec 25283 591 25284
= 737 6
imp 25286 89
all 25287
imp 25288 89
imp 25289 121
spec 342 5 4695
spec 25290 591 25291
mp 6593 25292 4695
mp 25280 25285 25293
mp 24991 25294 4695
mp 1079 25276 25295
mp 923 4695 25296
intro 25297
s 8431
+ 25299 1
s 6
* 25301 127
s 25302
= 25300 25303
imp 25304 89
all 25305
imp 25306 89
* 1 25303
+ 25308 8431
= 274 25309
imp 25310 89
all 25311
imp 25312 89
imp 25313 89
imp 25307 25314
imp 25315 89
subst 14774 5 591 4695 14813
+ 1155 1
* 2031 127
s 25319
= 25318 25320
imp 25321 89
all 25322
imp 25323 89
* 1 25320
+ 25325 1154
= 274 25326
imp 25327 89
all 25328
imp 25329 89
imp 25330 89
imp 25324 25331
imp 25332 89
= 7 20533
imp 25334 89
all 25335
imp 25336 89
* 1 20533
+ 25338 5
= 127 25339
imp 25340 89
all 25341
imp 25342 89
imp 25343 89
imp 25337 25344
imp 25345 89
= 1207 20533
imp 25347 89
all 25348
imp 25349 89
+ 25338 591
= 127 25351
imp 25352 89
all 25353
imp 25354 89
imp 25355 89
imp 25350 25356
imp 25357 89
= 4053 20559
imp 25359 89
all 25360
imp 25361 89
* 1 20559
+ 25363 762
= 274 25364
imp 25365 89
all 25366
imp 25367 89
imp 25368 89
imp 25362 25369
imp 25370 89
= 7 20559
imp 25372 89
all 25373
imp 25374 89
+ 25363 5
= 274 25376
imp 25377 89
all 25378
imp 25379 89
imp 25380 89
imp 25375 25381
imp 25382 89
imp 25383 23546
imp 25371 25384
= 169 12982
imp 25386 89
all 25387
imp 25388 89
* 1 12982
+ 25390 17
= 584 25391
imp 25392 89
all 25393
imp 25394 89
imp 25395 89
imp 25389 25396
imp 25397 89
= 7 12982
imp 25399 89
all 25400
imp 25401 89
+ 25390 5
= 584 25403
imp 25404 89
all 25405
imp 25406 89
imp 25407 89
imp 25402 25408
imp 25409 89
imp 25410 104
imp 25398 25411
all 25412
= 169 25066
imp 25414 89
all 25415
imp 25416 89
+ 25071 17
= 591 25418
imp 25419 89
all 25420
imp 25421 89
imp 25422 89
imp 25417 25423
imp 25424 89
imp 25079 104
imp 25425 25426
all 25427
all 25428
= 762 534
imp 25430 89
all 25431
imp 25432 89
imp 25433 89
imp 532 25434
imp 25435 89
= 762 689
imp 25437 89
all 25438
imp 25439 89
imp 25440 89
imp 688 25441
imp 25442 89
imp 25443 104
imp 25436 25444
all 25445
all 25446
all 25447
spec 702 112 4695
spec 25448 17 25449
spec 25429 591 25450
spec 25413 584 25451
spec 25385 1 25452
= 1207 11422
imp 25454 89
all 25455
imp 25456 89
* 1 11422
+ 25458 591
= 584 25459
imp 25460 89
all 25461
imp 25462 89
imp 25463 89
imp 25457 25464
imp 25465 89
= 4053 1013
imp 25467 89
all 25468
imp 25469 89
= 4267 1153
imp 25471 89
all 25472
imp 25473 89
= 7 11530
imp 25475 89
all 25476
imp 25477 89
* 1 11530
+ 25479 5
= 591 25480
imp 25481 89
all 25482
imp 25483 89
imp 25484 89
imp 25478 25485
imp 25486 89
imp 25487 25383
imp 25474 25488
spec 25049 591 4695
spec 25489 584 25490
spec 92 1048 4695
mp 25470 25491 25492
mp 25466 25493 4695
mp 25358 25453 25494
= 169 497
imp 25496 89
all 25497
imp 25498 89
* 1 497
+ 25500 17
= 274 25501
imp 25502 89
all 25503
imp 25504 89
imp 25505 89
imp 25499 25506
imp 25507 89
subst 25508 5 591 4695 4695
mp 25346 25495 25509
subst 25333 584 1 25510 4695
subst 25316 591 5 25317 25511
mp 923 4695 25512
intro 25513
mp 24991 25298 25514
intro 25515
dne 25516
intro 25517
intro 25518
gen 25519
gen 25520
mp 6596 4695 25521
mp 24779 25522 4695
intro 25523
mp 24782 24989 25524
intro 25525
mp 24785 24946 25526
intro 25527
mp 24944 24945 25528
intro 25529
intro 25530
mp 24808 4695 4695
intro 25532
intro 25533
mp 24810 4695 25534
intro 25535
dne 25536
mp 24808 25531 25537
intro 25538
mp 24779 4695 4695
intro 25540
intro 25541
mp 24810 4695 25542
intro 25543
dne 25544
mp 24779 25539 25545
intro 25546
mp 24811 25547 4695
mp 24910 4695 25548
intro 25549
gen 25550
mp 24813 4695 25551
intro 25552
dne 25553
mp 24883 4695 25554
intro 25555
gen 25556
mp 24816 24856 25557
intro 25558
dne 25559
intro 25560
mp 751 4695 4695
intro 25562
intro 25563
mp 942 4695 25564
intro 25565
dne 25566
mp 751 25561 25567
intro 25568
mp 941 4695 4695
intro 25570
intro 25571
mp 942 4695 25572
intro 25573
dne 25574
mp 941 25569 25575
intro 25576
mp 943 4695 4695
intro 25578
intro 25579
mp 945 4695 25580
intro 25581
dne 25582
mp 943 25577 25583
intro 25584
mp 945 4695 17819
intro 25586
dne 25587
mp 254 25585 25588
intro 25589
mp 946 25590 4695
mp 24791 4695 25591
intro 25592
gen 25593
mp 948 4695 25594
intro 25595
dne 25596
mp 24764 4695 25597
intro 25598
gen 25599
mp 951 4695 25600
intro 25601
dne 25602
intro 25603
gen 25604
gen 25605
mp 985 24737 25606
intro 25607
= 51 247
imp 25609 89
all 25610
imp 25611 89
imp 25612 89
imp 245 25613
imp 25614 89
= 51 266
imp 25616 89
all 25617
imp 25618 89
imp 25619 89
imp 264 25620
imp 25621 89
= 51 916
imp 25623 89
all 25624
imp 25625 89
imp 25626 89
imp 915 25627
imp 25628 89
imp 25622 25629
imp 258 25630
all 25631
all 25632
imp 25615 89
imp 25633 25634
imp 25635 89
imp 25636 89
imp 25615 25637
imp 25638 89
imp 25639 89
all 25640
imp 25641 89
spec 936 51 4695
s 16108
= 239 25644
imp 25645 89
all 25646
imp 25647 89
* 1 25644
+ 25649 51
= 51 25650
imp 25651 89
all 25652
imp 25653 89
imp 25654 89
imp 25648 25655
imp 25656 89
* 168 51
s 25658
= 7 25659
imp 25660 89
all 25661
imp 25662 89
* 1 25659
+ 25664 5
= 51 25665
imp 25666 89
all 25667
imp 25668 89
imp 25669 89
imp 25663 25670
imp 25671 89
* 278 51
s 25673
= 911 25674
imp 25675 89
all 25676
imp 25677 89
* 1 25674
+ 25679 909
= 51 25680
imp 25681 89
all 25682
imp 25683 89
imp 25684 89
imp 25678 25685
imp 25686 89
imp 25672 25687
imp 258 25688
all 25689
all 25690
imp 25657 89
imp 25691 25692
imp 25693 89
imp 25694 89
imp 25657 25695
imp 25696 89
spec 25640 51 4695
+ 238 0
= 25699 25644
spec 25646 0 4695
= 25699 1
= 1 25644
= 25644 1
= 25644 193
refl 25644
law 25706
subst 25705 16108 51 16109 25707
subst 25704 238 4710 4751 25708
subst 25703 25644 4710 25709 25707
+ 4710 0
add0 4710
law 25712
= 25699 8474
refl 25699
law 25715
subst 25714 238 4710 4751 25716
subst 25702 25711 4710 25713 25717
subst 25702 4710 25644 25710 25718
mp 25700 25701 25719
intro 25720
mp 25648 4695 25721
* 0 25644
+ 25723 51
= 51 25724
spec 25652 0 4695
= 1 25724
= 25724 1
+ 0 51
spec 3 51 4695
= 25724 4809
= 25723 1
* 0 4710
spec 49 4710 4695
= 25723 48
refl 25723
law 25736
subst 25735 25644 4710 25709 25737
subst 25732 25733 0 25734 25738
refl 25724
law 25740
subst 25731 25723 0 25739 25741
subst 25728 25729 51 25730 25742
subst 25727 25724 51 25743 25741
mp 25725 25726 25744
intro 25745
mp 25654 25722 25746
intro 25747
mp 25657 4695 25748
imp 97 4176
imp 14938 25750
spec 17588 0 17589
spec 25751 5 25752
mp 258 25753 4695
spec 97 5 4695
mp 16114 25754 25755
mp 19821 24608 25756
intro 25757
dne 25758
intro 25759
intro 25760
gen 25761
gen 25762
mp 25691 4695 25763
mp 25657 25764 25748
intro 25765
mp 25694 25749 25766
intro 25767
mp 25697 25698 25768
intro 25769
mp 25642 25643 25770
intro 25771
mp 938 25608 25772
intro 25773
imp 2370 89
all 25775
imp 25776 89
imp 906 25777
all 25778
imp 2356 89
all 25780
imp 25781 89
ind 906
spec 25780 51 4695
spec 309 1 4695
mp 309 25784 25785
intro 25786
mp 25782 25783 25787
imp 2463 89
all 25789
imp 25790 89
spec 25789 8423 4695
s 11331
+ 25793 1
= 25794 2438
imp 25795 89
all 25796
imp 25797 89
+ 2443 11331
= 17 25799
imp 25800 89
all 25801
imp 25802 89
imp 25803 89
imp 25798 25804
imp 25805 89
imp 25806 89
imp 2436 25807
imp 25808 89
imp 25809 89
imp 254 25810
imp 25811 89
imp 25812 89
all 25813
imp 25814 89
imp 25815 89
all 25816
imp 25817 89
imp 2400 25818
imp 755 4217
all 25820
all 25821
imp 25822 849
imp 25823 89
imp 25824 89
imp 254 25825
imp 25826 89
imp 25827 89
all 25828
imp 25829 89
imp 25830 89
all 25831
imp 25832 89
= 17129 874
imp 25834 89
all 25835
imp 25836 89
+ 879 14429
= 17 25838
imp 25839 89
all 25840
imp 25841 89
imp 25842 89
imp 25837 25843
imp 25844 89
imp 25845 89
imp 16546 25846
imp 25847 89
imp 25848 89
imp 254 25849
imp 25850 89
imp 25851 89
all 25852
imp 25853 89
imp 25854 89
all 25855
imp 25856 89
imp 25833 25857
all 25858
spec 902 17 4695
spec 25859 5 25860
spec 25819 1 25861
mp 860 25862 4695
mp 899 25792 25863
intro 25864
mp 25791 4695 25865
intro 25866
gen 25867
mp 905 4695 25868
intro 25869
dne 25870
intro 25871
gen 25872
mp 25779 25788 25873
gen 25874
mp 908 25774 25875
intro 25876
s 12565
+ 25878 1
= 25879 6599
imp 25880 89
all 25881
imp 25882 89
+ 6604 12565
= 17 25884
imp 25885 89
all 25886
imp 25887 89
imp 25888 89
imp 25883 25889
imp 25890 89
imp 25891 89
imp 17018 25892
imp 25893 89
imp 25894 89
imp 254 25895
imp 25896 89
imp 25897 89
all 25898
imp 25899 89
imp 25900 89
all 25901
imp 25902 89
imp 25891 24809
imp 25904 89
imp 25905 89
all 25906
imp 25907 89
imp 25908 89
all 25909
spec 24829 16798 24855
s 12574
+ 25912 1
= 25913 3434
imp 25914 89
all 25915
imp 25916 89
+ 3439 12574
= 17 25918
imp 25919 89
all 25920
imp 25921 89
imp 25922 89
imp 25917 25923
imp 25924 89
imp 25925 89
imp 7116 25926
imp 25927 89
imp 25928 89
imp 254 25929
imp 25930 89
imp 25931 89
all 25932
imp 25933 89
imp 25934 89
all 25935
imp 25936 89
s 14575
+ 25938 1
= 25939 7178
imp 25940 89
all 25941
imp 25942 89
+ 7183 14575
= 17 25944
imp 25945 89
all 25946
imp 25947 89
imp 25948 89
imp 25943 25949
imp 25950 89
imp 25951 89
imp 7175 25952
imp 25953 89
imp 25954 89
imp 254 25955
imp 25956 89
imp 25957 89
all 25958
imp 25959 89
imp 25960 89
all 25961
imp 25962 89
= 274 5278
imp 25964 89
all 25965
imp 25966 89
imp 25967 89
imp 5277 25968
imp 25969 89
imp 17423 25970
imp 3428 25971
all 25972
all 25973
= 112 25918
imp 25975 89
all 25976
imp 25977 89
imp 25978 89
imp 25917 25979
imp 25980 89
imp 25981 89
imp 25974 25982
imp 25983 89
imp 25984 89
imp 24917 25985
imp 25986 89
imp 25987 89
all 25988
imp 25989 89
spec 25961 5 4695
spec 25988 1 4695
= 4204 24993
imp 25993 89
all 25994
imp 25995 89
+ 24998 4202
= 584 25997
imp 25998 89
all 25999
imp 26000 89
imp 26001 89
imp 25996 26002
imp 26003 89
spec 25046 12607 25050
mp 25010 26005 25059
= 5273 25016
imp 26007 89
all 26008
imp 26009 89
+ 25021 5271
= 591 26011
imp 26012 89
all 26013
imp 26014 89
imp 26015 89
imp 26010 26016
imp 26017 89
imp 25079 26018
imp 25064 26019
= 6726 25095
imp 26021 89
all 26022
imp 26023 89
+ 25100 6724
= 762 26025
imp 26026 89
all 26027
imp 26028 89
imp 26029 89
imp 26024 26030
imp 26031 89
imp 771 26032
imp 1008 26033
all 26034
spec 26035 5 4695
spec 26020 1 26036
mp 1079 26037 4695
mp 24804 26038 25273
mp 26004 26006 26039
intro 26040
mp 1079 26041 25295
mp 4216 4695 26042
intro 26043
* 17 1004
s 26045
+ 26046 1
= 26047 25303
imp 26048 89
all 26049
imp 26050 89
+ 25308 26045
= 274 26052
imp 26053 89
all 26054
imp 26055 89
imp 26056 89
imp 26051 26057
imp 26058 89
= 5273 25320
imp 26060 89
all 26061
imp 26062 89
+ 25325 5271
= 274 26064
imp 26065 89
all 26066
imp 26067 89
imp 26068 89
imp 26063 26069
imp 26070 89
subst 26071 584 1 25510 4695
subst 26059 591 5 25317 26072
mp 4216 4695 26073
intro 26074
mp 24991 26044 26075
intro 26076
dne 26077
intro 26078
intro 26079
gen 26080
gen 26081
mp 17018 4695 26082
mp 25891 26083 4695
intro 26084
mp 25894 24989 26085
intro 26086
mp 25897 25992 26087
intro 26088
mp 25990 25991 26089
intro 26090
intro 26091
mp 25904 4695 25534
intro 26093
dne 26094
mp 24808 26092 26095
intro 26096
mp 25891 4695 4695
intro 26098
intro 26099
mp 25904 4695 26100
intro 26101
dne 26102
mp 25891 26097 26103
intro 26104
mp 25905 26105 4695
mp 25963 4695 26106
intro 26107
gen 26108
mp 25907 4695 26109
intro 26110
dne 26111
mp 25937 4695 26112
intro 26113
gen 26114
mp 25910 25911 26115
intro 26116
dne 26117
intro 26118
mp 850 4695 25564
intro 26120
dne 26121
mp 751 26119 26122
intro 26123
mp 848 4695 4695
intro 26125
intro 26126
mp 850 4695 26127
intro 26128
dne 26129
mp 848 26124 26130
intro 26131
mp 851 4695 4695
intro 26133
intro 26134
mp 853 4695 26135
intro 26136
dne 26137
mp 851 26132 26138
intro 26139
mp 853 4695 17819
intro 26141
dne 26142
mp 254 26140 26143
intro 26144
mp 854 26145 4695
mp 25903 4695 26146
intro 26147
gen 26148
mp 856 4695 26149
intro 26150
dne 26151
mp 17015 4695 26152
intro 26153
gen 26154
mp 859 4695 26155
intro 26156
dne 26157
intro 26158
gen 26159
gen 26160
gen 26161
mp 903 25877 26162
intro 26163
* 373 591
s 26165
= 7 26166
imp 26167 89
all 26168
imp 26169 89
* 1 26166
+ 26171 5
= 762 26172
imp 26173 89
all 26174
imp 26175 89
imp 26176 89
imp 26170 26177
imp 26178 89
imp 26179 89
all 26180
imp 804 89
all 26182
imp 26183 89
= 1004 266
imp 26185 89
all 26186
imp 26187 89
imp 26188 89
imp 264 26189
imp 26190 89
imp 26191 89
all 26192
imp 26193 89
all 26194
spec 410 584 4695
spec 26195 274 26196
spec 26184 5 26197
= 169 26166
imp 26199 89
all 26200
imp 26201 89
+ 26171 17
= 762 26203
imp 26204 89
all 26205
imp 26206 89
imp 26207 89
imp 26202 26208
imp 26209 89
* 633 762
s 26211
= 7 26212
imp 26213 89
all 26214
imp 26215 89
* 1 26212
+ 26217 5
= 795 26218
imp 26219 89
all 26220
imp 26221 89
imp 26222 89
imp 26216 26223
imp 26224 89
* 633 584
s 26226
= 169 26227
imp 26228 89
all 26229
imp 26230 89
* 1 26227
+ 26232 17
= 591 26233
imp 26234 89
all 26235
imp 26236 89
imp 26237 89
imp 26231 26238
imp 26239 89
= 7 26227
imp 26241 89
all 26242
imp 26243 89
+ 26232 5
= 591 26245
imp 26246 89
all 26247
imp 26248 89
imp 26249 89
imp 26244 26250
imp 26251 89
imp 26252 104
imp 26240 26253
* 635 591
s 26255
= 169 26256
imp 26257 89
all 26258
imp 26259 89
* 1 26256
+ 26261 17
= 762 26262
imp 26263 89
all 26264
imp 26265 89
imp 26266 89
imp 26260 26267
imp 26268 89
= 7 26256
imp 26270 89
all 26271
imp 26272 89
+ 26261 5
= 762 26274
imp 26275 89
all 26276
imp 26277 89
imp 26278 89
imp 26273 26279
imp 26280 89
imp 26281 104
imp 26269 26282
all 26283
* 373 762
s 26285
= 169 26286
imp 26287 89
all 26288
imp 26289 89
* 1 26286
+ 26291 17
= 795 26292
imp 26293 89
all 26294
imp 26295 89
imp 26296 89
imp 26290 26297
imp 26298 89
= 7 26286
imp 26300 89
all 26301
imp 26302 89
+ 26291 5
= 795 26304
imp 26305 89
all 26306
imp 26307 89
imp 26308 89
imp 26303 26309
imp 26310 89
imp 26311 104
imp 26299 26312
all 26313
all 26314
= 1004 534
imp 26316 89
all 26317
imp 26318 89
imp 26319 89
imp 532 26320
imp 26321 89
= 1004 689
imp 26323 89
all 26324
imp 26325 89
imp 26326 89
imp 688 26327
imp 26328 89
imp 26329 104
imp 26322 26330
all 26331
all 26332
all 26333
spec 702 274 4695
spec 26334 127 26335
spec 26315 17 26336
spec 26284 1 26337
spec 26254 5 26338
imp 26225 26252
imp 1687 26340
imp 755 25141
all 26342
spec 26343 17 4695
spec 26341 1 26344
mp 2021 26345 4695
mp 26179 26346 4695
mp 17538 26339 26347
mp 17708 26348 4695
subst 26225 1 5 26349 4695
mp 26210 4695 26350
intro 26351
gen 26352
mp 26181 26198 26353
intro 26354
dne 26355
intro 26356
intro 26357
intro 26358
gen 26359
gen 26360
gen 26361
gen 26362
gen 26363
gen 26364
gen 26365
mp 829 26164 26366
intro 26367
imp 436 358
imp 235 26369
all 26370
+ 5968 1
= 26372 5
imp 26373 89
all 26374
imp 26375 89
imp 26376 89
imp 26371 26377
imp 26378 89
imp 26379 89
imp 235 26380
imp 26381 89
imp 26382 89
all 26383
= 5971 5
imp 26385 89
all 26386
imp 26387 89
imp 26388 89
imp 361 26389
imp 26390 89
imp 26391 89
imp 235 26392
imp 26393 89
imp 26394 89
all 26395
imp 26396 89
spec 371 113 4695
spec 26397 5 26398
imp 804 273
imp 1482 26400
all 26401
all 26402
imp 26403 89
imp 1535 26404
imp 26405 89
imp 26406 89
all 26407
imp 26408 89
imp 26409 89
all 26410
imp 26411 89
imp 771 722
imp 755 26413
all 26414
all 26415
imp 26416 89
all 26417
imp 10203 358
imp 235 26419
all 26420
imp 804 722
imp 1482 26422
all 26423
all 26424
imp 26425 89
all 26426
imp 26427 89
imp 2857 26428
imp 26421 26429
imp 235 26430
imp 25140 722
imp 583 26432
all 26433
all 26434
imp 26435 89
all 26436
imp 26437 89
imp 2760 26438
imp 361 26439
imp 235 26440
all 26441
= 1145 593
imp 26443 89
all 26444
imp 26445 89
imp 26446 89
imp 590 26447
imp 26448 89
imp 26449 722
imp 583 26450
all 26451
all 26452
imp 26453 89
all 26454
imp 26455 89
imp 5076 26456
imp 361 26457
imp 235 26458
all 26459
all 26460
spec 735 127 4695
spec 26461 112 26462
spec 26442 17 26463
spec 26431 1 26464
mp 235 26465 4695
mp 26371 26466 4695
= 2248 5968
imp 26468 89
all 26469
imp 26470 89
= 1214 1881
imp 26472 89
all 26473
imp 26474 89
imp 26388 2857
imp 26475 26476
= 2756 17
imp 26478 89
all 26479
imp 26480 89
imp 108 2760
imp 26481 26482
all 26483
spec 125 127 4695
spec 26484 4926 26485
spec 26477 1 26486
= 4926 4926
spec 26469 5 4695
refl 4926
law 26490
mp 26488 26489 26491
intro 26492
mp 26471 26487 26493
mp 26376 26494 4695
mp 2252 26467 26495
imp 25140 273
imp 1079 26497
all 26498
all 26499
imp 26500 89
imp 18029 26501
imp 26502 89
imp 26503 89
all 26504
imp 26505 89
imp 26506 89
all 26507
imp 26508 89
= 634 24695
imp 26510 89
all 26511
imp 26512 89
* 1 24695
+ 26514 127
= 5 26515
imp 26516 89
all 26517
imp 26518 89
imp 26519 89
imp 26513 26520
imp 26521 89
= 127 24797
imp 26523 89
all 26524
imp 26525 89
imp 26526 89
imp 24795 26527
imp 26528 89
= 112 24797
imp 26530 89
all 26531
imp 26532 89
imp 26533 89
imp 24795 26534
imp 26535 89
imp 26529 26536
imp 1482 26537
all 26538
all 26539
imp 26540 89
imp 26522 26541
imp 26542 89
imp 26543 89
all 26544
imp 10203 488
imp 235 26546
all 26547
= 8 584
imp 26549 89
all 26550
imp 26551 89
imp 26552 569
imp 235 26553
all 26554
s 12434
= 169 26556
imp 26557 89
all 26558
imp 26559 89
* 1 26556
+ 26561 17
= 5 26562
imp 26563 89
all 26564
imp 26565 89
imp 26566 89
imp 26560 26567
imp 26568 89
= 274 593
imp 26570 89
all 26571
imp 26572 89
imp 26573 89
imp 590 26574
imp 26575 89
imp 26576 607
imp 1079 26577
all 26578
all 26579
imp 26580 89
imp 26569 26581
imp 26582 89
imp 26583 89
all 26584
imp 26585 89
imp 354 26586
imp 26555 26587
imp 565 26588
imp 354 440
imp 235 26590
all 26591
= 5 17701
imp 26593 89
all 26594
imp 26595 89
imp 26596 89
imp 17700 26597
imp 26598 89
= 584 764
imp 26600 89
all 26601
imp 26602 89
imp 26603 89
imp 761 26604
imp 26605 89
= 112 764
imp 26607 89
all 26608
imp 26609 89
imp 26610 89
imp 761 26611
imp 26612 89
imp 26606 26613
imp 583 26614
all 26615
all 26616
imp 26617 89
imp 26599 26618
imp 26619 89
imp 26620 89
all 26621
imp 26622 89
imp 436 26623
imp 26592 26624
imp 432 26625
all 26626
spec 623 1 4695
spec 622 5 26628
spec 26627 112 26629
spec 26589 17 26630
mp 319 26631 4695
mp 26548 26632 4695
= 5971 17
imp 26634 89
all 26635
imp 26636 89
= 113 1881
imp 26638 89
all 26639
imp 26640 89
= 128 13759
imp 26642 89
all 26643
imp 26644 89
+ 13759 1
= 26646 5
imp 26647 89
all 26648
imp 26649 89
imp 26650 707
imp 26645 26651
imp 108 2252
imp 10255 26653
all 26654
spec 125 17 4695
spec 26655 5968 26656
spec 26652 5 26657
+ 17 274
= 26659 5968
spec 26639 274 4695
spec 10019 274 10020
mp 26660 26661 26662
intro 26663
mp 26641 26658 26664
mp 26637 26665 4695
mp 117 26633 26666
= 3330 1050
imp 26668 89
all 26669
imp 26670 89
+ 1055 584
= 17 26672
imp 26673 89
all 26674
imp 26675 89
imp 26676 89
imp 26671 26677
imp 26678 89
imp 25163 273
imp 1044 26680
all 26681
all 26682
imp 26683 89
imp 26679 26684
imp 26685 89
imp 26686 89
all 26687
imp 26688 89
imp 26689 89
all 26690
imp 26691 89
spec 26690 1 4695
imp 804 26536
imp 1482 26694
all 26695
all 26696
imp 26697 89
imp 26522 26698
imp 26699 89
spec 26504 17 4695
mp 26522 4695 4695
= 274 25072
imp 26703 89
all 26704
imp 26705 89
imp 26706 89
imp 25070 26707
imp 26708 89
= 127 25072
imp 26710 89
all 26711
imp 26712 89
imp 26713 89
imp 25070 26714
imp 26715 89
imp 26709 26716
imp 5911 26717
= 274 764
imp 26719 89
all 26720
imp 26721 89
imp 26722 89
imp 761 26723
imp 26724 89
imp 26606 26725
imp 1044 26726
all 26727
spec 26728 5 4695
spec 26718 1 26729
mp 1482 26730 4695
* 373 795
s 26732
= 7 26733
imp 26734 89
all 26735
imp 26736 89
* 1 26733
+ 26738 5
= 1004 26739
imp 26740 89
all 26741
imp 26742 89
imp 26743 89
imp 26737 26744
imp 26745 89
imp 26746 26709
imp 5911 26747
imp 25163 26606
imp 1044 26749
all 26750
spec 26751 5 4695
spec 26748 1 26752
mp 1482 26753 4695
mp 804 26754 4695
mp 26529 26731 26755
intro 26756
intro 26757
gen 26758
gen 26759
mp 26697 26702 26760
intro 26761
mp 26700 26701 26762
intro 26763
mp 26506 26693 26764
intro 26765
intro 26766
mp 26540 4695 4695
intro 26768
intro 26769
mp 26542 4695 26770
intro 26771
dne 26772
mp 26540 26767 26773
intro 26774
intro 26702
intro 26776
mp 26542 4695 26777
intro 26778
dne 26779
mp 26522 26775 26780
intro 26781
mp 26543 26782 4695
mp 26692 4695 26783
intro 26784
gen 26785
mp 26545 26667 26786
intro 26787
dne 26788
mp 26509 4695 26789
intro 26790
gen 26791
mp 26418 26496 26792
intro 26793
dne 26794
intro 26795
mp 26376 4695 4695
intro 26797
intro 26798
mp 26378 4695 26799
intro 26800
dne 26801
mp 26376 26796 26802
intro 26803
mp 26371 4695 4695
intro 26805
intro 26806
mp 26378 4695 26807
intro 26808
dne 26809
mp 26371 26804 26810
intro 26811
mp 26379 4695 4695
intro 26813
intro 26814
mp 26381 4695 26815
intro 26816
dne 26817
mp 26379 26812 26818
intro 26819
mp 235 4695 4695
intro 26821
intro 26822
mp 26381 4695 26823
intro 26824
dne 26825
mp 235 26820 26826
intro 26827
mp 26382 26828 4695
mp 26412 4695 26829
intro 26830
gen 26831
mp 26384 26399 26832
intro 26833
dne 26834
gen 26835
gen 26836
gen 26837
gen 26838
mp 788 26368 26839
intro 26840
imp 771 26536
imp 15933 26842
all 26843
all 26844
imp 26845 89
all 26846
imp 26847 89
imp 354 26848
all 26849
spec 26849 5 4695
spec 92 5 4695
mp 19826 26851 26852
intro 26853
= 169 633
imp 26855 89
all 26856
imp 26857 89
imp 26858 26842
all 26859
all 26860
imp 26861 89
all 26862
imp 26863 89
imp 495 26864
imp 26849 26865
all 26866
imp 258 723
all 26868
all 26869
imp 26870 89
all 26871
imp 26872 89
imp 16114 26873
ind 26849
= 0 266
imp 26876 89
all 26877
imp 26878 89
imp 26879 89
imp 264 26880
imp 26881 89
imp 24804 26882
imp 258 26883
all 26884
all 26885
spec 26871 0 4695
mp 26886 26887 25763
intro 26888
intro 26889
mp 26874 26875 26890
mp 354 4695 4695
imp 804 607
imp 6531 26893
all 26894
all 26895
imp 26896 89
all 26897
imp 26898 89
imp 25079 89
all 26900
imp 771 89
all 26902
imp 26903 89
= 795 266
imp 26905 89
all 26906
imp 26907 89
imp 26908 89
imp 264 26909
imp 26910 89
imp 26911 89
all 26912
imp 26913 89
all 26914
spec 410 274 4695
spec 26915 127 26916
spec 26904 5 26917
imp 25140 26613
imp 865 26919
all 26920
all 26921
imp 26922 89
all 26923
imp 26924 89
* 633 274
s 26926
= 169 26927
imp 26928 89
all 26929
imp 26930 89
* 1 26927
+ 26932 17
= 5 26933
imp 26934 89
all 26935
imp 26936 89
imp 26937 89
imp 26931 26938
imp 26939 89
imp 26725 26613
imp 755 26941
all 26942
all 26943
imp 26944 89
imp 26940 26945
imp 26946 89
imp 26947 89
all 26948
= 59 584
imp 26950 89
all 26951
imp 26952 89
imp 10203 26953
imp 235 26954
all 26955
* 635 584
s 26957
= 169 26958
imp 26959 89
all 26960
imp 26961 89
* 1 26958
+ 26963 17
= 5 26964
imp 26965 89
all 26966
imp 26967 89
imp 26968 89
imp 26962 26969
imp 26970 89
= 584 797
imp 26972 89
all 26973
imp 26974 89
imp 26975 89
imp 794 26976
imp 26977 89
= 112 797
imp 26979 89
all 26980
imp 26981 89
imp 26982 89
imp 794 26983
imp 26984 89
imp 26978 26985
imp 1482 26986
all 26987
all 26988
imp 26989 89
imp 26971 26990
imp 26991 89
imp 26992 89
all 26993
imp 26994 89
imp 10203 26995
imp 26956 26996
imp 5151 26997
= 59 591
imp 26999 89
all 27000
imp 27001 89
imp 354 27002
imp 235 27003
all 27004
= 5 26203
imp 27006 89
all 27007
imp 27008 89
imp 27009 89
imp 26202 27010
imp 27011 89
= 591 25133
imp 27013 89
all 27014
imp 27015 89
imp 27016 89
imp 25131 27017
imp 27018 89
= 112 25133
imp 27020 89
all 27021
imp 27022 89
imp 27023 89
imp 25131 27024
imp 27025 89
imp 27019 27026
imp 583 27027
all 27028
all 27029
imp 27030 89
imp 27012 27031
imp 27032 89
imp 27033 89
all 27034
imp 27035 89
imp 26552 27036
imp 27005 27037
imp 5270 27038
all 27039
= 762 593
imp 27041 89
all 27042
imp 27043 89
imp 27044 89
imp 590 27045
imp 27046 89
imp 27047 607
imp 583 27048
all 27049
all 27050
imp 27051 89
imp 579 27052
imp 27053 89
imp 27054 89
all 27055
imp 27056 89
imp 354 27057
imp 572 27058
imp 565 27059
all 27060
all 27061
spec 623 5 4695
spec 27062 112 27063
spec 27040 17 27064
spec 26998 1 27065
mp 432 27066 4695
= 8 591
imp 27068 89
all 27069
imp 27070 89
imp 27071 26953
imp 235 27072
spec 27073 1 4695
mp 235 27074 4695
imp 2252 108
imp 10250 27076
spec 125 1 4695
spec 124 112 27078
spec 27077 274 27079
mp 436 27080 4695
mp 16326 27081 4695
mp 26552 27075 27082
intro 27083
intro 27084
gen 27085
mp 443 27067 27086
imp 5076 108
imp 25280 27088
spec 124 584 27078
spec 27089 112 27090
* 633 591
s 27092
= 7 27093
imp 27094 89
all 27095
imp 27096 89
* 1 27093
+ 27098 5
= 762 27099
imp 27100 89
all 27101
imp 27102 89
imp 27103 89
imp 27097 27104
imp 27105 89
= 8 762
imp 27107 89
all 27108
imp 27109 89
imp 27106 27110
= 8 795
imp 27112 89
all 27113
imp 27114 89
imp 804 27115
all 27116
= 8 1004
imp 27118 89
all 27119
imp 27120 89
imp 26191 27121
all 27122
all 27123
spec 628 584 4695
spec 27124 274 27125
spec 27117 17 27126
spec 27111 1 27127
mp 25079 27128 4695
mp 27071 27091 27129
mp 8764 27130 4695
mp 436 27087 27131
imp 25163 26985
imp 2433 27133
all 27134
all 27135
imp 27136 89
all 27137
imp 27138 89
spec 27137 1 4695
= 5 274
imp 27141 89
= 584 26304
imp 27143 89
all 27144
imp 27145 89
imp 27146 89
imp 26303 27147
imp 27148 89
= 127 26304
imp 27150 89
all 27151
imp 27152 89
imp 27153 89
imp 26303 27154
imp 27155 89
imp 27149 27156
imp 5856 27157
= 274 25133
imp 27159 89
all 27160
imp 27161 89
imp 27162 89
imp 25131 27163
imp 27164 89
imp 27019 27165
imp 1079 27166
all 27167
spec 27168 5 4695
spec 27158 1 27169
mp 755 27170 4695
* 373 1004
s 27172
= 7 27173
imp 27174 89
all 27175
imp 27176 89
* 1 27173
+ 27178 5
= 1145 27179
imp 27180 89
all 27181
imp 27182 89
imp 27183 89
imp 27177 27184
imp 27185 89
imp 27186 27149
imp 5856 27187
imp 25187 27019
imp 1079 27189
all 27190
spec 27191 5 4695
spec 27188 1 27192
mp 755 27193 4695
mp 25140 27194 4695
mp 26725 27171 27195
intro 27196
spec 25283 274 25284
spec 25290 274 25291
mp 865 27199 4695
mp 14781 27198 27200
mp 27142 27201 4695
mp 755 27197 27202
mp 26613 4695 27203
intro 27204
* 6 762
s 27206
= 169 27207
imp 27208 89
all 27209
imp 27210 89
* 1 27207
+ 27212 17
= 127 27213
imp 27214 89
all 27215
imp 27216 89
imp 27217 89
imp 27211 27218
imp 27219 89
subst 14774 5 274 4695 14813
* 861 795
s 27222
= 7 27223
imp 27224 89
all 27225
imp 27226 89
* 1 27223
+ 27228 5
= 1004 27229
imp 27230 89
all 27231
imp 27232 89
imp 27233 89
imp 27227 27234
imp 27235 89
* 1048 762
s 27237
= 7 27238
imp 27239 89
all 27240
imp 27241 89
* 1 27238
+ 27243 5
= 127 27244
imp 27245 89
all 27246
imp 27247 89
imp 27248 89
imp 27242 27249
imp 27250 89
= 634 27223
imp 27252 89
all 27253
imp 27254 89
+ 27228 127
= 1004 27256
imp 27257 89
all 27258
imp 27259 89
imp 27260 89
imp 27255 27261
imp 27262 89
* 1048 1004
s 27264
= 1012 27265
imp 27266 89
all 27267
imp 27268 89
* 1 27265
+ 27270 274
= 1145 27271
imp 27272 89
all 27273
imp 27274 89
imp 27275 89
imp 27269 27276
imp 27277 89
= 7 27265
imp 27279 89
all 27280
imp 27281 89
+ 27270 5
= 1145 27283
imp 27284 89
all 27285
imp 27286 89
imp 27287 89
imp 27282 27288
imp 27289 89
imp 27290 6071
imp 27278 27291
* 1013 1145
s 27293
= 169 27294
imp 27295 89
all 27296
imp 27297 89
* 1 27294
+ 27299 17
= 1266 27300
imp 27301 89
all 27302
imp 27303 89
imp 27304 89
imp 27298 27305
imp 27306 89
= 7 27294
imp 27308 89
all 27309
imp 27310 89
+ 27299 5
= 1266 27312
imp 27313 89
all 27314
imp 27315 89
imp 27316 89
imp 27311 27317
imp 27318 89
imp 27319 104
imp 27307 27320
all 27321
* 373 1266
s 27323
= 169 27324
imp 27325 89
all 27326
imp 27327 89
* 1 27324
+ 27329 17
= 1229 27330
imp 27331 89
all 27332
imp 27333 89
imp 27334 89
imp 27328 27335
imp 27336 89
= 7 27324
imp 27338 89
all 27339
imp 27340 89
+ 27329 5
= 1229 27342
imp 27343 89
all 27344
imp 27345 89
imp 27346 89
imp 27341 27347
imp 27348 89
imp 27349 104
imp 27337 27350
all 27351
all 27352
= 1258 534
imp 27354 89
all 27355
imp 27356 89
imp 27357 89
imp 532 27358
imp 27359 89
= 1258 689
imp 27361 89
all 27362
imp 27363 89
imp 27364 89
imp 688 27365
imp 27366 89
imp 27367 104
imp 27360 27368
all 27369
all 27370
all 27371
spec 702 795 4695
spec 27372 762 27373
spec 27353 274 27374
spec 27322 112 27375
spec 27292 1 27376
mp 27263 27377 4695
mp 27236 27378 4695
subst 27251 112 1 27379 4695
intro 27380
* 6 1004
s 27382
= 169 27383
imp 27384 89
all 27385
imp 27386 89
* 1 27383
+ 27388 17
= 1145 27389
imp 27390 89
all 27391
imp 27392 89
imp 27393 89
imp 27387 27394
imp 27395 89
subst 23586 274 5 27221 23647
subst 27396 5 274 27397 4695
mp 27236 27381 27398
subst 27220 274 5 27221 27399
mp 26613 4695 27400
intro 27401
mp 27142 27205 27402
intro 27403
dne 27404
intro 27405
intro 27406
gen 27407
gen 27408
mp 26922 27140 27409
intro 27410
intro 27411
mp 26944 4695 4695
intro 27413
intro 27414
mp 26946 4695 27415
intro 27416
dne 27417
mp 26944 27412 27418
intro 27419
mp 26940 4695 4695
intro 27421
intro 27422
mp 26946 4695 27423
intro 27424
dne 27425
mp 26940 27420 27426
intro 27427
mp 26947 27428 4695
mp 27139 4695 27429
intro 27430
gen 27431
mp 26949 27132 27432
intro 27433
dne 27434
mp 26925 4695 27435
intro 27436
gen 27437
mp 26901 26918 27438
intro 27439
dne 27440
mp 26899 4695 27441
intro 27442
gen 27443
mp 26847 26892 27444
intro 27445
dne 27446
intro 27447
= 25 168
imp 27449 89
all 27450
imp 27451 89
imp 186 108
imp 27452 27453
spec 124 193 27078
spec 27454 17 27455
spec 102 1 4695
mp 102 27456 27457
mp 495 27458 4695
mp 354 27448 27459
intro 27460
intro 27461
gen 27462
mp 26867 26891 27463
mp 26850 26854 27464
intro 27465
intro 27466
intro 27467
gen 27468
gen 27469
gen 27470
gen 27471
mp 736 26841 27472
intro 27473
+ 542 5
= 27475 274
imp 27476 89
all 27477
imp 27478 89
imp 27479 89
imp 688 27480
imp 27481 89
+ 542 17
= 27483 274
imp 27484 89
all 27485
imp 27486 89
imp 27487 89
imp 532 27488
imp 27489 89
= 737 26927
imp 27491 89
all 27492
imp 27493 89
* 26927 1
+ 27495 112
= 27496 584
imp 27497 89
all 27498
imp 27499 89
imp 27500 89
imp 27494 27501
imp 27502 89
= 7 26927
imp 27504 89
all 27505
imp 27506 89
+ 27495 5
= 27508 584
imp 27509 89
all 27510
imp 27511 89
imp 27512 89
imp 27507 27513
imp 27514 89
imp 27515 8211
imp 27503 27516
* 26958 1
+ 27518 17
= 27519 591
imp 27520 89
all 27521
imp 27522 89
imp 27523 89
imp 26962 27524
imp 27525 89
= 7 26958
imp 27527 89
all 27528
imp 27529 89
+ 27518 5
= 27531 591
imp 27532 89
all 27533
imp 27534 89
imp 27535 89
imp 27530 27536
imp 27537 89
imp 27538 104
imp 27526 27539
all 27540
= 659 762
imp 27542 89
all 27543
imp 27544 89
imp 27545 89
imp 658 27546
imp 27547 89
= 379 762
imp 27549 89
all 27550
imp 27551 89
imp 27552 89
imp 377 27553
imp 27554 89
imp 27555 104
imp 27548 27556
all 27557
all 27558
spec 678 127 4695
spec 27559 259 27560
spec 27541 5 27561
spec 27517 1 27562
+ 26932 5
= 584 27564
imp 27565 89
all 27566
imp 27567 89
imp 27568 89
imp 27507 27569
imp 27570 89
imp 27571 27515
* 586 1
+ 27573 5
= 27574 591
imp 27575 89
all 27576
imp 27577 89
imp 27578 89
imp 590 27579
imp 27580 89
imp 600 27581
all 27582
= 762 266
imp 27584 89
all 27585
imp 27586 89
imp 27587 89
imp 264 27588
imp 27589 89
= 393 762
imp 27591 89
all 27592
imp 27593 89
imp 27594 89
imp 264 27595
imp 27596 89
imp 27590 27597
all 27598
all 27599
spec 683 127 4695
spec 27600 112 27601
spec 27583 17 27602
spec 27572 5 27603
mp 541 27604 4695
mp 27490 27563 27605
spec 27572 1 27603
mp 696 27607 4695
mp 27482 27606 27608
intro 27609
intro 27610
gen 27611
gen 27612
gen 27613
gen 27614
gen 27615
mp 703 27474 27616
intro 27617
mp 264 4695 4695
intro 27619
intro 27620
mp 272 4695 27621
intro 27622
dne 27623
mp 264 4695 27624
mp 270 4695 4695
intro 27626
intro 27627
mp 272 4695 27628
intro 27629
dne 27630
spec 27485 1 4695
* 500 5
+ 27633 17
= 27634 1
subst 23651 127 266 4695 23756
= 27634 42
= 542 533
spec 66 260 4695
spec 27638 1 27639
refl 393
law 27641
subst 27637 392 265 27640 27642
subst 27635 266 127 27636 27643
mp 394 27632 27644
intro 27645
mp 27487 4695 27646
intro 27647
gen 27648
mp 269 27631 27649
intro 27650
dne 27651
mp 397 27625 27652
intro 27653
intro 27654
gen 27655
gen 27656
gen 27657
gen 27658
mp 684 27618 27659
intro 27660
imp 645 89
all 27662
+ 640 17
= 641 27664
= 4717 4957
imp 27666 20070
spec 23741 17 23742
spec 27667 640 27668
+ 10437 127
= 27670 1
+ 20529 112
+ 10437 112
= 27672 27673
imp 354 8211
imp 121 27675
spec 214 5 4695
spec 27676 1 27677
= 737 635
imp 27679 89
all 27680
imp 27681 89
+ 1486 112
= 27683 584
+ 20529 127
= 27685 584
imp 27686 204
imp 27684 27687
imp 18731 27688
+ 1083 127
= 27690 591
+ 21444 274
= 27692 591
imp 27693 204
imp 27691 27694
imp 18831 27695
all 27696
= 3330 1013
imp 27698 89
all 27699
imp 27700 89
+ 1049 274
= 27702 762
+ 21289 17
= 27704 762
imp 27705 204
imp 27703 27706
imp 27701 27707
all 27708
all 27709
+ 1014 112
= 27711 795
* 1013 1
+ 27713 17
= 27714 795
imp 27715 204
imp 27712 27716
imp 19433 27717
all 27718
all 27719
all 27720
= 641 1004
= 644 1004
imp 27723 204
imp 27722 27724
imp 639 27725
all 27726
all 27727
all 27728
all 27729
spec 653 274 4695
spec 27730 127 27731
spec 27721 17 27732
spec 27710 112 27733
spec 27697 1 27734
spec 27689 5 27735
mp 27682 27736 4695
mp 645 27737 4695
mp 642 27738 4695
mp 108 27678 27739
= 27670 584
= 27672 584
imp 27742 354
imp 27741 27743
imp 12137 27744
+ 1083 274
= 27746 591
+ 21444 127
= 27748 591
imp 27749 204
imp 27747 27750
imp 19265 27751
all 27752
+ 1049 584
= 27754 762
imp 27755 27706
imp 19335 27756
all 27757
all 27758
spec 27721 112 27732
spec 27759 17 27760
spec 27753 5 27761
spec 27745 1 27762
mp 639 27763 4695
mp 642 27764 4695
mp 645 27765 4695
mp 204 27740 27766
subst 14774 5 1 27767 14813
subst 8215 1 5 27768 8252
refl 27664
law 27770
subst 27674 5 1 27769 27771
= 1 27683
refl 644
law 27774
subst 27773 644 274 4695 27775
subst 23635 644 27664 27772 27776
subst 27671 274 27664 27777 4695
mp 27665 27669 27778
mp 6070 4695 27779
intro 27780
gen 27781
mp 27663 4695 27782
intro 27783
dne 27784
mp 37 4695 27785
intro 27786
gen 27787
mp 662 4695 27788
intro 27789
dne 27790
intro 27791
mp 670 4695 4695
intro 27793
intro 27794
mp 672 4695 27795
intro 27796
dne 27797
mp 670 27792 27798
intro 27799
mp 377 4695 4695
intro 27801
intro 27802
mp 672 4695 27803
intro 27804
dne 27805
mp 377 27800 27806
intro 27807
mp 673 27808 4695
intro 27809
mp 663 4695 4695
intro 27811
intro 27812
mp 665 4695 27813
intro 27814
dne 27815
mp 663 27810 27816
intro 27817
mp 658 4695 4695
intro 27819
intro 27820
mp 665 4695 27821
intro 27822
dne 27823
mp 658 27818 27824
intro 27825
mp 666 27826 4695
intro 27827
intro 27828
gen 27829
gen 27830
gen 27831
gen 27832
mp 679 27661 27833
intro 27834
s 27670
+ 27836 1
= 27837 27670
imp 27838 89
all 27839
imp 27840 89
spec 181 641 4695
+ 27683 1
= 27843 27670
imp 27844 89
all 27845
imp 27846 89
= 27837 27683
imp 27848 89
all 27849
imp 27850 89
+ 10439 274
s 27852
+ 27853 1
+ 16955 127
= 27854 27855
imp 27856 89
all 27857
imp 27858 89
+ 27855 1
= 27860 5
imp 27861 89
all 27862
imp 27863 89
= 27854 5
imp 27865 89
all 27866
imp 27867 89
imp 27864 27868
imp 27859 27869
* 1048 127
+ 27871 584
s 27872
+ 27873 1
= 27874 17
imp 27875 89
all 27876
imp 27877 89
= 27874 5
imp 27879 89
all 27880
imp 27881 89
imp 108 27882
imp 27878 27883
all 27884
s 641
spec 125 27886 4695
spec 27885 644 27887
spec 27870 641 27888
+ 10437 635
+ 27890 1
= 27891 27683
imp 27892 89
all 27893
imp 27894 89
= 27837 27890
imp 27896 89
all 27897
imp 27898 89
+ 10439 861
= 27854 27900
imp 27901 89
all 27902
imp 27903 89
+ 27900 1
= 27905 5
imp 27906 89
all 27907
imp 27908 89
imp 27909 27868
imp 27904 27910
+ 640 633
spec 27885 27912 27887
spec 27911 644 27913
+ 10437 633
+ 27915 1
= 27916 27890
imp 27917 89
all 27918
imp 27919 89
= 27837 27915
imp 27921 89
all 27922
imp 27923 89
+ 10439 635
= 27854 27925
imp 27926 89
all 27927
imp 27928 89
+ 27925 1
= 27930 5
imp 27931 89
all 27932
imp 27933 89
imp 27934 27868
imp 27929 27935
+ 640 373
spec 27885 27937 27887
spec 27936 27912 27938
= 27886 27937
= 27836 1
imp 27941 27868
spec 110 27886 4695
spec 27942 27937 27943
= 1 27915
addS 640 112
law 27946
refl 27937
law 27948
subst 27945 27937 27886 27947 27949
mp 27940 27944 27950
mp 27924 27939 27951
+ 10437 1
= 27953 10437
imp 27954 89
all 27955
imp 27956 89
+ 10439 1
= 27958 10439
imp 27959 89
all 27960
imp 27961 89
+ 10439 5
= 27930 27963
imp 27964 89
all 27965
imp 27966 89
imp 6648 27967
imp 27962 27968
+ 27871 1
= 27970 27871
imp 27971 89
all 27972
imp 27973 89
+ 27871 17
+ 27975 1
+ 27871 5
= 27976 27977
imp 27978 89
all 27979
imp 27980 89
imp 108 27981
imp 27974 27982
all 27983
+ 11421 1
= 27985 112
imp 27986 89
all 27987
imp 27988 89
+ 11421 17
+ 27990 1
= 27991 135
imp 27992 89
all 27993
imp 27994 89
imp 108 27995
imp 27989 27996
all 27997
all 27998
spec 144 640 4695
spec 27999 640 28000
spec 27984 373 28001
spec 27969 633 28002
spec 92 640 4695
mp 27957 28003 28004
mp 639 28005 4695
mp 27920 27952 28006
mp 27899 27914 28007
+ 1486 1
= 28009 27683
imp 28010 89
all 28011
imp 28012 89
= 27891 1486
imp 28014 89
all 28015
imp 28016 89
= 27905 16955
imp 28018 89
all 28019
imp 28020 89
= 16956 5
imp 28022 89
all 28023
imp 28024 89
imp 28025 27909
imp 28021 28026
+ 27871 1048
+ 28028 1
= 28029 17
imp 28030 89
all 28031
imp 28032 89
= 28029 5
imp 28034 89
all 28035
imp 28036 89
imp 108 28037
imp 28033 28038
all 28039
spec 125 27912 4695
spec 28040 643 28041
spec 28027 644 28042
* 635 168
+ 28044 1
= 28045 1486
imp 28046 89
all 28047
imp 28048 89
= 27891 28044
imp 28050 89
all 28051
imp 28052 89
* 861 373
= 27905 28054
imp 28055 89
all 28056
imp 28057 89
+ 28054 1
= 28059 5
imp 28060 89
all 28061
imp 28062 89
imp 28063 27909
imp 28058 28064
* 633 6
spec 28040 28066 28041
spec 28065 643 28067
= 27912 28066
= 27890 1
imp 28070 27909
spec 110 27912 4695
spec 28071 28066 28072
= 1 28044
mulS 633 5
law 28075
refl 28066
law 28077
subst 28074 28066 27912 28076 28078
mp 28069 28073 28079
mp 28053 28068 28080
= 28059 1083
imp 28082 89
all 28083
imp 28084 89
imp 4176 28085
imp 17745 28086
= 1207 1048
imp 28088 89
all 28089
imp 28090 89
= 16964 1049
imp 28092 89
all 28093
imp 28094 89
imp 108 28095
imp 28091 28096
all 28097
* 1013 17
+ 28099 1
= 28100 148
imp 28101 89
all 28102
imp 28103 89
imp 108 28104
imp 9359 28105
all 28106
all 28107
spec 157 633 4695
spec 28108 633 28109
spec 28098 6 28110
spec 28087 1 28111
mp 17741 28112 17778
mp 186 28113 4695
mp 28049 28081 28114
mp 28017 28043 28115
= 644 644
spec 28011 17 4695
mp 28117 28118 27775
intro 28119
mp 28013 28116 28120
mp 27895 28008 28121
mp 27851 27889 28122
= 644 641
= 27683 1
imp 28125 27864
spec 110 644 4695
spec 28126 641 28127
= 1 27670
refl 641
law 28130
subst 28129 641 274 4695 28131
subst 28125 274 641 28132 4695
mp 28124 28128 28133
mp 27847 28123 28134
mp 27841 27842 28135
intro 28136
mp 186 28137 24248
intro 28138
dne 28139
intro 28140
intro 28141
intro 28142
gen 28143
gen 28144
gen 28145
gen 28146
gen 28147
gen 28148
mp 654 27835 28149
intro 28150
imp 8215 89
spec 210 1 4695
spec 209 5 28153
mp 204 28154 24629
subst 8215 1 5 4695 8252
mp 104 8214 28156
mp 108 4695 28157
intro 28158
mp 28152 28155 28159
intro 28160
gen 28161
gen 28162
mp 632 28151 28163
intro 28164
+ 5 265
= 28166 127
spec 10248 265 4695
* 5 500
+ 17 28169
= 28170 1
spec 8440 265 8441
subst 28171 266 127 27636 28172
mp 28167 28168 28173
intro 28174
mp 10250 4695 28175
intro 28176
gen 28177
mp 269 27631 28178
intro 28179
dne 28180
intro 28181
gen 28182
gen 28183
gen 28184
gen 28185
mp 629 28165 28186
intro 28187
* 6 274
s 28189
* 28190 1
* 26927 17
s 28192
= 28191 28193
imp 28194 89
all 28195
imp 28196 89
imp 2654 28197
all 28198
imp 28199 89
all 28200
imp 204 440
imp 235 28202
all 28203
* 6 584
s 28205
* 28206 1
* 25066 17
s 28208
= 28207 28209
imp 28210 89
all 28211
imp 28212 89
imp 495 28213
all 28214
imp 28215 89
all 28216
imp 28217 89
imp 28204 28218
imp 432 28219
spec 514 17 4695
spec 28220 5 28221
mp 565 28222 4695
mp 572 28223 4695
+ 26932 112
= 5 28225
imp 28226 89
all 28227
imp 28228 89
imp 28229 89
imp 27494 28230
imp 28231 89
imp 771 26613
imp 755 28233
all 28234
all 28235
imp 28236 89
imp 28232 28237
imp 28238 89
imp 28239 89
all 28240
imp 28241 89
s 27633
* 499 274
+ 28244 17
* 28243 28245
+ 274 28246
= 28247 534
imp 28248 89
all 28249
imp 28250 89
imp 28251 89
imp 532 28252
imp 28253 89
* 26958 112
s 28255
* 26957 591
+ 28257 127
* 28256 28258
+ 591 28259
= 28260 593
imp 28261 89
all 28262
imp 28263 89
imp 28264 89
imp 590 28265
imp 28266 89
imp 600 28267
imp 583 28268
all 28269
all 28270
imp 28271 89
imp 28254 28272
imp 28273 89
s 392
* 259 127
+ 28276 5
* 28275 28277
+ 127 28278
spec 28240 28279 4695
= 25 499
imp 28281 89
all 28282
imp 28283 89
imp 121 25289
spec 175 5 4695
spec 28285 259 28286
= 128 499
imp 28288 89
all 28289
imp 28290 89
imp 2252 121
imp 18651 28292
imp 108 707
imp 14924 28294
all 28295
spec 125 5 4695
spec 28296 112 28297
spec 28293 259 28298
mp 14919 28299 4695
+ 24967 1
= 28301 499
imp 28302 89
all 28303
imp 28304 89
= 128 24967
imp 28306 89
all 28307
imp 28308 89
* 51 274
= 2248 28310
imp 28311 89
all 28312
imp 28313 89
+ 28310 1
= 28315 5
imp 28316 89
all 28317
imp 28318 89
imp 28319 2252
imp 28314 28320
spec 5412 11386 5413
spec 28321 259 28322
= 112 11386
spec 8302 11386 8303
= 1 24967
spec 56 112 4695
refl 11386
law 28328
subst 28326 11386 112 28327 28329
mp 28324 28325 28330
mp 28309 28323 28331
= 28315 640
imp 28333 89
all 28334
imp 28335 89
imp 2252 28336
imp 20396 28337
= 231 635
imp 28339 89
all 28340
imp 28341 89
+ 8444 1
= 28343 1486
imp 28344 89
all 28345
imp 28346 89
imp 108 28347
imp 28342 28348
all 28349
= 28343 148
imp 28351 89
all 28352
imp 28353 89
imp 108 28354
imp 565 28355
all 28356
all 28357
spec 157 51 4695
spec 28358 168 28359
spec 28350 112 28360
spec 28338 112 28361
mp 20392 28362 9838
spec 92 112 4695
mp 19543 28363 28364
mp 28305 28332 28365
mp 28291 28300 28366
mp 28284 28287 28367
mp 532 4695 28368
* 1 28277
+ 28370 127
* 28371 260
+ 28372 5
= 28279 28373
spec 28249 28371 4695
s 542
* 28376 28245
+ 274 28377
* 1 28245
+ 28379 274
* 28380 500
+ 28381 17
= 28378 28382
s 27495
* 26926 584
+ 28385 5
* 28384 28386
+ 584 28387
* 1 28386
+ 28389 584
* 28390 26927
+ 28391 5
= 28388 28392
all 28393
s 27518
* 26957 17
+ 28396 5
* 28395 28397
+ 17 28398
* 1 28397
+ 28400 17
* 28401 26958
+ 28402 5
= 28399 28403
all 28404
all 28405
spec 527 259 4695
spec 28406 127 28407
spec 28394 5 28408
spec 28383 1 28409
mp 28374 28375 28410
intro 28411
mp 28251 28369 28412
intro 28413
mp 28254 4695 28414
= 27573 28259
imp 28416 89
all 28417
imp 28418 89
* 26166 1
= 28420 5
imp 28421 89
all 28422
imp 28423 89
= 14686 26203
imp 28425 89
all 28426
imp 28427 89
imp 28428 89
imp 26202 28429
imp 28430 89
imp 28424 28431
imp 26210 28432
+ 28385 112
* 28193 28434
= 169 26212
imp 28436 89
all 28437
imp 28438 89
+ 26217 17
= 795 28440
imp 28441 89
all 28442
imp 28443 89
imp 28444 89
imp 28439 28445
imp 28446 89
* 26212 1
= 28448 5
imp 28449 89
all 28450
imp 28451 89
+ 795 5
= 28453 28440
imp 28454 89
all 28455
imp 28456 89
imp 28457 89
imp 28439 28458
imp 28459 89
imp 28452 28460
imp 28447 28461
all 28462
= 169 26733
imp 28464 89
all 28465
imp 28466 89
+ 26738 17
= 1004 28468
imp 28469 89
all 28470
imp 28471 89
imp 28472 89
imp 28467 28473
imp 28474 89
* 26733 1
= 28476 5
imp 28477 89
all 28478
imp 28479 89
+ 1004 5
= 28481 28468
imp 28482 89
all 28483
imp 28484 89
imp 28485 89
imp 28467 28486
imp 28487 89
imp 28480 28488
imp 28475 28489
all 28490
all 28491
= 1145 534
imp 28493 89
all 28494
imp 28495 89
imp 28496 89
imp 532 28497
imp 28498 89
+ 1145 5
= 28500 534
imp 28501 89
all 28502
imp 28503 89
imp 28504 89
imp 532 28505
imp 28506 89
imp 546 28507
imp 28499 28508
all 28509
all 28510
all 28511
spec 560 584 4695
spec 28512 274 28513
spec 28492 5 28514
spec 28463 1 28515
spec 28433 28435 28516
mp 600 28517 4695
= 27573 28256
imp 28519 89
all 28520
imp 28521 89
* 861 591
s 28523
* 28524 127
s 28525
= 28420 28526
imp 28527 89
all 28528
imp 28529 89
* 28526 5
= 28420 28531
imp 28532 89
all 28533
imp 28534 89
imp 28530 28535
= 28448 17
imp 28537 89
all 28538
imp 28539 89
= 28448 69
imp 28541 89
all 28542
imp 28543 89
imp 28540 28544
all 28545
spec 339 28190 4695
spec 28546 28193 28547
spec 28536 28434 28548
* 6 591
s 28550
* 28551 1
= 28552 28526
imp 28553 89
all 28554
imp 28555 89
imp 2852 28556
spec 28557 5 4695
mp 583 28558 4695
mp 28522 28549 28559
mp 28419 28518 28560
intro 28561
intro 28562
gen 28563
gen 28564
mp 28271 28415 28565
intro 28566
mp 28274 28280 28567
intro 28568
mp 28242 4695 28569
intro 28570
gen 28571
mp 28201 28224 28572
intro 28573
dne 28574
intro 28575
intro 28576
intro 28577
gen 28578
gen 28579
gen 28580
gen 28581
mp 624 28188 28582
intro 28583
mp 532 4695 4695
intro 28585
intro 28586
mp 540 4695 28587
intro 28588
dne 28589
mp 532 4695 28590
mp 538 4695 4695
intro 28592
intro 28593
mp 540 4695 28594
intro 28595
dne 28596
= 9968 28225
imp 28598 89
all 28599
imp 28600 89
= 27495 17
imp 28602 89
all 28603
+ 26963 127
= 1577 28605
imp 28606 89
all 28607
imp 28608 89
* 8 26927
+ 28610 112
= 9968 28611
spec 28607 8 4695
* 18 26958
+ 28614 127
= 4957 28615
* 5 26927
+ 28617 112
subst 23473 584 28618 4695 23582
* 17 26958
+ 28620 127
+ 28621 1
= 28622 28615
* 26958 5
= 1 28624
refl 27495
law 28626
subst 28625 27495 17 4695 28627
subst 5386 17 27495 28628 5388
+ 28621 28624
= 28630 1
* 1 21711
+ 275 112
+ 21712 28633
+ 5 28634
+ 11241 28635
+ 28632 28636
+ 1 28637
= 1 28615
= 28615 1
+ 21712 275
+ 5 28641
+ 11241 28642
+ 28632 28643
+ 1 28644
+ 28645 112
+ 21731 7204
+ 17 28647
+ 2327 28648
+ 22878 28649
+ 5 28650
+ 28651 127
= 28652 1
+ 28644 112
+ 1 28654
+ 28650 127
+ 5 28656
= 28657 8
= 28656 1
+ 28643 112
+ 28632 28660
+ 28649 127
+ 22878 28662
+ 22878 1
= 28663 28664
= 28662 1
+ 28642 112
+ 11241 28667
+ 28648 127
+ 2327 28669
+ 2327 1
= 28670 28671
= 28669 1
+ 28641 112
+ 5 28674
+ 28647 127
+ 17 28676
= 28677 25
+ 28647 1
+ 7204 1
+ 21731 28680
= 28679 28681
+ 21862 5
+ 28683 1
+ 21862 8
= 28684 28685
all 28686
spec 23 21712 4695
spec 28687 275 28688
spec 28682 112 28689
refl 28675
law 28691
subst 28678 28674 28634 28690 28692
+ 28648 1
+ 17 28679
= 28694 28695
+ 112 8
= 159 28697
all 28698
spec 23 5 4695
spec 28699 28641 28700
spec 28696 112 28701
subst 28673 28675 28635 28693 28702
refl 28668
law 28704
subst 28672 28667 28635 28703 28705
+ 28649 1
+ 2327 28694
= 28707 28708
+ 10732 5
+ 28710 1
+ 10732 8
= 28711 28712
all 28713
spec 23 11241 4695
spec 28714 28642 28715
spec 28709 112 28716
subst 28666 28668 28636 28706 28717
refl 28661
law 28719
subst 28665 28660 28636 28718 28720
+ 28650 1
+ 22878 28707
= 28722 28723
+ 22884 5
+ 28725 1
+ 22884 8
= 28726 28727
all 28728
spec 23 28632 4695
spec 28729 28643 28730
spec 28724 112 28731
subst 28659 28661 28637 28721 28732
refl 28655
law 28734
subst 28658 28654 28637 28733 28735
+ 28651 1
+ 5 28722
= 28737 28738
spec 23 1 4695
spec 22 28644 28740
spec 28739 112 28741
subst 28653 28655 28638 28736 28742
= 28615 4717
= 28614 1
+ 21711 274
+ 51 28746
* 13 28747
+ 5 17
+ 21703 584
+ 51 28750
* 28749 28751
= 28752 1
+ 28632 11241
+ 1 28754
+ 28755 28642
+ 22878 2327
+ 5 28757
+ 28758 28648
= 28759 1
+ 28754 28642
+ 1 28761
+ 28757 28648
+ 5 28763
= 28764 8
+ 28757 1
+ 22878 28671
= 28766 28767
spec 28729 11241 28730
spec 28768 28642 28769
refl 28762
law 28771
subst 28765 28761 28644 28770 28772
+ 28758 1
+ 5 28766
= 28774 28775
spec 22 28754 28740
spec 28776 28642 28777
subst 28760 28762 28645 28773 28778
* 1 28747
* 5 28747
+ 28780 28781
* 5 28751
* 17 28751
+ 28783 28784
= 28785 1
+ 28755 28781
+ 28758 28784
= 28788 28774
= 28784 1
* 5 28746
+ 10811 28791
* 17 28750
+ 10813 28793
= 28794 1
+ 5 28791
+ 17 28793
= 28797 25
+ 21703 1
* 17 28799
+ 21731 70
= 28800 28801
spec 10827 21711 10828
spec 28802 274 28803
refl 28796
law 28805
subst 28798 28791 28641 28804 28806
+ 1 28793
= 28794 28808
refl 28792
law 28810
subst 28809 10811 5 10817 28811
subst 28795 28796 28642 28807 28812
spec 10823 28746 10829
subst 28790 28792 28642 28813 28814
refl 28787
law 28816
subst 28789 28781 28642 28815 28817
+ 1 28784
= 28785 28819
= 28783 1
* 1 28746
+ 52 28822
* 5 28750
+ 10811 28824
= 28825 1
+ 1 28822
+ 5 28824
= 28828 8
* 5 28799
+ 22878 59
= 28830 28831
spec 73 21711 11256
spec 28832 274 28833
refl 28827
law 28835
subst 28829 28822 28754 28834 28836
+ 1 28824
= 28825 28838
refl 28823
law 28840
subst 28839 52 1 11249 28841
subst 28826 28827 28755 28837 28842
spec 11255 28746 11257
subst 28821 28823 28755 28843 28844
refl 28782
law 28846
subst 28820 28780 28755 28845 28847
subst 28786 28787 28756 28818 28848
* 28749 1
+ 59 70
= 28850 28851
spec 80 1 4695
spec 79 5 28853
spec 28852 28747 28854
subst 28753 28782 28756 28849 28855
subst 28753 28756 28645 28779 28856
* 13 26927
* 28749 26958
= 28859 28850
= 26958 1
+ 28746 51
+ 28750 51
= 28863 1
+ 21711 6009
+ 21703 231
+ 51 28799
= 28866 28867
+ 21733 8
+ 21733 1
+ 5 28870
= 28869 28871
all 28872
spec 34 21711 4695
spec 28873 51 28874
spec 28868 274 28875
+ 21711 3209
+ 21703 3060
= 28878 28799
refl 28877
law 28880
subst 28879 3209 6009 7456 28881
+ 28750 1
+ 21703 1214
= 28883 28884
+ 21733 5
+ 28886 1
= 28887 28869
all 28888
spec 23 21711 4695
spec 28889 274 28890
spec 28885 51 28891
subst 28864 28877 28865 28882 28892
subst 28864 28865 28747 28876 28893
s 28746
= 1 28863
+ 28746 0
s 28897
+ 28750 0
s 28899
= 28900 193
add0 28746
law 28902
refl 28898
law 28904
subst 28901 28897 28746 28903 28905
addS 28746 0
law 28907
subst 28864 28898 28895 28906 28908
refl 28862
law 28910
subst 28896 28862 28895 28909 28911
= 26958 193
= 26957 1
* 4868 274
* 6009 584
= 28916 1
+ 274 21711
spec 7454 21711 7455
+ 28310 21711
+ 14706 21703
+ 1 21703
= 28921 28922
spec 56 274 4695
refl 28920
law 28925
subst 28923 28310 274 28924 28926
= 22833 22835
spec 8456 127 8457
spec 28928 274 28929
subst 28917 28920 28918 28927 28930
subst 28917 28918 28746 28919 28931
= 26957 7107
refl 26926
law 28934
subst 28933 633 4868 5447 28935
subst 28914 28915 28746 28932 28936
refl 26927
law 28938
subst 28913 26926 28746 28937 28939
subst 28861 28895 28862 28912 28940
subst 28861 28862 28747 28894 28941
refl 28858
law 28943
subst 28860 26927 28747 28942 28944
= 28614 26963
spec 8440 1 8441
refl 28610
law 28948
subst 28946 8 13 28947 28949
subst 28745 28858 28748 28945 28950
subst 28745 28748 28645 28857 28951
refl 28611
law 28953
subst 28744 28610 28645 28952 28954
subst 28640 28646 28638 28743 28955
subst 28639 28611 28638 28956 28954
+ 28635 28755
+ 7204 127
+ 21731 28959
+ 17 28960
+ 28961 28758
= 28962 1
+ 11241 28634
+ 28632 28964
+ 1 28965
+ 5 28966
+ 2327 28960
+ 22878 28968
+ 5 28969
+ 17 28970
= 28971 1
+ 5 28965
+ 1 28973
+ 17 28969
+ 5 28975
= 28976 8
= 28975 1
+ 5 28964
+ 28632 28979
+ 17 28968
+ 22878 28981
= 28982 28664
+ 17 28671
+ 2327 25
= 28984 28985
+ 5 113
= 28697 28987
all 28988
spec 34 5 4695
spec 28989 11241 28990
spec 28986 28634 28991
refl 28980
law 28993
subst 28983 28979 28636 28992 28994
+ 17 28664
+ 22878 25
= 28996 28997
spec 28989 28632 28990
spec 28998 28964 28999
subst 28978 28980 28637 28995 29000
refl 28974
law 29002
subst 28977 28973 28637 29001 29003
spec 28989 1 28990
spec 32 28965 29005
subst 28972 28974 28638 29004 29006
+ 28634 28755
+ 5 29008
+ 28960 28758
+ 17 29010
= 29011 25
= 29010 1
+ 11241 28633
+ 28632 29014
+ 1 29015
+ 21712 29016
+ 2327 28959
+ 22878 29018
+ 5 29019
+ 21731 29020
= 29021 1
+ 21712 29015
+ 1 29023
+ 21731 29019
+ 5 29025
= 29026 8
= 29025 1
+ 21712 29014
+ 28632 29029
+ 21731 29018
+ 22878 29031
= 29032 28664
+ 21731 28671
+ 21731 1
+ 2327 29035
= 29034 29036
+ 21862 1
+ 5 29038
= 28685 29039
all 29040
spec 34 21712 4695
spec 29041 11241 29042
spec 29037 28633 29043
refl 29030
law 29045
subst 29033 29029 28964 29044 29046
+ 21731 28664
+ 22878 29035
= 29048 29049
spec 29041 28632 29042
spec 29050 29014 29051
subst 29028 29030 28965 29047 29052
refl 29024
law 29054
subst 29027 29023 28965 29053 29055
+ 21731 8
+ 5 29035
= 29057 29058
spec 29041 1 29042
spec 29059 29015 29060
subst 29022 29024 28966 29056 29061
+ 28633 28755
+ 21712 29063
+ 28959 28758
+ 21731 29065
= 29066 29035
= 29065 1
+ 11241 112
+ 28632 29069
+ 1 29070
+ 275 29071
+ 2327 127
+ 22878 29073
+ 5 29074
+ 7204 29075
= 29076 1
+ 275 29070
+ 1 29078
+ 7204 29074
+ 5 29080
= 29081 8
= 29080 1
+ 275 29069
+ 28632 29084
+ 7204 29073
+ 22878 29086
= 29087 28664
+ 7204 28671
+ 2327 28680
= 29089 29090
+ 14429 8
+ 5 21220
= 29092 29093
all 29094
spec 34 275 4695
spec 29095 11241 29096
spec 29091 112 29097
refl 29085
law 29099
subst 29088 29084 29014 29098 29100
+ 7204 28664
+ 22878 28680
= 29102 29103
spec 29095 28632 29096
spec 29104 29069 29105
subst 29083 29085 29015 29101 29106
refl 29079
law 29108
subst 29082 29078 29015 29107 29109
+ 7204 8
+ 5 28680
= 29111 29112
spec 29095 1 29096
spec 29113 29070 29114
subst 29077 29079 29016 29110 29115
+ 112 28755
+ 275 29117
+ 127 28758
+ 7204 29119
= 29120 28680
= 29119 1
+ 112 28754
+ 1 29123
+ 127 28757
+ 5 29125
= 29126 8
= 29125 1
+ 112 11241
+ 28632 29129
+ 127 2327
+ 22878 29131
= 29132 28664
spec 4718 11241 4719
refl 29130
law 29135
subst 29133 29129 29069 29134 29136
+ 127 28664
+ 22878 128
= 29138 29139
spec 4730 28632 4731
spec 29140 11241 29141
subst 29128 29130 29070 29137 29142
refl 29124
law 29144
subst 29127 29123 29070 29143 29145
spec 4730 1 4731
spec 4912 28754 29147
subst 29122 29124 29071 29146 29148
refl 29118
law 29150
subst 29121 29117 29071 29149 29151
+ 28959 1
+ 7204 128
= 29153 29154
+ 14429 5
+ 29156 1
= 29157 29092
all 29158
spec 23 275 4695
spec 29159 112 29160
spec 29155 28755 29161
subst 29068 29118 29072 29152 29162
subst 29068 29072 29016 29116 29163
refl 29064
law 29165
subst 29067 29063 29016 29164 29166
+ 28960 1
+ 21731 29153
= 29168 29169
spec 28687 28633 28688
spec 29170 28755 29171
subst 29013 29064 29017 29167 29172
subst 29013 29017 28966 29062 29173
refl 29009
law 29175
subst 29012 29008 28966 29174 29176
+ 28961 1
+ 17 29168
= 29178 29179
spec 28699 28634 28700
spec 29180 28755 29181
subst 28963 29009 28967 29177 29182
subst 28963 28967 28638 29007 29183
+ 28635 27495
+ 28961 28624
= 29186 29178
= 28624 1
* 28747 1
* 28751 5
= 29190 1
* 28746 1
+ 55 29192
* 28750 5
+ 240 29194
= 29195 1
+ 1 29192
+ 5 29194
= 29198 8
= 29194 1
* 21711 1
+ 29201 11344
* 21703 5
+ 29203 10876
= 29204 1
+ 28632 11344
+ 22878 10876
= 29207 28664
refl 29206
law 29209
subst 29208 11344 11241 11348 29210
= 29204 22842
= 29203 1
* 127 11241
* 274 2327
= 29215 1
* 12370 274
* 275 1
* 5 11344
= 29218 29219
spec 85 127 11298
spec 29220 274 29221
* 10796 274
* 7094 584
= 29224 7107
= 11344 11241
spec 66 127 4695
spec 29226 1 29227
refl 29223
law 29229
subst 29225 10796 12370 29228 29230
= 1 29224
spec 22572 1 22573
spec 22187 274 29233
subst 29232 29223 29214 29234 29230
subst 29216 29223 29217 29231 29235
subst 29216 29217 28632 29222 29236
* 127 11344
* 274 10876
= 29239 11344
refl 29238
law 29241
subst 29240 11344 11241 11348 29242
spec 23044 1 23045
subst 29213 29238 29214 29243 29244
subst 29213 29214 28632 29237 29245
refl 29202
law 29247
subst 29212 29201 28632 29246 29248
subst 29205 29206 28754 29211 29249
* 28750 1
+ 23042 7106
= 29251 29252
* 28886 1
+ 23068 59
= 29254 29255
all 29256
spec 80 21711 4695
spec 29257 274 29258
spec 29253 1 29259
subst 29200 29202 28754 29250 29260
refl 29197
law 29262
subst 29199 29192 28754 29261 29263
+ 1 29194
= 29195 29265
refl 29193
law 29267
subst 29266 55 1 22844 29268
subst 29196 29197 28755 29264 29269
* 28751 1
+ 55 29251
= 29271 29272
spec 8456 28746 8457
spec 29273 1 29274
subst 29191 29193 28755 29270 29275
= 28624 64
subst 29277 26927 28747 28942 28627
subst 29188 29189 28755 29276 29278
refl 29185
law 29280
subst 29187 27495 28755 29279 29281
+ 1 28624
= 28630 29283
= 28621 1
= 28621 4717
= 28620 1
= 28620 70
refl 28617
law 29289
subst 29288 26927 28747 28942 29290
subst 29287 28781 28642 28815 29291
refl 28618
law 29293
subst 29286 28617 28642 29292 29294
subst 29285 28667 28635 28703 29295
+ 28618 27495
refl 29297
law 29298
subst 29284 28618 28635 29296 29299
subst 28631 29185 28958 29282 29300
subst 28631 28958 28638 29184 29301
subst 28631 28638 28611 28957 29302
subst 28623 27495 17 28629 29303
subst 28616 28618 584 28619 29304
mp 28612 28613 29305
intro 29306
mp 28609 4695 29307
intro 29308
gen 29309
mp 28604 4695 29310
intro 29311
dne 29312
mp 28601 4695 29313
intro 29314
gen 29315
mp 537 28597 29316
intro 29317
dne 29318
mp 551 28591 29319
intro 29320
intro 29321
intro 29322
gen 29323
gen 29324
gen 29325
gen 29326
gen 29327
mp 561 28584 29328
intro 29329
+ 15529 17
* 738 29331
+ 112 29332
= 29333 1
* 1 10742
* 112 112
* 17 29336
* 1 29337
+ 17 10742
+ 5 29339
+ 29338 29340
+ 29335 29341
+ 21700 29342
+ 64 29343
* 5 29331
+ 29345 112
* 29346 633
+ 29347 17
= 1 29348
= 29348 1
+ 29338 29339
+ 29335 29351
+ 21700 29352
+ 64 29353
+ 29354 5
* 5 12877
* 127 127
* 112 29357
* 5 29358
+ 112 12877
+ 29359 29360
+ 29356 29361
+ 21740 29362
+ 8445 29363
+ 29364 17
= 29365 1
+ 29353 5
+ 64 29367
+ 29363 17
+ 8445 29369
= 29370 22435
= 29369 1
+ 29352 5
+ 21700 29373
+ 29362 17
+ 21740 29375
= 29376 21769
= 29375 1
+ 29351 5
+ 29335 29379
+ 29361 17
+ 29356 29381
+ 29356 1
= 29382 29383
= 29381 1
+ 29339 5
+ 29338 29386
+ 29360 17
+ 29359 29388
+ 29359 1
= 29389 29390
= 29388 1
+ 5 10742
+ 17 29393
+ 112 25
+ 17 113
= 29395 29396
spec 4913 5 4914
spec 29397 10742 29398
+ 17 22419
+ 12877 17
+ 112 29401
= 29402 113
+ 12877 1
+ 1 12877
= 29404 29405
spec 15 10742 4695
spec 29406 5 29407
refl 29400
law 29409
subst 29403 22419 29393 29408 29410
+ 29360 1
+ 112 29404
= 29412 29413
spec 4929 10742 4930
spec 29414 5 29415
subst 29392 29400 29394 29411 29416
subst 29392 29394 29340 29399 29417
refl 29387
law 29419
subst 29391 29386 29340 29418 29420
+ 29361 1
+ 29359 29412
= 29422 29423
* 274 274
* 127 29425
* 17 29426
+ 29427 5
+ 29428 1
+ 29427 8
= 29429 29430
all 29431
spec 23 29338 4695
spec 29432 29339 29433
spec 29424 5 29434
subst 29385 29387 29341 29421 29435
refl 29380
law 29437
subst 29384 29379 29341 29436 29438
+ 29362 1
+ 29356 29422
= 29440 29441
* 17 21711
+ 29443 5
+ 29444 1
+ 29443 8
= 29445 29446
all 29447
spec 23 29335 4695
spec 29448 29351 29449
spec 29442 5 29450
subst 29378 29380 29342 29439 29451
refl 29374
law 29453
subst 29377 29373 29342 29452 29454
+ 29363 1
+ 21740 29440
= 29456 29457
spec 22142 29352 22143
spec 29458 5 29459
subst 29372 29374 29343 29455 29460
refl 29368
law 29462
subst 29371 29367 29343 29461 29463
+ 29364 1
+ 8445 29456
= 29465 29466
spec 23294 29353 23295
spec 29467 5 29468
subst 29366 29368 29344 29464 29469
= 29348 42
= 29347 1
+ 29335 17
+ 64 29473
* 29474 4706
+ 29356 112
+ 8445 29476
* 29477 4868
= 29478 1
+ 64 21700
+ 29480 29352
+ 8445 21740
+ 29482 1
+ 8445 21769
= 29483 29484
spec 23294 21700 23295
spec 29485 29352 29486
* 64 4706
* 29473 4706
+ 29488 29489
* 8445 4868
* 29476 4868
+ 29491 29492
= 29493 1
+ 29480 29489
+ 29482 29492
= 29496 29483
= 29492 1
+ 29335 29338
+ 29499 29339
+ 29356 29359
+ 29501 1
+ 29356 29390
= 29502 29503
spec 29448 29338 29449
spec 29504 29339 29505
* 29335 4706
* 17 4706
+ 29507 29508
* 29356 4868
* 112 4868
+ 29510 29511
= 29512 1
+ 29499 29508
+ 29501 29511
= 29515 29502
= 29511 1
+ 10813 10742
* 112 51
+ 29519 12877
= 29520 29405
spec 53 17 4695
refl 29518
law 29523
subst 29521 10813 17 29522 29524
* 112 231
+ 29519 328
= 29526 29527
spec 10799 51 10800
spec 29528 112 29529
subst 29517 29518 29339 29525 29530
refl 29514
law 29532
subst 29516 29508 29339 29531 29533
+ 1 29511
= 29512 29535
= 29510 1
* 29335 51
* 29335 112
+ 29538 29539
* 29356 51
* 29356 127
+ 29541 29542
= 29543 1
+ 29335 29539
+ 29356 29542
= 29546 29383
= 29542 1
* 10742 112
* 1 29549
* 12877 127
* 5 29551
= 29552 59
* 112 10796
= 12880 29554
spec 10776 112 10777
spec 29555 112 29556
refl 29550
law 29558
subst 29553 29549 29337 29557 29559
* 29356 1
* 5 12880
= 29561 29562
spec 85 10742 11298
spec 29563 112 29564
subst 29548 29550 29338 29560 29565
refl 29545
law 29567
subst 29547 29539 29338 29566 29568
+ 1 29542
= 29543 29570
spec 53 29335 4695
refl 29540
law 29573
subst 29571 29538 29335 29572 29574
subst 29544 29545 29499 29569 29575
* 29356 231
+ 29541 29561
= 29577 29578
* 29443 8
* 29443 5
* 29443 1
+ 29581 29582
= 29580 29583
all 29584
spec 74 29335 4695
spec 29585 51 29586
spec 29579 112 29587
subst 29537 29540 29499 29576 29588
refl 29509
law 29590
subst 29536 29507 29499 29589 29591
subst 29513 29514 29500 29534 29592
* 29476 1
+ 29561 328
= 29594 29595
* 29444 1
+ 29582 59
= 29597 29598
all 29599
spec 80 29335 4695
spec 29600 17 29601
spec 29596 4706 29602
subst 29498 29509 29500 29593 29603
subst 29498 29500 29352 29506 29604
refl 29495
law 29606
subst 29497 29489 29352 29605 29607
+ 1 29492
= 29493 29609
= 29491 1
* 64 51
+ 29612 22366
* 8445 51
+ 29614 22369
= 29615 1
+ 64 22366
+ 8445 22369
= 29618 22435
refl 29617
law 29620
subst 29619 22366 21700 22411 29621
+ 1 22369
= 29615 29623
spec 53 64 4695
refl 29613
law 29626
subst 29624 29612 64 29625 29627
subst 29616 29617 29480 29622 29628
* 8445 231
+ 29614 22407
= 29630 29631
spec 23258 51 23259
spec 29632 112 29633
subst 29611 29613 29480 29629 29634
refl 29490
law 29636
subst 29610 29488 29480 29635 29637
subst 29494 29495 29481 29608 29638
* 29477 1
+ 22407 29594
= 29640 29641
spec 22423 29473 22424
spec 29642 4706 29643
subst 29479 29490 29481 29639 29644
subst 29479 29481 29354 29487 29645
* 29474 373
* 29477 633
= 29648 29640
refl 29647
law 29650
subst 29649 373 4706 9126 29651
= 29347 12184
= 29346 1
+ 64 29335
+ 29655 17
+ 8445 29356
+ 29657 1
+ 8445 29383
= 29658 29659
spec 23294 29335 23295
spec 29660 17 29661
= 29346 4957
= 29345 1
* 1 29393
* 5 25
+ 8445 59
= 29666 29667
spec 73 5 11256
spec 29668 10742 29669
= 29345 59
= 29331 1
= 29331 42
spec 12371 17 12372
refl 517
law 29675
subst 29673 421 10742 29674 29676
subst 29672 22419 29393 29408 29677
refl 520
law 29679
subst 29671 517 29393 29678 29680
subst 29664 29665 29655 29670 29681
refl 521
law 29683
subst 29663 520 29655 29682 29684
subst 29654 29656 29474 29662 29685
refl 522
law 29687
subst 29653 521 29474 29686 29688
subst 29472 29647 29475 29652 29689
subst 29472 29475 29354 29646 29690
refl 523
law 29692
subst 29471 522 29354 29691 29693
subst 29350 29355 29344 29470 29694
subst 29349 523 29344 29695 29693
+ 29338 29393
+ 29335 29697
+ 21700 29698
+ 64 29699
+ 17 29700
+ 17 12877
+ 29359 29702
+ 29356 29703
+ 21740 29704
+ 8445 29705
+ 112 29706
= 29707 1
+ 17 29699
+ 64 29709
+ 112 29705
+ 8445 29711
= 29712 22435
= 29711 1
+ 17 29698
+ 21700 29715
+ 112 29704
+ 21740 29717
= 29718 21769
= 29717 1
+ 17 29697
+ 29335 29721
+ 112 29703
+ 29356 29723
= 29724 29383
= 29723 1
+ 29338 29394
+ 112 29702
+ 29359 29728
= 29729 29390
refl 29727
law 29731
subst 29730 29394 29340 29399 29732
+ 112 29390
+ 29359 113
= 29734 29735
spec 4913 29338 4914
spec 29736 29393 29737
subst 29726 29727 29341 29733 29738
refl 29722
law 29740
subst 29725 29721 29341 29739 29741
+ 112 29383
+ 29356 113
= 29743 29744
spec 4913 29335 4914
spec 29745 29697 29746
subst 29720 29722 29342 29742 29747
refl 29716
law 29749
subst 29719 29715 29342 29748 29750
+ 112 21769
+ 21740 113
= 29752 29753
spec 4913 21700 4914
spec 29754 29698 29755
subst 29714 29716 29343 29751 29756
refl 29710
law 29758
subst 29713 29709 29343 29757 29759
+ 112 22435
+ 8445 113
= 29761 29762
spec 4913 64 4914
spec 29763 29699 29764
subst 29708 29710 29344 29760 29765
= 29333 113
= 29332 1
+ 1 2401
+ 51 29769
* 29770 29393
+ 5 21709
+ 51 29772
* 29773 29702
= 29774 1
+ 21700 29499
+ 64 29776
+ 29393 29777
+ 21740 29501
+ 8445 29779
+ 29702 29780
= 29781 1
+ 29338 10742
+ 29335 29783
+ 21700 29784
+ 64 29785
+ 5 29786
+ 29359 12877
+ 29356 29788
+ 21740 29789
+ 8445 29790
+ 17 29791
= 29792 1
+ 5 29785
+ 64 29794
+ 17 29790
+ 8445 29796
= 29797 22435
= 29796 1
+ 5 29784
+ 21700 29800
+ 17 29789
+ 21740 29802
= 29803 21769
= 29802 1
+ 5 29783
+ 29335 29806
+ 17 29788
+ 29356 29808
= 29809 29383
+ 17 29390
+ 29359 25
= 29811 29812
spec 28989 29338 28990
spec 29813 10742 29814
refl 29807
law 29816
subst 29810 29806 29697 29815 29817
+ 17 29383
+ 29356 25
= 29819 29820
spec 28989 29335 28990
spec 29821 29783 29822
subst 29805 29807 29698 29818 29823
refl 29801
law 29825
subst 29804 29800 29698 29824 29826
+ 17 21769
+ 21740 25
= 29828 29829
spec 28989 21700 28990
spec 29830 29784 29831
subst 29799 29801 29699 29827 29832
refl 29795
law 29834
subst 29798 29794 29699 29833 29835
+ 17 22435
+ 8445 25
= 29837 29838
spec 28989 64 28990
spec 29839 29785 29840
subst 29793 29795 29700 29836 29841
+ 10742 29777
+ 5 29843
+ 12877 29780
+ 17 29845
= 29846 25
= 29845 1
+ 10742 29776
+ 64 29849
+ 12877 29779
+ 8445 29851
= 29852 22435
= 29851 1
+ 10742 29499
+ 21700 29855
+ 12877 29501
+ 21740 29857
= 29858 21769
= 29857 1
+ 10742 29338
+ 29335 29861
+ 12877 29359
+ 29356 29863
= 29864 29383
spec 29406 29338 29407
refl 29862
law 29867
subst 29865 29861 29783 29866 29868
+ 12877 29383
+ 29356 29404
= 29870 29871
+ 21711 8
+ 21711 1
+ 5 29874
= 29873 29875
all 29876
spec 34 10742 4695
spec 29877 29335 29878
spec 29872 29338 29879
subst 29860 29862 29784 29869 29880
refl 29856
law 29882
subst 29859 29855 29784 29881 29883
+ 12877 21769
+ 21740 29404
= 29885 29886
spec 29877 21700 29878
spec 29887 29499 29888
subst 29854 29856 29785 29884 29889
refl 29850
law 29891
subst 29853 29849 29785 29890 29892
+ 12877 22435
+ 8445 29404
= 29894 29895
spec 29877 64 29878
spec 29896 29776 29897
subst 29848 29850 29786 29893 29898
refl 29844
law 29900
subst 29847 29843 29786 29899 29901
+ 29702 1
+ 17 29404
= 29903 29904
spec 28699 10742 28700
spec 29905 29777 29906
subst 29782 29844 29787 29902 29907
subst 29782 29787 29700 29842 29908
* 51 29393
* 29769 29393
+ 29910 29911
* 51 29702
* 29772 29702
+ 29913 29914
= 29915 1
+ 29393 29911
+ 29702 29914
= 29918 29903
= 29914 1
+ 21700 29338
+ 29655 29921
+ 21740 29359
+ 29657 29923
= 29924 1
+ 29335 29921
+ 64 29926
+ 29356 29923
+ 8445 29928
= 29929 22435
+ 29356 21769
+ 21740 29383
= 29931 29932
+ 29443 1
+ 5 29934
= 29446 29935
all 29936
spec 34 29335 4695
spec 29937 21700 29938
spec 29933 29338 29939
refl 29927
law 29941
subst 29930 29926 29776 29940 29942
spec 29660 29921 29661
subst 29925 29927 29777 29943 29944
* 2401 29393
+ 29665 29946
* 5 29702
* 21709 29702
+ 29948 29949
= 29950 1
+ 29655 29946
+ 29657 29949
= 29953 29658
= 29949 1
* 2401 5
* 2401 10742
+ 29956 29957
* 21709 17
* 21709 12877
+ 29959 29960
= 29961 1
+ 21700 29957
+ 21740 29960
= 29964 21769
= 29960 1
* 112 10742
* 1 29967
* 127 12877
* 5 29969
= 29970 59
= 29969 1
* 421 112
* 15529 127
= 29974 12370
refl 29973
law 29976
subst 29975 421 10742 29674 29977
= 1 29974
* 15529 1
* 127 328
= 29980 29981
spec 22188 17 22189
spec 29982 112 29983
subst 29979 29973 29967 29984 29977
subst 29972 29973 29549 29978 29985
subst 29972 29549 29337 29557 29986
refl 29968
law 29988
subst 29971 29967 29337 29987 29989
* 21709 1
* 5 10796
= 29991 29992
spec 85 112 11298
spec 29993 10742 29994
subst 29966 29968 29338 29990 29995
refl 29963
law 29997
subst 29965 29957 29338 29996 29998
+ 1 29960
= 29961 30000
= 29959 1
* 1 148
* 5 146
= 30004 59
refl 30003
law 30006
subst 30005 148 2464 12373 30007
spec 29993 5 29994
subst 30002 30003 21700 30008 30009
refl 29958
law 30011
subst 30001 29956 21700 30010 30012
subst 29962 29963 29921 29999 30013
* 21709 25
+ 29959 29991
= 30015 30016
* 11277 8
* 11277 5
+ 30019 11335
= 30018 30020
all 30021
spec 74 2401 4695
spec 30022 5 30023
spec 30017 10742 30024
subst 29955 29958 29921 30014 30025
refl 29952
law 30027
subst 29954 29946 29921 30026 30028
+ 1 29949
= 29950 30030
refl 29947
law 30032
subst 30031 29665 29655 29670 30033
subst 29951 29952 29922 30029 30034
* 29772 1
+ 59 29991
= 30036 30037
spec 79 2401 28853
spec 30038 29393 30039
subst 29920 29947 29922 30035 30040
subst 29920 29922 29777 29945 30041
refl 29917
law 30043
subst 29919 29911 29777 30042 30044
+ 1 29914
= 29915 30046
= 29913 1
+ 240 10852
* 51 12877
+ 8444 30050
= 30051 1
+ 5 10852
+ 17 30050
= 30054 25
spec 56 10742 4695
refl 30053
law 30057
subst 30055 10852 10742 30056 30058
+ 1 30050
= 30051 30060
refl 30049
law 30062
subst 30061 240 5 8449 30063
subst 30052 30053 29393 30059 30064
* 51 25
+ 8444 55
= 30066 30067
spec 22345 5 22346
spec 30068 10742 30069
subst 30048 30049 29393 30065 30070
refl 29912
law 30072
subst 30047 29910 29393 30071 30073
subst 29916 29917 29778 30045 30074
* 29773 1
+ 55 30036
= 30076 30077
spec 8456 29769 8457
spec 30078 29393 30079
subst 29775 29912 29778 30075 30080
subst 29775 29778 29700 29909 30081
* 29770 517
* 29773 29331
= 30084 30076
refl 30083
law 30086
subst 30085 517 29393 29678 30087
* 1 29331
= 29332 30089
= 738 1
+ 29769 51
+ 29772 51
= 30093 1
+ 51 2401
+ 1 30095
+ 5 231
= 30097 4763
spec 34 1 4695
spec 33 51 30099
spec 30098 2401 30100
+ 2401 51
+ 1 30102
+ 21709 51
+ 5 30104
= 30105 8
+ 21709 1
+ 1 21709
= 30107 30108
spec 15 2401 4695
spec 30109 51 30110
refl 30103
law 30112
subst 30106 30102 30095 30111 30113
+ 29772 1
+ 5 30107
= 30115 30116
spec 22 2401 28740
spec 30117 51 30118
subst 30094 30103 30096 30114 30119
subst 30094 30096 29770 30101 30120
s 29769
= 1 30093
+ 29769 0
s 30124
+ 29772 0
s 30126
= 30127 193
add0 29769
law 30129
refl 30125
law 30131
subst 30128 30124 29769 30130 30132
addS 29769 0
law 30134
subst 30094 30125 30122 30133 30135
refl 30092
law 30137
subst 30123 30092 30122 30136 30138
= 738 193
= 640 1
* 4706 1
* 4868 5
= 30143 1
+ 55 328
+ 240 10772
= 30146 1
+ 1 328
+ 5 10772
= 30149 8
spec 12371 1 12372
refl 30148
law 30152
subst 30150 328 2401 30151 30153
+ 1 10772
= 30146 30155
refl 30145
law 30157
subst 30156 55 1 22844 30158
subst 30147 30148 29769 30154 30159
spec 12385 1 12386
subst 30144 30145 29769 30160 30161
= 640 64
refl 378
law 30164
subst 30163 373 4706 9126 30165
subst 30141 30142 29769 30162 30166
refl 516
law 30168
subst 30140 378 29769 30167 30169
subst 30091 30122 30092 30139 30170
subst 30091 30092 29770 30121 30171
refl 518
law 30173
subst 30090 516 29770 30172 30174
subst 29768 30083 29771 30088 30175
subst 29768 29771 29700 30082 30176
refl 519
law 30178
subst 29767 518 29700 30177 30179
subst 29334 29701 29344 29766 30180
subst 29334 29344 523 29696 30181
gen 30182
gen 30183
gen 30184
gen 30185
mp 528 29330 30186
intro 30187
imp 495 28197
all 30189
imp 30190 89
all 30191
imp 30192 89
imp 204 30193
all 30194
spec 30194 1 4695
spec 92 1 4695
mp 92 30196 30197
intro 30198
imp 377 28197
all 30200
imp 30201 89
all 30202
imp 30203 89
imp 451 30204
imp 30194 30205
all 30206
imp 1340 506
all 30208
imp 30209 89
all 30210
imp 30211 89
imp 97 30212
ind 30194
* 6 112
s 30215
* 30216 1
* 260 0
s 30218
= 30217 30219
imp 30220 89
all 30221
imp 30222 89
imp 1340 30223
all 30224
spec 30210 0 4695
spec 181 1 4695
imp 97 186
imp 258 30228
all 24610
spec 125 193 4695
spec 30230 0 30231
spec 30229 1 30232
mp 1340 30233 4695
mp 97 30234 18336
mp 180 30227 30235
intro 30236
dne 30237
intro 30238
gen 30239
mp 30225 30226 30240
intro 30241
intro 30242
mp 30213 30214 30243
spec 27454 5 27455
mp 102 30245 27457
mp 451 30246 4695
mp 204 4695 30247
* 26958 17
s 30249
= 28207 30250
imp 30251 89
all 30252
imp 30253 89
imp 6480 30254
all 30255
imp 30256 89
all 30257
imp 30258 89
* 456 5
= 30260 28384
imp 30261 89
all 30262
imp 30263 89
imp 30264 89
all 30265
* 586 5
= 30267 28395
imp 30268 89
all 30269
imp 30270 89
imp 30271 89
all 30272
imp 30273 89
imp 2654 30274
imp 19543 30275
imp 26956 30276
imp 5151 30277
imp 26552 27002
imp 235 30279
all 30280
* 757 5
s 28420
= 30282 30283
imp 30284 89
all 30285
imp 30286 89
imp 30287 89
all 30288
imp 30289 89
imp 451 30290
imp 10250 30291
imp 30281 30292
imp 5270 30293
all 30294
= 59 762
imp 30296 89
all 30297
imp 30298 89
imp 436 30299
imp 235 30300
all 30301
* 790 5
* 26286 1
s 30304
= 30303 30305
imp 30306 89
all 30307
imp 30308 89
imp 30309 89
all 30310
imp 30311 89
imp 451 30312
imp 447 30313
imp 30302 30314
imp 6723 30315
all 30316
all 30317
spec 472 112 4695
spec 30318 17 30319
spec 30295 17 30320
spec 30278 5 30321
mp 432 30322 4695
mp 443 30323 4695
spec 92 17 4695
mp 19488 30324 30325
mp 812 30326 4695
* 28524 17
s 30328
= 28552 30329
imp 30330 89
all 30331
imp 30332 89
imp 6643 30333
all 30334
imp 30335 89
all 30336
imp 30337 89
* 27207 1
* 27238 17
s 30340
= 30339 30341
imp 30342 89
all 30343
imp 30344 89
imp 3480 30345
all 30346
imp 30347 89
all 30348
imp 30349 89
* 127 30329
+ 30351 17
* 28524 30352
s 30353
= 28552 30354
imp 30355 89
all 30356
imp 30357 89
imp 6643 30358
all 30359
* 17 28384
+ 30361 1
spec 30348 30362 4695
* 790 1
= 30364 5
imp 30365 89
all 30366
imp 30367 89
s 28624
* 28256 30369
* 112 30369
+ 30371 5
* 26958 30372
s 30373
= 1 30354
* 28524 1
s 30376
* 127 30377
+ 30378 1
* 28524 30379
s 30380
* 28526 30377
= 30381 30382
* 27238 1
s 30384
* 5 30385
+ 30386 1
* 27238 30387
s 30388
* 27238 5
s 30390
* 30391 30385
= 30389 30392
all 30393
spec 483 26958 4695
spec 30394 112 30395
spec 30383 5 30396
refl 30374
law 30398
subst 30375 30374 30370 30397 30399
imp 10455 89
* 28526 30329
= 28552 30402
imp 30403 89
all 30404
imp 30405 89
* 27238 274
s 30407
= 30364 30408
imp 30409 89
all 30410
imp 30411 89
* 30408 5
= 30364 30413
imp 30414 89
all 30415
imp 30416 89
imp 30412 30417
= 28476 17
imp 30419 89
all 30420
imp 30421 89
= 28476 69
imp 30423 89
all 30424
imp 30425 89
imp 30422 30426
all 30427
* 193 584
s 30429
spec 339 30430 4695
spec 30428 28256 30431
spec 30418 30369 30432
= 30339 30408
imp 30434 89
all 30435
imp 30436 89
imp 2852 30437
spec 30438 1 4695
spec 209 127 28153
spec 342 1 4695
spec 341 127 30441
mp 6643 30442 4695
mp 10203 30440 30443
mp 30401 30444 4695
mp 2246 30439 30445
mp 28556 30433 30446
mp 30406 4695 30447
intro 30448
* 27238 112
s 30450
* 30408 30451
= 30339 30452
imp 30453 89
all 30454
imp 30455 89
subst 8215 1 127 4695 8252
* 861 762
s 30458
* 30459 1
= 30460 5
imp 30461 89
all 30462
imp 30463 89
* 30369 28256
= 1 30402
* 28526 1
* 1 28526
= 30467 30468
spec 66 28256 4695
spec 30469 30369 30470
refl 30370
law 30472
subst 30466 30370 30465 30471 30473
* 26256 1
= 30475 30329
imp 30476 89
all 30477
imp 30478 89
= 30460 30451
imp 30480 89
all 30481
imp 30482 89
* 30451 5
= 30460 30484
imp 30485 89
all 30486
imp 30487 89
imp 30483 30488
* 1048 795
s 30490
* 30491 1
= 30492 17
imp 30493 89
all 30494
imp 30495 89
= 30492 69
imp 30497 89
all 30498
imp 30499 89
imp 30496 30500
all 30501
spec 339 26227 4695
spec 30502 30369 30503
spec 30489 28256 30504
* 26227 17
= 30506 30369
spec 30477 17 4695
mp 30507 30508 4695
intro 30509
mp 30479 30505 30510
subst 30464 30465 30370 30474 30511
subst 30456 127 1 30457 30512
mp 30406 4695 30513
intro 30514
mp 30401 30449 30515
intro 30516
dne 30517
subst 30368 30370 30374 30400 30518
intro 30519
gen 30520
mp 30360 30363 30521
intro 30522
mp 30350 4695 30523
intro 30524
gen 30525
mp 30263 4695 30526
intro 30527
dne 30528
mp 30338 4695 30529
intro 30530
gen 30531
mp 30266 30327 30532
intro 30533
dne 30534
mp 30259 4695 30535
intro 30536
gen 30537
mp 30192 30248 30538
intro 30539
dne 30540
intro 30541
intro 30542
gen 30543
mp 30207 30244 30544
mp 30195 30199 30545
intro 30546
intro 30547
gen 30548
gen 30549
mp 515 30188 30550
intro 30551
* 17 16760
+ 30553 5
* 112 30554
s 30555
= 30556 1
* 17 17
* 5 30558
* 1 30559
+ 8423 8445
+ 30560 30561
+ 51 30562
s 421
* 30564 16760
= 1 30565
= 30565 1
+ 51 8445
+ 51 8423
* 30568 30569
+ 51 10742
* 30571 16794
= 30572 1
+ 30560 8445
+ 30569 30574
* 5 29337
+ 30576 10742
+ 16794 30577
= 30578 1
+ 8423 30574
+ 51 30580
+ 2464 30577
+ 51 30582
= 30583 231
+ 30576 1
+ 2464 30585
+ 30576 11291
= 30586 30587
+ 16798 8
+ 5 16799
= 30589 30590
all 30591
spec 34 8423 4695
spec 30592 30560 30593
spec 30588 8445 30594
refl 30581
law 30596
subst 30584 30580 30562 30595 30597
+ 16794 1
+ 51 11291
= 30599 30600
spec 4765 8423 4766
spec 30601 30574 30602
subst 30579 30581 30563 30598 30603
* 51 30569
* 8445 30569
+ 30605 30606
* 51 16794
* 10742 16794
+ 30608 30609
= 30610 1
+ 30569 30606
+ 16794 30609
= 30613 30599
= 30609 1
+ 8445 30560
+ 1 10742
= 10744 30617
spec 15 8445 4695
spec 30618 30560 30619
* 8445 8423
+ 29614 30621
* 10742 51
* 10742 2464
+ 30623 30624
= 30625 1
+ 8445 30621
+ 10742 30624
= 30628 10744
= 30624 1
* 1 30558
* 5 30631
* 5 29336
* 17 30633
= 30634 1
* 64 30558
spec 22409 30558 22410
* 59 30558
* 69 29336
* 1 29336
= 30639 30640
refl 30638
law 30642
subst 30641 59 64 22445 30643
= 1 30639
spec 84 30558 22450
subst 30645 30638 30632 30646 30643
subst 30635 30638 30636 30644 30647
subst 30635 30636 30560 30637 30648
* 17 8423
* 5 30650
* 112 2464
* 17 30652
= 30653 70
= 30652 1
* 8423 17
spec 11297 17 11299
* 70 17
* 148 112
= 30659 2401
refl 30658
law 30661
subst 30660 70 8423 11304 30662
= 1 30659
spec 10753 17 11309
subst 30664 30658 30650 30665 30662
subst 30655 30658 30656 30663 30666
subst 30655 30656 30631 30657 30667
refl 30651
law 30669
subst 30654 30650 30631 30668 30670
spec 10750 8423 10756
subst 30630 30651 30632 30671 30672
subst 30630 30632 30560 30649 30673
refl 30627
law 30675
subst 30629 30621 30560 30674 30676
+ 1 30624
= 30625 30678
spec 53 8445 4695
refl 30622
law 30681
subst 30679 29614 8445 30680 30682
subst 30626 30627 30616 30677 30683
* 10742 231
+ 30623 10748
= 30685 30686
* 12877 8
* 12877 5
+ 30689 12880
= 30688 30690
all 30691
spec 74 8445 4695
spec 30692 51 30693
spec 30687 8423 30694
subst 30615 30622 30616 30684 30695
subst 30615 30616 30574 30620 30696
refl 30612
law 30698
subst 30614 30606 30574 30697 30699
+ 1 30609
= 30610 30701
= 30608 1
* 51 8423
+ 16108 30704
* 51 2464
+ 16108 30706
= 30707 1
+ 51 30704
+ 51 30706
= 30710 231
spec 56 8423 4695
refl 30709
law 30713
subst 30711 30704 8423 30712 30714
+ 1 30706
= 30707 30716
refl 30705
law 30718
subst 30717 16108 51 16109 30719
subst 30708 30709 30569 30715 30720
* 51 231
+ 16108 55
= 30722 30723
spec 22345 51 22346
spec 30724 8423 30725
subst 30703 30705 30569 30721 30726
refl 30607
law 30728
subst 30702 30605 30569 30727 30729
subst 30611 30612 30575 30700 30730
* 30571 1
+ 55 10748
= 30732 30733
spec 8456 8445 8457
spec 30734 30569 30735
subst 30573 30607 30575 30731 30736
subst 30573 30575 30563 30604 30737
* 30568 474
* 30571 16760
= 30740 30732
= 16760 1
+ 8423 51
= 11291 12039
spec 15 8423 4695
spec 30744 51 30745
s 8423
= 1 16797
= 16797 1
+ 8423 0
s 30750
= 16815 193
add0 8423
law 30753
refl 30751
law 30755
subst 30752 30750 8423 30754 30756
addS 8423 0
law 30758
subst 30749 30751 30747 30757 30759
refl 30743
law 30761
subst 30748 30743 30747 30760 30762
= 16760 193
refl 474
law 30765
subst 30764 70 8423 11304 30766
subst 30742 30747 30743 30763 30767
subst 30742 30743 30569 30746 30768
refl 30739
law 30770
subst 30741 474 30569 30769 30771
* 1 16760
= 30565 30773
= 30564 1
+ 8445 51
spec 30618 51 30619
s 8445
+ 10742 51
= 1 30779
= 30779 1
+ 8445 0
s 30782
+ 10742 0
s 30784
= 30785 193
add0 8445
law 30787
refl 30783
law 30789
subst 30786 30782 8445 30788 30790
addS 8445 0
law 30792
subst 30781 30783 30778 30791 30793
refl 30776
law 30795
subst 30780 30776 30778 30794 30796
= 30564 193
refl 479
law 30799
subst 30798 69 8445 10764 30800
subst 30775 30778 30776 30797 30801
subst 30775 30776 30568 30777 30802
refl 480
law 30804
subst 30774 479 30568 30803 30805
subst 30567 30739 30570 30772 30806
subst 30567 30570 30563 30738 30807
subst 30566 480 30563 30808 30805
+ 30562 51
+ 2464 10742
+ 30576 30811
+ 30812 51
= 30813 1
+ 51 30561
+ 30560 30815
+ 30576 231
+ 51 30585
= 30817 30818
* 17 29358
+ 30820 8
+ 30820 1
+ 5 30822
= 30821 30823
all 30824
spec 34 30560 4695
spec 30825 51 30826
spec 30819 30561 30827
+ 30561 51
+ 30560 30829
+ 30811 51
+ 30576 30831
= 30832 30585
= 30831 1
+ 8423 30568
+ 2464 231
= 30836 30600
spec 30592 51 30593
spec 30837 8445 30838
+ 8423 30776
+ 2464 30779
= 30841 11291
refl 30840
law 30843
subst 30842 30776 30568 30777 30844
+ 30811 1
+ 2464 10744
= 30846 30847
+ 16798 5
+ 30849 1
= 30850 30589
all 30851
spec 23 8423 4695
spec 30852 8445 30853
spec 30848 51 30854
subst 30834 30840 30835 30845 30855
subst 30834 30835 30815 30839 30856
refl 30830
law 30858
subst 30833 30829 30815 30857 30859
+ 30812 1
+ 30576 30846
= 30861 30862
+ 30820 5
+ 30864 1
= 30865 30821
all 30866
spec 23 30560 4695
spec 30867 30561 30868
spec 30863 51 30869
subst 30814 30830 30816 30860 30870
subst 30814 30816 30563 30828 30871
s 30562
= 1 30813
+ 30562 0
s 30875
+ 30812 0
s 30877
= 30878 193
add0 30562
law 30880
refl 30876
law 30882
subst 30879 30875 30562 30881 30883
addS 30562 0
law 30885
subst 30814 30876 30873 30884 30886
refl 30810
law 30888
subst 30874 30810 30873 30887 30889
= 30556 193
= 30555 1
* 1 8445
+ 30893 5
+ 1 30894
* 17 30895
* 5 10742
+ 30897 17
+ 5 30898
* 112 30899
= 30900 1
* 17 30894
+ 70 30902
* 112 30898
+ 148 30904
= 30905 1
+ 8423 30902
+ 2464 30904
= 30908 11291
= 30904 1
* 17 30893
+ 30911 69
* 112 30897
+ 30913 421
= 30914 1
+ 30560 69
+ 30576 421
= 30917 30585
refl 30916
law 30919
subst 30918 69 8445 10764 30920
+ 1 421
= 30914 30922
= 30913 1
* 17 8445
* 1 30925
* 5 29967
= 30927 59
= 29967 1
* 8445 17
spec 10750 17 10756
* 69 17
= 29973 2401
refl 30932
law 30934
subst 30933 69 8445 10764 30935
= 1 29973
spec 10771 17 10778
subst 30937 30932 30925 30938 30935
subst 30929 30932 30930 30936 30939
subst 30929 30930 30559 30931 30940
refl 30926
law 30942
subst 30928 30925 30559 30941 30943
* 8423 8445
spec 11297 8445 11299
* 70 8445
* 148 10742
= 30948 29335
refl 30947
law 30950
subst 30949 70 8423 11304 30951
= 1 30948
spec 10753 8445 11309
subst 30953 30947 30911 30954 30951
subst 30924 30947 30945 30952 30955
subst 30924 30945 30926 30946 30956
subst 30924 30926 30560 30944 30957
refl 30912
law 30959
subst 30923 30911 30560 30958 30960
subst 30915 30916 30574 30921 30961
+ 30897 1
* 112 30963
+ 30913 328
= 30964 30965
spec 10799 30893 10800
spec 30966 5 30967
subst 30910 30912 30574 30962 30968
refl 30907
law 30970
subst 30909 30902 30574 30969 30971
+ 1 30904
= 30905 30973
refl 30903
law 30975
subst 30974 70 8423 11304 30976
subst 30906 30907 30580 30972 30977
spec 10826 30894 11323
subst 30901 30903 30580 30978 30979
subst 30901 30580 30562 30595 30980
= 30555 328
= 30554 1
+ 30894 1
+ 30898 5
= 30985 1
+ 30893 13
+ 30897 8
+ 5 30963
= 30988 30989
* 17 12877
+ 30991 8
+ 30991 1
+ 5 30993
= 30992 30994
all 30995
spec 34 30893 4695
spec 30996 1 30997
spec 30990 5 30998
+ 30893 8
+ 30897 18
= 31001 30963
refl 31000
law 31003
subst 31002 8 13 28947 31004
+ 30898 1
+ 30897 25
= 31006 31007
+ 30991 5
+ 31009 1
= 31010 30992
all 31011
spec 23 30893 4695
spec 31012 5 31013
spec 31008 1 31014
subst 30986 31000 30987 31005 31015
subst 30986 30987 30895 30999 31016
= 30554 13
= 30553 1
* 5 30569
* 17 16794
= 31021 1
+ 5 30893
spec 8440 30893 8441
* 5 8423
+ 10811 31025
* 17 2464
+ 10813 31027
= 31028 1
+ 5 31025
+ 17 31027
= 31031 25
= 31027 1
* 64 17
spec 22409 17 22410
* 59 17
* 69 112
= 31037 2401
refl 31036
law 31039
subst 31038 59 64 22445 31040
= 1 31037
spec 84 17 22450
subst 31042 31036 31025 31043 31040
subst 31033 31036 31034 31041 31044
subst 31033 31034 30893 31035 31045
refl 31030
law 31047
subst 31032 31025 30893 31046 31048
+ 1 31027
= 31028 31050
refl 31026
law 31052
subst 31051 10811 5 10817 31053
subst 31029 31030 31023 31049 31054
spec 10823 8423 10829
subst 31022 31026 31023 31055 31056
subst 31022 31023 30894 31024 31057
= 30553 70
refl 475
law 31060
subst 31059 474 30569 30769 31061
subst 31019 31020 30894 31058 31062
refl 476
law 31064
subst 31018 475 30894 31063 31065
subst 30983 30984 30895 31017 31066
refl 477
law 31068
subst 30982 476 30895 31067 31069
subst 30892 30896 30562 30981 31070
refl 478
law 31072
subst 30891 477 30562 31071 31073
subst 30557 30873 30810 30890 31074
subst 30557 30810 30563 30872 31075
subst 30557 30563 480 30809 31076
gen 31077
gen 31078
gen 31079
mp 484 30552 31080
intro 31081
* 25066 5
* 26227 1
s 31084
= 31083 31085
imp 31086 89
all 31087
imp 31088 89
imp 31089 89
all 31090
imp 31091 89
= 58 274
imp 31093 89
all 31094
spec 26955 193 4695
spec 314 1 4695
mp 314 31096 31097
imp 707 186
imp 15933 31099
spec 30230 17 30231
spec 31100 112 31101
+ 193 5
= 31103 17
spec 493 5 4695
+ 6 17
= 31106 1
+ 51 13
+ 168 5
= 1 31109
= 31109 1
+ 10012 5
= 31112 1
+ 51 18
= 31114 231
refl 4763
law 31116
subst 31115 8 13 28947 31117
+ 10012 1
+ 51 25
= 31119 31120
spec 4765 5 4766
spec 31121 1 31122
subst 31113 4763 31108 31118 31123
= 31109 13
= 168 1
spec 8440 51 8441
= 1 3163
= 3163 1
= 10025 193
refl 8477
law 31131
subst 31130 8476 5 20048 31132
addS 5 0
law 31134
subst 31129 8477 6 31133 31135
refl 8424
law 31137
subst 31128 8424 6 31136 31138
subst 31126 8424 4761 31127 31139
refl 7
law 31141
subst 31125 6 4761 31140 31142
subst 31111 4762 31108 31124 31143
subst 31110 7 31108 31144 31142
+ 231 5
spec 4765 1 4766
spec 4764 5 31147
= 31106 42
refl 31103
law 31150
subst 31149 193 231 8490 31151
subst 31107 31146 31108 31148 31152
subst 31107 31108 7 31145 31153
subst 31107 7 17 4695 31154
mp 31104 31105 31155
intro 31156
mp 495 31102 31157
mp 1880 31158 4695
mp 2654 31098 31159
* 27093 5
s 30475
= 31161 31162
imp 31163 89
all 31164
imp 31165 89
imp 31166 89
all 31167
imp 31168 89
* 25066 1
* 25065 25065
* 25065 31171
s 31172
= 31170 31173
imp 31174 89
all 31175
= 231 25065
imp 31177 89
all 31178
imp 31179 89
spec 419 452 4695
spec 20402 274 20403
mp 20392 31182 9838
mp 5270 31183 4695
mp 31180 31181 31184
* 635 762
s 31186
* 31187 5
s 30460
= 31188 31189
imp 31190 89
all 31191
imp 31192 89
imp 31193 89
all 31194
imp 31195 89
* 633 27092
* 12026 31197
+ 31198 5
* 27093 31199
= 31200 31162
imp 31201 89
all 31202
imp 31203 89
* 373 25065
* 3037 31205
+ 31206 1
spec 31194 31207 4695
* 25066 31207
* 26227 31206
s 31210
= 31209 31211
spec 31202 31206 4695
= 31200 1
* 25066 31206
+ 31215 31170
* 27093 31198
+ 31217 31161
= 31218 1
+ 31215 31173
* 27092 27092
* 27092 31221
s 31222
+ 31217 31223
= 31224 1
* 585 31206
s 31226
+ 31215 31227
* 26165 31198
s 31229
+ 31217 31230
= 31231 1
+ 25066 585
* 31233 31206
s 31234
+ 27093 26165
* 31236 31198
s 31237
* 1 31198
s 31239
= 31238 31240
= 1 26256
= 26256 1
+ 373 168
* 31244 584
s 31245
+ 633 373
* 31247 591
s 31248
= 31249 1
+ 25065 585
s 31251
= 1 31236
+ 27093 1
+ 27092 1
s 31255
= 31254 31256
spec 11 25065 4695
spec 31257 585 31258
refl 31233
law 31260
subst 31253 31233 31252 31259 31261
= 31249 193
* 31247 1
+ 643 378
= 31264 31265
+ 635 5
* 31267 1
+ 20529 59
= 31268 31269
all 31270
spec 80 373 4695
spec 31271 168 31272
spec 31266 584 31273
refl 31246
law 31275
subst 31263 31245 31251 31274 31276
subst 31250 31252 31233 31262 31277
s 10760
= 26256 31279
s 1565
= 1 31247
addS 373 17
law 31283
refl 31244
law 31285
subst 31282 31244 31281 31284 31286
= 635 193
+ 633 112
= 1 31289
refl 1565
law 31291
subst 31290 1565 127 4695 31292
refl 633
law 31294
subst 31288 127 1565 31293 31295
subst 5380 31281 31244 31287 31296
refl 26227
law 31298
subst 31280 633 31244 31297 31299
subst 31243 31246 31233 31278 31300
subst 31242 26227 31233 31301 31299
refl 31235
law 31303
subst 31241 31233 26227 31302 31304
+ 31215 31226
s 31306
+ 31217 31229
s 31308
= 31309 193
= 1 31237
* 31236 1
* 27093 1
* 26165 1
+ 31313 31314
= 31312 31315
+ 31187 5
* 31317 1
* 31187 1
+ 31319 59
= 31318 31320
all 31321
spec 80 25066 4695
spec 31322 585 31323
spec 31316 31206 31324
refl 31234
law 31326
subst 31311 31234 31306 31325 31327
refl 31307
law 31329
subst 31310 31306 31234 31328 31330
addS 31215 31226
law 31332
subst 31232 31307 31235 31331 31333
subst 31232 31235 31211 31305 31334
+ 31217 193
= 31224 31336
= 1 31229
= 31229 1
* 168 3037
* 584 31205
* 31340 31341
* 591 31197
* 1 31343
= 31344 31222
* 373 12026
= 1 31346
= 31346 1
* 373 909
* 633 24830
= 31350 643
refl 31349
law 31352
subst 31351 909 584 4695 31353
+ 30897 2464
+ 8445 31355
+ 5 31356
= 1 31350
= 31350 1
+ 5 8445
* 4706 31360
* 4868 29339
= 31362 1
+ 31360 31355
+ 29339 1
+ 17 10744
= 31365 31366
spec 28699 8445 28700
spec 31367 31355 31368
* 51 31360
* 112 31360
+ 31370 31371
* 51 29339
* 127 29339
+ 31373 31374
= 31375 1
+ 31360 31371
+ 29339 31374
= 31378 31365
= 31374 1
+ 2464 30897
spec 16801 30897 16802
* 112 8445
+ 148 31383
* 127 10742
+ 146 31385
= 31386 1
+ 2464 31383
+ 16798 31385
= 31389 16799
= 31385 1
* 5 421
* 17 15529
= 31393 70
refl 31392
law 31395
subst 31394 421 10742 29674 31396
* 2464 17
* 16798 1
* 17 10796
= 31399 31400
spec 10754 112 10755
spec 31401 17 31402
* 148 17
* 146 112
= 31405 2401
refl 31404
law 31407
subst 31406 148 2464 12373 31408
= 1 31405
* 146 1
* 127 70
= 31411 31412
spec 22188 5 22189
spec 31413 17 31414
subst 31410 31404 31383 31415 31408
subst 31391 31404 31398 31409 31416
subst 31391 31398 31392 31403 31417
subst 31391 31392 30897 31397 31418
refl 31388
law 31420
subst 31390 31383 30897 31419 31421
+ 1 31385
= 31386 31423
refl 31384
law 31425
subst 31424 148 2464 12373 31426
subst 31387 31388 31381 31422 31427
* 127 25
+ 146 10796
= 31429 31430
* 274 8
+ 7094 11344
= 31432 31433
all 31434
spec 74 112 4695
spec 31435 5 31436
spec 31431 8445 31437
subst 31380 31384 31381 31428 31438
subst 31380 31381 31355 31382 31439
refl 31377
law 31441
subst 31379 31371 31355 31440 31442
+ 1 31374
= 31375 31444
= 31373 1
+ 240 10849
+ 8444 10852
= 31448 1
+ 5 10849
+ 17 10852
= 31451 25
refl 31450
law 31453
subst 31452 10849 8445 10906 31454
+ 1 10852
= 31448 31456
refl 31447
law 31458
subst 31457 240 5 8449 31459
subst 31449 31450 31360 31455 31460
spec 30068 8445 30069
subst 31446 31447 31360 31461 31462
refl 31372
law 31464
subst 31445 31370 31360 31463 31465
subst 31376 31377 31364 31443 31466
spec 12385 31360 12386
subst 31363 31372 31364 31467 31468
subst 31363 31364 31357 31369 31469
* 4706 909
* 4868 24830
= 31472 12383
= 24830 1
* 10012 5
* 4706 17
= 31476 1
+ 240 69
+ 8444 421
= 31479 1
+ 5 69
+ 17 421
= 31482 25
refl 31481
law 31484
subst 31483 69 8445 10764 31485
= 31479 30922
refl 31478
law 31488
subst 31487 240 5 8449 31489
subst 31480 31481 31360 31486 31490
= 30142 30145
spec 8456 17 8457
spec 31492 5 31493
subst 31477 31478 31360 31491 31494
= 24830 8423
refl 909
law 31497
subst 31496 168 10012 10038 31498
subst 31474 31475 31360 31495 31499
refl 31471
law 31501
subst 31473 909 31360 31500 31502
* 1 24830
= 31350 31504
subst 31505 373 4706 9126 31353
subst 31359 31471 31361 31503 31506
subst 31359 31361 31357 31470 31507
subst 31358 31349 31357 31508 31353
* 10012 12359
+ 17 16798
* 4706 31511
= 31512 1
+ 8445 30897
+ 12359 31514
+ 10742 30991
+ 31511 31516
= 31517 1
+ 2464 31514
+ 5 31519
+ 16798 31516
+ 17 31521
= 31522 25
= 31521 1
+ 8445 31381
+ 16798 30991
+ 10742 31526
= 31527 10744
refl 31525
law 31529
subst 31528 31381 31355 31382 31530
+ 16798 10744
+ 10742 16799
= 31532 31533
+ 869 8
+ 869 1
+ 5 31536
= 31535 31537
all 31538
spec 34 2464 4695
spec 31539 8445 31540
spec 31534 30897 31541
subst 31524 31525 31356 31531 31542
refl 31520
law 31544
subst 31523 31519 31356 31543 31545
+ 31511 1
+ 17 16799
= 31547 31548
spec 28699 2464 28700
spec 31549 31514 31550
subst 31518 31520 31357 31546 31551
* 51 12359
* 17 12359
+ 31553 31554
* 51 31511
* 112 31511
+ 31556 31557
= 31558 1
+ 12359 31554
+ 31511 31557
= 31561 31547
= 31557 1
+ 69 31027
* 112 16798
+ 421 31565
= 31566 1
+ 8445 31027
+ 10742 31565
= 31569 10744
= 31565 1
* 8445 112
spec 10750 112 10756
* 421 127
= 31574 12370
refl 31037
law 31576
subst 31575 69 8445 10764 31577
= 1 31574
spec 10771 112 10778
subst 31579 31037 31027 31580 31577
subst 31571 31037 31572 31578 31581
subst 31571 31572 30897 31573 31582
refl 31568
law 31584
subst 31570 31027 30897 31583 31585
+ 1 31565
= 31566 31587
refl 31564
law 31589
subst 31588 69 8445 10764 31590
subst 31567 31568 31514 31586 31591
spec 10794 2464 10801
subst 31563 31564 31514 31592 31593
refl 31560
law 31595
subst 31562 31554 31514 31594 31596
+ 1 31557
= 31558 31598
= 31556 1
+ 240 30706
* 51 16798
+ 8444 31602
= 31603 1
+ 5 30706
+ 17 31602
= 31606 25
spec 56 2464 4695
refl 31605
law 31609
subst 31607 30706 2464 31608 31610
+ 1 31602
= 31603 31612
refl 31601
law 31614
subst 31613 240 5 8449 31615
subst 31604 31605 12359 31611 31616
spec 30068 2464 30069
subst 31600 31601 12359 31617 31618
refl 31555
law 31620
subst 31599 31553 12359 31619 31621
subst 31559 31560 31515 31597 31622
spec 31492 12359 31493
subst 31513 31555 31515 31623 31624
subst 31513 31515 31357 31552 31625
* 10012 3037
* 4706 12026
= 31628 30142
refl 31627
law 31630
subst 31629 3037 12359 12393 31631
* 1 12026
= 31346 31633
refl 31340
law 31635
subst 31634 168 10012 10038 31636
subst 31348 31627 31510 31632 31637
subst 31348 31510 31357 31626 31638
subst 31348 31357 31349 31509 31639
subst 31348 31349 25065 31354 31640
subst 31347 31340 25065 31641 31636
* 27092 1
= 31643 31222
= 1 31343
= 31343 1
* 584 373
* 31647 25065
* 591 633
* 31649 27092
* 1 27092
= 31650 31651
spec 10864 373 10865
refl 31648
law 31654
subst 31652 31647 25065 31653 31655
= 1 31650
* 31649 1
* 591 643
= 31658 31659
spec 10893 373 10894
spec 31660 25065 31661
subst 31657 31648 31341 31662 31655
subst 31646 31648 31171 31656 31663
refl 31341
law 31665
subst 31645 31341 31171 31664 31666
refl 31172
law 31668
subst 31644 31171 31341 31667 31669
subst 31345 25065 31340 31642 31670
* 12026 1
* 26165 31672
* 31346 10863
= 31673 31674
* 26211 59
* 640 12663
= 31676 31677
all 31678
* 10437 59
* 1486 70
= 31680 31681
all 31682
all 31683
spec 427 168 4695
spec 31684 584 31685
spec 31679 3037 31686
spec 31675 31205 31687
subst 31339 31342 31172 31671 31688
refl 31226
law 31690
subst 31338 31226 31172 31689 31691
refl 31220
law 31693
subst 31337 31172 31226 31692 31694
subst 31225 31228 31211 31335 31695
+ 31217 1
= 31218 31697
refl 31216
law 31699
subst 31698 31170 31173 4695 31700
subst 31219 31220 31211 31696 31701
+ 31198 1
* 27093 31703
+ 31217 31313
= 31704 31705
* 31187 8
+ 31188 31319
= 31707 31708
all 31709
spec 74 25066 4695
spec 31710 31206 31711
spec 31706 1 31712
subst 31214 31216 31211 31702 31713
mp 31212 31213 31714
intro 31715
mp 31204 31208 31716
intro 31717
mp 31196 4695 31718
intro 31719
gen 31720
mp 31176 31185 31721
intro 31722
dne 31723
mp 31169 4695 31724
intro 31725
gen 31726
mp 31095 31160 31727
intro 31728
dne 31729
mp 31092 4695 31730
intro 31731
gen 31732
mp 450 4695 31733
intro 31734
dne 31735
intro 31736
intro 31737
intro 31738
intro 31739
gen 31740
gen 31741
gen 31742
gen 31743
mp 473 31082 31744
intro 31745
* 15529 69
= 31747 1
* 112 83
* 112 69
* 127 31750
= 31751 1
* 112 22408
* 146 148
= 1 31754
spec 31413 70 31414
refl 423
law 31757
subst 31755 423 31753 31756 31758
= 31751 10796
= 31750 1
* 17 148
= 1 31762
= 31762 1
= 31762 70
refl 22408
law 31766
subst 31765 70 8423 11304 31767
subst 31764 31025 30893 31046 31768
subst 31763 22408 30893 31769 31767
* 17 64
= 31383 1
* 1 69
= 31392 59
refl 31773
law 31775
subst 31774 69 8445 10764 31776
* 8423 5
spec 11297 5 11299
* 70 5
= 31404 8423
refl 31780
law 31782
subst 31781 70 8423 11304 31783
= 1 31404
spec 10753 5 11309
subst 31785 31780 31771 31786 31783
subst 31772 31780 31778 31784 31787
subst 31772 31778 31773 31779 31788
subst 31772 31773 30893 31777 31789
= 31750 328
refl 83
law 31792
subst 31791 59 64 22445 31793
subst 31761 31771 30893 31790 31794
subst 31761 30893 22408 31770 31795
refl 31749
law 31797
subst 31760 83 22408 31796 31798
subst 31752 31753 423 31759 31799
spec 29982 59 29983
subst 31748 31749 423 31800 31801
gen 31802
gen 31803
gen 31804
gen 31805
mp 428 31746 31806
intro 31807
spec 236 1 4695
mp 235 31809 4695
* 17 30558
s 31811
= 1513 31812
imp 31813 89
all 31814
imp 31815 89
s 59
* 6 31817
= 31818 414
spec 31814 31817 4695
s 64
* 193 31821
* 1 1
* 1 31823
s 31824
= 31822 31825
subst 14774 5 193 4695 14813
* 6 5
s 31828
* 25301 31829
= 31830 1
+ 31823 31824
+ 31823 31832
+ 31823 31833
+ 1 31834
+ 1 31835
+ 1 31836
+ 51 31837
+ 51 31838
* 193 193
* 193 31840
s 31841
* 6 6
* 6 31843
s 31844
= 1 31845
= 31845 1
+ 31838 51
+ 412 413
+ 412 31849
+ 412 31850
+ 5 31851
+ 5 31852
+ 5 31853
+ 51 31854
+ 31855 51
= 31856 1
+ 31837 51
+ 51 31858
+ 31854 51
+ 51 31860
= 31861 231
= 31860 1
+ 51 31836
+ 1 31864
spec 30098 31836 30100
+ 31836 51
+ 1 31867
+ 31853 51
+ 5 31869
= 31870 8
= 31869 1
+ 51 31835
+ 1 31873
spec 30098 31835 30100
+ 31835 51
+ 1 31876
+ 31852 51
+ 5 31878
= 31879 8
= 31878 1
+ 51 31834
+ 1 31882
spec 30098 31834 30100
+ 31834 51
+ 1 31885
+ 31851 51
+ 5 31887
= 31888 8
= 31887 1
+ 51 31833
+ 31823 31891
+ 412 231
+ 412 1
+ 51 31894
= 31893 31895
+ 30558 8
+ 30558 1
+ 5 31898
= 31897 31899
all 31900
spec 34 31823 4695
spec 31901 51 31902
spec 31896 31833 31903
+ 31833 51
+ 31823 31905
+ 31850 51
+ 412 31907
= 31908 31894
= 31907 1
+ 51 31832
+ 31823 31911
spec 31896 31832 31903
+ 31832 51
+ 31823 31914
+ 31849 51
+ 412 31916
= 31917 31894
= 31916 1
+ 51 31824
+ 31823 31920
spec 31896 31824 31903
+ 31824 51
+ 31823 31923
+ 413 51
+ 412 31925
= 31926 31894
+ 413 1
+ 1 413
= 31928 31929
spec 15 31824 4695
spec 31930 51 31931
refl 31924
law 31933
subst 31927 31923 31920 31932 31934
+ 31849 1
+ 412 31928
= 31936 31937
+ 30558 5
+ 31939 1
= 31940 31897
all 31941
spec 23 31823 4695
spec 31942 31824 31943
spec 31938 51 31944
subst 31919 31924 31921 31935 31945
subst 31919 31921 31911 31922 31946
refl 31915
law 31948
subst 31918 31914 31911 31947 31949
+ 31850 1
+ 412 31936
= 31951 31952
spec 31942 31832 31943
spec 31953 51 31954
subst 31910 31915 31912 31950 31955
subst 31910 31912 31891 31913 31956
refl 31906
law 31958
subst 31909 31905 31891 31957 31959
+ 31851 1
+ 412 31951
= 31961 31962
spec 31942 31833 31943
spec 31963 51 31964
subst 31890 31906 31892 31960 31965
subst 31890 31892 31882 31904 31966
refl 31886
law 31968
subst 31889 31885 31882 31967 31969
+ 31852 1
+ 5 31961
= 31971 31972
spec 22 31834 28740
spec 31973 51 31974
subst 31881 31886 31883 31970 31975
subst 31881 31883 31873 31884 31976
refl 31877
law 31978
subst 31880 31876 31873 31977 31979
+ 31853 1
+ 5 31971
= 31981 31982
spec 22 31835 28740
spec 31983 51 31984
subst 31872 31877 31874 31980 31985
subst 31872 31874 31864 31875 31986
refl 31868
law 31988
subst 31871 31867 31864 31987 31989
+ 31854 1
+ 5 31981
= 31991 31992
spec 22 31836 28740
spec 31993 51 31994
subst 31863 31868 31865 31990 31995
subst 31863 31865 31838 31866 31996
refl 31859
law 31998
subst 31862 31858 31838 31997 31999
+ 31855 1
+ 51 31991
= 32001 32002
spec 4765 31837 4766
spec 32003 51 32004
subst 31857 31859 31839 32000 32005
s 31838
= 1 31856
+ 31838 0
s 32009
+ 31855 0
s 32011
= 32012 193
add0 31838
law 32014
refl 32010
law 32016
subst 32013 32009 31838 32015 32017
addS 31838 0
law 32019
subst 31857 32010 32007 32018 32020
refl 31848
law 32022
subst 32008 31848 32007 32021 32023
= 31845 193
= 31844 1
+ 1 31823
+ 1 32027
+ 51 32028
* 231 32029
+ 5 412
+ 5 32031
+ 51 32032
* 4761 32033
= 32034 1
+ 1 31833
+ 32029 32036
+ 5 31850
+ 32033 32038
= 32039 1
+ 32028 32036
+ 51 32041
+ 32032 32038
+ 51 32043
= 32044 231
= 32043 1
+ 32027 32036
+ 1 32047
+ 32031 32038
+ 5 32049
= 32050 8
= 32049 1
+ 31823 32036
+ 1 32053
+ 412 32038
+ 5 32055
= 32056 8
+ 412 8
+ 5 31894
= 32058 32059
spec 31901 1 31902
spec 32060 31833 32061
refl 32054
law 32063
subst 32057 32053 31835 32062 32064
+ 32031 1
= 32066 32059
spec 22 31823 28740
spec 32067 32036 32068
subst 32052 32054 31836 32065 32069
refl 32048
law 32071
subst 32051 32047 31836 32070 32072
+ 32032 1
+ 5 32066
= 32074 32075
spec 22 32027 28740
spec 32076 32036 32077
subst 32046 32048 31837 32073 32078
refl 32042
law 32080
subst 32045 32041 31837 32079 32081
+ 32033 1
+ 51 32074
= 32083 32084
spec 4765 32028 4766
spec 32085 32036 32086
subst 32040 32042 31838 32082 32087
* 51 32029
* 1 32029
+ 32089 32090
* 51 32033
* 5 32033
+ 32092 32093
= 32094 1
+ 32029 32090
+ 32033 32093
= 32097 32083
= 32093 1
* 1 32028
+ 52 32100
* 5 32032
+ 10811 32102
= 32103 1
+ 1 32100
+ 5 32102
= 32106 8
= 32102 1
* 1 32027
+ 31823 32109
* 5 32031
+ 412 32111
= 32112 31894
* 5 8
+ 412 59
= 32114 32115
spec 73 1 11256
spec 32116 31823 32117
refl 32110
law 32119
subst 32113 32109 31832 32118 32120
spec 32116 32027 32117
subst 32108 32110 31833 32121 32122
refl 32105
law 32124
subst 32107 32100 31833 32123 32125
+ 1 32102
= 32103 32127
refl 32101
law 32129
subst 32128 52 1 11249 32130
subst 32104 32105 32036 32126 32131
spec 11255 32028 11257
subst 32099 32101 32036 32132 32133
refl 32096
law 32135
subst 32098 32090 32036 32134 32136
+ 1 32093
= 32094 32138
= 32092 1
* 51 32028
+ 16108 32141
* 51 32032
+ 16108 32143
= 32144 1
+ 51 32141
+ 51 32143
= 32147 231
= 32143 1
* 51 32027
+ 55 32150
* 51 32031
+ 240 32152
= 32153 1
+ 1 32150
+ 5 32152
= 32156 8
= 32152 1
* 51 31823
+ 55 32159
* 51 412
+ 240 32161
= 32162 1
+ 1 32159
+ 5 32161
= 32165 8
spec 56 31823 4695
refl 32164
law 32168
subst 32166 32159 31823 32167 32169
+ 1 32161
= 32162 32171
refl 32160
law 32173
subst 32172 55 1 22844 32174
subst 32163 32164 32027 32170 32175
spec 22345 1 22346
spec 22344 31823 32177
subst 32158 32160 32027 32176 32178
refl 32155
law 32180
subst 32157 32150 32027 32179 32181
+ 1 32152
= 32153 32183
refl 32151
law 32185
subst 32184 55 1 22844 32186
subst 32154 32155 32028 32182 32187
spec 22344 32027 32177
subst 32149 32151 32028 32188 32189
refl 32146
law 32191
subst 32148 32141 32028 32190 32192
+ 1 32143
= 32144 32194
refl 32142
law 32196
subst 32195 16108 51 16109 32197
subst 32145 32146 32029 32193 32198
spec 30724 32028 30725
subst 32140 32142 32029 32199 32200
refl 32091
law 32202
subst 32139 32089 32029 32201 32203
subst 32095 32096 32037 32137 32204
spec 8455 32029 8458
subst 32035 32091 32037 32205 32206
subst 32035 32037 31838 32088 32207
* 231 31840
* 4761 31843
= 32210 8453
= 31843 1
* 231 231
* 4761 4761
= 32214 1
+ 231 32027
spec 4764 32027 31147
* 1 231
+ 30722 32218
* 51 4761
* 5 4761
+ 32220 32221
= 32222 1
+ 231 32218
+ 4761 32221
= 32225 4762
= 32221 1
+ 52 31823
+ 10811 412
+ 1 412
= 32229 32230
refl 32228
law 32232
subst 32231 52 1 11249 32233
spec 11255 1 11257
subst 32227 32228 32027 32234 32235
refl 32224
law 32237
subst 32226 32218 32027 32236 32238
+ 1 32221
= 32222 32240
= 32220 1
+ 16108 240
= 32243 1
+ 51 55
+ 51 240
= 32246 231
refl 32245
law 32248
subst 32247 55 1 22844 32249
+ 1 240
= 32243 32251
refl 30723
law 32253
subst 32252 16108 51 16109 32254
subst 32244 32245 231 32250 32255
spec 30724 1 30725
subst 32242 30723 231 32256 32257
refl 32219
law 32259
subst 32241 30722 231 32258 32260
subst 32223 32224 32216 32239 32261
spec 8455 231 8458
subst 32215 32219 32216 32262 32263
subst 32215 32216 32029 32217 32264
* 231 193
* 4761 6
= 32267 8453
refl 32266
law 32269
subst 32268 193 231 8490 32270
* 1 6
= 31843 32272
refl 31840
law 32274
subst 32273 193 231 8490 32275
subst 32212 32266 32213 32271 32276
subst 32212 32213 32029 32265 32277
refl 32209
law 32279
subst 32211 31840 32029 32278 32280
* 1 31843
= 31844 32282
refl 31841
law 32284
subst 32283 193 231 8490 32285
subst 32026 32209 32030 32281 32286
subst 32026 32030 31838 32208 32287
refl 31842
law 32289
subst 32025 31841 31838 32288 32290
subst 31847 32007 31848 32024 32291
subst 31847 31848 31839 32006 32292
subst 31846 31842 31839 32293 32290
+ 51 32027
* 4759 32295
+ 51 4761
+ 51 32031
* 32297 32298
= 32299 1
+ 1 32036
+ 51 32301
+ 32295 32302
+ 5 32038
+ 51 32304
+ 32298 32305
= 32306 1
+ 32027 32302
+ 51 32308
+ 32031 32305
+ 51 32310
= 32311 231
= 32310 1
+ 31823 32302
+ 1 32314
+ 412 32305
+ 5 32316
= 32317 8
= 32316 1
+ 31823 32301
+ 51 32320
+ 412 32304
+ 51 32322
= 32323 231
= 32322 1
spec 32060 32036 32061
subst 32325 32054 31836 32065 32326
refl 32321
law 32328
subst 32324 32320 31836 32327 32329
spec 31896 32301 31903
subst 32319 32321 31864 32330 32331
refl 32315
law 32333
subst 32318 32314 31864 32332 32334
spec 32067 32302 32068
subst 32313 32315 31865 32335 32336
subst 32313 31865 31838 31866 32337
refl 32309
law 32339
subst 32312 32308 31838 32338 32340
+ 32298 1
+ 51 32066
= 32342 32343
spec 4765 32027 4766
spec 32344 32302 32345
subst 32307 32309 31839 32341 32346
* 51 32295
* 231 32295
+ 32348 32349
* 51 32298
* 4761 32298
+ 32351 32352
= 32353 1
+ 32295 32349
+ 32298 32352
= 32356 32342
= 32352 1
+ 1 31832
+ 32295 32359
+ 5 31849
+ 32298 32361
= 32362 1
+ 32027 32359
+ 51 32364
+ 32031 32361
+ 51 32366
= 32367 231
= 32366 1
+ 31823 32359
+ 1 32370
+ 412 32361
+ 5 32372
= 32373 8
spec 32060 31832 32061
refl 32371
law 32376
subst 32374 32370 32036 32375 32377
spec 32067 32359 32068
subst 32369 32371 32301 32378 32379
refl 32365
law 32381
subst 32368 32364 32301 32380 32382
spec 32344 32359 32345
subst 32363 32365 32302 32383 32384
* 1 32295
+ 32348 32386
* 5 32298
+ 32351 32388
= 32389 1
+ 32295 32386
+ 32298 32388
= 32392 32342
= 32388 1
+ 52 32109
+ 10811 32111
= 32396 1
+ 1 32109
+ 5 32111
= 32399 8
refl 32398
law 32401
subst 32400 32109 31832 32118 32402
+ 1 32111
= 32396 32404
refl 32395
law 32406
subst 32405 52 1 11249 32407
subst 32397 32398 32359 32403 32408
spec 11255 32027 11257
subst 32394 32395 32359 32409 32410
refl 32391
law 32412
subst 32393 32386 32359 32411 32413
+ 1 32388
= 32389 32415
= 32351 1
+ 16108 32150
+ 16108 32152
= 32419 1
+ 51 32150
+ 51 32152
= 32422 231
refl 32421
law 32424
subst 32423 32150 32027 32179 32425
= 32419 32183
refl 32418
law 32428
subst 32427 16108 51 16109 32429
subst 32420 32421 32295 32426 32430
spec 30724 32027 30725
subst 32417 32418 32295 32431 32432
refl 32387
law 32434
subst 32416 32348 32295 32433 32435
subst 32390 32391 32360 32414 32436
spec 8455 32295 8458
subst 32358 32387 32360 32437 32438
subst 32358 32360 32302 32385 32439
refl 32355
law 32441
subst 32357 32349 32302 32440 32442
+ 1 32352
= 32353 32444
refl 32350
law 32446
subst 32445 32348 32295 32433 32447
subst 32354 32355 32303 32443 32448
* 32297 1
+ 55 8453
= 32450 32451
spec 8456 231 8457
spec 32452 32295 32453
subst 32300 32350 32303 32449 32454
subst 32300 32303 31839 32347 32455
* 193 1
s 32457
* 4759 32458
* 32297 31829
= 32460 32450
= 31829 1
+ 32027 51
+ 32031 51
= 32464 1
+ 51 31823
+ 1 32466
spec 30098 31823 30100
+ 31823 51
+ 1 32469
+ 412 51
+ 5 32471
= 32472 8
= 31894 32230
spec 15 31823 4695
spec 32474 51 32475
refl 32470
law 32477
subst 32473 32469 32466 32476 32478
spec 32067 51 32068
subst 32465 32470 32467 32479 32480
subst 32465 32467 32295 32468 32481
s 32027
= 1 32464
+ 32027 0
s 32485
+ 32031 0
s 32487
= 32488 193
add0 32027
law 32490
refl 32486
law 32492
subst 32489 32485 32027 32491 32493
addS 32027 0
law 32495
subst 32465 32486 32483 32494 32496
refl 32463
law 32498
subst 32484 32463 32483 32497 32499
= 31829 193
= 31828 1
* 231 1
* 4761 5
= 32504 1
+ 55 31823
+ 240 412
= 32507 32230
refl 32506
law 32509
subst 32508 55 1 22844 32510
spec 8455 1 8458
subst 32505 32506 32027 32511 32512
= 31828 64
refl 32457
law 32515
subst 32514 193 231 8490 32516
subst 32502 32503 32027 32513 32517
refl 32458
law 32519
subst 32501 32457 32027 32518 32520
subst 32462 32483 32463 32500 32521
subst 32462 32463 32295 32482 32522
refl 32459
law 32524
subst 32461 32458 32295 32523 32525
* 1 31829
= 31830 32527
s 193
= 25301 1
+ 231 51
+ 4761 51
= 32532 1
+ 51 4809
+ 51 8424
= 32535 231
refl 32534
law 32537
subst 32536 4809 231 8464 32538
spec 4764 51 31147
subst 32533 32534 4759 32539 32540
s 231
= 1 32532
+ 231 0
s 32544
+ 4761 0
s 32546
= 32547 193
add0 231
law 32549
refl 32545
law 32551
subst 32548 32544 231 32550 32552
addS 231 0
law 32554
subst 32533 32545 32542 32553 32555
refl 32531
law 32557
subst 32543 32531 32542 32556 32558
= 25301 193
refl 32529
law 32561
subst 32560 193 231 8490 32562
subst 32530 32542 32531 32559 32563
subst 32530 32531 4759 32541 32564
* 32529 32458
refl 32566
law 32567
subst 32528 32529 4759 32565 32568
subst 31831 32459 32296 32526 32569
subst 31831 32296 31839 32456 32570
subst 31831 31839 31842 32294 32571
subst 31826 193 5 31827 32572
mp 31819 31820 32573
intro 32574
mp 31816 4695 32575
intro 32576
gen 32577
mp 196 31810 32578
intro 32579
dne 32580
intro 32581
gen 32582
mp 420 31808 32583
intro 32584
imp 400 89
all 32586
= 27475 17
imp 32588 89
all 32589
imp 32590 89
imp 32591 89
imp 688 32592
imp 32593 89
imp 32594 89
all 32595
imp 32596 89
spec 390 8491 4695
spec 32597 17 32598
imp 696 89
all 32600
imp 32601 89
spec 32600 1 4695
imp 27482 696
* 453 1
+ 32605 5
= 32606 584
imp 32607 89
all 32608
imp 32609 89
imp 32610 89
imp 24795 32611
imp 32612 89
imp 32613 24804
all 32614
= 393 591
imp 32616 89
all 32617
imp 32618 89
imp 32619 89
imp 264 32620
imp 32621 89
= 591 266
imp 32623 89
all 32624
imp 32625 89
imp 32626 89
imp 264 32627
imp 32628 89
imp 32622 32629
all 32630
all 32631
spec 404 112 4695
spec 32632 17 32633
spec 32615 5 32634
spec 32604 1 32635
mp 400 32636 4695
mp 273 32603 32637
intro 32638
mp 32602 4695 32639
intro 32640
gen 32641
mp 32587 32599 32642
intro 32643
dne 32644
gen 32645
gen 32646
gen 32647
mp 411 32585 32648
intro 32649
mp 399 4695 27621
intro 32651
dne 32652
mp 264 4695 32653
mp 397 4695 4695
intro 32655
intro 32656
mp 399 4695 32657
intro 32658
dne 32659
spec 536 1 4695
= 1 27634
subst 32662 393 127 4695 27642
subst 10436 393 266 27643 32663
mp 267 32661 32664
intro 32665
mp 538 4695 32666
intro 32667
gen 32668
mp 396 32660 32669
intro 32670
dne 32671
mp 270 32654 32672
intro 32673
intro 32674
gen 32675
gen 32676
gen 32677
gen 32678
mp 405 32650 32679
intro 32680
= 379 168
imp 32682 89
all 32683
imp 32684 89
imp 32685 89
imp 377 32686
imp 32687 89
imp 32688 89
all 32689
imp 32690 89
imp 389 32691
all 32692
= 7 168
imp 32694 89
all 32695
imp 32696 89
+ 1513 5
= 32698 0
imp 32699 89
all 32700
imp 32701 89
imp 32702 89
imp 32697 32703
imp 32704 89
imp 32705 89
all 32706
imp 32707 89
ind 389
+ 58 0
= 32710 0
imp 32711 89
all 32712
imp 32713 89
imp 32714 89
imp 314 32715
imp 32716 89
spec 32706 0 4695
mp 314 4695 31097
* 193 0
+ 32720 0
= 32721 0
spec 32712 0 4695
* 6 0
+ 32724 0
= 32725 1
mul0 193
law 32727
add0 32720
law 32729
subst 32726 32720 0 32728 32730
mp 32722 32723 32731
intro 32732
mp 32714 32719 32733
intro 32734
mp 32717 32718 32735
intro 32736
mp 32708 32709 32737
+ 643 5
= 32739 373
imp 32740 89
all 32741
imp 32742 89
imp 32743 89
imp 6480 32744
imp 32745 89
imp 32746 89
all 32747
imp 32748 89
mp 383 4695 4695
intro 32750
intro 32751
mp 385 4695 32752
intro 32753
dne 32754
+ 20529 5
= 32756 633
imp 32757 89
all 32758
imp 32759 89
imp 32760 89
imp 6643 32761
imp 32762 89
imp 32763 89
all 32764
imp 32765 89
= 6 373
imp 32767 89
= 18971 633
imp 32769 89
all 32770
imp 32771 89
+ 643 168
= 32773 373
imp 32774 89
all 32775
imp 32776 89
imp 32777 89
imp 32772 32778
imp 32779 89
spec 32764 6 4695
imp 31126 89
imp 32782 19031
imp 4176 32783
spec 210 6 4695
spec 32784 373 32785
mp 26858 32786 4695
mp 32768 32787 4695
mp 32772 4695 32788
+ 378 6
= 32790 168
spec 32775 1 4695
+ 640 168
= 32793 1
s 379
s 27664
= 32796 193
refl 32795
law 32798
subst 32797 379 17 4695 32799
addS 378 5
law 32801
subst 32794 32795 168 32800 32802
mp 32791 32792 32803
intro 32804
mp 32777 32789 32805
intro 32806
mp 32780 32781 32807
intro 32808
mp 32766 4695 32809
intro 32810
+ 643 0
= 32812 373
imp 32813 89
all 32814
imp 32815 89
imp 32816 89
imp 20396 32817
imp 32818 89
spec 32764 0 4695
spec 314 112 4695
mp 20396 4695 32821
* 373 193
+ 32823 0
= 32824 168
spec 32814 193 4695
+ 28066 0
= 32827 1
+ 378 373
= 27912 1
+ 64 1
+ 64 168
= 32831 32832
= 1 168
refl 6
law 32835
subst 32834 6 373 4695 32836
subst 12352 373 6 32837 7310
+ 58 6
refl 32839
law 32840
subst 32833 6 373 32838 32841
subst 32830 32790 168 32803 32842
mulS 373 1
law 32844
add0 32823
law 32846
subst 32828 32823 32829 32845 32847
subst 32828 32829 168 32843 32848
mp 32825 32826 32849
intro 32850
mp 32816 32822 32851
intro 32852
mp 32819 32820 32853
intro 32854
mp 32766 4695 32855
intro 32856
mp 32768 32811 32857
intro 32858
dne 32859
mp 32766 4695 32860
intro 32861
gen 32862
mp 382 32755 32863
intro 32864
dne 32865
intro 32866
mp 385 4695 27803
intro 32868
dne 32869
mp 377 32867 32870
mp 32749 4695 32871
intro 32872
gen 32873
mp 388 4695 32874
intro 32875
dne 32876
intro 32877
gen 32878
mp 32693 32738 32879
gen 32880
mp 391 32681 32881
intro 32882
imp 19036 358
imp 235 32884
all 32885
imp 32886 362
imp 32887 89
imp 32888 89
imp 235 32889
imp 32890 89
imp 32891 89
all 32892
imp 32893 89
imp 370 32894
all 32895
imp 18309 358
imp 235 32897
all 32898
imp 32899 200
imp 32900 89
imp 32901 89
imp 235 32902
imp 32903 89
imp 32904 89
all 32905
imp 32906 89
ind 370
= 59 168
imp 32909 89
all 32910
imp 32911 89
imp 18309 32912
imp 235 32913
all 32914
imp 102 89
imp 32915 32916
imp 32917 89
imp 32918 89
imp 314 32919
imp 32920 89
spec 32905 193 4695
= 231 0
imp 32923 89
all 32924
imp 32925 89
spec 181 0 4695
spec 6438 1 6439
spec 6437 0 32928
mp 235 32929 4695
mp 18309 32930 4695
mp 32926 32927 32931
intro 32932
dne 32933
intro 32934
intro 32935
gen 32936
mp 32915 4695 32937
mp 102 32938 27457
intro 32939
mp 32918 32719 32940
intro 32941
mp 32921 32922 32942
intro 32943
mp 32907 32908 32944
= 8 633
imp 32946 89
all 32947
imp 32948 89
imp 32949 358
imp 235 32950
all 32951
imp 707 89
imp 32952 32953
imp 32954 89
imp 32955 89
imp 235 32956
imp 32957 89
imp 32958 89
all 32959
imp 32960 89
* 5 168
= 231 32962
imp 32963 89
all 32964
imp 32965 89
* 17 373
= 59 32967
imp 32968 89
all 32969
imp 32970 89
imp 19036 32971
imp 235 32972
all 32973
= 113 32962
imp 32975 89
all 32976
imp 32977 89
imp 32978 89
imp 32974 32979
imp 32980 89
imp 32981 89
imp 32966 32982
imp 32983 89
spec 32959 32272 4695
= 231 168
imp 32986 89
all 32987
imp 32988 89
spec 325 6 16589
mp 235 32990 4695
spec 314 5 4695
mp 32989 32991 32992
mp 32966 4695 32993
imp 32834 89
= 70 112
imp 32996 89
all 32997
imp 32998 89
= 70 148
imp 33000 89
all 33001
imp 33002 89
imp 32999 33003
spec 339 1 4695
spec 338 5 33005
spec 33004 168 33006
imp 436 488
imp 235 33008
spec 33009 1 4695
mp 235 33010 4695
spec 341 17 30441
spec 209 168 28153
mp 19036 33013 4695
mp 32995 33014 4695
mp 377 33012 33015
mp 354 33011 33016
mp 358 33007 33017
mp 32971 4695 33018
intro 33019
= 64 32962
spec 32969 5 4695
= 8423 32967
subst 8215 1 168 4695 8252
= 378 12102
spec 66 168 4695
spec 33025 5 33026
subst 33023 168 1 33024 33027
mp 33021 33022 33028
intro 33029
mp 32971 4695 33030
intro 33031
mp 32995 33020 33032
intro 33033
dne 33034
intro 33035
intro 33036
gen 33037
mp 32974 4695 33038
= 8 32962
imp 33040 89
all 33041
imp 33042 89
spec 26655 1 26656
spec 28295 32272 33044
mp 121 33045 4695
spec 349 1 4695
spec 348 6 33047
mp 32989 33048 32992
mp 33043 33046 33049
mp 32978 33039 33050
intro 33051
mp 32981 32994 33052
intro 33053
mp 32984 32985 33054
intro 33055
intro 33056
mp 121 4695 4695
intro 33058
intro 33059
mp 363 4695 33060
intro 33061
dne 33062
mp 121 33057 33063
intro 33064
mp 361 4695 4695
intro 33066
intro 33067
mp 363 4695 33068
intro 33069
dne 33070
mp 361 33065 33071
intro 33072
mp 364 4695 4695
intro 33074
intro 33075
mp 366 4695 33076
intro 33077
dne 33078
mp 364 33073 33079
intro 33080
mp 366 4695 26823
intro 33082
dne 33083
mp 235 33081 33084
intro 33085
mp 367 33086 4695
mp 32961 4695 33087
intro 33088
gen 33089
mp 369 4695 33090
intro 33091
dne 33092
intro 33093
gen 33094
mp 32896 32945 33095
gen 33096
mp 372 32883 33097
intro 33098
+ 10813 1
= 33100 69
imp 33101 89
all 33102
imp 33103 89
= 25 10813
imp 33105 89
all 33106
imp 33107 89
= 113 29519
imp 33109 89
all 33110
imp 33111 89
+ 29519 1
= 33113 5
imp 33114 89
all 33115
imp 33116 89
imp 33117 121
imp 33112 33118
spec 28296 10811 28297
spec 33119 59 33120
= 5 10811
spec 8212 10811 8213
= 1 10813
refl 10811
law 33125
subst 33124 10811 5 10817 33126
mp 33122 33123 33127
mp 33108 33121 33128
= 33113 148
imp 33130 89
all 33131
imp 33132 89
imp 235 33133
imp 19488 33134
= 147 10772
imp 33136 89
all 33137
imp 33138 89
imp 108 33139
imp 19543 33140
all 33141
+ 11384 1
= 33143 148
imp 33144 89
all 33145
imp 33146 89
imp 108 33147
imp 2910 33148
all 33149
all 33150
spec 157 5 4695
spec 33151 5 33152
spec 33142 51 33153
spec 33135 1 33154
mp 19826 33155 26852
mp 235 33156 4695
mp 33104 33129 33157
intro 33158
gen 33159
gen 33160
mp 350 33099 33161
intro 33162
+ 3163 1
= 33164 8424
imp 33165 89
all 33166
imp 33167 89
= 4927 18
imp 33169 89
all 33170
imp 33171 89
imp 33172 14924
all 33173
spec 166 5 4695
spec 33174 1 33175
spec 164 51 33176
= 169 8424
imp 33178 89
all 33179
imp 33180 89
= 33164 168
imp 33182 89
all 33183
imp 33184 89
= 3055 373
imp 33186 89
all 33187
imp 33188 89
= 3055 5
imp 33190 89
all 33191
imp 33192 89
imp 4176 33193
imp 33189 33194
= 3668 17
imp 33196 89
all 33197
imp 33198 89
imp 108 12325
imp 33199 33200
all 33201
spec 125 8424 4695
spec 33202 6 33203
spec 33195 4809 33204
= 8424 6
imp 31129 33193
spec 110 8424 4695
spec 33207 6 33208
subst 32834 6 4761 31140 32836
subst 31129 4761 6 33210 31127
mp 33206 33209 33211
mp 33185 33205 33212
= 7 8424
imp 33214 89
all 33215
imp 33216 89
= 737 168
imp 33218 89
all 33219
imp 33220 89
imp 186 4176
imp 33221 33222
spec 17588 193 17589
spec 33223 4809 33224
mp 173 33225 4695
= 193 4809
imp 8471 186
spec 110 193 4695
spec 33228 4809 33229
mp 33227 33230 9028
mp 33217 33226 33231
mp 33181 33213 33232
mp 33168 33177 33233
intro 33234
gen 33235
gen 33236
mp 343 33163 33237
intro 33238
= 10796 421
imp 33240 89
all 33241
imp 33242 89
* 112 64
= 33244 69
spec 33241 64 4695
* 127 8445
= 33247 1
* 328 5
* 10772 17
= 33250 8423
refl 33249
law 33252
subst 33251 328 17 4695 33253
= 1 33250
spec 22188 1 22189
spec 10775 5 33256
subst 33255 33249 33244 33257 33253
subst 33248 33249 69 33254 33258
mp 33245 33246 33259
intro 33260
mp 33243 4695 33261
intro 33262
gen 33263
mp 331 4695 33264
intro 33265
dne 33266
intro 33267
gen 33268
gen 33269
gen 33270
mp 340 33239 33271
intro 33272
+ 16108 1
= 33274 69
imp 33275 89
all 33276
imp 33277 89
= 231 16108
imp 33279 89
all 33280
imp 33281 89
= 33274 5
imp 33283 89
all 33284
imp 33285 89
imp 33286 235
imp 33282 33287
spec 6438 16108 6439
spec 33288 59 33289
= 51 16108
= 51 1
imp 33292 235
spec 110 51 4695
spec 33293 16108 33294
= 1 16108
refl 16108
law 33297
subst 33296 16108 51 16109 33298
mp 33291 33295 33299
mp 33282 33290 33300
= 33274 148
imp 33302 89
all 33303
imp 33304 89
imp 235 33305
imp 565 33306
= 28343 10772
imp 33308 89
all 33309
imp 33310 89
imp 108 33311
imp 432 33312
all 33313
spec 28358 5 28359
spec 33314 51 33315
spec 33307 1 33316
mp 319 33317 4695
mp 235 33318 4695
mp 33278 33301 33319
intro 33320
intro 33321
gen 33322
gen 33323
mp 327 33273 33324
intro 33325
imp 97 314
spec 175 0 4695
spec 33327 1 33328
mp 97 33329 18336
gen 33330
mp 315 33326 33331
intro 33332
s 21709
+ 33334 1
= 33335 280
imp 33336 89
all 33337
imp 33338 89
+ 285 21709
= 51 33340
imp 33341 89
all 33342
imp 33343 89
imp 33344 89
imp 33339 33345
imp 33346 89
imp 25622 33347
imp 258 33348
all 33349
all 33350
imp 33351 25634
imp 33352 89
imp 33353 89
imp 25615 33354
imp 33355 89
imp 33356 89
all 33357
imp 33358 89
spec 307 51 4695
+ 16810 1
= 33361 25674
imp 33362 89
all 33363
imp 33364 89
+ 25679 2464
= 51 33366
imp 33367 89
all 33368
imp 33369 89
imp 33370 89
imp 33365 33371
imp 33372 89
imp 25672 33373
imp 258 33374
all 33375
all 33376
imp 33377 25692
imp 33378 89
imp 33379 89
imp 25657 33380
imp 33381 89
spec 33357 51 4695
mp 33377 4695 25763
mp 25657 33384 25748
intro 33385
mp 33379 25749 33386
intro 33387
mp 33382 33383 33388
intro 33389
mp 33359 33360 33390
intro 33391
gen 33392
mp 310 33333 33393
intro 33394
spec 12447 1 12448
mp 235 33396 4695
mp 5350 33397 18370
intro 33398
mp 192 18382 33399
intro 33400
gen 33401
mp 237 33395 33402
intro 33403
imp 117 89
= 221 220
* 112 193
= 220 33407
imp 33408 19075
imp 1880 33409
= 33407 221
imp 33411 16051
imp 14924 33412
all 33413
spec 226 5 4695
spec 33414 17 33415
spec 33410 1 33416
imp 32953 436
spec 206 17 4695
spec 33418 5 33419
mp 33405 33420 4695
mp 447 33417 33421
* 112 6
= 1 33423
refl 220
law 33425
subst 33424 220 221 4695 33426
mp 33406 33422 33427
subst 14774 5 17 33428 14813
mp 37 4695 33429
intro 33430
= 33407 220
imp 33432 6070
imp 132 33433
* 127 193
= 33435 221
= 127 5
imp 33436 33437
imp 10255 33438
all 33439
spec 226 17 4695
spec 33440 5 33441
spec 33434 1 33442
mp 117 33443 4695
mp 222 33444 4695
mp 37 4695 33445
intro 33446
mp 33405 33431 33447
intro 33448
dne 33449
intro 33450
gen 33451
gen 33452
gen 33453
mp 230 33404 33454
intro 33455
= 32272 0
= 127 128
= 1 2958
refl 9116
law 33460
subst 33459 9116 112 5391 33461
subst 33458 0 1 18370 33462
subst 6071 113 17 4695 33463
intro 33464
= 32831 0
= 22435 0
imp 33467 191
spec 218 64 4695
spec 33468 1 33469
+ 8445 5
= 33471 1
= 1 32962
mulS 1 5
law 33474
refl 32272
law 33476
subst 33473 32272 32831 33475 33477
subst 33472 32272 0 4695 33478
mp 33466 33470 33479
mp 191 33465 33480
intro 33481
+ 33423 32272
+ 33423 0
= 33483 33484
+ 1 32962
= 33486 8474
= 32962 0
imp 33487 33488
+ 1 32967
= 33490 13
= 32967 5
imp 33491 33492
all 33493
spec 46 32272 4695
spec 33494 0 33495
spec 33489 33423 33496
* 127 168
+ 33498 32962
= 33499 1
* 113 6
* 4926 168
= 33502 1
* 17 6
* 112 168
= 33505 1
+ 33498 0
= 1 33507
add0 33423
law 33509
refl 33484
law 33511
subst 33508 33484 33423 33510 33512
= 1 33498
refl 33423
law 33515
subst 33514 33423 33504 4695 33516
subst 33506 33423 33484 33513 33517
= 33502 3038
refl 33501
law 33520
subst 33519 113 17 4695 33521
subst 33503 33504 33484 33518 33522
+ 2464 112
+ 64 33524
+ 1 33525
= 1 33502
* 4957 4761
+ 5 127
* 33529 10012
= 33530 1
+ 1 64
+ 33532 33524
+ 31360 1
+ 5 22435
= 33534 33535
spec 22 64 28740
spec 33536 33524 33537
* 1 4761
* 112 4761
+ 33539 33540
* 5 10012
* 127 10012
+ 33542 33543
= 33544 1
+ 33532 33540
+ 31360 33543
= 33547 33534
= 33543 1
+ 112 2464
spec 4718 2464 4719
+ 29519 148
* 127 51
+ 33553 146
= 33554 1
+ 112 148
+ 127 146
= 33557 128
refl 33556
law 33559
subst 33558 148 2464 12373 33560
= 33554 12377
spec 53 112 4695
refl 33552
law 33564
subst 33562 29519 112 33563 33565
subst 33555 33556 33550 33561 33566
* 127 231
+ 33553 10796
= 33568 33569
spec 31435 51 31436
spec 33570 5 33571
subst 33549 33552 33550 33567 33572
subst 33549 33550 33524 33551 33573
refl 33546
law 33575
subst 33548 33540 33524 33574 33576
+ 1 33543
= 33544 33578
= 33542 1
+ 52 64
+ 10811 8445
= 33582 8447
refl 33581
law 33584
subst 33583 52 1 11249 33585
spec 11255 5 11257
subst 33580 33581 33532 33586 33587
refl 33541
law 33589
subst 33579 33539 33532 33588 33590
subst 33545 33546 33533 33577 33591
* 33529 1
+ 59 10796
= 33593 33594
spec 79 112 28853
spec 33595 4761 33596
subst 33531 33541 33533 33592 33597
subst 33531 33533 33526 33538 33598
* 4957 6
* 33529 168
= 33601 33593
refl 33600
law 33603
subst 33602 6 4761 31140 33604
spec 4718 1 4719
subst 33519 113 4957 33606 33521
subst 33503 33600 33528 33605 33607
subst 33503 33528 33526 33599 33608
subst 33527 33501 33526 33609 33521
+ 33524 33532
+ 16798 127
+ 33612 31360
= 33613 1
+ 64 112
+ 1 33615
+ 2464 33616
+ 8445 127
+ 5 33618
+ 16798 33619
= 33620 1
+ 2464 33615
+ 1 33622
+ 16798 33618
+ 5 33624
= 33625 8
+ 16798 22435
+ 8445 16799
= 33627 33628
spec 31539 64 31540
spec 33629 112 33630
refl 33623
law 33632
subst 33626 33622 33525 33631 33633
spec 31539 1 31540
spec 30591 33615 33635
subst 33621 33623 33526 33634 33636
+ 112 33532
+ 2464 33638
+ 127 31360
+ 16798 33640
= 33641 16799
= 33640 1
+ 112 64
+ 1 33644
+ 127 8445
+ 5 33646
= 33647 8
spec 4718 64 4719
refl 33645
law 33650
subst 33648 33644 33615 33649 33651
spec 4912 64 29147
subst 33643 33645 33616 33652 33653
refl 33639
law 33655
subst 33642 33638 33616 33654 33656
+ 33612 1
+ 16798 128
= 33658 33659
+ 869 5
+ 33661 1
= 33662 31535
all 33663
spec 23 2464 4695
spec 33664 112 33665
spec 33660 33532 33666
subst 33614 33639 33617 33657 33667
subst 33614 33617 33526 33637 33668
+ 33524 32272
+ 33612 32962
= 33671 33658
= 32962 1
= 32962 59
subst 33674 6 4761 31140 33477
subst 33673 33539 33532 33588 33675
refl 33670
law 33677
subst 33672 32272 33532 33676 33678
= 33499 33486
= 33498 1
= 33498 10796
subst 33682 6 4761 31140 33516
subst 33681 33540 33524 33574 33683
refl 33483
law 33685
subst 33680 33423 33524 33684 33686
subst 33500 33670 33611 33679 33687
subst 33500 33611 33526 33669 33688
subst 33500 33526 33501 33610 33689
subst 33500 33501 33484 33523 33690
mp 33485 33497 33691
mp 33457 33482 33692
mp 6070 4695 33693
intro 33694
gen 33695
mp 116 4695 33696
intro 33697
dne 33698
intro 33699
intro 33700
gen 33701
gen 33702
gen 33703
mp 227 33456 33704
intro 33705
+ 5 193
= 33707 0
= 193 0
imp 33708 33709
imp 217 33710
all 33711
= 8474 0
imp 33713 1000
ind 217
mp 33714 33715 24606
= 9 0
nz 8
law 33718
s 18
= 33720 1
+ 17 6
= 1 33722
addS 5 1
law 33724
refl 33707
law 33726
subst 33723 33707 9 33725 33727
subst 33721 33707 0 4695 33728
mp 33717 33719 33729
intro 33730
dne 33731
intro 33732
intro 33733
gen 33734
mp 33712 33716 33735
gen 33736
mp 219 33706 33737
intro 33738
spec 25283 1 25284
mp 108 33740 4695
mp 187 33741 4695
mp 186 24612 33742
mp 204 33743 4695
mp 19821 24608 33744
intro 33745
dne 33746
intro 33747
intro 33748
gen 33749
gen 33750
mp 215 33739 33751
intro 33752
spec 1873 1 4695
= 19134 1
= 1 133
refl 135
law 33757
subst 33756 135 17 4695 33758
subst 5386 17 135 33759 5388
= 19134 128
+ 51 4957
+ 112 193
+ 127 6
= 1 33764
= 33764 1
+ 127 4761
= 33767 1
+ 51 4926
= 33769 231
refl 4908
law 33771
subst 33770 113 4957 33606 33772
spec 4726 1 4732
subst 33768 4908 33762 33773 33774
= 33764 128
refl 33763
law 33777
subst 33776 193 231 8490 33778
subst 33766 4907 33762 33775 33779
subst 33765 33763 33762 33780 33778
+ 4706 1
+ 4868 5
= 33783 1
spec 4872 1 4873
subst 33784 4908 33762 33773 33785
= 19134 13
refl 737
law 33788
subst 33787 373 4706 9126 33789
subst 33755 33782 33762 33786 33790
subst 33755 33762 33763 33781 33791
subst 33761 193 5 31827 33792
subst 33755 135 17 33760 33793
mp 1838 33754 33794
intro 33795
mp 1875 4695 33796
intro 33797
gen 33798
mp 196 18383 33799
intro 33800
dne 33801
mp 1841 4695 33802
intro 33803
= 112 113
subst 33805 0 1 18370 15087
subst 8419 25 5 4695 33806
mp 37 4695 33807
intro 33808
dne 33809
mp 1841 4695 33810
intro 33811
mp 192 33804 33812
intro 33813
dne 33814
mp 1841 4695 33815
intro 33816
gen 33817
mp 107 4695 33818
intro 33819
dne 33820
intro 33821
intro 33822
gen 33823
gen 33824
mp 211 33753 33825
intro 33826
imp 1424 18980
all 33828
imp 206 33829
all 33830
imp 97 89
imp 33832 18309
all 33833
ind 206
mp 97 4695 18336
intro 33836
dne 33837
intro 33838
gen 33839
mp 33834 33835 33840
spec 175 1 4695
spec 174 17 33842
spec 33418 1 4695
= 634 6
imp 33845 89
all 33846
imp 33847 89
imp 707 33848
spec 175 17 4695
spec 33849 1 33850
mp 121 33851 4695
subst 6485 193 5 31827 33852
mp 1841 4695 33853
intro 33854
mp 362 33844 33855
mp 354 33843 33856
subst 32949 193 5 31827 33857
mp 18197 4695 33858
intro 33859
gen 33860
mp 196 18383 33861
intro 33862
dne 33863
mp 18980 4695 33864
intro 33865
spec 97 6 4695
subst 19036 0 1 18370 33867
mp 18980 4695 33868
intro 33869
mp 192 33866 33870
intro 33871
dne 33872
intro 33873
gen 33874
intro 33875
gen 33876
mp 33831 33841 33877
mp 207 33827 33878
intro 33879
imp 33709 89
= 6 193
imp 33882 89
all 33883
imp 33884 89
imp 33881 33885
imp 198 33886
all 33887
imp 1000 89
= 0 193
imp 33890 89
all 33891
imp 33892 89
imp 33889 33893
ind 198
mp 1000 4695 5456
intro 33896
dne 33897
intro 33898
mp 33894 33895 33899
= 193 193
spec 33883 1 4695
refl 193
law 33903
mp 33901 33902 33904
intro 33905
intro 33906
intro 33907
gen 33908
mp 33888 33900 33909
mp 199 33880 33910
intro 33911
spec 110 1 4695
spec 109 5 33913
subst 14774 5 1 4695 14813
mp 8215 33914 33915
mp 204 24613 33916
mp 19821 24608 33917
intro 33918
intro 33919
gen 33920
gen 33921
mp 190 33912 33922
intro 33923
nz 1
law 33925
= 33707 8476
+ 1 6
= 33928 8474
= 6 0
imp 33929 33930
+ 1 168
= 33932 13
= 168 5
imp 33933 33934
all 33935
spec 46 193 4695
spec 33936 0 33937
spec 33931 5 33938
= 33722 1
= 1 10024
refl 8476
law 33942
subst 33941 8476 5 20048 33943
subst 31111 5 8476 33944 4695
+ 17 4761
= 33946 1
+ 17 231
= 33948 31120
spec 28989 51 28990
spec 33949 1 33950
subst 33947 4763 31108 31118 33951
= 33722 25
subst 33953 193 231 8490 33727
subst 33940 30097 31108 33952 33954
subst 33940 31108 7 31145 33955
subst 33940 7 8476 33945 33956
mp 33927 33939 33957
mp 33709 33926 33958
mp 89 4695 33959
intro 33960
gen 33961
mp 179 4695 33962
intro 33963
dne 33964
intro 33965
gen 33966
mp 182 33924 33967
intro 33968
spec 33219 1 4695
= 16659 193
subst 16058 25 5 4695 16066
subst 14774 5 25 33972 14813
= 16659 1
+ 51 42
s 25
= 1 16660
= 16660 1
+ 42 51
+ 5 112
+ 33980 51
= 33981 1
+ 1 10012
spec 30098 17 30100
+ 1 3163
+ 5 3049
= 33986 8
refl 33985
law 33988
subst 33987 3163 10012 10021 33989
+ 33980 1
= 33991 28987
spec 22 17 28740
spec 33992 51 33993
subst 33982 33985 33983 33990 33994
subst 33982 33983 33975 33984 33995
s 42
= 1 33981
+ 42 0
s 33999
+ 33980 0
s 34001
= 34002 193
add0 42
law 34004
refl 34000
law 34006
subst 34003 33999 42 34005 34007
addS 42 0
law 34009
subst 33982 34000 33997 34008 34010
refl 33979
law 34012
subst 33998 33979 33997 34011 34013
= 16660 193
spec 10019 1 10020
refl 33976
law 34017
subst 34015 25 42 34016 34018
subst 33978 33997 33979 34014 34019
subst 33978 33979 33975 33996 34020
subst 33977 33976 33975 34021 34018
+ 4706 5
= 34023 1
+ 51 135
= 34025 231
refl 31120
law 34027
subst 34026 25 42 34016 34028
= 33782 4908
spec 4765 17 4766
spec 34030 1 34031
subst 34024 31120 33975 34029 34032
= 16659 13
refl 169
law 34035
subst 34034 168 10012 10038 34036
subst 33974 31119 33975 34033 34037
subst 33974 33975 33976 34022 34038
subst 33971 25 5 33973 34039
mp 170 33970 34040
intro 34041
mp 33221 4695 34042
intro 34043
gen 34044
mp 107 4695 34045
intro 34046
dne 34047
intro 34048
gen 34049
gen 34050
mp 176 33969 34051
intro 34052
spec 130 1 4695
+ 113 5
= 34055 18
= 4927 113
= 4926 112
imp 34057 34058
= 26372 8
= 5968 5
imp 34060 34061
all 34062
spec 40 113 4695
spec 34063 17 34064
spec 34059 5 34065
+ 4926 17
= 34067 1
+ 1 33980
+ 133 5
= 1 34070
= 34070 1
+ 17 127
+ 34073 5
= 34074 1
+ 5 4957
spec 32 112 29005
+ 17 4926
= 34078 25
refl 28987
law 34080
subst 34079 113 4957 33606 34081
+ 34073 1
+ 17 128
= 34083 34084
spec 28699 112 28700
spec 34085 1 34086
subst 34075 28987 34076 34082 34087
subst 34075 34076 34069 34077 34088
= 34070 13
spec 4718 5 4719
refl 159
law 34092
subst 34090 135 33980 34091 34093
subst 34072 33991 34069 34089 34094
subst 34071 159 34069 34095 34093
+ 4957 5
+ 33529 17
= 34098 1
+ 1 135
+ 5 133
= 34101 8
refl 34100
law 34103
subst 34102 135 33980 34091 34104
+ 33529 1
= 34106 4911
spec 22 112 28740
spec 34107 5 34108
subst 34099 34100 34069 34105 34109
= 34067 42
refl 34055
law 34112
subst 34111 113 4957 33606 34113
subst 34068 34097 34069 34110 34114
subst 34068 34069 159 34096 34115
subst 34068 159 18 4695 34116
mp 34056 34066 34117
mp 114 34054 34118
intro 34119
mp 132 4695 34120
intro 34121
gen 34122
mp 162 4695 34123
intro 34124
dne 34125
intro 34126
gen 34127
gen 34128
gen 34129
mp 167 34053 34130
intro 34131
= 16882 146
imp 34133 89
all 34134
imp 34135 89
= 16894 16728
imp 34137 89
all 34138
imp 34139 89
+ 2464 10796
+ 16728 34141
= 34142 146
spec 34138 34141 4695
+ 16798 64
+ 16746 34145
= 34146 2401
= 1 9968
refl 547
law 34149
subst 34148 547 127 4695 34150
subst 23651 127 547 34151 23756
* 9968 5
+ 16798 34153
+ 16746 34154
* 9968 1
= 34155 34156
= 1 4926
refl 113
law 34159
subst 34158 113 17 4695 34160
subst 5386 17 113 34161 5388
= 34155 1
+ 2464 869
+ 11241 34164
+ 64 34165
* 547 113
* 9968 4926
= 1 34168
= 34168 1
+ 5 274
* 34171 4957
+ 17 584
* 34173 33529
= 34174 1
+ 64 2464
+ 11241 869
+ 34176 34177
+ 8445 16798
+ 2327 16989
+ 34179 34180
= 34181 1
+ 2464 34177
+ 64 34183
+ 16798 34180
+ 8445 34185
= 34186 22435
+ 16798 28671
+ 2327 16799
= 34188 34189
spec 31539 11241 31540
spec 34190 869 34191
refl 34184
law 34193
subst 34187 34183 34165 34192 34194
+ 34179 1
= 34196 33628
spec 23294 2464 23295
spec 34197 34177 34198
subst 34182 34184 34166 34195 34199
* 5 4957
* 274 4957
+ 34201 34202
* 17 33529
* 584 33529
+ 34204 34205
= 34206 1
+ 34176 34202
+ 34179 34205
= 34209 34196
= 34205 1
+ 11344 16728
+ 10876 16746
= 34213 1
+ 11241 16728
+ 2327 16746
= 34216 28671
refl 34215
law 34218
subst 34217 16728 869 22195 34219
+ 1 16746
= 34213 34221
refl 34212
law 34223
subst 34222 11344 11241 11348 34224
subst 34214 34215 34177 34220 34225
* 584 8
+ 10876 7106
= 34227 34228
spec 12779 1 12780
spec 34229 112 34230
subst 34211 34212 34177 34226 34231
refl 34208
law 34233
subst 34210 34202 34177 34232 34234
+ 1 34205
= 34206 34236
= 34204 1
+ 59 2464
+ 69 16798
= 34240 16800
refl 34239
law 34242
subst 34241 59 64 22445 34243
spec 72 112 22828
subst 34238 34239 34176 34244 34245
refl 34203
law 34247
subst 34237 34201 34176 34246 34248
subst 34207 34208 34178 34235 34249
* 34173 1
+ 70 7106
= 34251 34252
spec 22478 274 22479
spec 34253 4957 34254
subst 34175 34203 34178 34250 34255
subst 34175 34178 34166 34200 34256
* 34171 113
* 34173 4926
= 34259 34251
refl 34258
law 34261
subst 34260 113 4957 33606 34262
* 1 4926
= 34168 34264
spec 7454 5 7455
refl 34167
law 34267
subst 34265 547 34171 34266 34268
subst 34170 34258 34172 34263 34269
subst 34170 34172 34166 34257 34270
subst 34169 34167 34166 34271 34268
+ 11241 2464
+ 64 34273
+ 869 34274
+ 2327 16798
+ 8445 34276
+ 16989 34277
= 34278 1
+ 869 34273
+ 64 34280
+ 16989 34276
+ 8445 34282
= 34283 22435
= 34282 1
+ 869 2464
+ 11241 34286
+ 16989 16798
+ 2327 34288
= 34289 28671
+ 16989 1
+ 1 16989
= 34291 34292
spec 15 869 4695
spec 34293 2464 34294
refl 34287
law 34296
subst 34290 34286 34164 34295 34297
+ 16989 28671
+ 2327 34291
= 34299 34300
+ 12565 8
+ 12565 1
+ 5 34303
= 34302 34304
all 34305
spec 34 869 4695
spec 34306 11241 34307
spec 34301 2464 34308
subst 34285 34287 34165 34298 34309
refl 34281
law 34311
subst 34284 34280 34165 34310 34312
+ 16989 22435
+ 8445 34291
= 34314 34315
spec 34306 64 34307
spec 34316 34273 34317
subst 34279 34281 34166 34313 34318
* 547 1
+ 2464 34320
+ 869 34321
+ 16989 34154
= 34323 34291
= 34154 1
+ 64 11241
+ 2464 34326
+ 8445 2327
+ 16798 34328
= 34329 1
+ 2464 11241
+ 64 34331
+ 16798 2327
+ 8445 34333
= 34334 22435
spec 16801 11241 16802
refl 34332
law 34337
subst 34335 34331 34273 34336 34338
spec 33629 11241 33630
subst 34330 34332 34274 34339 34340
= 34154 16799
= 34153 1
* 34171 1
* 34173 5
= 34345 1
+ 59 11344
+ 69 10876
= 34348 1
+ 64 11344
+ 8445 10876
= 34351 22435
refl 34350
law 34353
subst 34352 11344 11241 11348 34354
= 34348 22842
refl 34347
law 34357
subst 34356 59 64 22445 34358
subst 34349 34350 34326 34355 34359
spec 34253 1 34254
subst 34346 34347 34326 34360 34361
= 34153 64
refl 34320
law 34364
subst 34363 547 34171 34266 34365
subst 34343 34344 34326 34362 34366
refl 34321
law 34368
subst 34342 34320 34326 34367 34369
subst 34325 34327 34274 34341 34370
refl 34322
law 34372
subst 34324 34321 34274 34371 34373
+ 1 34154
= 34155 34375
+ 16728 34321
refl 34377
law 34378
subst 34376 16728 869 22195 34379
subst 34163 34322 34275 34374 34380
subst 34163 34275 34166 34319 34381
subst 34163 34166 34167 34272 34382
subst 34157 113 17 34162 34383
subst 34147 547 127 34152 34384
mp 34143 34144 34385
intro 34386
mp 34140 4695 34387
intro 34388
gen 34389
mp 116 4695 34390
intro 34391
dne 34392
mp 34136 4695 34393
intro 34394
gen 34395
mp 131 4695 34396
intro 34397
dne 34398
intro 34399
intro 34400
gen 34401
gen 34402
gen 34403
gen 34404
mp 158 34132 34405
intro 34406
+ 1143 1
= 34408 133
imp 34409 89
all 34410
imp 34411 89
+ 5714 1
= 34413 1143
imp 34414 89
all 34415
imp 34416 89
+ 1143 8
= 34418 133
spec 34415 8 4695
+ 5714 18
= 34421 4957
+ 9968 1
= 34421 34423
= 34421 1
+ 112 274
+ 5 34426
+ 1 34427
+ 547 113
+ 9968 4926
= 1 34430
= 34430 1
+ 34171 4957
+ 34173 33529
= 34434 1
+ 1 34426
+ 5 34436
spec 32 34426 29005
+ 274 4957
+ 5 34439
+ 584 33529
+ 17 34441
= 34442 25
= 34441 1
+ 1 1143
+ 5 5714
= 34446 8
spec 7454 112 7455
refl 34445
law 34449
subst 34447 1143 34426 34448 34450
spec 20923 1 20924
spec 9491 112 34452
subst 34444 34445 34436 34451 34453
refl 34440
law 34455
subst 34443 34439 34436 34454 34456
+ 34173 1
+ 17 1214
= 34458 34459
spec 28699 274 28700
spec 34460 4957 34461
subst 34435 34440 34437 34457 34462
subst 34435 34437 34428 34438 34463
+ 34171 113
+ 34173 4926
= 34466 34458
refl 34465
law 34468
subst 34467 113 4957 33606 34469
+ 1 4926
= 34430 34471
refl 34429
law 34473
subst 34472 547 34171 34266 34474
subst 34432 34465 34433 34470 34475
subst 34432 34433 34428 34464 34476
subst 34431 34429 34428 34477 34474
+ 34426 13
+ 127 584
+ 34480 28749
= 34481 1
+ 1 34171
+ 112 34483
+ 5 34173
+ 127 34485
= 34486 1
+ 112 34171
+ 1 34488
+ 127 34173
+ 5 34490
= 34491 8
+ 127 25
= 34493 34084
spec 4730 5 4731
spec 34494 274 34495
refl 34489
law 34497
subst 34492 34488 34427 34496 34498
spec 4912 34171 29147
subst 34487 34489 34428 34499 34500
+ 274 13
+ 112 34502
+ 584 28749
+ 127 34504
= 34505 128
= 34504 1
+ 1 547
+ 5 9968
= 34509 8
refl 34508
law 34511
subst 34510 547 34171 34266 34512
spec 9491 5 34452
subst 34507 34508 34483 34513 34514
refl 34503
law 34516
subst 34506 34502 34483 34515 34517
+ 34480 1
+ 127 1214
= 34519 34520
+ 547 1
= 34522 4727
all 34523
spec 23 112 4695
spec 34524 274 34525
spec 34521 13 34526
subst 34482 34503 34484 34518 34527
subst 34482 34484 34428 34501 34528
+ 34426 8
+ 34480 18
= 34531 34519
refl 34530
law 34533
subst 34532 8 13 28947 34534
+ 1 18
= 34421 34536
refl 34418
law 34538
subst 34537 1143 34426 34448 34539
subst 34425 34530 34479 34535 34540
subst 34425 34479 34428 34529 34541
subst 34425 34428 34429 34478 34542
subst 34424 113 17 34162 34543
subst 34422 547 127 34152 34544
mp 34419 34420 34545
intro 34546
mp 34417 4695 34547
intro 34548
gen 34549
mp 116 4695 34550
intro 34551
dne 34552
mp 34412 4695 34553
intro 34554
gen 34555
mp 131 4695 34556
intro 34557
dne 34558
intro 34559
intro 34560
gen 34561
gen 34562
gen 34563
gen 34564
mp 145 34407 34565
intro 34566
= 4910 17
spec 2908 8 4695
+ 274 18
= 34570 1
= 34570 13
= 1 5968
subst 34573 4926 112 4695 26491
subst 10455 112 4926 34574 10722
+ 1 33529
+ 5968 5
= 1 34577
= 34577 1
+ 26659 5
= 34580 1
+ 5 4717
spec 32 127 29005
+ 17 547
= 34584 25
spec 5431 1 5432
refl 4911
law 34587
subst 34585 128 4717 34586 34588
+ 26659 1
+ 17 2248
= 34590 34591
spec 28699 127 28700
spec 34592 1 34593
subst 34581 4911 34582 34589 34594
subst 34581 34582 34576 34583 34595
= 34577 13
spec 5431 5 5432
refl 4927
law 34599
subst 34597 4926 33529 34598 34600
subst 34579 34106 34576 34596 34601
subst 34578 4927 34576 34602 34600
+ 127 13
+ 274 28749
= 34605 1
+ 5 5968
= 34607 8
refl 34471
law 34609
subst 34608 4926 33529 34598 34610
spec 9492 1 9493
spec 4729 5 34612
subst 34606 34471 34576 34611 34613
= 34570 2248
refl 4910
law 34616
subst 34615 8 13 28947 34617
subst 34571 34604 34576 34614 34618
subst 34571 34576 4927 34603 34619
subst 34572 4926 112 34575 34620
subst 34571 113 17 34162 34621
mp 34568 34569 34622
intro 34623
mp 2910 4695 34624
intro 34625
gen 34626
mp 116 4695 34627
intro 34628
dne 34629
mp 14924 4695 34630
intro 34631
gen 34632
mp 116 4695 34633
intro 34634
dne 34635
intro 34636
intro 34637
gen 34638
gen 34639
gen 34640
mp 126 34567 34641
intro 34642
spec 106 0 4695
= 10024 1
subst 34645 5 1 4695 20048
mp 24657 34644 34646
intro 34647
intro 34648
gen 34649
gen 34650
mp 111 34643 34651
intro 34652
= 4809 193
spec 100 51 4695
= 1 6
subst 34656 193 231 8490 33904
subst 8473 231 193 34657 8464
mp 34654 34655 34658
intro 34659
gen 34660
mp 103 34653 34661
intro 34662
spec 95 1 4695
spec 3 1 4695
mp 3 34664 34665
intro 34666
gen 34667
mp 98 34663 34668
intro 34669
= 8474 1
spec 90 0 4695
mp 34671 34672 8480
intro 34673
gen 34674
mp 93 34670 34675
intro 34676
* 69 193
* 17 221
= 34678 34679
imp 84 34680
all 34681
* 5 10065
= 1110 34683
ind 84
* 69 0
= 34686 1
* 5 0
* 17 0
= 34689 70
= 1 34688
refl 10065
law 34692
subst 34691 10065 0 10067 34693
refl 34688
law 34695
subst 34690 0 10065 34694 34696
= 1 34689
mul0 5
law 34699
subst 34698 34688 0 34700 34696
subst 5350 34688 34683 34697 34701
mul0 59
law 34703
subst 34687 0 34683 34702 34704
mp 34684 34685 34705
* 421 6
= 34707 1
+ 82 69
* 421 5
+ 34710 421
= 34711 1
+ 83 69
+ 31750 421
= 34714 1
+ 59 5
* 17 34716
+ 69 17
* 112 34718
= 34719 328
= 1 33504
mulS 5 1
law 34722
refl 221
law 34724
subst 34721 221 34716 34723 34725
refl 34717
law 34727
subst 34720 34716 221 34726 34728
= 1 34719
+ 69 1
* 112 34731
+ 31750 328
= 34732 34733
spec 10799 59 10800
spec 34734 5 34735
subst 34730 34717 34713 34736 34728
subst 34715 34717 34679 34729 34737
= 34711 30922
refl 34709
law 34740
subst 34739 82 83 4695 34741
subst 34712 34713 34679 34738 34742
mulS 69 1
law 34744
subst 34708 34709 34679 34743 34745
intro 34746
gen 34747
mp 34682 34706 34748
gen 34749
gen 34750
mp 87 34677 34751
intro 34752
* 2157 5
= 34754 1
* 1 18
* 5 2157
= 34757 1
+ 8423 64
+ 2464 8445
= 34760 1
+ 70 64
+ 148 8445
+ 148 1
= 34763 34764
spec 66 1 4695
spec 65 5 34766
refl 34762
law 34768
subst 34765 64 59 34767 34769
= 34760 8447
spec 65 17 34766
refl 34759
law 34773
subst 34771 8423 70 34772 34774
subst 34761 34762 77 34770 34775
* 5 113
+ 2464 59
= 34777 34778
spec 73 17 11256
spec 34779 5 34780
subst 34758 34759 77 34776 34781
* 1 2157
= 3576 34783
spec 66 18 4695
spec 34784 1 34785
subst 34755 34756 77 34782 34786
gen 34787
gen 34788
gen 34789
mp 81 34753 34790
intro 34791
* 17 33707
+ 69 220
= 34793 34794
imp 72 34795
all 34796
* 5 8474
+ 59 34688
= 34798 34799
ind 72
* 17 8476
= 34802 1
= 69 1
+ 59 0
+ 69 0
= 34806 34731
refl 34805
law 34808
subst 34807 0 34688 34701 34809
= 1 34806
add0 59
law 34812
subst 34811 34805 59 34813 34809
subst 34804 34805 34799 34810 34814
= 34802 70
refl 34798
law 34817
subst 34816 8474 1 8480 34818
subst 34803 59 34799 34815 34819
mp 34800 34801 34820
* 112 33722
= 34822 1
* 17 9
* 112 33720
= 34825 1
+ 68 17
* 112 18
+ 34828 112
= 34829 1
+ 71 17
+ 421 148
+ 34832 112
= 34833 1
+ 70 17
+ 69 34835
+ 148 112
+ 421 34837
+ 421 1
= 34838 34839
mulS 17 1
law 34841
subst 33424 220 34835 34842 33426
refl 34836
law 34844
subst 34840 34835 220 34843 34845
+ 34832 1
+ 421 34764
= 34847 34848
+ 15529 5
+ 34850 1
+ 15529 8
= 34851 34852
all 34853
spec 23 69 4695
spec 34854 70 34855
spec 34849 17 34856
subst 34834 34836 34794 34846 34857
= 34829 4957
refl 34827
law 34860
subst 34859 68 71 4695 34861
subst 34830 34831 34794 34858 34862
mulS 17 8
law 34864
subst 34826 34827 34794 34863 34865
= 34822 328
refl 34793
law 34868
subst 34867 33707 9 33725 34869
subst 34823 34824 34794 34866 34870
intro 34871
gen 34872
mp 34797 34821 34873
gen 34874
gen 34875
mp 75 34792 34876
intro 34877
= 221 8491
imp 65 34879
all 34880
= 10065 48
ind 65
= 34688 1
* 0 5
= 1 34885
refl 48
law 34887
subst 34886 48 0 9600 34888
subst 34884 0 48 34889 10067
mp 34882 34883 34890
= 33504 1
= 34718 1
= 1 8431
spec 62 1 4695
spec 61 5 34895
subst 34894 8491 8433 34896 8493
= 34718 42
refl 34716
law 34899
subst 34898 59 64 4695 34900
subst 34893 8433 8491 34897 34901
subst 34892 34716 8491 34902 34723
intro 34903
gen 34904
mp 34881 34891 34905
gen 34906
mp 67 34878 34907
intro 34908
* 6 193
+ 221 193
= 34910 34911
imp 61 34912
all 34913
+ 10065 0
= 32720 34915
ind 61
= 32724 1
+ 34688 0
= 1 34919
add0 10065
law 34921
refl 34915
law 34923
subst 34920 34915 10065 34922 34924
subst 5350 10065 34915 34925 34694
subst 34918 0 34915 34926 32728
mp 34916 34917 34927
* 168 6
= 34929 1
+ 909 168
= 34931 1
+ 60 6
+ 69 5
+ 34934 168
= 34935 1
+ 60 5
s 34937
+ 34934 17
s 34939
= 34940 1
+ 34716 1
s 34942
+ 34718 5
s 34944
= 34945 1
+ 34716 193
+ 34718 6
= 34948 33928
refl 34947
law 34950
subst 34949 34716 221 34726 34951
= 1 34948
addS 34716 1
law 34954
subst 34953 34947 34943 34955 34951
subst 34946 34947 34911 34952 34956
= 34940 193
+ 34934 1
+ 34731 5
= 34959 34960
+ 517 1
+ 34839 5
= 34962 34963
all 34964
spec 29 59 4695
spec 34965 1 34966
spec 34961 5 34967
refl 34938
law 34969
subst 34958 34937 34942 34968 34970
subst 34941 34943 34911 34957 34971
addS 60 5
law 34973
subst 34936 34938 34911 34972 34974
= 34931 33932
subst 34976 58 60 4695 32841
subst 34932 34933 34911 34975 34977
mulS 6 1
law 34979
subst 34930 32839 34911 34978 34980
intro 34981
gen 34982
mp 34914 34928 34983
gen 34984
mp 63 34909 34985
intro 34986
* 51 193
= 34988 193
imp 56 34989
all 34990
* 51 0
= 34992 0
ind 56
mul0 51
law 34995
mp 34993 34994 34996
* 51 6
= 34998 1
+ 55 51
+ 240 51
= 35001 1
+ 55 0
s 35003
+ 240 0
s 35005
= 35006 1
s 55
= 241 193
refl 35008
law 35010
subst 35009 55 1 4695 35011
= 35006 193
add0 55
law 35014
refl 35004
law 35016
subst 35013 35003 55 35015 35017
subst 35007 35008 193 35012 35018
addS 55 0
law 35020
subst 35002 35004 193 35019 35021
mulS 51 1
law 35023
subst 34999 35000 193 35022 35024
intro 35025
gen 35026
mp 34991 34997 35027
mp 57 34987 35028
intro 35029
= 10811 1
+ 10065 1
+ 34688 5
= 35033 1
= 35033 13
refl 35032
law 35036
subst 35035 10065 0 10067 35037
subst 35034 2 1 34665 35038
mulS 1 0
law 35040
subst 35031 35032 1 35039 35041
gen 35042
mp 54 35030 35043
intro 35044
* 0 193
= 35046 0
imp 49 35047
all 35048
* 0 0
= 35050 0
ind 49
mul0 0
law 35053
mp 35051 35052 35054
* 0 6
= 35056 1
+ 48 0
+ 34885 0
= 35059 1
add0 48
law 35061
subst 35060 48 0 4695 35062
mulS 0 1
law 35064
subst 35057 35058 0 35063 35065
intro 35066
gen 35067
mp 35049 35055 35068
mp 50 35045 35069
intro 35070
= 113 25
imp 35072 6070
= 128 8
imp 35074 33437
all 35075
spec 40 17 4695
spec 35076 5 35077
spec 35073 1 35078
= 33980 1
spec 14 5 8463
subst 35080 13 8 35081 4695
subst 10281 42 8 35082 34016
mp 36 35079 35083
intro 35084
gen 35085
gen 35086
gen 35087
mp 47 35071 35088
intro 35089
+ 17 193
= 35091 33707
imp 35092 37
imp 38 35093
all 35094
= 8476 8474
imp 35096 104
ind 38
subst 34645 8474 1 8480 4695
subst 8211 8476 1 35099 33944
intro 35100
mp 35097 35098 35101
= 33976 9
inj 25 8
law 35104
+ 112 6
= 35106 1
subst 35107 33707 9 33725 4695
= 1 35106
addS 17 1
law 35110
refl 35091
law 35112
subst 35109 35091 33976 35111 35113
subst 33978 35091 9 35108 35114
mp 35103 35105 35115
mp 36 4695 35116
intro 35117
intro 35118
gen 35119
mp 35095 35102 35120
gen 35121
gen 35122
mp 41 35090 35123
intro 35124
+ 112 18
= 35126 1
+ 2157 5
= 35128 1
+ 28749 1
+ 4890 1
= 35131 29396
spec 28699 17 28700
spec 35132 1 35133
= 35128 13
spec 10019 5 10020
refl 19
law 35137
subst 35135 18 28749 35136 35138
subst 35129 35130 31 35134 35139
= 1 35128
= 18094 29395
spec 4929 5 4930
spec 35142 1 35143
subst 35141 19 20 35144 35138
subst 35127 19 31 35140 35145
gen 35146
gen 35147
gen 35148
mp 35 35125 35149
intro 35150
+ 17 13
+ 135 17
= 1 35153
spec 4929 1 4930
spec 28698 5 35155
refl 26
law 35157
subst 35154 26 35152 35156 35158
= 35126 113
refl 20
law 35161
subst 35160 8 13 28947 35162
subst 35127 35152 26 35159 35163
subst 35129 20 26 35164 35144
gen 35165
gen 35166
gen 35167
mp 30 35151 35168
intro 35169
+ 18 193
+ 17 33707
= 35171 35172
imp 21 35173
all 35174
+ 8 0
+ 5 8474
= 35176 35177
ind 21
+ 18 0
= 35180 1
= 1 8476
refl 8474
law 35183
subst 35182 8474 1 8480 35184
subst 16049 1 8474 35185 19718
add0 8
law 35187
subst 35181 8 35177 35186 35188
mp 35178 35179 35189
+ 2157 6
= 35191 1
s 19
s 35128
= 35194 1
s 20
s 35126
= 35197 1
+ 17 9
+ 112 33720
= 35200 113
refl 35199
law 35202
subst 35201 9 33707 33728 35203
= 1 35200
addS 17 8
law 35206
subst 35205 35199 35196 35207 35203
subst 35198 35199 35172 35204 35208
= 35194 193
refl 35193
law 35211
subst 35210 19 20 4695 35212
subst 35195 35196 35172 35209 35213
addS 18 1
law 35215
subst 35192 35193 35172 35214 35216
intro 35217
gen 35218
mp 35175 35190 35219
gen 35220
gen 35221
mp 24 35170 35222
intro 35223
= 33707 31103
imp 14 35225
all 35226
= 8474 2
ind 14
= 1 24259
refl 2
law 35231
subst 35230 2 1 34665 35232
subst 24657 1 2 35233 8480
mp 35228 35229 35234
s 13
= 1 31106
spec 11 1 4695
spec 10 5 35238
subst 35237 31103 35236 35239 31151
= 33720 193
refl 9
law 35242
subst 35241 8 13 4695 35243
subst 33721 35236 31103 35240 35244
subst 33940 9 31103 35245 33725
intro 35246
gen 35247
mp 35227 35235 35248
gen 35249
mp 16 35224 35250
intro 35251
+ 6 193
s 33707
= 35253 35254
imp 10 35255
all 35256
+ 193 0
= 35258 8475
ind 10
+ 6 0
= 35261 1
subst 33882 1 8474 35185 33904
add0 193
law 35264
subst 35262 193 8475 35263 35265
mp 35259 35260 35266
+ 168 6
= 35268 1
s 7
s 31109
= 35271 1
s 9
s 33720
= 35274 193
refl 35273
law 35276
subst 35275 9 33707 33728 35277
= 35271 193
refl 35270
law 35280
subst 35279 7 9 4695 35281
subst 35272 35273 35254 35278 35282
addS 6 1
law 35284
subst 35269 35270 35254 35283 35285
intro 35286
gen 35287
mp 35257 35267 35288
gen 35289
mp 12 35252 35290
intro 35291
+ 0 193
= 35293 193
imp 3 35294
all 35295
+ 0 0
= 35297 0
ind 3
mp 35298 35299 19774
+ 0 6
= 35301 1
s 2
s 24259
= 35304 193
refl 35303
law 35306
subst 35305 2 1 4695 35307
addS 0 1
law 35309
subst 35302 35303 193 35308 35310
intro 35311
gen 35312
mp 35296 35300 35313
mp 4 35292 35314"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 11
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 3
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 4
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 6
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 1
theorem result17 : part17.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part17.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 11 result12
    (link Peanis.Theory.pa target part12.rest 3 result13
    (link Peanis.Theory.pa target part13.rest 1 result14
    (link Peanis.Theory.pa target part14.rest 4 result15
    (link Peanis.Theory.pa target part15.rest 6 result16
    (link Peanis.Theory.pa target part16.rest 1 result17 bodyOk))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((n1 + (Nat.succ (Nat.succ 0))) + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((n1 + (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 + (Nat.succ 0)) + n2) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (n1 + (Nat.succ 0))) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (n1 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (n1 + (Nat.succ (Nat.succ 0)))) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n1 + (Nat.succ (Nat.succ 0)))) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (n1 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ (n1 + (Nat.succ (Nat.succ 0)))) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (n1 + (Nat.succ (Nat.succ 0)))) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ n0) + n7) = (n1 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, ((((n1 + (Nat.succ (Nat.succ 0))) + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, ((((((n1 + (Nat.succ (Nat.succ 0))) + n7) = n0) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (n1 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ (n1 + (Nat.succ (Nat.succ 0)))) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (n1 + (Nat.succ (Nat.succ 0)))) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n4 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((n1 + (Nat.succ (Nat.succ 0))) + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((n1 + (Nat.succ 0)) + n5) = n0)) → (((n1 + (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (n1 + (Nat.succ 0)))) → (n2 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (n1 + (Nat.succ (Nat.succ 0))))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (n1 + (Nat.succ (Nat.succ 0)))) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n1 + (Nat.succ (Nat.succ 0)))) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (n1 + (Nat.succ (Nat.succ 0))))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ (n1 + (Nat.succ (Nat.succ 0)))) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (n1 + (Nat.succ (Nat.succ 0)))) * n8))) + n5)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ n0) + n7) = (n1 + (Nat.succ (Nat.succ 0))))) → (n6 = 0)) ∧ ((∃ n7 : Nat, (((n1 + (Nat.succ (Nat.succ 0))) + n7) = n0)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, ((((n1 + (Nat.succ (Nat.succ 0))) + n7) = n0) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (n1 + (Nat.succ (Nat.succ 0))))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ (n1 + (Nat.succ (Nat.succ 0)))) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (n1 + (Nat.succ (Nat.succ 0)))) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) ∧ (n4 = (n5 * n6)))))) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n4))))))))))) :=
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
