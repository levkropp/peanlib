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
v n3
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n4
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
s 11
+ 27 3
= 28 5
imp 29 7
all 30
imp 31 7
v n2
+ 33 3
= 34 11
imp 35 7
all 36
imp 37 7
s 33
+ 39 3
= 40 5
imp 41 7
all 42
imp 43 7
= 3 0
imp 44 45
+ 5 3
= 47 33
imp 48 7
all 49
imp 50 7
v n6
+ 52 5
v n5
= 53 54
* 1 11
s 56
= 4 57
imp 58 7
all 59
imp 60 7
* 3 57
+ 62 1
= 33 63
imp 64 7
all 65
imp 66 7
imp 67 7
imp 61 68
imp 69 7
v n10
= 40 71
imp 72 7
all 73
imp 74 7
* 39 5
s 76
= 28 77
imp 78 7
all 79
imp 80 7
* 3 77
+ 82 11
= 13 83
imp 84 7
all 85
imp 86 7
imp 87 7
imp 81 88
imp 89 7
* 39 11
s 91
+ 92 3
s 39
* 94 5
s 95
= 93 96
imp 97 7
all 98
imp 99 7
* 3 96
+ 101 91
= 13 102
imp 103 7
all 104
imp 105 7
imp 106 7
imp 100 107
imp 108 7
imp 90 109
imp 75 110
all 111
all 112
s 54
+ 114 3
v n8
s 116
* 117 11
s 118
= 115 119
imp 120 7
all 121
imp 122 7
* 3 119
+ 124 54
= 33 125
imp 126 7
all 127
imp 128 7
imp 129 7
imp 123 130
imp 131 7
imp 132 7
imp 113 133
imp 134 7
imp 135 7
imp 70 136
imp 137 7
imp 138 7
all 139
imp 140 7
imp 141 7
all 142
imp 143 7
v n11
= 40 145
imp 146 7
all 147
imp 148 7
imp 149 110
all 150
all 151
s 13
+ 153 3
v n9
s 155
* 156 11
s 157
= 154 158
imp 159 7
all 160
imp 161 7
* 3 158
+ 163 13
= 33 164
imp 165 7
all 166
imp 167 7
imp 168 7
imp 162 169
imp 170 7
imp 171 7
imp 152 172
imp 173 7
imp 174 7
imp 70 175
imp 176 7
imp 177 7
all 178
imp 179 7
imp 180 7
all 181
imp 182 7
= 40 116
imp 184 7
all 185
imp 186 7
imp 187 110
all 188
all 189
s 5
+ 191 3
s 52
* 193 11
s 194
= 192 195
imp 196 7
all 197
imp 198 7
* 3 195
+ 200 5
= 33 201
imp 202 7
all 203
imp 204 7
imp 205 7
imp 199 206
imp 207 7
imp 208 7
imp 190 209
imp 210 7
imp 211 7
imp 70 212
imp 213 7
imp 214 7
all 215
imp 216 7
imp 217 7
all 218
imp 219 7
* 12 13
= 221 33
imp 222 7
imp 220 223
imp 224 7
imp 225 7
imp 183 226
imp 227 7
imp 228 7
imp 144 229
imp 230 7
imp 231 7
imp 55 232
imp 233 7
imp 234 7
all 235
imp 236 7
imp 237 7
all 238
imp 239 7
imp 240 7
all 241
imp 242 7
imp 243 7
all 244
imp 245 7
imp 51 246
imp 247 7
imp 46 248
imp 249 7
= 12 54
imp 251 7
all 252
imp 253 7
= 12 33
imp 255 7
all 256
imp 257 7
imp 258 18
imp 254 259
all 260
imp 250 261
all 262
imp 38 263
imp 32 264
imp 26 265
all 266
all 267
all 268"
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
= 25 127
imp 246 89
all 247
imp 248 89
imp 249 216
imp 132 206
imp 251 89
imp 250 252
imp 253 89
imp 254 89
all 255
imp 256 89
all 257
all 258
s 51
+ 260 1
* 51 5
s 262
= 261 263
imp 264 89
all 265
imp 266 89
* 1 263
+ 268 51
= 17 269
imp 270 89
all 271
imp 272 89
imp 273 89
imp 267 274
imp 275 89
= 184 0
imp 277 89
all 278
imp 279 89
* 183 127
s 281
= 7 282
imp 283 89
all 284
imp 285 89
* 1 282
+ 287 5
= 142 288
imp 289 89
all 290
imp 291 89
imp 292 89
imp 286 293
imp 294 89
* 183 5
s 296
+ 297 1
s 183
* 299 127
s 300
= 298 301
imp 302 89
all 303
imp 304 89
* 1 301
+ 306 296
= 142 307
imp 308 89
all 309
imp 310 89
imp 311 89
imp 305 312
imp 313 89
imp 295 314
imp 280 315
all 316
all 317
imp 276 89
imp 318 319
imp 320 89
imp 321 89
imp 276 322
imp 323 89
imp 324 89
all 325
imp 326 89
imp 327 89
all 328
imp 329 89
+ 51 1
= 331 6
imp 332 89
all 333
imp 334 89
all 335
= 331 17
imp 337 89
all 338
imp 339 89
= 331 5
imp 341 89
all 342
imp 343 89
= 331 69
imp 345 89
all 346
imp 347 89
imp 344 348
imp 340 349
all 350
all 351
* 127 1
= 353 17
imp 354 89
all 355
imp 356 89
= 353 69
imp 358 89
all 359
imp 360 89
imp 357 361
all 362
all 363
all 364
imp 188 123
all 366
all 367
= 25 69
imp 369 89
all 370
imp 371 89
imp 344 372
all 373
all 374
= 8 127
imp 376 89
all 377
imp 378 89
= 59 17
imp 380 89
all 381
imp 382 89
imp 379 383
imp 344 384
all 385
imp 136 89
imp 386 387
imp 388 89
imp 389 89
imp 344 390
imp 391 89
imp 392 89
all 393
imp 394 89
all 395
all 396
s 127
= 7 398
imp 399 89
all 400
imp 401 89
* 398 1
+ 403 5
= 404 17
imp 405 89
all 406
imp 407 89
imp 408 89
imp 402 409
imp 410 89
imp 411 89
all 412
imp 413 89
all 414
all 415
* 282 1
+ 417 5
= 418 142
imp 419 89
all 420
imp 421 89
imp 422 89
imp 286 423
imp 424 89
imp 425 295
all 426
all 427
all 428
all 429
imp 295 89
all 431
imp 432 89
all 433
all 434
all 435
imp 344 212
all 437
* 5 5
* 5 439
s 440
= 58 441
imp 442 89
all 443
imp 444 89
imp 344 445
all 446
* 127 17
* 448 59
* 163 70
= 449 450
all 451
all 452
all 453
all 454
= 331 142
imp 456 89
all 457
imp 458 89
= 8 142
imp 460 89
all 461
imp 462 89
v n5
= 59 464
imp 465 89
all 466
imp 467 89
imp 463 468
imp 344 469
all 470
= 7 17
imp 472 89
all 473
imp 474 89
* 183 464
s 476
* 477 5
* 398 464
s 479
* 480 1
s 481
= 478 482
imp 483 89
all 484
imp 485 89
imp 486 89
all 487
imp 488 89
imp 475 489
imp 249 490
imp 471 491
imp 459 492
all 493
all 494
all 495
all 496
s 70
* 5 498
+ 499 1
* 17 500
s 501
s 69
* 503 498
= 502 504
all 505
all 506
all 507
= 59 127
imp 509 89
all 510
imp 511 89
imp 219 512
imp 344 513
all 514
= 7 127
imp 516 89
all 517
imp 518 89
* 6 142
s 520
* 521 1
* 398 142
s 523
* 524 17
s 525
= 522 526
imp 527 89
all 528
imp 529 89
imp 519 530
all 531
imp 532 89
all 533
imp 534 89
imp 515 535
imp 340 536
all 537
all 538
s 403
+ 448 5
* 540 541
+ 17 542
* 1 541
+ 544 17
* 545 398
+ 546 5
= 543 547
all 548
all 549
all 550
all 551
= 184 524
imp 553 89
all 554
imp 555 89
* 1 524
+ 557 17
= 464 558
imp 559 89
all 560
imp 561 89
imp 562 89
imp 556 563
imp 564 89
* 524 1
= 566 5
imp 567 89
all 568
imp 569 89
+ 464 5
= 571 558
imp 572 89
all 573
imp 574 89
imp 575 89
imp 556 576
imp 577 89
imp 570 578
imp 565 579
all 580
all 581
all 582
all 583
all 584
= 331 127
imp 586 89
all 587
imp 588 89
= 59 142
imp 590 89
all 591
imp 592 89
imp 379 593
imp 344 594
all 595
= 5 558
imp 597 89
all 598
imp 599 89
imp 600 89
imp 556 601
imp 602 89
= 184 464
imp 604 89
all 605
imp 606 89
v n6
* 183 608
s 609
= 7 610
imp 611 89
all 612
imp 613 89
v n7
* 1 610
+ 616 5
= 615 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 614 622
imp 623 89
= 127 617
imp 625 89
all 626
imp 627 89
imp 628 89
imp 614 629
imp 630 89
imp 624 631
imp 607 632
all 633
all 634
imp 635 89
imp 603 636
imp 637 89
imp 638 89
all 639
imp 640 89
imp 379 641
imp 596 642
imp 589 643
all 644
all 645
all 646
all 647
imp 295 463
all 649
all 650
all 651
all 652
imp 215 475
all 654
all 655
s 142
+ 657 1
s 464
= 658 659
imp 660 89
all 661
imp 662 89
* 657 5
+ 664 127
= 665 464
* 657 1
+ 667 17
= 668 464
imp 669 219
imp 666 670
imp 663 671
all 672
all 673
all 674
all 675
all 676
all 677
= 184 398
imp 679 89
all 680
imp 681 89
+ 403 17
= 683 142
imp 684 89
all 685
imp 686 89
imp 687 89
imp 682 688
imp 689 89
= 404 142
imp 691 89
all 692
imp 693 89
imp 694 89
imp 402 695
imp 696 89
imp 697 119
imp 690 698
all 699
all 700
all 701
all 702
imp 295 425
all 704
all 705
all 706
all 707
= 7 524
imp 709 89
all 710
imp 711 89
+ 557 5
= 464 713
imp 714 89
all 715
imp 716 89
imp 717 89
imp 712 718
imp 719 89
imp 720 119
imp 565 721
all 722
all 723
all 724
all 725
all 726
= 143 5
imp 728 89
all 729
imp 730 89
* 183 142
s 732
= 7 733
imp 734 89
all 735
imp 736 89
* 1 733
+ 738 5
= 127 739
imp 740 89
all 741
imp 742 89
imp 743 89
imp 737 744
imp 745 89
imp 624 746
imp 607 747
all 748
all 749
imp 750 89
all 751
imp 752 89
imp 731 753
imp 386 754
imp 344 755
all 756
all 757
all 758
all 759
+ 398 1
s 664
= 761 762
imp 763 89
all 764
imp 765 89
* 1 762
+ 767 127
= 17 768
imp 769 89
all 770
imp 771 89
imp 772 89
imp 766 773
imp 774 89
= 184 608
imp 776 89
all 777
imp 778 89
* 183 615
s 780
= 7 781
imp 782 89
all 783
imp 784 89
v n8
* 1 781
+ 787 5
= 786 788
imp 789 89
all 790
imp 791 89
imp 792 89
imp 785 793
imp 794 89
imp 795 295
imp 779 796
all 797
all 798
imp 799 89
imp 775 800
imp 801 89
imp 802 89
all 803
imp 804 89
imp 805 89
all 806
imp 807 89
all 808
all 809
all 810
all 811
* 183 786
s 813
= 7 814
imp 815 89
all 816
imp 817 89
v n9
* 1 814
+ 820 5
= 819 821
imp 822 89
all 823
imp 824 89
imp 825 89
imp 818 826
imp 827 89
imp 828 624
imp 607 829
all 830
all 831
= 184 127
imp 833 89
all 834
imp 835 89
= 464 739
imp 837 89
all 838
imp 839 89
imp 840 89
imp 737 841
imp 842 89
imp 843 624
imp 836 844
imp 832 845
all 846
all 847
all 848
all 849
all 850
all 851
all 852
imp 779 315
all 854
all 855
imp 775 89
imp 856 857
imp 858 89
imp 859 89
imp 276 860
imp 861 89
imp 862 89
all 863
imp 864 89
imp 865 89
all 866
imp 867 89
s 608
= 184 869
imp 870 89
all 871
imp 872 89
imp 873 315
all 874
all 875
* 657 127
s 877
+ 878 1
s 657
* 880 5
s 881
= 879 882
imp 883 89
all 884
imp 885 89
* 1 882
+ 887 877
= 17 888
imp 889 89
all 890
imp 891 89
imp 892 89
imp 886 893
imp 894 89
imp 895 89
imp 876 896
imp 897 89
imp 898 89
imp 276 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 904 89
all 905
imp 906 89
imp 868 907
all 908
all 909
imp 868 89
all 911
imp 912 89
all 913
= 70 5
imp 915 89
all 916
imp 917 89
imp 207 123
imp 918 919
all 920
all 921
= 48 5
imp 923 89
all 924
imp 925 89
imp 926 206
all 927
imp 383 119
imp 918 929
all 930
all 931
= 59 51
imp 933 89
all 934
imp 935 89
= 1 51
imp 936 937
all 938
= 261 5
imp 940 89
all 941
imp 942 89
imp 937 89
= 1 5
imp 944 945
imp 383 946
all 947
imp 948 89
imp 943 949
imp 950 89
imp 936 89
imp 951 952
all 953
= 761 263
imp 955 89
all 956
imp 957 89
+ 268 127
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 958 964
imp 965 89
imp 966 89
imp 318 967
imp 968 89
imp 969 89
imp 276 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
imp 978 937
all 979
= 761 882
imp 981 89
all 982
imp 983 89
+ 887 127
= 17 985
imp 986 89
all 987
imp 988 89
imp 989 89
imp 984 990
imp 991 89
imp 992 89
imp 876 993
imp 994 89
imp 995 89
imp 276 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 1001 89
all 1002
imp 1003 89
= 184 615
imp 1005 89
all 1006
imp 1007 89
imp 1008 315
all 1009
all 1010
* 659 5
s 1012
= 761 1013
imp 1014 89
all 1015
imp 1016 89
* 1 1013
+ 1018 127
= 17 1019
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
imp 1017 1024
imp 1025 89
imp 1026 89
imp 1011 1027
imp 1028 89
imp 1029 89
imp 276 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
* 183 1
= 5 1039
imp 1040 89
imp 1038 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 1004 1046
all 1047
all 1048
imp 231 89
all 1050
imp 1051 89
imp 1052 206
all 1053
imp 383 383
imp 102 1055
all 1056
imp 1057 89
imp 92 1058
imp 1059 89
imp 1060 89
imp 102 1061
imp 1062 89
all 1063
+ 69 1
= 1065 127
imp 1066 89
imp 519 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 344 1075
all 1076
all 1077
= 17 0
= 1 127
imp 1079 1080
+ 353 5
= 1082 142
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
imp 519 1087
imp 1088 89
imp 589 1089
imp 1090 89
imp 1081 1091
imp 1092 89
imp 1069 1093
all 1094
all 1095
all 1096
all 1097
= 5 0
= 1 17
imp 1099 1100
+ 70 5
= 1102 127
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 475 1107
imp 1108 89
imp 340 1109
imp 1110 89
imp 1101 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
all 1116
all 1117
imp 512 383
imp 593 1119
all 1120
imp 1121 89
imp 383 1122
imp 1123 89
imp 1124 89
imp 512 1125
imp 1126 89
imp 593 383
imp 512 1128
all 1129
imp 1130 89
imp 512 1131
imp 1132 89
imp 1133 89
imp 383 1134
imp 1135 89
imp 1127 1136
all 1137
all 1138
all 1139
= 353 18
imp 1141 89
all 1142
imp 1143 89
= 353 5
imp 1145 89
all 1146
imp 1147 89
imp 1144 1148
imp 357 1149
all 1150
all 1151
all 1152
imp 1144 357
imp 1148 1154
all 1155
all 1156
all 1157
+ 17 163
+ 0 353
= 1159 1160
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 1167 918
all 1168
all 1169
* 464 5
+ 142 1171
* 464 1
+ 127 1173
= 1172 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
+ 127 1171
+ 17 1173
= 1182 1183
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
= 1172 1183
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1190 1197
imp 1181 1198
all 1199
all 1200
all 1201
all 1202
* 142 5
+ 127 1204
* 142 1
+ 17 1206
= 1205 1207
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
+ 17 1204
+ 127 1206
= 1215 1216
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1214 1223
all 1224
all 1225
all 1226
= 1206 127
imp 1228 89
all 1229
imp 1230 89
imp 1214 1190
imp 1231 1232
all 1233
all 1234
all 1235
all 1236
imp 918 1167
all 1238
all 1239
imp 468 383
imp 593 1241
all 1242
imp 1243 89
imp 593 1244
imp 1245 89
imp 1246 89
imp 512 1247
imp 1248 89
imp 512 1241
all 1250
imp 1251 89
imp 593 1252
imp 1253 89
imp 1254 89
imp 383 1255
imp 1256 89
imp 1249 1257
imp 1181 1258
all 1259
all 1260
all 1261
all 1262
imp 1079 1099
= 7 142
imp 1265 89
all 1266
imp 1267 89
+ 448 1
= 1269 142
imp 1270 89
imp 1268 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 589 1276
imp 1277 89
imp 1264 1278
imp 1279 89
imp 1069 1280
all 1281
all 1282
all 1283
all 1284
imp 1099 206
imp 340 1072
imp 1287 89
imp 1286 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
all 1293
all 1294
= 761 464
imp 1296 89
all 1297
imp 1298 89
* 142 127
+ 1300 17
= 1301 464
imp 1302 89
imp 1299 1303
imp 1304 89
= 7 464
imp 1306 89
all 1307
imp 1308 89
+ 1204 1
= 1310 464
imp 1311 89
imp 1309 1312
imp 1313 89
= 127 5
= 17 1
imp 1316 89
imp 1315 1317
imp 1318 89
imp 1314 1319
imp 1305 1320
all 1321
all 1322
all 1323
all 1324
all 1325
all 1326
imp 1093 1069
imp 1280 1328
imp 589 1329
all 1330
all 1331
all 1332
all 1333
imp 1093 1066
imp 1280 1335
all 1336
all 1337
all 1338
all 1339
+ 142 353
= 1159 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1113 1348
all 1349
all 1350
all 1351
= 127 0
= 5 17
imp 1353 1354
= 184 142
imp 1356 89
all 1357
imp 1358 89
+ 1206 17
= 1360 127
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
imp 1359 1365
imp 1366 89
imp 459 1367
imp 1368 89
imp 1355 1369
imp 1370 89
imp 468 1128
all 1372
imp 1373 89
imp 512 1374
imp 1375 89
imp 1376 89
imp 593 1377
imp 1378 89
imp 1257 1379
imp 1371 1380
all 1381
all 1382
all 1383
all 1384
imp 1127 89
all 1386
imp 1387 89
imp 249 1388
all 1389
all 1390
all 1391
all 1388
all 1393
imp 918 1148
imp 357 1395
all 1396
all 1397
all 1398
* 448 1
= 1400 163
imp 1401 89
all 1402
imp 1403 89
imp 918 1404
all 1405
all 1406
all 1407
imp 1079 89
imp 1404 918
imp 1409 1410
all 1411
all 1412
all 1413
= 353 464
imp 1415 89
all 1416
imp 1417 89
= 353 142
imp 1419 89
all 1420
imp 1421 89
= 59 608
imp 1423 89
all 1424
imp 1425 89
imp 468 593
imp 1426 1427
all 1428
imp 1429 89
imp 1422 1430
imp 1431 89
imp 1432 89
imp 1418 1433
imp 1434 89
* 17 464
= 59 1436
imp 1437 89
all 1438
imp 1439 89
* 17 142
= 59 1441
imp 1442 89
all 1443
imp 1444 89
* 17 127
= 59 1446
imp 1447 89
all 1448
imp 1449 89
imp 1445 1450
imp 1440 1451
imp 1435 1452
all 1453
all 1454
all 1455
all 1456
all 1457
imp 119 918
all 1459
all 1460
imp 383 937
imp 512 1462
all 1463
= 55 17
imp 1465 89
all 1466
imp 1467 89
imp 383 936
imp 512 1469
all 1470
imp 1471 89
imp 97 1472
imp 1473 89
imp 1474 89
imp 1468 1475
imp 1476 89
imp 1464 1477
all 1478
all 1479
imp 512 937
imp 383 1481
all 1482
= 59 448
imp 1484 89
all 1485
imp 1486 89
imp 1487 512
imp 512 1487
imp 1489 89
imp 1488 1490
imp 1491 89
imp 1483 1492
all 1493
all 1494
all 1495
imp 593 937
imp 383 1497
all 1498
imp 1487 383
imp 383 1487
imp 1501 89
imp 1500 1502
imp 1503 89
imp 1499 1504
all 1505
all 1506
all 1507
imp 1148 132
imp 868 1509
all 1510
all 1511
imp 951 1512
all 1513
= 658 1013
imp 1515 89
all 1516
imp 1517 89
+ 1018 142
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1518 1524
imp 1525 89
imp 1526 89
imp 1011 1527
imp 1528 89
imp 1529 89
imp 276 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1038 119
imp 1538 1539
all 1540
all 1541
all 1542
s 615
+ 1544 1
= 1545 608
imp 1546 89
all 1547
imp 1548 89
= 142 0
imp 1549 1550
+ 608 1
= 1552 615
imp 1553 89
all 1554
imp 1555 89
+ 819 127
v n10
= 1557 1558
v n15
= 184 1560
imp 1561 89
all 1562
imp 1563 89
imp 1564 315
all 1565
all 1566
+ 659 1
v n13
s 1569
* 1570 5
s 1571
= 1568 1572
imp 1573 89
all 1574
imp 1575 89
* 1 1572
+ 1577 464
= 17 1578
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1576 1583
imp 1584 89
imp 1585 89
imp 1567 1586
imp 1587 89
imp 1588 89
imp 276 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
v n14
= 184 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 315
all 1603
all 1604
v n12
s 1606
* 1607 5
s 1608
= 658 1609
imp 1610 89
all 1611
imp 1612 89
* 1 1609
+ 1614 142
= 17 1615
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
imp 1613 1620
imp 1621 89
imp 1622 89
imp 1605 1623
imp 1624 89
imp 1625 89
imp 276 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
= 184 786
imp 1635 89
all 1636
imp 1637 89
imp 1638 315
all 1639
all 1640
* 869 5
s 1642
= 761 1643
imp 1644 89
all 1645
imp 1646 89
* 1 1643
+ 1648 127
= 17 1649
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
imp 1647 1654
imp 1655 89
imp 1656 89
imp 1641 1657
imp 1658 89
imp 1659 89
imp 276 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
* 59 786
= 1669 17
imp 1670 89
imp 1668 1671
imp 1672 89
imp 1673 89
imp 1634 1674
imp 1675 89
imp 1676 89
imp 1597 1677
imp 1678 89
imp 1679 89
imp 1559 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1556 1694
imp 1695 89
imp 1551 1696
imp 1697 89
+ 464 127
= 1699 608
v n11
= 184 1701
imp 1702 89
all 1703
imp 1704 89
imp 1705 315
all 1706
all 1707
s 819
* 1709 5
s 1710
= 1568 1711
imp 1712 89
all 1713
imp 1714 89
* 1 1711
+ 1716 464
= 17 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1715 1722
imp 1723 89
imp 1724 89
imp 1708 1725
imp 1726 89
imp 1727 89
imp 276 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
= 184 1558
imp 1737 89
all 1738
imp 1739 89
imp 1740 315
all 1741
all 1742
s 786
* 1744 5
s 1745
= 658 1746
imp 1747 89
all 1748
imp 1749 89
* 1 1746
+ 1751 142
= 17 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
imp 1750 1757
imp 1758 89
imp 1759 89
imp 1743 1760
imp 1761 89
imp 1762 89
imp 276 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
* 59 142
= 1772 17
imp 1668 1773
imp 1771 1774
imp 1736 1775
imp 1700 1776
imp 1698 1777
all 1778
all 1779
all 1780
all 1781
all 1782
all 1783
all 1784
imp 147 129
= 128 142
imp 1787 89
all 1788
imp 1789 89
imp 1790 206
imp 1791 89
imp 1786 1792
imp 1793 89
imp 1794 89
all 1795
= 25 142
imp 1797 89
all 1798
imp 1799 89
imp 1800 376
= 143 17
imp 1802 89
all 1803
imp 1804 89
imp 1805 206
imp 1806 89
imp 1801 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
hyp
spec 258 5 1813
spec 1812 17 1814
imp 1426 1481
all 1816
imp 1668 89
all 1818
spec 913 17 1813
= 59 615
imp 1821 89
all 1822
imp 1823 89
imp 1824 1497
all 1825
= 761 1746
imp 1827 89
all 1828
imp 1829 89
+ 1751 127
= 17 1831
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
imp 1830 1836
imp 1837 89
imp 1838 89
imp 1743 1839
imp 1840 89
imp 1841 89
imp 276 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
all 1851
spec 913 142 1813
= 59 786
imp 1854 89
all 1855
imp 1856 89
imp 468 937
imp 1857 1858
all 1859
= 59 819
imp 1861 89
all 1862
imp 1863 89
imp 1426 937
imp 1864 1865
all 1866
* 819 1
= 1868 608
imp 1869 89
all 1870
imp 1871 89
= 1545 615
imp 1873 89
all 1874
imp 1875 89
spec 196 608 1813
+ 819 1
= 1878 615
imp 1879 89
all 1880
imp 1881 89
= 1545 819
imp 1883 89
all 1884
imp 1885 89
+ 1744 1
= 1887 1558
imp 1888 89
all 1889
imp 1890 89
+ 1558 1
= 1892 5
imp 1893 89
all 1894
imp 1895 89
= 1887 5
imp 1897 89
all 1898
imp 1899 89
imp 1896 1900
imp 1891 1901
+ 1709 1
= 1903 17
imp 1904 89
all 1905
imp 1906 89
= 1903 5
imp 1908 89
all 1909
imp 1910 89
imp 123 1911
imp 1907 1912
all 1913
spec 140 869 1813
spec 1914 786 1915
spec 1902 608 1916
mp 1886 1917 1813
= 1868 142
imp 1919 89
all 1920
imp 1921 89
+ 869 1
= 1923 1711
imp 1924 89
all 1925
imp 1926 89
+ 1716 608
= 17 1928
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1927 1933
imp 1934 89
imp 1935 89
imp 1708 1936
imp 1937 89
imp 1938 89
imp 276 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
= 184 1606
imp 1948 89
all 1949
imp 1950 89
imp 1951 315
all 1952
all 1953
s 1558
* 1955 5
s 1956
= 761 1957
imp 1958 89
all 1959
imp 1960 89
* 1 1957
+ 1962 127
= 17 1963
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
imp 1961 1968
imp 1969 89
imp 1970 89
imp 1954 1971
imp 1972 89
imp 1973 89
imp 276 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
* 1558 1
= 1983 5
imp 1984 89
all 1985
imp 1986 89
= 1892 786
imp 1988 89
all 1989
imp 1990 89
imp 1987 1991
imp 1982 1992
* 1701 1
= 1994 5
imp 1995 89
all 1996
imp 1997 89
+ 1701 1
= 1999 17
imp 2000 89
all 2001
imp 2002 89
imp 1998 2003
imp 868 2004
all 2005
= 261 819
imp 2007 89
all 2008
imp 2009 89
= 59 1558
imp 2011 89
all 2012
imp 2013 89
= 1 819
imp 944 2015
imp 2014 2016
all 2017
imp 2018 89
imp 2010 2019
imp 2020 89
spec 1513 786 1813
mp 2021 2022 1813
spec 2006 608 2023
spec 1993 127 2024
mp 1947 2025 1813
* 608 1
= 2027 142
imp 2028 89
all 2029
imp 2030 89
= 1983 615
imp 2032 89
all 2033
imp 2034 89
* 615 1
= 2036 5
imp 2037 89
all 2038
imp 2039 89
imp 2040 1987
imp 2035 2041
= 1994 17
imp 2043 89
all 2044
imp 2045 89
imp 918 1998
imp 2046 2047
all 2048
spec 1398 786 1813
spec 2049 464 2050
spec 2042 127 2051
mp 1872 2052 1813
* 464 69
= 2054 127
spec 2029 69 1813
* 608 448
= 2057 1
* 69 464
= 184 819
imp 2060 89
all 2061
imp 2062 89
imp 2063 315
all 2064
all 2065
* 1544 5
s 2067
= 658 2068
imp 2069 89
all 2070
imp 2071 89
* 1 2068
+ 2073 142
= 17 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 2072 2079
imp 2080 89
imp 2081 89
imp 2066 2082
imp 2083 89
imp 2084 89
imp 276 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
= 1568 1957
imp 2094 89
all 2095
imp 2096 89
+ 1962 464
= 17 2098
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
imp 2097 2103
imp 2104 89
imp 2105 89
imp 1954 2106
imp 2107 89
imp 2108 89
imp 276 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
+ 615 142
= 2118 608
= 1545 786
imp 2120 89
all 2121
imp 2122 89
= 464 0
imp 2123 2124
+ 786 1
= 2126 615
imp 2127 89
all 2128
imp 2129 89
+ 1701 127
= 2131 1558
v n16
= 184 2133
imp 2134 89
all 2135
imp 2136 89
imp 2137 315
all 2138
all 2139
s 1598
* 2141 5
s 2142
= 658 2143
imp 2144 89
all 2145
imp 2146 89
* 1 2143
+ 2148 142
= 17 2149
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
imp 2147 2154
imp 2155 89
imp 2156 89
imp 2140 2157
imp 2158 89
imp 2159 89
imp 276 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
* 59 819
= 2169 17
imp 2170 89
imp 1668 2171
imp 2172 89
imp 2173 89
imp 2168 2174
imp 2175 89
imp 2176 89
imp 1597 2177
imp 2178 89
imp 2179 89
imp 2132 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 2130 2194
imp 2195 89
imp 2125 2196
imp 2197 89
= 1887 819
imp 2199 89
all 2200
imp 2201 89
= 608 0
imp 2202 2203
= 1878 786
imp 2205 89
all 2206
imp 2207 89
+ 1606 127
= 2209 1701
= 1568 2143
imp 2211 89
all 2212
imp 2213 89
+ 2148 464
= 17 2215
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
imp 2214 2220
imp 2221 89
imp 2222 89
imp 2140 2223
imp 2224 89
imp 2225 89
imp 276 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
v n17
= 184 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 315
all 2240
all 2241
s 1560
* 2243 5
s 2244
= 658 2245
imp 2246 89
all 2247
imp 2248 89
* 1 2245
+ 2250 142
= 17 2251
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
imp 2249 2256
imp 2257 89
imp 2258 89
imp 2242 2259
imp 2260 89
imp 2261 89
imp 276 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
* 59 1558
= 2271 17
imp 2272 89
imp 1668 2273
imp 2274 89
imp 2275 89
imp 2270 2276
imp 2277 89
imp 2278 89
imp 2234 2279
imp 2280 89
imp 2281 89
imp 2210 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2208 2296
imp 2297 89
imp 2204 2298
imp 2299 89
+ 786 464
= 2301 615
= 1545 1957
imp 2303 89
all 2304
imp 2305 89
+ 1962 615
= 17 2307
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 2306 2312
imp 2313 89
imp 2314 89
imp 1954 2315
imp 2316 89
imp 2317 89
imp 276 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
= 184 1569
imp 2327 89
all 2328
imp 2329 89
imp 2330 315
all 2331
all 2332
s 1701
* 2334 5
s 2335
= 1923 2336
imp 2337 89
all 2338
imp 2339 89
* 1 2336
+ 2341 608
= 17 2342
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
imp 2340 2347
imp 2348 89
imp 2349 89
imp 2333 2350
imp 2351 89
imp 2352 89
imp 276 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
* 353 608
= 2362 142
imp 1850 2363
imp 2361 2364
imp 2326 2365
imp 2302 2366
imp 2300 2367
= 1903 1558
imp 2369 89
all 2370
imp 2371 89
= 615 0
imp 2372 2373
= 1892 819
imp 2375 89
all 2376
imp 2377 89
+ 1569 127
= 2379 1606
= 1568 2245
imp 2381 89
all 2382
imp 2383 89
+ 2250 464
= 17 2385
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
imp 2384 2390
imp 2391 89
imp 2392 89
imp 2242 2393
imp 2394 89
imp 2395 89
imp 276 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
v n18
= 184 2405
imp 2406 89
all 2407
imp 2408 89
imp 2409 315
all 2410
all 2411
s 2133
* 2413 5
s 2414
= 658 2415
imp 2416 89
all 2417
imp 2418 89
* 1 2415
+ 2420 142
= 17 2421
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
imp 2419 2426
imp 2427 89
imp 2428 89
imp 2412 2429
imp 2430 89
imp 2431 89
imp 276 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
* 59 1701
= 2441 17
imp 2442 89
imp 1668 2443
imp 2444 89
imp 2445 89
imp 2440 2446
imp 2447 89
imp 2448 89
imp 2404 2449
imp 2450 89
imp 2451 89
imp 2380 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2378 2466
imp 2467 89
imp 2374 2468
imp 2469 89
+ 819 608
= 2471 786
= 1887 2336
imp 2473 89
all 2474
imp 2475 89
+ 2341 786
= 17 2477
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 2476 2482
imp 2483 89
imp 2484 89
imp 2333 2485
imp 2486 89
imp 2487 89
imp 276 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
= 761 1711
imp 2497 89
all 2498
imp 2499 89
+ 1716 127
= 17 2501
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
imp 2500 2506
imp 2507 89
imp 2508 89
imp 1708 2509
imp 2510 89
imp 2511 89
imp 276 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
* 59 615
= 2521 464
imp 2520 2522
imp 1634 2523
imp 2496 2524
imp 2472 2525
imp 2470 2526
all 2527
+ 1955 1
= 2529 1701
imp 2530 89
all 2531
imp 2532 89
= 786 0
imp 2533 2534
= 1999 1558
imp 2536 89
all 2537
imp 2538 89
+ 1598 127
= 2540 1569
= 1568 2415
imp 2542 89
all 2543
imp 2544 89
+ 2420 464
= 17 2546
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
imp 2545 2551
imp 2552 89
imp 2553 89
imp 2412 2554
imp 2555 89
imp 2556 89
imp 276 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
v n19
= 184 2566
imp 2567 89
all 2568
imp 2569 89
imp 2570 315
all 2571
all 2572
s 2235
* 2574 5
s 2575
= 658 2576
imp 2577 89
all 2578
imp 2579 89
* 1 2576
+ 2581 142
= 17 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 2580 2587
imp 2588 89
imp 2589 89
imp 2573 2590
imp 2591 89
imp 2592 89
imp 276 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
* 59 1606
= 2602 17
imp 2603 89
imp 1668 2604
imp 2605 89
imp 2606 89
imp 2601 2607
imp 2608 89
imp 2609 89
imp 2565 2610
imp 2611 89
imp 2612 89
imp 2541 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2539 2627
imp 2628 89
imp 2535 2629
imp 2630 89
+ 1558 615
= 2632 819
= 1568 1609
imp 2634 89
all 2635
imp 2636 89
+ 1614 464
= 17 2638
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
imp 2637 2643
imp 2644 89
imp 2645 89
imp 1605 2646
imp 2647 89
imp 2648 89
imp 276 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
= 658 1572
imp 2658 89
all 2659
imp 2660 89
+ 1577 142
= 17 2662
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
imp 2661 2667
imp 2668 89
imp 2669 89
imp 1567 2670
imp 2671 89
imp 2672 89
imp 276 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 1982 1670
imp 2681 2682
imp 2657 2683
imp 2633 2684
imp 2631 2685
all 2686
all 2687
+ 2334 1
= 2689 1606
imp 2690 89
all 2691
imp 2692 89
= 819 0
imp 2693 2694
+ 1606 1
= 2696 1701
imp 2697 89
all 2698
imp 2699 89
+ 1560 127
= 2701 1598
= 1568 2576
imp 2703 89
all 2704
imp 2705 89
+ 2581 464
= 17 2707
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
imp 2706 2712
imp 2713 89
imp 2714 89
imp 2573 2715
imp 2716 89
imp 2717 89
imp 276 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
v n20
= 184 2727
imp 2728 89
all 2729
imp 2730 89
imp 2731 315
all 2732
all 2733
s 2405
* 2735 5
s 2736
= 658 2737
imp 2738 89
all 2739
imp 2740 89
* 1 2737
+ 2742 142
= 17 2743
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 2741 2748
imp 2749 89
imp 2750 89
imp 2734 2751
imp 2752 89
imp 2753 89
imp 276 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
* 59 1569
= 2763 17
imp 2764 89
imp 1668 2765
imp 2766 89
imp 2767 89
imp 2762 2768
imp 2769 89
imp 2770 89
imp 2726 2771
imp 2772 89
imp 2773 89
imp 2702 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2700 2788
imp 2789 89
imp 2695 2790
imp 2791 89
imp 1668 2170
imp 2168 2793
imp 1597 2794
imp 2132 2795
imp 2792 2796
all 2797
all 2798
all 2799
+ 1607 1
= 2801 1569
imp 2802 89
all 2803
imp 2804 89
imp 2805 1550
+ 1569 1
= 2807 1606
imp 2808 89
all 2809
imp 2810 89
+ 2133 127
= 2812 1560
= 1568 2737
imp 2814 89
all 2815
imp 2816 89
+ 2742 464
= 17 2818
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
imp 2817 2823
imp 2824 89
imp 2825 89
imp 2734 2826
imp 2827 89
imp 2828 89
imp 276 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
v n21
= 184 2838
imp 2839 89
all 2840
imp 2841 89
imp 2842 315
all 2843
all 2844
s 2566
* 2846 5
s 2847
= 658 2848
imp 2849 89
all 2850
imp 2851 89
* 1 2848
+ 2853 142
= 17 2854
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
imp 2852 2859
imp 2860 89
imp 2861 89
imp 2845 2862
imp 2863 89
imp 2864 89
imp 276 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 1674
imp 2874 89
imp 2875 89
imp 2837 2876
imp 2877 89
imp 2878 89
imp 2813 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2811 2893
imp 2894 89
imp 2806 2895
imp 2896 89
imp 2270 1774
imp 2234 2898
imp 2210 2899
imp 2897 2900
all 2901
all 2902
all 2903
all 2904
+ 1570 1
= 2906 608
imp 2907 89
all 2908
imp 2909 89
imp 2910 1550
= 1552 1569
imp 2912 89
all 2913
imp 2914 89
= 1557 2133
= 1568 2848
imp 2917 89
all 2918
imp 2919 89
+ 2853 464
= 17 2921
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
imp 2920 2926
imp 2927 89
imp 2928 89
imp 2845 2929
imp 2930 89
imp 2931 89
imp 276 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 1677
imp 2941 89
imp 2942 89
imp 2916 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2915 2957
imp 2958 89
imp 2911 2959
imp 2960 89
= 1699 1606
imp 2404 1775
imp 2962 2963
imp 2961 2964
all 2965
all 2966
all 2967
all 2968
all 2969
spec 1784 608 1813
spec 2970 615 2971
spec 2905 464 2972
spec 2800 142 2973
spec 2688 127 2974
spec 2528 17 2975
spec 2368 5 2976
mp 2198 2977 1813
imp 2130 2119
+ 615 1
= 2980 786
imp 2981 89
all 2982
imp 2983 89
imp 2984 1550
imp 2985 89
imp 2979 2986
mp 2979 1813 1813
intro 2988
intro 2989
mp 2987 1813 2990
intro 2991
dne 2992
mp 2130 2993 1813
mp 2119 2978 2994
mp 1947 2995 1813
mp 2117 2996 1813
mp 2093 2997 1813
* 5 1436
* 448 608
= 1 3000
= 3000 1
* 5 17
* 3003 464
* 1446 1
* 17 353
= 3005 3006
* 163 1
* 127 59
= 3008 3009
all 3010
spec 86 5 1813
spec 3011 17 3012
spec 3007 464 3013
* 1 608
= 3000 3015
* 1 127
= 353 3017
spec 66 17 1813
spec 3018 5 3019
refl 2059
law 3021
subst 3016 69 3003 3020 3022
subst 3002 3004 2999 3014 3023
subst 3001 2059 2999 3024 3022
* 464 3003
* 608 1446
= 3027 1
* 464 17
* 5 3029
* 608 127
* 17 3031
= 3032 70
= 2027 3015
spec 66 464 1813
spec 3034 17 3035
refl 3030
law 3037
subst 3033 3029 1436 3036 3038
* 5 464
* 3040 17
* 17 608
* 3042 1
* 17 2027
= 3043 3044
spec 3011 464 3012
spec 3045 17 3046
* 1171 17
* 608 17
* 3049 127
= 3050 3017
spec 3034 5 3035
refl 3048
law 3053
subst 3051 1171 3040 3052 3054
= 1 3050
* 3049 1
* 608 70
= 3057 3058
* 615 5
* 3060 1
* 615 59
= 3061 3062
all 3063
spec 86 464 1813
spec 3064 5 3065
spec 3059 17 3066
subst 3056 3048 3026 3067 3054
subst 3028 3048 3041 3055 3068
subst 3028 3041 3030 3047 3069
subst 3028 3030 2999 3039 3070
= 2057 2027
refl 2054
law 3073
subst 3072 69 3003 3020 3074
subst 2058 3026 2999 3071 3075
subst 2058 2999 2059 3025 3076
subst 2058 2059 127 2998 3077
mp 2055 2056 3078
intro 3079
mp 2031 2053 3080
mp 1922 2026 3081
mp 1882 1918 3082
mp 1876 1877 3083
intro 3084
mp 2018 1813 1813
intro 3086
intro 3087
mp 2020 1813 3088
intro 3089
dne 3090
spec 2017 1 3091
mp 1864 3092 1813
mp 944 3093 1813
subst 1824 1 786 3094 1813
mp 1872 3085 3095
intro 3096
dne 3097
intro 3098
intro 3099
gen 3100
mp 1867 1813 3101
intro 3102
gen 3103
mp 1819 1820 3104
intro 3105
dne 3106
mp 1860 1813 3107
intro 3108
gen 3109
mp 1852 1853 3110
intro 3111
dne 3112
mp 1826 1813 3113
intro 3114
gen 3115
mp 1819 1820 3116
intro 3117
dne 3118
mp 1817 1813 3119
intro 3120
gen 3121
mp 1796 1815 3122
intro 3123
dne 3124
intro 3125
gen 3126
intro 3127
intro 3128
intro 3129
gen 3130
gen 3131
gen 3132
intro 3133
mp 1695 1813 1813
intro 3135
intro 3136
mp 1697 1813 3137
intro 3138
dne 3139
spec 1554 127 1813
mp 1700 3141 1813
intro 3142
mp 1556 3140 3143
= 2059 127
= 3000 142
* 1300 615
= 3147 464
* 464 142
* 3149 786
= 3150 608
* 608 464
* 3152 819
= 3153 1
= 1 615
= 1903 1572
imp 3156 89
all 3157
imp 3158 89
+ 1577 819
= 17 3160
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
imp 3159 3165
imp 3166 89
imp 3167 89
imp 1567 3168
imp 3169 89
imp 3170 89
imp 276 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
= 2529 2143
imp 3180 89
all 3181
imp 3182 89
+ 2148 1558
= 17 3184
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
imp 3183 3189
imp 3190 89
imp 3191 89
imp 2140 3192
imp 3193 89
imp 3194 89
imp 276 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
= 761 2143
imp 3204 89
all 3205
imp 3206 89
+ 2148 127
= 17 3208
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
imp 3207 3213
imp 3214 89
imp 3215 89
imp 2140 3216
imp 3217 89
imp 3218 89
imp 276 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
= 615 1
imp 3227 3228
imp 3203 3229
= 761 2245
imp 3231 89
all 3232
imp 3233 89
+ 2250 127
= 17 3235
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
imp 3234 3240
imp 3241 89
imp 3242 89
imp 2242 3243
imp 3244 89
imp 3245 89
imp 276 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 119
imp 2270 3255
all 3256
spec 1542 1558 1813
spec 3257 608 3258
spec 3230 17 3259
mp 3179 3260 1813
mp 1597 3261 1813
refl 608
law 3263
subst 3155 608 17 3262 3264
* 1 464
* 3266 819
= 3267 127
= 1 608
= 1887 1609
imp 3270 89
all 3271
imp 3272 89
+ 1614 786
= 17 3274
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
imp 3273 3279
imp 3280 89
imp 3281 89
imp 1605 3282
imp 3283 89
imp 3284 89
imp 276 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
= 761 1572
imp 3294 89
all 3295
imp 3296 89
+ 1577 127
= 17 3298
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
imp 3297 3303
imp 3304 89
imp 3305 89
imp 1567 3306
imp 3307 89
imp 3308 89
imp 276 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
= 608 1
imp 3317 3318
imp 3179 3319
imp 3227 119
imp 2168 3321
all 3322
spec 1542 819 1813
spec 3323 464 3324
spec 3320 5 3325
mp 3293 3326 1813
mp 1634 3327 1813
refl 464
law 3329
subst 3269 464 5 3328 3330
* 70 819
= 3332 127
= 1 464
= 761 2336
imp 3335 89
all 3336
imp 3337 89
+ 2341 127
= 17 3339
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
imp 3338 3344
imp 3345 89
imp 3346 89
imp 2333 3347
imp 3348 89
imp 3349 89
imp 276 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
= 464 1
imp 3358 3359
imp 2496 3360
= 761 1609
imp 3362 89
all 3363
imp 3364 89
+ 1614 127
= 17 3366
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 3365 3371
imp 3372 89
imp 3373 89
imp 1605 3374
imp 3375 89
imp 3376 89
imp 276 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3385 119
imp 1634 3386
all 3387
spec 1542 615 1813
spec 3388 142 3389
spec 3361 1 3390
mp 2326 3391 1813
imp 607 315
all 3393
all 3394
* 398 5
s 3396
= 658 3397
imp 3398 89
all 3399
imp 3400 89
* 1 3397
+ 3402 142
= 17 3403
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
imp 3401 3408
imp 3409 89
imp 3410 89
imp 3395 3411
imp 3412 89
imp 3413 89
imp 276 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
+ 819 615
= 1557 3423
+ 1 142
+ 1 786
= 3425 3426
= 142 786
imp 3427 3428
+ 1 464
= 3430 13
= 464 5
imp 3431 3432
all 3433
spec 46 127 1813
spec 3434 615 3435
spec 3429 819 3436
+ 1558 142
= 3438 1
+ 1558 786
= 1 3440
refl 3423
law 3442
subst 3441 3423 1558 1813 3443
subst 3439 1558 3423 3444 1813
mp 3424 3437 3445
subst 3422 127 615 3446 1813
mp 1982 3392 3447
refl 142
law 3449
subst 3334 142 1 3448 3450
subst 3333 1 142 3451 1813
subst 3268 5 464 3331 3452
subst 3154 17 608 3265 3453
intro 3454
mp 1670 1813 1813
intro 3456
intro 3457
mp 1672 1813 3458
intro 3459
dne 3460
mp 1670 3455 3461
intro 3462
mp 1668 1813 1813
intro 3464
intro 3465
mp 1672 1813 3466
intro 3467
dne 3468
mp 1668 3463 3469
intro 3470
mp 1673 1813 1813
intro 3472
intro 3473
mp 1675 1813 3474
intro 3475
dne 3476
mp 1673 3471 3477
intro 3478
mp 1634 1813 1813
intro 3480
intro 3481
mp 1675 1813 3482
intro 3483
dne 3484
mp 1634 3479 3485
intro 3486
mp 1676 1813 1813
intro 3488
intro 3489
mp 1678 1813 3490
intro 3491
dne 3492
mp 1676 3487 3493
intro 3494
mp 1597 1813 1813
intro 3496
intro 3497
mp 1678 1813 3498
intro 3499
dne 3500
mp 1597 3495 3501
intro 3502
mp 1679 1813 1813
intro 3504
intro 3505
mp 1681 1813 3506
intro 3507
dne 3508
mp 1679 3503 3509
intro 3510
mp 1559 1813 1813
intro 3512
intro 3513
mp 1681 1813 3514
intro 3515
dne 3516
mp 1559 3511 3517
intro 3518
mp 1682 3519 1813
mp 3151 1813 3520
intro 3521
gen 3522
mp 1684 1813 3523
intro 3524
dne 3525
mp 3148 1813 3526
intro 3527
gen 3528
mp 1687 1813 3529
intro 3530
dne 3531
mp 3146 1813 3532
intro 3533
gen 3534
mp 1690 1813 3535
intro 3536
dne 3537
mp 3145 1813 3538
intro 3539
gen 3540
mp 1693 3144 3541
intro 3542
dne 3543
intro 3544
intro 3545
intro 3546
intro 3547
intro 3548
gen 3549
gen 3550
gen 3551
gen 3552
gen 3553
gen 3554
gen 3555
mp 1785 3134 3556
intro 3557
= 184 1544
imp 3559 89
all 3560
imp 3561 89
imp 3562 315
all 3563
all 3564
s 659
* 3566 5
s 3567
= 658 3568
imp 3569 89
all 3570
imp 3571 89
* 1 3568
+ 3573 142
= 17 3574
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
imp 3572 3579
imp 3580 89
imp 3581 89
imp 3565 3582
imp 3583 89
imp 3584 89
imp 276 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
= 761 3568
imp 3594 89
all 3595
imp 3596 89
+ 3573 127
= 17 3598
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 3597 3603
imp 3604 89
imp 3605 89
imp 3565 3606
imp 3607 89
imp 3608 89
imp 276 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 119
imp 3593 3618
all 3619
all 3620
imp 1542 3621
all 3622
= 658 263
imp 3624 89
all 3625
imp 3626 89
+ 268 142
= 17 3628
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
imp 3627 3633
imp 3634 89
imp 3635 89
imp 318 3636
imp 3637 89
imp 3638 89
imp 276 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 978 119
imp 3647 3648
all 3649
all 3650
ind 1542
spec 979 1 1813
mp 978 3653 1813
refl 1
law 3655
subst 945 1 51 3654 3656
spec 979 5 1813
mp 3647 3658 1813
subst 1316 51 1 3657 3659
intro 3660
intro 3661
gen 3662
gen 3663
mp 3651 3652 3664
= 17 403
imp 3666 89
imp 1668 3667
imp 3668 89
imp 3669 89
all 3670
= 184 1744
imp 3672 89
all 3673
imp 3674 89
imp 3675 315
all 3676
all 3677
s 869
* 3679 5
s 3680
= 761 3681
imp 3682 89
all 3683
imp 3684 89
* 1 3681
+ 3686 127
= 17 3687
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
imp 3685 3692
imp 3693 89
imp 3694 89
imp 3678 3695
imp 3696 89
imp 3697 89
imp 276 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
= 761 2068
imp 3707 89
all 3708
imp 3709 89
+ 2073 127
= 17 3711
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
imp 3710 3716
imp 3717 89
imp 3718 89
imp 2066 3719
imp 3720 89
imp 3721 89
imp 276 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
= 5 667
imp 3731 89
imp 3730 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3706 3737
spec 1048 17 1813
spec 3738 5 3739
mp 3593 3740 1813
= 17 667
imp 3742 89
imp 3730 3743
imp 3744 89
imp 3745 89
all 3746
= 658 3681
imp 3748 89
all 3749
imp 3750 89
+ 3686 142
= 17 3752
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
imp 3751 3757
imp 3758 89
imp 3759 89
imp 3678 3760
imp 3761 89
imp 3762 89
imp 276 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
= 184 1709
imp 3772 89
all 3773
imp 3774 89
imp 3775 315
all 3776
all 3777
s 1544
* 3779 5
s 3780
= 761 3781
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
imp 3778 3795
imp 3796 89
imp 3797 89
imp 276 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
* 659 1
= 5 3807
imp 3808 89
imp 1850 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3806 3814
spec 1048 127 1813
spec 3815 5 3816
mp 3771 3817 1813
= 127 17
= 142 1
* 659 17
= 3821 1
mp 3742 1813 1813
intro 3823
intro 3824
mp 3744 1813 3825
intro 3826
dne 3827
refl 17
law 3829
subst 1080 17 667 3828 3830
= 3821 3807
= 1568 1746
imp 3833 89
all 3834
imp 3835 89
+ 1751 464
= 17 3837
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
imp 3836 3842
imp 3843 89
imp 3844 89
imp 1743 3845
imp 3846 89
imp 3847 89
imp 276 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 1850 1316
imp 3856 3857
= 658 1711
imp 3859 89
all 3860
imp 3861 89
+ 1716 142
= 17 3863
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
imp 3862 3868
imp 3869 89
imp 3870 89
imp 1708 3871
imp 3872 89
imp 3873 89
imp 276 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 2520 119
imp 3882 3883
all 3884
spec 3885 5 1813
spec 3858 1 3886
= 127 664
imp 3888 89
imp 2093 3889
mp 2093 1813 1813
intro 3891
intro 3892
mp 3890 1813 3893
intro 3894
dne 3895
mp 2093 3887 3896
mp 3730 1813 1813
intro 3898
intro 3899
mp 3744 1813 3900
intro 3901
dne 3902
mp 3730 3897 3903
refl 664
law 3905
subst 3832 5 1 3904 3906
subst 3822 667 17 3831 3907
mp 3888 1813 1813
intro 3909
intro 3910
mp 3890 1813 3911
intro 3912
dne 3913
subst 3820 664 17 3908 3914
mp 3819 1813 3915
intro 3916
gen 3917
mp 3747 3818 3918
intro 3919
dne 3920
mp 37 1813 3921
intro 3922
gen 3923
mp 3671 3741 3924
intro 3925
dne 3926
intro 3927
intro 3928
gen 3929
gen 3930
intro 3931
gen 3932
mp 3623 3665 3933
mp 1543 3558 3934
intro 3935
= 128 183
imp 3937 89
all 3938
imp 3939 89
imp 1148 3940
imp 1004 3941
all 3942
imp 1511 3943
all 3944
= 25 0
imp 3946 89
all 3947
imp 3948 89
imp 918 3949
imp 978 3950
all 3951
ind 1511
= 70 51
imp 3954 89
all 3955
imp 3956 89
= 261 17
imp 3958 89
all 3959
imp 3960 89
imp 944 1100
imp 512 3962
all 3963
imp 3964 89
imp 3961 3965
imp 3966 89
spec 953 5 1813
mp 3967 3968 1813
subst 1148 1 51 3654 1813
mp 3957 3969 3970
intro 3971
dne 3972
intro 3973
intro 3974
gen 3975
mp 3952 3953 3976
= 5 403
imp 3978 89
imp 1668 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3617 3984
spec 1048 5 1813
spec 3985 1 3986
mp 1004 3987 1813
= 143 398
imp 3989 89
all 3990
imp 3991 89
= 1206 398
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
= 128 398
imp 3998 89
all 3999
imp 4000 89
+ 464 1
= 4002 142
imp 4003 89
all 4004
imp 4005 89
= 4002 5
imp 4007 89
all 4008
imp 4009 89
imp 731 4010
imp 4006 4011
= 1552 17
imp 4013 89
all 4014
imp 4015 89
= 1552 5
imp 4017 89
all 4018
imp 4019 89
imp 123 4020
imp 4016 4021
all 4022
spec 140 127 1813
spec 4023 17 4024
spec 4012 183 4025
= 1206 5
imp 4027 89
all 4028
imp 4029 89
= 1173 5
imp 4031 89
all 4032
imp 4033 89
imp 4034 4006
imp 1668 4035
spec 4036 1 1813
mp 1038 4037 1813
= 1206 3396
imp 4039 89
all 4040
imp 4041 89
imp 4042 4030
imp 4030 4042
imp 4044 89
imp 4043 4045
= 59 657
imp 4047 89
all 4048
imp 4049 89
imp 4050 937
imp 468 4051
all 4052
= 59 659
imp 4054 89
all 4055
imp 4056 89
imp 4057 937
imp 383 4058
all 4059
* 657 17
= 59 4061
imp 4062 89
all 4063
imp 4064 89
imp 4065 383
imp 383 4065
imp 4067 89
imp 4066 4068
imp 4069 89
imp 4060 4070
= 59 869
imp 4072 89
all 4073
imp 4074 89
imp 4075 937
imp 383 4076
all 4077
= 59 3821
imp 4079 89
all 4080
imp 4081 89
imp 4082 383
imp 383 4082
imp 4084 89
imp 4083 4085
imp 4086 89
imp 4078 4087
all 4088
spec 1507 183 1813
spec 4089 1 4090
spec 4071 127 4091
= 1173 657
imp 4093 89
all 4094
imp 4095 89
imp 944 3334
imp 1426 4097
= 261 464
imp 4099 89
all 4100
imp 4101 89
all 4098
imp 4103 89
imp 4102 4104
mp 4103 1813 1813
intro 4106
intro 4107
mp 4105 1813 4108
intro 4109
dne 4110
spec 4098 1 4111
mp 468 4112 1813
mp 944 4113 1813
subst 4057 1 142 4114 1813
mp 4096 1813 4115
intro 4116
dne 4117
intro 4118
intro 4119
gen 4120
mp 4053 4092 4121
mp 4043 1813 1813
intro 4123
intro 4124
mp 4046 4122 4125
intro 4126
dne 4127
subst 4034 5 1039 1813 1813
mp 4042 4128 4129
mp 4030 4038 4130
mp 147 4026 4131
spec 117 17 1813
mp 4001 4132 4133
mp 3992 1813 4134
intro 4135
= 183 0
imp 4137 89
imp 207 4010
imp 4034 4139
spec 921 127 1813
spec 4140 183 4141
mp 3996 4142 1813
nz 17
law 4144
mp 4138 4143 4145
mp 3992 1813 4146
intro 4147
mp 3997 4136 4148
intro 4149
dne 4150
intro 4151
mp 1040 1813 1813
intro 4153
intro 4154
mp 1042 1813 4155
intro 4156
dne 4157
mp 1040 4152 4158
intro 4159
mp 1038 1813 1813
intro 4161
intro 4162
mp 1042 1813 4163
intro 4164
dne 4165
mp 1038 4160 4166
intro 4167
mp 1043 4168 1813
mp 3992 1813 4169
intro 4170
gen 4171
mp 1045 3988 4172
intro 4173
dne 4174
intro 4175
intro 4176
gen 4177
intro 4178
gen 4179
mp 3945 3977 4180
intro 4181
gen 4182
mp 1514 3936 4183
intro 4184
imp 1450 383
imp 383 1450
imp 4187 89
imp 4186 4188
imp 383 1858
all 4190
* 127 142
= 59 4192
imp 4193 89
all 4194
imp 4195 89
imp 4196 512
imp 512 4196
imp 4198 89
imp 4197 4199
imp 4200 89
imp 4191 4201
= 59 161
imp 4203 89
all 4204
imp 4205 89
imp 4206 593
imp 593 4206
imp 4208 89
imp 4207 4209
imp 4210 89
imp 1483 4211
all 4212
spec 1495 5 1813
spec 4213 17 4214
spec 4202 1 4215
mp 1499 4216 1813
mp 4186 1813 1813
intro 4218
intro 4219
mp 4189 4217 4220
intro 4221
dne 4222
subst 918 69 3003 3020 1813
mp 1450 4223 4224
intro 4225
mp 1500 1813 4226
= 1 448
refl 69
law 4229
subst 4228 69 3003 3020 4230
= 70 127
imp 4232 89
all 4233
imp 4234 89
= 70 163
imp 4236 89
all 4237
imp 4238 89
imp 4235 4239
spec 364 1 1813
spec 363 5 4241
spec 4240 17 4242
mp 383 4243 1813
subst 918 3003 69 4231 4244
intro 4245
mp 1501 4227 4246
intro 4247
intro 4248
gen 4249
gen 4250
gen 4251
mp 1508 4185 4252
intro 4253
* 17 51
spec 53 17 1813
= 59 163
imp 4257 89
all 4258
imp 4259 89
imp 512 936
imp 383 4261
all 4262
imp 4263 89
imp 1468 4264
imp 4265 89
imp 4266 89
imp 97 4267
imp 4268 89
= 55 127
imp 4270 89
all 4271
imp 4272 89
imp 593 936
imp 512 4274
all 4275
imp 4276 89
imp 4273 4277
imp 4278 89
imp 4279 89
imp 1468 4280
imp 4281 89
= 59 1300
imp 4283 89
all 4284
imp 4285 89
* 142 51
= 59 4287
imp 4288 89
all 4289
imp 4290 89
imp 4286 4291
imp 4206 4292
imp 4282 4293
= 55 142
imp 4295 89
all 4296
imp 4297 89
imp 468 936
imp 593 4299
all 4300
imp 4301 89
imp 4298 4302
imp 4303 89
imp 4304 89
imp 4273 4305
imp 4306 89
= 59 4255
imp 4308 89
all 4309
imp 4310 89
imp 1445 4311
imp 1450 4312
imp 4307 4313
all 4314
imp 1426 593
imp 468 4316
all 4317
imp 4318 89
imp 1418 4319
imp 4320 89
imp 4321 89
imp 1422 4322
imp 4323 89
imp 1440 1450
imp 1445 4325
imp 4324 4326
all 4327
all 4328
spec 1457 1 1813
spec 1456 5 4330
spec 4329 51 4331
spec 4315 17 4332
spec 4294 1 4333
spec 1479 1 1813
spec 1478 5 4335
mp 1483 4336 1813
mp 4269 4334 4337
* 1 17
= 4339 70
spec 4258 17 1813
= 1 163
spec 3018 1 3019
refl 70
law 4344
subst 4342 70 4339 4343 4345
mp 4340 4341 4346
intro 4347
mp 4260 4338 4348
mp 1487 4349 1813
subst 918 4255 17 4256 4350
intro 4351
mp 1488 1813 4352
= 70 142
imp 4354 89
all 4355
imp 4356 89
= 70 1204
imp 4358 89
all 4359
imp 4360 89
imp 4357 4361
spec 363 17 4241
spec 4362 5 4363
mp 512 4364 1813
intro 4365
mp 1489 4353 4366
intro 4367
intro 4368
gen 4369
gen 4370
gen 4371
mp 1496 4254 4372
intro 4373
spec 97 5 1813
mp 1468 1813 4375
spec 97 1 1813
mp 97 1813 4377
spec 1460 1 1813
spec 1459 51 4379
imp 593 1481
spec 4381 1 1813
mp 512 4382 1813
mp 383 4383 1813
mp 937 4380 4384
intro 4385
intro 4386
gen 4387
mp 1471 4378 4388
intro 4389
mp 1474 4376 4390
intro 4391
intro 4392
gen 4393
gen 4394
mp 1480 4374 4395
intro 4396
spec 92 5 1813
subst 1148 5 1 1813 4398
intro 4399
gen 4400
gen 4401
mp 1461 4397 4402
intro 4403
imp 1099 89
* 127 608
= 59 4406
imp 4407 89
all 4408
imp 4409 89
* 127 464
= 59 4411
imp 4412 89
all 4413
imp 4414 89
* 142 615
= 59 4416
imp 4417 89
all 4418
imp 4419 89
* 142 608
= 59 4421
imp 4422 89
all 4423
imp 4424 89
imp 4425 383
imp 4420 4426
all 4427
imp 4428 89
imp 4415 4429
imp 4430 89
imp 4431 89
imp 4410 4432
imp 4433 89
imp 4434 89
all 4435
* 464 786
= 59 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 1119
all 4442
imp 4443 89
imp 383 4444
imp 4445 89
imp 4446 89
imp 4420 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
* 5 127
* 5 142
spec 1393 4454 1813
spec 4452 4453 4455
= 70 4192
imp 4457 89
all 4458
imp 4459 89
= 353 4411
imp 4461 89
all 4462
imp 4463 89
= 353 4406
imp 4465 89
all 4466
imp 4467 89
mp 4431 1813 1813
intro 4469
intro 4470
mp 4433 1813 4471
intro 4472
dne 4473
mp 4428 1813 1813
intro 4475
intro 4476
mp 4430 4474 4477
intro 4478
dne 4479
spec 4427 17 4480
= 1436 1436
spec 4466 464 1813
refl 1436
law 4484
mp 4482 4483 4485
intro 4486
mp 4468 4481 4487
= 1441 1441
spec 4462 142 1813
refl 1441
law 4491
mp 4489 4490 4492
intro 4493
mp 4464 4488 4494
* 142 464
= 353 4496
imp 4497 89
all 4498
imp 4499 89
= 70 4496
imp 4501 89
all 4502
imp 4503 89
imp 1148 4030
imp 1231 4505
= 1173 17
imp 4507 89
all 4508
imp 4509 89
imp 918 4034
imp 4510 4511
all 4512
spec 1398 17 1813
spec 4513 5 4514
spec 4506 4192 4515
= 353 4421
imp 4517 89
all 4518
imp 4519 89
= 353 4416
imp 4521 89
all 4522
imp 4523 89
* 464 615
= 59 4525
imp 4526 89
all 4527
imp 4528 89
imp 4529 512
imp 4441 4530
= 70 4421
imp 4532 89
all 4533
imp 4534 89
all 4531
imp 4536 89
imp 4535 4537
= 70 4416
imp 4539 89
all 4540
imp 4541 89
imp 4538 89
imp 4543 89
imp 4542 4544
mp 4543 1813 1813
intro 4546
intro 4547
mp 4545 1813 4548
intro 4549
dne 4550
mp 4536 1813 1813
intro 4552
intro 4553
mp 4538 4551 4554
intro 4555
dne 4556
spec 4531 17 4557
mp 4524 4558 1813
mp 4520 4559 1813
mp 357 4516 4560
* 464 608
= 59 4562
imp 4563 89
all 4564
imp 4565 89
* 3029 1
= 4567 1171
imp 4568 89
all 4569
imp 4570 89
imp 918 4571
* 608 5
= 3057 4573
imp 4574 89
all 4575
imp 4576 89
imp 918 4577
all 4578
spec 1407 127 1813
spec 4579 1 4580
spec 4572 142 4581
imp 1824 1426
imp 1857 4583
= 1173 608
imp 4585 89
all 4586
imp 4587 89
all 4584
imp 4589 89
imp 4588 4590
= 1173 615
imp 4592 89
all 4593
imp 4594 89
imp 4591 89
imp 4596 89
imp 4595 4597
mp 4596 1813 1813
intro 4599
intro 4600
mp 4598 1813 4601
intro 4602
dne 4603
mp 4589 1813 1813
intro 4605
intro 4606
mp 4591 4604 4607
intro 4608
dne 4609
spec 4584 1 4610
* 1204 1
= 4612 4416
imp 4613 89
all 4614
imp 4615 89
imp 1353 89
imp 1550 89
imp 4571 918
imp 4618 4619
imp 2124 89
imp 4577 918
imp 4621 4622
all 4623
spec 1413 127 1813
spec 4624 1 4625
spec 4620 608 4626
mp 4617 4627 1813
= 1 1204
refl 353
law 4630
subst 4629 353 5 1813 4631
mp 4542 1813 1813
intro 4633
intro 4634
mp 4545 1813 4635
intro 4636
dne 4637
subst 4441 5 353 4632 4638
mp 4616 4628 4639
mp 1824 4611 4640
= 4612 4421
imp 4642 89
all 4643
imp 4644 89
spec 4620 464 4626
mp 4617 4646 1813
mp 4535 1813 1813
intro 4648
intro 4649
mp 4538 4551 4650
intro 4651
dne 4652
subst 4529 5 353 4632 4653
mp 4645 4647 4654
mp 1426 4641 4655
mp 468 4582 4656
subst 4566 353 5 1813 4657
mp 4504 4561 4658
mp 4500 1813 4659
intro 4660
gen 4661
mp 1147 4495 4662
intro 4663
dne 4664
mp 4460 1813 4665
intro 4666
gen 4667
mp 4436 4456 4668
intro 4669
dne 4670
mp 1450 1813 4671
intro 4672
= 1 1446
= 3017 0
refl 5
law 4676
subst 1100 5 0 1813 4677
spec 49 17 1813
subst 4675 0 5 4678 4679
refl 3003
law 4681
subst 4674 3003 0 4680 4682
spec 102 1 1813
subst 918 0 3003 4683 4684
mp 1450 1813 4685
intro 4686
mp 4405 4673 4687
intro 4688
dne 4689
intro 4690
intro 4691
intro 4692
gen 4693
gen 4694
gen 4695
gen 4696
gen 4697
mp 1458 4404 4698
intro 4699
spec 355 1 1813
= 142 208
imp 4702 89
all 4703
spec 213 127 1813
mp 4617 4705 1813
= 163 17
* 163 208
= 4708 235
* 161 208
* 127 208
= 4710 4711
= 161 127
imp 4712 4713
* 464 127
* 4715 208
= 4716 236
= 4715 5
imp 4717 4718
all 4719
spec 244 163 1813
spec 4720 17 4721
spec 4714 1 4722
* 161 1
= 4724 353
* 161 464
= 4726 1
* 1300 5
* 3149 17
= 4729 1
= 1173 3266
spec 66 142 1813
spec 4731 17 4732
subst 4730 161 1441 4733 1813
* 5 4192
= 1 4729
* 4192 5
* 4496 17
= 4738 1
* 127 4454
* 142 1436
= 4741 1
* 4453 142
* 1441 1
* 17 1206
= 4744 4745
spec 3011 127 3012
spec 4746 142 4747
* 163 142
= 4726 3266
* 1 142
= 1206 4751
spec 66 127 1813
spec 4752 5 4753
refl 4749
law 4755
subst 4750 163 4453 4754 4756
= 1 4726
* 142 70
= 4724 4759
* 1171 1
* 464 59
= 4761 4762
all 4763
spec 86 127 1813
spec 4764 5 4765
spec 4760 142 4766
subst 4758 4749 4740 4767 4756
subst 4742 4749 4743 4757 4768
subst 4742 4743 4735 4748 4769
* 127 1204
* 142 3029
= 4772 1206
spec 4731 5 4732
refl 4771
law 4775
subst 4773 1204 4454 4774 4776
* 4496 1
* 142 1173
= 4778 4779
spec 4764 142 4765
spec 4780 5 4781
subst 4739 4771 4740 4777 4782
subst 4739 4740 4735 4770 4783
= 4729 4339
spec 4731 127 4732
refl 4728
law 4787
subst 4785 1300 4192 4786 4788
subst 4730 4737 4735 4784 4789
subst 4736 4728 4735 4790 4788
subst 4727 4743 4735 4748 4757
subst 4727 4735 4728 4791 4792
subst 4727 4728 1441 4734 4793
subst 4725 142 208 1813 4794
mp 4709 4723 4795
mp 4707 1813 4796
intro 4797
gen 4798
mp 4704 4706 4799
intro 4800
dne 4801
mp 915 4701 4802
intro 4803
mp 357 1813 4804
intro 4805
gen 4806
mp 1403 1813 4807
intro 4808
dne 4809
intro 4810
intro 4811
gen 4812
gen 4813
gen 4814
mp 1414 4700 4815
intro 4816
* 1300 1
= 4818 161
imp 4819 89
all 4820
imp 4821 89
spec 4820 1 1813
= 4728 1
* 127 70
* 142 163
= 4826 1206
refl 4825
law 4828
subst 4827 70 5 1813 4829
* 1 1446
= 1 4826
= 4826 1
* 127 4339
* 142 4453
= 4835 1
* 1 448
* 5 1300
= 4838 59
spec 4752 17 4753
refl 4837
law 4841
subst 4839 448 1446 4840 4842
* 3017 17
* 4454 1
* 5 1206
= 4845 4846
spec 86 1 1813
spec 85 127 4848
spec 4847 17 4849
* 353 17
* 1204 127
= 4852 3017
spec 4752 1 4753
refl 4851
law 4855
subst 4853 353 3017 4854 4856
= 1 4852
* 142 59
= 4612 4859
spec 4764 1 4765
spec 4860 17 4861
subst 4858 4851 4834 4862 4856
subst 4836 4851 4844 4857 4863
subst 4836 4844 4837 4850 4864
subst 4836 4837 4831 4843 4865
subst 4827 70 4339 4343 4829
subst 4833 4834 4831 4866 4867
subst 4832 4825 4831 4868 4829
= 4737 1
* 17 3017
= 4740 1
* 4339 127
* 4453 1
* 5 353
= 4874 4875
spec 85 17 4848
spec 4876 127 4877
* 70 127
= 4749 4751
refl 4879
law 4881
subst 4880 70 4339 4343 4882
= 1 4749
all 4860
spec 86 17 1813
spec 4885 1 4886
spec 3010 127 4887
subst 4884 4879 4871 4888 4882
subst 4872 4879 4873 4883 4889
subst 4872 4873 4831 4878 4890
= 4771 353
refl 3006
law 4893
subst 4892 353 3017 4854 4894
* 4192 1
* 127 1206
= 4896 4897
spec 4885 127 4886
spec 4898 1 4899
subst 4870 3006 4871 4895 4900
subst 4870 4871 4831 4891 4901
= 4728 64
refl 1400
law 4904
subst 4903 448 1446 4840 4905
subst 4824 3005 4831 4902 4906
subst 4824 4831 4825 4869 4907
subst 4824 4825 163 4830 4908
mp 1401 4823 4909
intro 4910
mp 4822 1813 4911
intro 4912
gen 4913
mp 917 1813 4914
intro 4915
dne 4916
intro 4917
gen 4918
gen 4919
gen 4920
mp 1408 4817 4921
intro 4922
= 1206 17
imp 4924 89
all 4925
imp 4926 89
= 1173 127
imp 4928 89
all 4929
imp 4930 89
= 4859 17
spec 4929 59 1813
= 2054 1
* 3029 5
= 4935 1
= 4935 64
refl 4612
law 4938
subst 4937 1204 127 1813 4939
subst 4936 353 17 1813 4940
= 1 4935
* 464 70
= 4567 4943
* 4573 1
* 608 59
= 4945 4946
all 4947
spec 86 142 1813
spec 4948 5 4949
spec 4944 1 4950
subst 4942 4612 4859 4951 4939
subst 4934 4612 17 4941 4952
mp 4932 4933 4953
intro 4954
mp 4931 1813 4955
intro 4956
gen 4957
mp 356 1813 4958
intro 4959
dne 4960
mp 4927 1813 4961
intro 4962
gen 4963
mp 356 1813 4964
intro 4965
dne 4966
intro 4967
intro 4968
gen 4969
gen 4970
gen 4971
mp 1399 4923 4972
intro 4973
= 25 17
imp 4975 89
all 4976
imp 4977 89
= 128 127
imp 4979 89
all 4980
imp 4981 89
imp 468 1119
all 4983
imp 4984 89
imp 383 4985
imp 4986 89
imp 4987 89
imp 593 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4982 4993
imp 1800 1388
all 4995
spec 1391 5 1813
spec 4996 5 4997
spec 4994 1 4998
spec 107 5 1813
mp 4978 4999 5000
gen 5001
gen 5002
mp 1394 4974 5003
intro 5004
= 25 398
imp 5006 89
all 5007
imp 5008 89
imp 5009 1388
all 5010
all 5011
imp 1391 5012
all 5013
imp 3949 1388
all 5015
all 5016
ind 1391
imp 512 1055
all 5019
imp 5020 89
imp 92 5021
imp 5022 89
imp 5023 89
imp 383 5024
imp 5025 89
spec 1386 1 1813
= 70 17
imp 5028 89
all 5029
imp 5030 89
imp 512 512
imp 383 5032
all 5033
imp 5034 89
imp 5031 5035
imp 5036 89
imp 5037 89
imp 918 5038
imp 5039 89
spec 1053 5 1813
mp 3949 5041 1813
subst 1100 5 0 5042 4677
spec 1063 1 1813
subst 5040 0 5 5043 5044
mp 5026 5027 5045
intro 5046
intro 5047
gen 5048
gen 5049
mp 5017 5018 5050
imp 1079 945
= 1082 17
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
imp 519 5057
imp 5058 89
imp 589 5059
imp 5060 89
imp 5052 5061
imp 5062 89
imp 5063 89
all 5064
spec 1117 1 1813
spec 1116 5 5066
imp 1379 89
all 5068
imp 5069 89
imp 1257 89
all 5071
= 25 464
imp 5073 89
all 5074
imp 5075 89
imp 5076 1388
= 25 608
imp 5078 89
all 5079
imp 5080 89
imp 5081 1388
all 5082
spec 5083 1 1813
spec 5077 17 5084
= 7 657
imp 5086 89
all 5087
imp 5088 89
spec 367 1 1813
spec 366 127 5090
= 128 657
imp 5092 89
all 5093
imp 5094 89
imp 731 201
imp 1359 5096
= 761 17
imp 5098 89
all 5099
imp 5100 89
= 761 5
imp 5102 89
all 5103
imp 5104 89
imp 123 5105
imp 5101 5106
all 5107
spec 140 208 1813
spec 5108 17 5109
spec 5097 398 5110
mp 5060 1813 1813
intro 5112
intro 5113
mp 5062 1813 5114
intro 5115
dne 5116
= 0 17
imp 5118 89
= 2 127
imp 5120 89
all 5121
imp 5122 89
= 0 1
imp 5124 89
imp 5125 344
imp 112 5126
spec 225 0 1813
spec 5127 17 5128
spec 112 17 1813
mp 5123 5129 5130
refl 0
law 5132
subst 206 0 17 1813 5133
mp 1079 1813 5134
intro 5135
mp 5119 5131 5136
mp 589 5117 5137
mp 519 1813 1813
intro 5139
intro 5140
mp 5058 5138 5141
intro 5142
dne 5143
mp 519 5111 5144
mp 5095 5145 1813
mp 5089 5091 5146
mp 463 5085 5147
imp 1426 1241
all 5149
imp 5150 89
imp 593 5151
imp 5152 89
imp 5153 89
imp 468 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
spec 5157 1 1813
= 17 127
imp 1550 5161
= 331 464
imp 5163 89
all 5164
imp 5165 89
+ 1173 127
= 5167 142
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
imp 1299 5172
imp 5173 89
imp 5166 5174
imp 5175 89
imp 5162 5176
imp 5177 89
imp 1426 383
imp 593 5179
all 5180
imp 5181 89
imp 468 5182
imp 5183 89
imp 5184 89
imp 512 5185
imp 5186 89
imp 5187 5156
imp 5178 5188
= 5 142
imp 2124 5190
= 331 608
imp 5192 89
all 5193
imp 5194 89
+ 2027 17
= 5196 464
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 779 5201
imp 5202 89
imp 5195 5203
imp 5204 89
imp 5191 5205
imp 5206 89
imp 1824 383
imp 512 5208
all 5209
imp 5210 89
imp 1426 5211
imp 5212 89
imp 5213 89
imp 383 5214
imp 5215 89
imp 1824 5179
all 5217
imp 5218 89
imp 468 5219
imp 5220 89
imp 5221 89
imp 1426 5222
imp 5223 89
imp 5216 5224
imp 5207 5225
all 5226
imp 2203 1354
= 331 615
imp 5229 89
all 5230
imp 5231 89
+ 2036 17
= 5233 127
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
imp 1008 5238
imp 5239 89
imp 5232 5240
imp 5241 89
imp 5228 5242
imp 5243 89
imp 1857 383
imp 512 5245
all 5246
imp 5247 89
imp 1824 5248
imp 5249 89
imp 5250 89
imp 383 5251
imp 5252 89
imp 1857 1128
all 5254
imp 5255 89
imp 512 5256
imp 5257 89
imp 5258 89
imp 1824 5259
imp 5260 89
imp 5253 5261
imp 5244 5262
all 5263
all 5264
spec 1384 127 1813
spec 5265 17 5266
spec 5227 5 5267
spec 5189 1 5268
mp 1371 5269 1813
mp 1257 5270 1813
mp 1379 5160 5271
intro 5272
mp 5159 1813 5273
intro 5274
gen 5275
mp 5072 5148 5276
intro 5277
dne 5278
mp 5070 1813 5279
intro 5280
gen 5281
mp 5065 5067 5282
intro 5283
dne 5284
mp 1388 1813 5285
intro 5286
subst 5040 0 5 4678 5044
mp 5026 5027 5288
intro 5289
mp 1388 1813 5290
intro 5291
mp 4405 5287 5292
intro 5293
dne 5294
intro 5295
gen 5296
gen 5297
intro 5298
gen 5299
mp 5014 5051 5300
mp 1392 5005 5301
intro 5302
imp 468 5179
all 5304
imp 5305 89
imp 468 5306
imp 5307 89
imp 5308 89
imp 593 5309
imp 5310 89
imp 5311 5156
imp 1426 1119
all 5313
imp 5314 89
imp 383 5315
imp 5316 89
imp 5317 89
imp 468 5318
imp 5319 89
imp 512 5179
all 5321
imp 5322 89
imp 468 5323
imp 5324 89
imp 5325 89
imp 383 5326
imp 5327 89
imp 5320 5328
all 5329
spec 1139 17 1813
spec 5330 127 5331
spec 5312 1 5332
+ 142 1173
= 1182 5334
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
+ 142 4573
+ 464 2027
= 5342 5343
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 5187 5311
imp 5350 5351
+ 464 3060
+ 127 2036
= 5353 5354
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 468 5208
all 5362
imp 5363 89
imp 1426 5364
imp 5365 89
imp 5366 89
imp 593 5367
imp 5368 89
imp 5369 5216
imp 5361 5370
all 5371
* 786 5
+ 142 5373
* 786 1
+ 127 5375
= 5374 5376
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 593 5245
all 5384
imp 5385 89
imp 1824 5386
imp 5387 89
imp 5388 89
imp 512 5389
imp 5390 89
imp 5391 5253
imp 5383 5392
all 5393
all 5394
spec 1262 127 1813
spec 5395 5 5396
spec 5372 17 5397
spec 5352 1 5398
imp 1550 1080
+ 1173 5
= 5401 142
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
imp 1309 5406
imp 5407 89
imp 5166 5408
imp 5409 89
imp 5400 5410
imp 5411 89
+ 17 4573
= 5413 5343
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 5412 5420
= 1 142
imp 1099 5422
= 1102 464
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
imp 475 5428
imp 5429 89
imp 340 5430
imp 5431 89
imp 5423 5432
imp 5433 89
+ 608 353
= 1159 5435
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5434 5442
all 5443
spec 1351 17 1813
spec 5444 127 5445
spec 5421 5 5446
mp 1371 5447 1813
mp 5341 5399 5448
mp 1257 5449 1813
mp 1249 5333 5450
intro 5451
intro 5452
gen 5453
gen 5454
gen 5455
gen 5456
mp 1385 5303 5457
intro 5458
imp 1079 206
+ 163 1
= 5461 142
imp 5462 89
imp 1268 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 589 5468
imp 5469 89
imp 5460 5470
imp 5471 89
imp 5472 89
all 5473
= 1065 464
imp 5475 89
imp 519 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 340 5481
imp 5482 89
imp 1286 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
spec 1294 17 1813
spec 5488 5 5489
+ 464 1206
= 1205 5491
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
spec 5496 1 1813
+ 5 70
* 17 0
+ 127 5501
= 5500 5502
spec 1343 0 1813
= 1159 1
+ 163 17
= 5506 1
* 127 0
+ 142 5508
= 1 5509
= 5509 1
+ 127 0
add0 127
law 5513
= 5509 143
mul0 17
law 5516
refl 5502
law 5518
subst 5515 5501 0 5517 5519
subst 5511 5512 127 5514 5520
subst 5510 5502 127 5521 5519
= 5 127
imp 1079 5523
+ 353 17
= 5525 142
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
imp 836 5530
imp 5531 89
imp 589 5532
imp 5533 89
imp 5524 5534
imp 5535 89
imp 1353 1099
= 162 464
imp 5538 89
imp 1309 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 459 5544
imp 5545 89
imp 5537 5546
imp 5547 89
imp 1353 5422
+ 1206 5
= 5550 464
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
imp 1268 5555
imp 5556 89
imp 459 5557
imp 5558 89
imp 5549 5559
imp 5560 89
imp 5561 5462
imp 5548 5562
imp 1550 1099
= 7 608
imp 5565 89
all 5566
imp 5567 89
+ 3029 1
= 5569 608
imp 5570 89
imp 5568 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5166 5576
imp 5577 89
imp 5564 5578
imp 5579 89
imp 1550 3334
= 5401 608
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
imp 1309 5586
imp 5587 89
imp 5166 5588
imp 5589 89
imp 5581 5590
imp 5591 89
imp 5592 1311
imp 5580 5593
all 5594
= 1269 615
imp 5596 89
imp 1268 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 589 5602
imp 5603 89
imp 1264 5604
imp 5605 89
imp 1079 3269
= 1082 615
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
imp 519 5612
imp 5613 89
imp 589 5614
imp 5615 89
imp 5607 5616
imp 5617 89
= 1065 608
imp 5618 5619
imp 5606 5620
all 5621
all 5622
spec 1339 127 1813
spec 5623 17 5624
spec 5595 1 5625
spec 5563 5 5626
mp 5472 5627 1813
mp 5536 5628 1813
subst 5507 127 5502 5522 5629
+ 4339 5
= 1 5506
= 5506 42
refl 1102
law 5634
subst 5633 70 4339 4343 5635
subst 5632 1102 5631 5636 5635
+ 5 4339
= 25 42
spec 15 5 1813
spec 5639 4339 5640
= 1159 25
refl 5500
law 5643
subst 5642 70 4339 4343 5644
subst 5505 5638 5631 5641 5645
subst 5505 5631 1102 5637 5646
subst 5505 1102 5502 5630 5647
mp 5503 5504 5648
intro 5649
mp 1345 5499 5650
intro 5651
mp 5498 1813 5652
intro 5653
gen 5654
mp 5474 5490 5655
intro 5656
dne 5657
intro 5658
gen 5659
gen 5660
gen 5661
mp 1352 5459 5662
intro 5663
imp 1353 1079
+ 1300 1
= 5666 464
imp 5667 89
imp 1309 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
imp 459 5673
imp 5674 89
imp 5665 5675
imp 5676 89
imp 5561 1273
imp 5677 5678
imp 459 5679
imp 5592 1314
imp 5580 5681
imp 5166 5682
all 5683
imp 5619 89
imp 519 5685
imp 5686 89
imp 5618 5687
imp 5606 5688
imp 589 5689
all 5690
all 5691
spec 1333 127 1813
spec 5692 17 5693
spec 5684 5 5694
spec 5680 1 5695
mp 589 5696 5137
mp 1280 5697 1813
mp 1093 5698 1813
mp 1066 1813 1813
intro 5700
intro 5701
mp 1068 5699 5702
intro 5703
dne 5704
mp 1066 1813 5705
intro 5706
= 541 1
mp 1081 1813 1813
intro 5709
intro 5710
mp 1092 1813 5711
intro 5712
dne 5713
mp 1079 5714 1813
spec 3 1 1813
= 541 13
= 448 1
* 0 5
spec 49 5 1813
= 448 4339
subst 5721 17 0 1813 4230
subst 5718 5719 0 5720 5722
refl 1065
law 5724
subst 5717 69 0 5723 5725
subst 5708 2 1 5716 5726
subst 5708 1 127 5715 5727
mp 1066 1813 5728
intro 5729
mp 1409 5707 5730
intro 5731
dne 5732
intro 5733
intro 5734
gen 5735
gen 5736
gen 5737
gen 5738
mp 1340 5664 5739
intro 5740
mp 1277 1813 1813
intro 5742
intro 5743
mp 1279 1813 5744
intro 5745
dne 5746
mp 589 5747 1813
= 541 142
imp 5749 89
imp 1359 5750
imp 5751 89
= 1360 464
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
imp 1359 5757
imp 5758 89
imp 1299 5754
imp 5760 89
+ 3149 1
= 5762 608
imp 5763 89
imp 5568 5764
imp 5765 89
= 127 1
imp 1354 89
imp 5767 5768
+ 1300 5
= 5770 464
imp 5771 89
imp 607 5772
imp 5773 89
= 761 608
imp 5775 89
all 5776
imp 5777 89
+ 3149 17
= 5779 608
imp 5780 89
imp 5778 5781
imp 5782 89
+ 1171 1
= 5784 608
imp 5785 89
imp 5568 5786
imp 5787 89
= 142 5
imp 5789 1317
imp 5790 89
imp 5788 5791
imp 5783 5792
= 658 615
imp 5794 89
all 5795
imp 5796 89
+ 3152 127
= 5798 615
imp 5799 89
imp 5797 5800
imp 5801 89
= 7 615
imp 5803 89
all 5804
imp 5805 89
+ 4573 1
= 5807 615
imp 5808 89
imp 5806 5809
imp 5810 89
imp 5767 89
imp 3432 5812
imp 5813 89
imp 5811 5814
imp 5802 5815
all 5816
= 761 786
imp 5818 89
all 5819
imp 5820 89
* 615 608
+ 5822 17
= 5823 786
imp 5824 89
imp 5821 5825
imp 5826 89
= 7 786
imp 5828 89
all 5829
imp 5830 89
+ 3060 1
= 5832 786
imp 5833 89
imp 5831 5834
imp 5835 89
= 608 5
imp 5837 1317
imp 5838 89
imp 5836 5839
imp 5827 5840
all 5841
all 5842
= 761 819
imp 5844 89
all 5845
imp 5846 89
* 786 127
+ 5848 17
= 5849 819
imp 5850 89
imp 5847 5851
imp 5852 89
= 7 819
imp 5854 89
all 5855
imp 5856 89
+ 5373 1
= 5858 819
imp 5859 89
imp 5857 5860
imp 5861 89
imp 5862 1319
imp 5853 5863
all 5864
all 5865
all 5866
= 1301 1558
imp 5868 89
imp 1299 5869
imp 5870 89
= 1310 1558
imp 5872 89
imp 1309 5873
imp 5874 89
imp 5875 1319
imp 5871 5876
all 5877
all 5878
all 5879
all 5880
spec 1326 464 1813
spec 5881 142 5882
spec 5867 127 5883
spec 5843 5 5884
spec 5817 1 5885
spec 5793 17 5886
mp 5774 5887 1813
mp 5761 5888 1813
mp 1354 1813 1813
intro 5890
intro 5891
mp 5769 5889 5892
intro 5893
dne 5894
subst 5766 5 17 5895 1813
intro 5896
mp 1299 1813 1813
mp 5753 5898 1813
intro 5899
mp 5761 5897 5900
mp 1305 1813 5901
intro 5902
gen 5903
mp 5755 1813 5904
intro 5905
dne 5906
intro 5907
mp 5756 1813 1813
intro 5909
intro 5910
mp 5758 1813 5911
intro 5912
dne 5913
mp 5756 5908 5914
intro 5915
mp 1359 1813 1813
intro 5917
intro 5918
mp 5758 1813 5919
intro 5920
dne 5921
mp 1359 5916 5922
intro 5923
imp 1353 5190
imp 459 5759
imp 5926 89
imp 5925 5927
mp 5926 1813 1813
intro 5929
intro 5930
mp 5928 1813 5931
intro 5932
dne 5933
mp 459 5934 1813
mp 5759 5924 5935
intro 5936
mp 1270 1813 1813
intro 5938
intro 5939
mp 1272 1813 5940
intro 5941
dne 5942
mp 1270 5937 5943
intro 5944
mp 1268 1813 1813
intro 5946
intro 5947
mp 1272 1813 5948
intro 5949
dne 5950
mp 1268 5945 5951
intro 5952
mp 1273 5953 1813
mp 5752 1813 5954
intro 5955
gen 5956
mp 1275 5748 5957
intro 5958
dne 5959
intro 5960
intro 5961
intro 5962
gen 5963
gen 5964
gen 5965
gen 5966
mp 1334 5741 5967
intro 5968
= 464 208
imp 5970 89
all 5971
spec 437 142 1813
= 331 398
imp 5974 89
all 5975
imp 5976 89
= 331 657
imp 5978 89
all 5979
imp 5980 89
= 658 5
imp 5982 89
all 5983
imp 5984 89
imp 5985 344
imp 5981 5986
imp 123 344
imp 340 5988
all 5989
spec 140 51 1813
spec 5990 183 5991
spec 5987 142 5992
imp 112 335
spec 190 0 1813
spec 5994 17 5995
mp 5123 5996 5130
mp 5977 5993 5997
intro 5898
intro 5999
mp 1304 1813 6000
intro 6001
dne 6002
mp 1299 5998 6003
mp 5166 5973 6004
= 142 17
imp 1315 89
imp 6006 6007
imp 6008 89
= 658 6
imp 6010 89
all 6011
imp 6012 89
* 208 142
+ 6014 127
= 6015 608
imp 6016 89
imp 6013 6017
imp 6018 89
* 208 17
+ 6020 5
= 6021 608
imp 6022 89
imp 188 6023
imp 6024 89
= 128 464
imp 6026 89
all 6027
imp 6028 89
= 4002 127
imp 6030 89
all 6031
imp 6032 89
= 8 608
imp 6034 89
all 6035
imp 6036 89
imp 6037 3359
imp 4020 6038
spec 229 142 1813
spec 6039 17 6040
= 761 183
imp 6042 89
all 6043
imp 6044 89
* 6 127
+ 6046 17
= 6047 615
+ 58 142
= 6049 615
imp 6050 463
imp 6048 6051
imp 6045 6052
= 658 398
imp 6054 89
all 6055
imp 6056 89
+ 296 127
= 6058 786
+ 1039 464
= 6060 786
imp 6061 219
imp 6059 6062
imp 6057 6063
all 6064
= 1568 657
imp 6066 89
all 6067
imp 6068 89
+ 3396 142
= 6070 819
= 683 819
imp 6072 219
imp 6071 6073
imp 6069 6074
all 6075
all 6076
= 665 1558
= 668 1558
imp 6079 219
imp 6078 6080
imp 663 6081
all 6082
all 6083
all 6084
= 665 1701
= 668 1701
imp 6087 219
imp 6086 6088
imp 663 6089
all 6090
all 6091
all 6092
all 6093
spec 677 608 1813
spec 6094 1 6095
spec 6085 5 6096
spec 6077 127 6097
spec 6065 17 6098
spec 6053 142 6099
mp 188 6100 1813
mp 6022 6101 1813
mp 6016 6102 1813
mp 6033 6041 6103
= 1568 183
imp 6105 89
all 6106
imp 6107 89
* 6 464
+ 6109 142
= 6110 615
+ 58 17
= 6112 615
imp 6113 6037
imp 6111 6114
imp 6108 6115
= 1923 398
imp 6117 89
all 6118
imp 6119 89
+ 296 464
= 6121 786
+ 1039 127
= 6123 786
imp 6124 219
imp 6122 6125
imp 6120 6126
all 6127
= 1545 657
imp 6129 89
all 6130
imp 6131 89
+ 3396 608
= 6133 819
imp 6134 6073
imp 6132 6135
all 6136
all 6137
spec 6085 127 6096
spec 6138 5 6139
spec 6128 142 6140
spec 6116 17 6141
mp 6013 6142 1813
mp 6016 6143 1813
mp 6022 6144 1813
mp 6029 6104 6145
mp 6006 1813 6146
+ 6014 5
= 6015 6148
= 3425 42
imp 6150 6006
spec 3434 5 3435
spec 6151 6014 6152
= 6110 1
= 6047 6112
subst 3334 142 17 6146 3450
refl 6021
law 6157
subst 6155 17 142 6156 6158
= 1 6047
subst 6160 6021 608 1813 6158
subst 3228 6021 6148 6159 6161
subst 6154 608 6148 6162 1813
mp 6149 6153 6163
mp 1315 6147 6164
intro 6165
intro 6166
mp 6022 1813 1813
intro 6168
intro 6169
mp 6024 1813 6170
intro 6171
dne 6172
mp 6022 6167 6173
intro 6174
mp 188 1813 1813
intro 6176
intro 6177
mp 6024 1813 6178
intro 6179
dne 6180
mp 188 6175 6181
intro 6182
+ 3017 17
= 6184 615
imp 6185 89
imp 5105 6186
imp 6187 89
subst 6188 464 208 1813 1813
mp 6025 6183 6189
intro 6190
mp 6016 1813 1813
intro 6192
intro 6193
mp 6018 1813 6194
intro 6195
dne 6196
mp 6016 6191 6197
intro 6198
mp 6013 1813 1813
intro 6200
intro 6201
mp 6018 1813 6202
intro 6203
dne 6204
mp 6013 6199 6205
intro 6206
= 1568 5
imp 6208 89
all 6209
imp 6210 89
+ 3266 142
= 6212 615
imp 6213 89
imp 6211 6214
imp 6215 89
subst 6216 464 208 1813 1813
mp 6019 6207 6217
mp 6009 1813 6218
intro 6219
gen 6220
mp 5972 6005 6221
intro 6222
dne 6223
intro 6224
intro 6225
gen 6226
gen 6227
gen 6228
gen 6229
gen 6230
gen 6231
mp 1327 5969 6232
intro 6233
= 1065 142
imp 6235 89
imp 519 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
imp 344 6244
spec 1077 5 1813
spec 6245 1 6246
spec 5127 1 5128
spec 112 1 1813
mp 112 6248 6249
subst 206 0 1 1813 5133
mp 206 1813 6251
intro 6252
mp 5125 6250 6253
mp 344 6247 6254
imp 5474 89
imp 1353 206
imp 1314 89
all 6258
imp 6259 89
imp 459 6260
imp 6261 89
imp 6257 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
spec 6265 5 1813
imp 1273 5677
imp 1314 5580
all 6270
imp 5687 5606
all 6272
all 6273
spec 1284 127 1813
spec 6274 17 6275
spec 6271 5 6276
spec 6269 1 6277
mp 1069 6278 1813
mp 1280 6268 6279
intro 6280
mp 6267 1813 6281
intro 6282
gen 6283
mp 1071 1813 6284
intro 6285
dne 6286
mp 6256 1813 6287
intro 6288
gen 6289
mp 1074 6255 6290
intro 6291
dne 6292
mp 1293 1813 6293
intro 6294
= 0 0
imp 206 6296
* 5 0
+ 6298 1
= 6299 17
imp 6300 89
imp 475 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 344 6306
imp 6307 89
imp 6297 6308
imp 6309 89
spec 1291 0 1813
intro 5133
mp 6297 1813 6312
imp 344 5125
spec 204 0 1813
spec 6314 1 6315
mp 344 6316 1813
subst 945 1 0 1813 3656
mp 5124 6317 6318
intro 6319
dne 6320
intro 6321
mp 6307 6313 6322
intro 6323
mp 6310 6311 6324
intro 6325
mp 1293 1813 6326
intro 6327
mp 207 6295 6328
intro 6329
dne 6330
gen 6331
gen 6332
mp 1295 6234 6333
intro 6334
spec 6314 17 6315
= 331 183
imp 6337 89
all 6338
imp 6339 89
imp 201 344
imp 6340 6341
spec 5990 208 5991
spec 6342 17 6343
spec 5994 1 5995
mp 112 6345 6249
mp 335 6344 6346
mp 1068 1813 5141
intro 6348
dne 6349
mp 519 6347 6350
mp 589 6336 6351
subst 1080 17 0 1813 3830
mp 5118 6352 6353
intro 6354
dne 6355
intro 6356
mp 1264 1813 6357
spec 1274 1 1813
mp 1069 6359 1813
intro 6360
intro 6361
mp 1277 6358 6362
intro 6363
intro 6364
gen 6365
gen 6366
gen 6367
gen 6368
mp 1285 6335 6369
intro 6370
+ 127 69
+ 0 70
= 6372 6373
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
spec 1169 1 1813
spec 1168 5 6381
+ 142 69
= 6383 6373
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
+ 142 70
= 6372 6391
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
+ 142 163
+ 464 353
= 6399 6400
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
all 6405
imp 6406 89
+ 464 163
+ 17 353
= 6408 6409
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
= 6399 6409
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6416 6423
imp 6407 6424
+ 464 1204
= 6426 1216
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
= 6426 1207
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 1214 6440
imp 6433 6441
all 6442
spec 1202 1 1813
spec 1201 5 6444
spec 6443 17 6445
spec 6425 0 6446
+ 127 70
= 6383 6448
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
= 1159 6400
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
imp 6416 6462
spec 1226 1 1813
spec 1225 17 6464
spec 6463 5 6465
= 70 464
imp 6467 89
all 6468
imp 6469 89
+ 464 4573
+ 17 2027
= 6471 6472
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
imp 6479 6416
imp 6470 6480
= 353 608
imp 6482 89
all 6483
imp 6484 89
+ 127 3060
+ 17 2036
= 6486 6487
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 6494 1214
imp 6485 6495
all 6496
spec 1236 1 1813
spec 1235 127 6498
spec 6497 17 6499
spec 6481 5 6500
mp 1246 1813 1813
intro 6502
intro 6503
mp 1248 1813 6504
intro 6505
dne 6506
mp 593 1813 1813
intro 6508
intro 6509
mp 1245 6507 6510
intro 6511
dne 6512
mp 593 6501 6513
mp 1181 6514 1813
mp 6455 6466 6515
mp 6398 6447 6516
spec 1239 1 1813
spec 1238 17 6518
mp 512 1813 1813
intro 6520
intro 6521
mp 1248 1813 6522
intro 6523
dne 6524
mp 512 6519 6525
mp 6390 6517 6526
mp 6380 6382 6527
mp 383 1813 6528
mp 593 1813 6513
imp 1426 512
imp 468 6531
all 6532
imp 6533 89
imp 6470 6534
imp 6535 89
imp 6536 89
imp 4357 6537
mp 6536 1813 1813
intro 6539
intro 6540
mp 6538 1813 6541
intro 6542
dne 6543
mp 6533 1813 1813
intro 6545
intro 6546
mp 6535 6544 6547
intro 6548
dne 6549
spec 6532 1 6550
+ 464 69
= 6552 6373
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
spec 1168 127 6381
= 6552 6391
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
all 6565
imp 6566 89
+ 608 163
= 6568 6400
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
= 6568 6409
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
imp 6416 6582
imp 6575 6583
+ 615 1204
= 6585 1216
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
= 6585 1207
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 1214 6599
imp 6592 6600
all 6601
spec 1201 127 6444
spec 6602 17 6603
spec 6584 0 6604
+ 464 70
= 6383 6606
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
spec 6463 127 6465
= 70 608
imp 6615 89
all 6616
imp 6617 89
= 5353 6487
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
imp 6625 6416
imp 6618 6626
= 353 615
imp 6628 89
all 6629
imp 6630 89
+ 127 5373
+ 17 5375
= 6632 6633
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
imp 6640 1214
imp 6631 6641
all 6642
spec 1235 142 6498
spec 6643 17 6644
spec 6627 127 6645
mp 468 6646 1813
+ 142 2027
= 6471 6648
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
+ 608 3060
= 6656 6487
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
+ 17 3060
+ 608 2036
= 6664 6665
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
imp 6663 6672
+ 17 5373
= 6674 5376
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 6640 6681
all 6682
spec 1226 142 1813
spec 6683 127 6684
spec 6673 17 6685
mp 6655 6686 1813
mp 5350 6647 6687
mp 6613 6614 6688
mp 6567 6605 6689
mp 512 6519 1813
mp 6390 6690 6691
mp 6559 6560 6692
mp 593 6551 6693
mp 468 6694 1813
intro 6695
intro 6696
gen 6697
mp 1251 6530 6698
intro 6699
mp 1254 6529 6700
intro 6701
intro 6702
intro 6703
gen 6704
gen 6705
gen 6706
gen 6707
mp 1263 6371 6708
intro 6709
+ 0 1206
= 1205 6711
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
+ 17 5508
= 6719 1160
imp 6720 89
all 6721
imp 6722 89
spec 6716 0 1813
+ 5 5501
= 6725 6373
spec 6721 1 1813
= 6719 1
= 163 1
+ 0 163
= 1 6730
= 6730 1
+ 0 4339
spec 3 4339 1813
= 6730 2
refl 6373
law 6736
subst 6735 70 4339 4343 6737
subst 6732 6733 4339 6734 6738
subst 6731 6373 4339 6739 6737
subst 6729 4339 6373 6740 4343
subst 4342 70 5 1813 4345
subst 1316 70 6373 6741 6742
+ 5 0
add0 5
law 6745
= 6719 25
refl 6725
law 6748
subst 6747 5501 0 5517 6749
subst 6728 6744 5 6746 6750
subst 6728 5 6373 6743 6751
mp 6726 6727 6752
intro 6753
mp 6723 6724 6754
intro 6755
mp 6718 1813 6756
intro 6757
gen 6758
mp 917 1813 6759
intro 6760
dne 6761
intro 6762
gen 6763
gen 6764
mp 1240 6710 6765
intro 6766
+ 127 2027
= 5342 6768
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
+ 142 2036
= 5353 6776
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
+ 608 5373
+ 464 5375
= 6784 6785
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
* 615 448
+ 464 6793
= 6794 6776
imp 6795 89
all 6796
imp 6797 89
spec 6790 69 1813
* 608 69
+ 142 6800
+ 127 3058
= 6801 6802
spec 6796 70 1813
= 6794 1
* 3049 5
+ 142 6806
* 615 127
* 6808 17
+ 464 6809
= 6810 1
+ 464 3049
= 6812 1
= 5342 1
+ 127 3057
* 6808 5
+ 142 6816
= 6817 1
* 1 3042
+ 6819 127
* 615 163
+ 142 6821
= 1 6822
= 6822 1
+ 127 6819
= 143 3425
spec 15 127 1813
spec 6826 6819 6827
= 6822 143
= 6821 1
* 608 4339
* 615 4453
= 6832 1
* 1 3049
* 5 6808
= 6835 59
* 1 615
= 2036 6837
spec 66 608 1813
spec 6838 17 6839
refl 6834
law 6841
subst 6836 3049 3042 6840 6842
* 3015 17
* 5 615
* 6845 1
* 5 2036
= 6846 6847
spec 85 608 4848
spec 6848 17 6849
* 2027 17
* 3060 127
= 6852 3017
spec 6838 1 6839
refl 6851
law 6855
subst 6853 2027 3015 6854 6856
= 1 6852
* 5373 1
* 786 59
= 6859 6860
all 6861
spec 86 608 1813
spec 6862 1 6863
spec 3063 17 6864
subst 6858 6851 6831 6865 6856
subst 6833 6851 6844 6857 6866
subst 6833 6844 6834 6850 6867
subst 6833 6834 6819 6843 6868
= 6821 2036
refl 3058
law 6871
subst 6870 70 4339 4343 6872
subst 6830 6831 6819 6869 6873
refl 6802
law 6875
subst 6829 3058 6819 6874 6876
subst 6824 6825 6820 6828 6877
subst 6823 6802 6820 6878 6876
= 6817 143
= 6816 1
* 127 615
* 6882 5
= 6883 1
* 17 3015
* 127 6845
= 6886 1
* 4339 608
spec 4876 608 4877
* 70 608
* 163 615
= 6891 6837
refl 6890
law 6893
subst 6892 70 4339 4343 6894
= 1 6891
spec 3010 608 4887
subst 6896 6890 6885 6897 6894
subst 6887 6890 6888 6895 6898
subst 6887 6888 6819 6889 6899
* 127 3060
= 6901 353
refl 3044
law 6903
subst 6902 2027 3015 6854 6904
* 6882 1
* 127 2036
= 6906 6907
spec 4885 608 4886
spec 6908 1 6909
subst 6884 3044 6885 6905 6910
subst 6884 6885 6819 6900 6911
= 6816 64
refl 3057
law 6914
subst 6913 3049 3042 6840 6915
subst 6881 3043 6819 6912 6916
refl 6815
law 6918
subst 6880 3057 6819 6917 6919
subst 6818 6825 6820 6828 6920
subst 6818 6820 6802 6879 6921
+ 142 64
= 5342 6923
= 1 6808
refl 3049
law 6926
subst 6925 3049 464 1813 6927
refl 1174
law 6929
subst 6924 464 3049 6928 6930
subst 6814 6815 6802 6922 6931
subst 6813 1174 6802 6932 1813
+ 464 4339
= 6810 6934
refl 6807
law 6936
subst 6935 3049 464 1813 6937
subst 6811 1172 6802 6933 6938
* 5 3042
+ 6940 142
= 1 6810
+ 142 6940
= 4002 3430
spec 15 142 1813
spec 6944 6940 6945
= 6810 4002
= 6809 1
* 3042 5
* 6882 17
= 6950 1
* 5 608
* 17 6952
* 17 615
* 127 6954
= 6955 1
* 3003 608
spec 3007 608 3013
* 69 608
* 448 615
= 6960 6837
refl 6959
law 6962
subst 6961 69 3003 3020 6963
= 1 6960
= 1400 4825
spec 4885 5 4886
spec 6966 608 6967
subst 6965 6959 6953 6968 6963
subst 6956 6959 6957 6964 6969
subst 6956 6957 6940 6958 6970
* 17 4573
* 615 17
* 127 6973
= 6974 353
spec 6838 5 6839
refl 6972
law 6977
subst 6975 4573 6952 6976 6978
spec 6908 5 6909
subst 6951 6972 6953 6979 6980
subst 6951 6953 6940 6971 6981
= 6809 4339
refl 6806
law 6984
subst 6983 3049 3042 6840 6985
subst 6948 6949 6940 6982 6986
subst 6947 6806 6940 6987 6937
subst 6811 6943 6941 6946 6988
subst 6942 6807 6941 6989 6937
= 6794 4002
= 6793 1
* 608 3003
* 615 1446
= 6994 1
* 5 3049
* 17 6808
= 6997 70
refl 6996
law 6999
subst 6998 3049 3042 6840 7000
* 6952 17
* 6954 1
* 17 2036
= 7003 7004
spec 3011 608 3012
spec 7005 17 7006
* 4573 17
* 6973 127
= 7009 3017
refl 7008
law 7011
subst 7010 4573 6952 6976 7012
= 1 7009
* 6973 1
* 615 70
= 7015 7016
spec 6862 5 6863
spec 7017 17 7018
subst 7014 7008 6993 7019 7012
subst 6995 7008 7002 7013 7020
subst 6995 7002 6996 7007 7021
subst 6995 6996 6940 7001 7022
= 6793 2036
refl 6800
law 7025
subst 7024 69 3003 3020 7026
subst 6992 6993 6940 7023 7027
refl 6801
law 7029
subst 6991 6800 6940 7028 7030
subst 6805 6943 6941 6946 7031
subst 6805 6941 6807 6990 7032
subst 6805 6807 6802 6939 7033
mp 6803 6804 7034
intro 7035
mp 6798 6799 7036
intro 7037
mp 6792 1813 7038
intro 7039
gen 7040
mp 1177 1813 7041
intro 7042
dne 7043
mp 6783 1813 7044
intro 7045
gen 7046
mp 1180 1813 7047
intro 7048
dne 7049
mp 6775 1813 7050
intro 7051
gen 7052
mp 1230 1813 7053
intro 7054
dne 7055
intro 7056
intro 7057
gen 7058
gen 7059
gen 7060
gen 7061
mp 1237 6767 7062
intro 7063
spec 5348 1 1813
= 1207 1205
spec 5336 5 1813
+ 142 3029
= 1 7068
refl 1205
law 7070
subst 7069 1205 1207 1813 7071
mp 7066 7067 7072
intro 7073
mp 5338 7065 7074
intro 7075
mp 5350 1813 7076
intro 7077
gen 7078
mp 1210 1813 7079
intro 7080
dne 7081
mp 5341 1813 7082
intro 7083
gen 7084
mp 1213 1813 7085
intro 7086
dne 7087
intro 7088
gen 7089
gen 7090
gen 7091
mp 1227 7064 7092
intro 7093
= 6471 6768
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
= 6656 6776
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
+ 615 5373
= 7109 6785
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
* 819 5
+ 786 7117
+ 608 1868
= 7118 7119
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
* 786 148
+ 615 7127
= 7128 6785
imp 7129 89
all 7130
imp 7131 89
spec 7124 150 1813
* 615 150
+ 608 7134
* 615 25
+ 142 7136
= 7135 7137
spec 7130 25 1813
= 7128 1
+ 608 6808
+ 7141 3060
* 786 142
+ 615 7143
* 786 17
+ 7144 7145
= 7146 1
+ 464 6973
+ 7148 3060
+ 608 5848
+ 7150 7145
= 7151 1
+ 5353 6973
+ 608 7145
+ 7154 5848
= 7155 1
+ 6776 6973
+ 464 5373
+ 7158 5848
= 7159 1
+ 6954 142
+ 6837 7161
* 786 150
+ 464 7163
= 1 7164
= 7164 1
+ 6837 6954
+ 142 7167
* 5 786
* 127 786
+ 7169 7170
+ 464 7171
= 7172 1
+ 142 6954
+ 6837 7174
+ 464 7170
+ 7169 7176
+ 7169 1
= 7177 7178
spec 6944 6954 6945
refl 7175
law 7181
subst 7179 7174 7161 7180 7182
+ 464 7178
+ 7169 4002
= 7184 7185
+ 608 8
+ 5 1552
= 7187 7188
all 7189
spec 34 142 1813
spec 7190 6837 7191
spec 7186 6954 7192
subst 7173 7175 7162 7183 7193
= 7164 4002
= 7163 1
* 615 42
+ 5 127
* 786 7198
= 7199 1
+ 2036 6973
+ 5373 5848
= 7202 1
+ 6837 6973
+ 7169 5848
= 7205 7178
* 1 786
= 5375 7207
spec 66 615 1813
spec 7208 17 7209
refl 7204
law 7211
subst 7206 6973 6954 7210 7212
+ 1 5848
= 7202 7214
spec 7208 1 7209
refl 7201
law 7217
subst 7215 2036 6837 7216 7218
subst 7203 7204 7167 7213 7219
* 786 8
+ 5373 5375
= 7221 7222
* 819 8
+ 7117 1868
= 7224 7225
all 7226
spec 74 615 1813
spec 7227 1 7228
spec 7223 17 7229
subst 7200 7201 7167 7220 7230
= 7163 5375
+ 1 127
= 128 7233
spec 15 17 1813
spec 7234 1 7235
refl 7136
law 7237
subst 7232 25 42 7236 7238
subst 7196 7197 7167 7231 7239
refl 7137
law 7241
subst 7195 7136 7167 7240 7242
subst 7166 7168 7162 7194 7243
subst 7165 7137 7162 7244 7242
+ 6837 142
+ 7246 6954
+ 7169 464
+ 7248 7170
= 7249 1
+ 7248 1
= 7251 7185
* 17 819
+ 7253 5
+ 7254 1
+ 7253 8
= 7255 7256
all 7257
spec 23 6837 1813
spec 7258 142 7259
spec 7252 6954 7260
subst 7250 7175 7162 7183 7261
+ 7246 6973
+ 7248 5848
= 7264 7251
refl 7263
law 7266
subst 7265 6973 6954 7210 7267
= 7159 7214
= 7158 1
+ 142 6837
spec 6944 6837 6945
= 7158 4002
refl 6776
law 7274
subst 7273 2036 6837 7216 7275
subst 7270 7271 7246 7272 7276
refl 7157
law 7278
subst 7269 6776 7246 7277 7279
subst 7160 7263 7247 7268 7280
subst 7160 7247 7162 7262 7281
subst 7160 7162 7137 7245 7282
= 7155 7214
refl 7153
law 7285
subst 7284 5353 6776 1813 7286
subst 7156 7157 7137 7283 7287
+ 6954 464
+ 6845 7289
= 1 7155
+ 6845 464
+ 7292 6954
* 17 786
+ 7294 608
+ 7295 7170
= 7296 1
+ 464 6954
+ 6845 7298
+ 608 7170
+ 7294 7300
+ 7294 1
= 7301 7302
+ 1 608
= 1552 7304
spec 15 464 1813
spec 7305 6954 7306
refl 7299
law 7308
subst 7303 7298 7289 7307 7309
+ 7295 1
+ 7294 1552
= 7311 7312
* 127 819
+ 7314 5
+ 7315 1
+ 7314 8
= 7316 7317
all 7318
spec 23 6845 1813
spec 7319 464 7320
spec 7313 6954 7321
subst 7297 7299 7290 7310 7322
+ 7292 6973
+ 7295 5848
= 7325 7311
refl 7324
law 7327
subst 7326 6973 6954 7210 7328
= 7154 1
+ 464 6845
spec 7305 6845 7306
= 7154 1552
spec 7208 5 7209
refl 5353
law 7335
subst 7333 3060 6845 7334 7336
subst 7330 7331 7292 7332 7337
subst 7284 5353 7292 7338 7286
subst 7156 7324 7293 7329 7339
subst 7156 7293 7290 7323 7340
subst 7291 7153 7290 7341 7286
+ 7289 6845
+ 7170 608
+ 7344 7294
= 7345 1
+ 6954 7292
+ 7170 7302
+ 7170 1
+ 7294 7349
= 7348 7350
* 142 819
+ 7352 8
+ 7352 1
+ 5 7354
= 7353 7355
all 7356
spec 34 6954 1813
spec 7357 6845 7358
spec 7351 464 7359
+ 6954 7331
+ 608 7294
+ 7170 7362
= 7363 7349
refl 7361
law 7365
subst 7364 7331 7292 7332 7366
+ 7344 1
+ 7170 1552
= 7368 7369
+ 7352 5
+ 7371 1
= 7372 7353
all 7373
spec 23 6954 1813
spec 7374 464 7375
spec 7370 6845 7376
subst 7346 7361 7347 7367 7377
subst 7346 7347 7290 7360 7378
+ 7289 3060
+ 7344 7145
= 7381 7368
refl 7380
law 7383
subst 7382 3060 6845 7334 7384
+ 1 7145
= 7151 7386
= 7150 1
= 7150 1552
refl 7148
law 7390
subst 7389 6973 6954 7210 7391
subst 7388 7298 7289 7307 7392
refl 7149
law 7394
subst 7387 7148 7289 7393 7395
subst 7152 7380 7343 7385 7396
subst 7152 7343 7290 7379 7397
subst 7152 7290 7153 7342 7398
subst 7152 7153 7137 7288 7399
= 7146 7386
refl 7142
law 7402
subst 7401 7141 7148 1813 7403
subst 7147 7149 7137 7400 7404
+ 6882 608
+ 6845 7406
= 1 7146
+ 7406 6845
* 142 786
+ 7410 615
+ 7411 7294
= 7412 1
+ 6845 608
+ 6882 7414
+ 7410 7302
+ 7410 1
+ 7294 7417
= 7416 7418
* 464 819
+ 7420 8
+ 7420 1
+ 5 7422
= 7421 7423
all 7424
spec 34 6882 1813
spec 7425 6845 7426
spec 7419 608 7427
+ 608 6845
+ 6882 7429
+ 615 7294
+ 7410 7431
= 7432 7417
+ 1 615
= 2980 7434
spec 15 608 1813
spec 7435 6845 7436
refl 7430
law 7438
subst 7433 7429 7414 7437 7439
+ 7411 1
+ 7410 2980
= 7441 7442
+ 7420 5
+ 7444 1
= 7445 7421
all 7446
spec 23 6882 1813
spec 7447 608 7448
spec 7443 6845 7449
subst 7413 7430 7415 7440 7450
subst 7413 7415 7407 7428 7451
+ 7406 3060
+ 7411 7145
= 7454 7441
refl 7453
law 7456
subst 7455 3060 6845 7334 7457
= 7144 1
+ 608 6882
spec 7435 6882 7436
= 7144 2980
spec 7208 127 7209
refl 7141
law 7464
subst 7462 6808 6882 7463 7465
subst 7459 7460 7406 7461 7466
subst 7401 7141 7406 7467 7403
subst 7147 7453 7409 7458 7468
subst 7147 7409 7407 7452 7469
subst 7408 7142 7407 7470 7403
+ 6845 6882
+ 608 7472
+ 7294 7410
+ 615 7474
= 7475 1
+ 6845 7460
+ 615 7410
+ 7294 7478
= 7479 7302
refl 7477
law 7481
subst 7480 7460 7406 7461 7482
+ 615 7302
+ 7294 2980
= 7484 7485
+ 786 8
+ 5 2126
= 7487 7488
all 7489
spec 34 608 1813
spec 7490 6845 7491
spec 7486 6882 7492
subst 7476 7477 7407 7483 7493
= 7128 2980
= 7127 1
* 615 7198
+ 17 142
* 786 7498
= 7499 1
+ 3060 6808
+ 7145 7143
= 7502 1
+ 6845 6808
+ 7294 7143
= 7505 7302
refl 7504
law 7507
subst 7506 6808 6882 7463 7508
+ 1 7143
= 7502 7510
refl 7501
law 7512
subst 7511 3060 6845 7334 7513
subst 7503 7504 7472 7509 7514
* 786 25
+ 7145 5375
= 7516 7517
spec 7227 5 7228
spec 7518 127 7519
subst 7500 7501 7472 7515 7520
= 7127 5375
spec 6826 5 6827
refl 7134
law 7524
subst 7522 150 7198 7523 7525
subst 7496 7497 7472 7521 7526
refl 7135
law 7528
subst 7495 7134 7472 7527 7529
subst 7140 7473 7407 7494 7530
subst 7140 7407 7142 7471 7531
subst 7140 7142 7137 7405 7532
mp 7138 7139 7533
intro 7534
mp 7132 7133 7535
intro 7536
mp 7126 1813 7537
intro 7538
gen 7539
mp 6779 1813 7540
intro 7541
dne 7542
mp 7116 1813 7543
intro 7544
gen 7545
mp 6782 1813 7546
intro 7547
dne 7548
mp 7108 1813 7549
intro 7550
gen 7551
mp 1177 1813 7552
intro 7553
dne 7554
mp 7101 1813 7555
intro 7556
gen 7557
mp 1180 1813 7558
intro 7559
dne 7560
intro 7561
intro 7562
gen 7563
gen 7564
gen 7565
gen 7566
mp 1203 7094 7567
intro 7568
+ 127 161
= 1206 7570
imp 7571 89
all 7572
imp 7573 89
= 1206 161
imp 7575 89
all 7576
imp 7577 89
+ 142 5
= 1173 7579
imp 7580 89
all 7581
imp 7582 89
= 1173 142
imp 7584 89
all 7585
imp 7586 89
imp 7583 7587
imp 4034 7588
= 2027 5
imp 7590 89
all 7591
imp 7592 89
= 2027 18
imp 7594 89
all 7595
imp 7596 89
= 2027 17
imp 7598 89
all 7599
imp 7600 89
imp 7597 7601
imp 7593 7602
all 7603
spec 1157 127 1813
spec 7604 17 7605
spec 7589 163 7606
= 163 163
spec 7576 5 1813
refl 163
law 7610
mp 7608 7609 7611
intro 7612
mp 7578 7607 7613
= 353 1159
spec 7572 1 1813
= 1204 1
= 1 7570
refl 1159
law 7619
subst 7618 1159 1160 1813 7620
+ 0 1204
= 1 7622
= 7622 1
+ 0 3017
spec 3 3017 1813
= 7622 2
refl 1160
law 7628
subst 7627 353 3017 4854 7629
subst 7624 7625 3017 7626 7630
subst 7623 1160 3017 7631 7629
subst 7617 3017 1160 7632 4854
subst 7617 1160 1159 7621 7633
mp 7615 7616 7634
intro 7635
mp 7574 7614 7636
mp 1231 1813 7637
intro 7638
gen 7639
mp 1163 1813 7640
intro 7641
dne 7642
mp 357 1813 7643
intro 7644
gen 7645
mp 1166 1813 7646
intro 7647
dne 7648
intro 7649
gen 7650
gen 7651
mp 1170 7569 7652
intro 7653
+ 5 17
= 353 7655
imp 7656 89
all 7657
imp 7658 89
= 1206 18
imp 7660 89
all 7661
imp 7662 89
imp 7663 4030
imp 4927 7664
= 1173 18
imp 7666 89
all 7667
imp 7668 89
imp 7669 4034
imp 4510 7670
all 7671
spec 1152 17 1813
spec 7672 1 7673
spec 7665 5 7674
mp 1148 7675 1813
spec 5639 1 5640
subst 4030 8 13 7677 1813
mp 7659 7676 7678
intro 7679
intro 7680
gen 7681
gen 7682
gen 7683
mp 1158 7654 7684
intro 7685
+ 127 17
= 1206 7687
imp 7688 89
all 7689
+ 142 127
+ 7691 1
= 7692 142
imp 7693 89
all 7694
imp 7695 89
spec 102 142 1813
subst 7593 0 17 6353 7697
intro 7698
= 128 0
imp 7700 89
all 7701
imp 7702 89
spec 1053 17 1813
+ 127 142
+ 7705 1
+ 0 142
= 7706 7707
imp 7708 89
all 7709
imp 7710 89
+ 7579 1
+ 0 5
= 7712 7713
imp 7714 89
all 7715
imp 7716 89
= 143 0
imp 7718 89
all 7719
imp 7720 89
imp 7717 7721
+ 571 1
= 7723 18
imp 7724 89
all 7725
imp 7726 89
= 4002 17
imp 7728 89
all 7729
imp 7730 89
imp 7727 7731
all 7732
spec 181 17 1813
spec 7733 0 7734
spec 7722 127 7735
= 7692 7707
imp 7737 89
all 7738
imp 7739 89
= 7706 7691
imp 7741 89
all 7742
imp 7743 89
+ 142 464
+ 7745 1
+ 464 142
= 7746 7747
imp 7748 89
all 7749
imp 7750 89
+ 7747 1
= 7752 5
imp 7753 89
all 7754
imp 7755 89
= 7746 5
imp 7757 89
all 7758
imp 7759 89
imp 7756 7760
imp 7751 7761
+ 0 127
+ 464 608
+ 7764 1
= 7765 17
imp 7766 89
all 7767
imp 7768 89
= 7765 5
imp 7770 89
all 7771
imp 7772 89
imp 123 7773
imp 7769 7774
all 7775
+ 17 127
spec 140 7777 1813
spec 7776 7687 7778
spec 7762 7763 7779
= 7777 7687
= 7705 1
imp 7782 7760
spec 125 7777 1813
spec 7783 7687 7784
= 1 7691
spec 6826 17 6827
refl 7687
law 7788
subst 7786 7687 7777 7787 7789
mp 7781 7785 7790
mp 7744 7780 7791
= 143 7707
imp 7793 89
all 7794
imp 7795 89
= 7752 464
imp 7797 89
all 7798
imp 7799 89
imp 4010 7756
imp 7800 7801
+ 608 464
+ 7803 1
= 7804 17
imp 7805 89
all 7806
imp 7807 89
= 7804 5
imp 7809 89
all 7810
imp 7811 89
imp 123 7812
imp 7808 7813
all 7814
spec 140 7687 1813
spec 7815 127 7816
spec 7802 7763 7817
mp 7696 7818 1813
= 127 7763
imp 3820 4010
spec 125 127 1813
spec 7821 7763 7822
= 1 7707
spec 3 127 1813
refl 7763
law 7826
subst 7824 7763 127 7825 7827
mp 7820 7823 7828
mp 7796 7819 7829
mp 7740 7792 7830
mp 7711 7736 7831
mp 7703 7704 7832
mp 1079 7699 7833
intro 7834
= 5784 142
imp 7836 89
all 7837
imp 7838 89
= 7692 1171
imp 7840 89
all 7841
imp 7842 89
= 7752 3049
imp 7844 89
all 7845
imp 7846 89
+ 3049 1
= 7848 5
imp 7849 89
all 7850
imp 7851 89
imp 7852 7756
imp 7847 7853
spec 7815 1206 7816
spec 7854 127 7855
= 7687 1206
= 7691 1
imp 7858 7756
spec 125 7687 1813
spec 7859 1206 7860
= 1 1171
refl 1206
law 7863
subst 7862 1206 7687 1813 7864
mp 7857 7861 7865
mp 7843 7856 7866
= 5569 142
imp 7868 89
all 7869
imp 7870 89
= 5784 3029
imp 7872 89
all 7873
imp 7874 89
= 7848 3031
imp 7876 89
all 7877
imp 7878 89
+ 3031 1
= 7880 5
imp 7881 89
all 7882
imp 7883 89
imp 7884 7852
imp 7879 7885
+ 6808 1
= 7887 17
imp 7888 89
all 7889
imp 7890 89
= 7887 5
imp 7892 89
all 7893
imp 7894 89
imp 123 7895
imp 7891 7896
all 7897
spec 140 1206 1813
spec 7898 1204 7899
spec 7886 127 7900
= 4002 464
imp 7902 89
all 7903
imp 7904 89
= 1552 608
imp 7906 89
all 7907
imp 7908 89
= 7848 4573
imp 7910 89
all 7911
imp 7912 89
imp 123 7913
imp 7909 7914
= 2980 615
imp 7916 89
all 7917
imp 7918 89
+ 6973 1
= 7920 3060
imp 7921 89
all 7922
imp 7923 89
imp 123 7924
imp 7919 7925
all 7926
= 2126 127
imp 7928 89
all 7929
imp 7930 89
+ 7145 1
= 7932 163
imp 7933 89
all 7934
imp 7935 89
imp 123 7936
imp 7931 7937
all 7938
all 7939
spec 172 142 1813
spec 7940 142 7941
spec 7927 1 7942
spec 7915 5 7943
spec 107 142 1813
mp 7905 7944 7945
imp 387 379
spec 221 5 1813
spec 7947 1 7948
mp 215 7949 1813
mp 219 7946 7950
mp 7875 7901 7951
= 1204 127
= 3029 1
imp 7954 7884
spec 125 1204 1813
spec 7955 127 7956
mp 7953 7957 1813
mp 7871 7952 7958
mp 7839 7867 7959
mp 7696 7835 7960
mp 4931 1813 7961
intro 7962
spec 2029 1 1813
= 5334 7691
+ 1 4573
= 7966 3425
= 4573 142
imp 7967 7968
+ 1 6973
= 7970 13
= 6973 5
imp 7971 7972
all 7973
spec 46 1173 1813
spec 7974 127 7975
spec 7969 142 7976
= 6471 1
+ 3029 1173
+ 3031 4573
= 7980 1
* 464 25
* 608 150
= 7983 1
= 7983 2027
refl 7982
law 7986
subst 7985 25 5 1813 7987
subst 7984 1171 7691 1813 7988
= 1 7983
* 608 128
+ 3031 2027
= 7991 7992
* 615 8
+ 3060 2036
= 7994 7995
all 7996
spec 74 464 1813
spec 7997 17 7998
spec 7993 1 7999
subst 7990 7982 7979 8000 7987
subst 7981 7982 7691 7989 8001
= 6471 7966
= 1 3031
refl 3029
law 8005
subst 8004 3029 142 1813 8006
refl 5334
law 8008
subst 8003 142 3029 8007 8009
subst 7978 7979 7691 8002 8010
mp 7965 7977 8011
mp 4928 7964 8012
intro 8013
mp 2031 1813 8014
intro 8015
gen 8016
mp 122 1813 8017
intro 8018
dne 8019
mp 4931 1813 8020
intro 8021
mp 215 7963 8022
intro 8023
dne 8024
mp 4931 1813 8025
intro 8026
gen 8027
mp 7690 1813 8028
intro 8029
dne 8030
mp 4927 1813 8031
intro 8032
gen 8033
mp 356 1813 8034
intro 8035
dne 8036
intro 8037
intro 8038
gen 8039
gen 8040
gen 8041
mp 1153 7686 8042
intro 8043
mp 1124 1813 1813
intro 8045
intro 8046
mp 1126 1813 8047
intro 8048
dne 8049
mp 383 1813 1813
intro 8051
intro 8052
mp 1123 8050 8053
intro 8054
dne 8055
mp 383 1813 8056
mp 1126 1813 6522
intro 8058
dne 8059
mp 512 1813 8060
imp 593 512
imp 468 8062
all 8063
imp 8064 89
imp 4235 8065
imp 8066 89
imp 8067 89
imp 4357 8068
mp 8067 1813 1813
intro 8070
intro 8071
mp 8069 1813 8072
intro 8073
dne 8074
mp 8064 1813 1813
intro 8076
intro 8077
mp 8066 8075 8078
intro 8079
dne 8080
spec 8063 1 8081
mp 593 8082 1813
mp 512 8083 1813
intro 8084
intro 8085
gen 8086
mp 1130 8061 8087
intro 8088
mp 1133 8057 8089
intro 8090
intro 8091
gen 8092
gen 8093
gen 8094
mp 1140 8044 8095
intro 8096
imp 1093 89
all 8098
imp 8099 89
imp 5561 89
all 8101
imp 8102 89
spec 8101 1 1813
imp 1273 5561
imp 1314 5592
all 8106
imp 5687 5618
all 8108
all 8109
spec 1097 127 1813
spec 8110 17 8111
spec 8107 5 8112
spec 8105 1 8113
mp 1069 8114 1813
mp 1093 8104 8115
intro 8116
mp 8103 1813 8117
intro 8118
gen 8119
mp 1071 1813 8120
intro 8121
dne 8122
mp 8100 1813 8123
intro 8124
gen 8125
mp 1074 6255 8126
intro 8127
dne 8128
mp 1116 1813 8129
intro 8130
= 5 5
imp 206 8132
+ 59 17
= 8134 17
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
imp 201 8139
imp 8140 89
imp 344 8141
imp 8142 89
imp 8133 8143
imp 8144 89
spec 1114 5 1813
intro 4677
mp 8133 1813 8147
mp 8142 8148 6322
intro 8149
mp 8145 8146 8150
intro 8151
mp 1116 1813 8152
intro 8153
mp 207 8131 8154
intro 8155
dne 8156
gen 8157
gen 8158
mp 1118 8097 8159
intro 8160
mp 1081 1813 6357
mp 519 1813 6350
spec 1084 5 1813
mp 1068 1813 5702
intro 8165
dne 8166
mp 1066 8164 8167
intro 8168
mp 1086 8163 8169
intro 8170
intro 8171
mp 1090 8162 8172
intro 8173
intro 8174
gen 8175
gen 8176
gen 8177
gen 8178
mp 1098 8161 8179
intro 8180
spec 437 1 1813
mp 344 8182 1813
imp 5468 89
all 8184
imp 8185 89
imp 5481 89
all 8187
imp 8188 89
subst 1100 5 208 1813 4677
= 7 183
imp 8191 89
all 8192
imp 8193 89
+ 1039 5
= 8195 142
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
imp 8194 8200
imp 8201 89
imp 8202 89
all 8203
spec 415 1 1813
spec 414 17 8205
+ 3396 1
= 8207 464
imp 8208 89
imp 5089 8209
imp 8210 89
imp 8211 89
all 8212
imp 8213 89
imp 8214 89
all 8215
imp 8216 89
= 7 659
imp 8218 89
all 8219
imp 8220 89
+ 664 1
= 8222 608
imp 8223 89
imp 8221 8224
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
spec 8230 1 1813
imp 682 8197
imp 8234 89
spec 8212 5 1813
mp 682 1813 1813
mp 8196 8237 1813
intro 8238
mp 8235 8236 8239
intro 8240
mp 8214 8233 8241
intro 8242
mp 8232 1813 8243
intro 8244
gen 8245
mp 8198 1813 8246
intro 8247
dne 8248
intro 8249
mp 8199 1813 1813
intro 8251
intro 8252
mp 8201 1813 8253
intro 8254
dne 8255
mp 8199 8250 8256
intro 8257
mp 8194 1813 1813
intro 8259
intro 8260
mp 8201 1813 8261
intro 8262
dne 8263
mp 8194 8258 8264
intro 8265
mp 8202 8266 1813
mp 8217 1813 8267
intro 8268
gen 8269
mp 8204 8206 8270
intro 8271
dne 8272
subst 8189 208 5 8190 8273
mp 8186 1813 8274
intro 8275
gen 8276
mp 211 8183 8277
intro 8278
dne 8279
intro 8280
gen 8281
gen 8282
mp 1078 8181 8283
intro 8284
mp 102 1813 4684
spec 92 1 1813
mp 92 1813 8287
intro 1813
intro 8289
gen 8290
mp 1057 8288 8291
intro 8292
mp 1060 8286 8293
intro 8294
gen 8295
mp 1064 8285 8296
intro 8297
spec 229 1 1813
spec 228 0 8299
mp 1052 8300 1813
mp 112 8301 6249
intro 8302
gen 8303
mp 1054 8298 8304
intro 8305
imp 3671 89
= 127 667
imp 8308 89
imp 3730 8309
imp 8310 89
imp 8311 89
all 8312
imp 8313 89
s 3821
= 7 8315
imp 8316 89
all 8317
imp 8318 89
* 1 8315
+ 8320 5
= 127 8321
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
imp 8319 8326
imp 8327 89
imp 8328 89
all 8329
= 464 288
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
imp 286 8335
imp 8336 89
imp 8337 89
all 8338
imp 8339 89
all 8340
spec 435 5 1813
spec 8341 1 8342
spec 433 127 8343
= 142 3807
imp 8345 89
imp 1850 8346
imp 8347 89
imp 8348 89
all 8349
imp 8350 89
spec 8349 1 1813
= 142 269
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
imp 267 8357
imp 8358 89
= 608 288
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
imp 286 8364
imp 8365 89
= 608 307
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
imp 305 8371
imp 8372 89
imp 8366 8373
imp 1638 8374
all 8375
all 8376
= 184 1643
imp 8378 89
all 8379
imp 8380 89
+ 1648 17
= 142 8382
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
imp 8381 8387
imp 8388 89
imp 8389 89
imp 8377 8390
imp 8391 89
imp 8392 89
imp 8359 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
spec 3728 17 1813
* 51 17
s 8400
= 261 8401
imp 8402 89
all 8403
imp 8404 89
* 1 8401
+ 8406 51
= 127 8407
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
imp 8405 8412
imp 8413 89
* 299 142
s 8415
= 298 8416
imp 8417 89
all 8418
imp 8419 89
* 1 8416
+ 8421 296
= 464 8422
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
imp 8420 8427
imp 8428 89
imp 843 8429
imp 1008 8430
all 8431
all 8432
imp 8433 8329
imp 8434 89
imp 8435 89
imp 8414 8436
imp 8437 89
spec 8396 5 1813
mp 8414 1813 1813
= 761 1744
imp 8441 89
all 8442
imp 8443 89
= 7 480
imp 8445 89
all 8446
imp 8447 89
* 1 480
+ 8449 5
= 608 8450
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
imp 8448 8455
imp 8456 89
+ 3397 1
s 398
* 8459 464
s 8460
= 8458 8461
imp 8462 89
all 8463
imp 8464 89
* 1 8461
+ 8466 3396
= 608 8467
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
imp 8465 8472
imp 8473 89
imp 8457 8474
imp 8444 8475
* 299 608
s 8477
= 298 8478
imp 8479 89
all 8480
imp 8481 89
* 1 8478
+ 8483 296
= 615 8484
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
imp 8482 8489
imp 8490 89
imp 624 8491
imp 3775 8492
all 8493
spec 8494 5 1813
spec 8476 1 8495
= 2980 1544
imp 8497 89
all 8498
imp 8499 89
= 2126 5
imp 8501 89
all 8502
imp 8503 89
imp 8504 5105
imp 5821 8505
= 658 17
imp 8507 89
all 8508
imp 8509 89
imp 123 5985
imp 8510 8511
all 8512
spec 140 6 1813
spec 8513 608 8514
spec 8506 869 8515
mp 1008 8516 1813
spec 117 608 1813
mp 8500 8517 8518
mp 3562 8496 8519
mp 843 8520 1813
intro 8521
intro 8522
gen 8523
gen 8524
mp 8433 1813 8525
mp 8328 8526 1813
intro 8527
mp 8435 8440 8528
intro 8529
mp 8438 8439 8530
intro 8531
mp 8398 8399 8532
intro 8533
mp 3730 1813 8534
+ 1013 1
* 3566 17
s 8537
= 8536 8538
imp 8539 89
all 8540
imp 8541 89
* 1 8538
+ 8543 1012
= 127 8544
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
imp 8542 8549
imp 8550 89
= 658 8538
imp 8552 89
all 8553
imp 8554 89
+ 8543 142
= 127 8556
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
imp 8555 8561
imp 8562 89
* 3679 127
s 8564
= 1568 8565
imp 8566 89
all 8567
imp 8568 89
* 1 8565
+ 8570 464
= 142 8571
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
imp 8569 8576
imp 8577 89
= 7 8565
imp 8579 89
all 8580
imp 8581 89
+ 8570 5
= 142 8583
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
imp 8582 8588
imp 8589 89
imp 8590 3820
imp 8578 8591
* 3779 142
s 8593
= 184 8594
imp 8595 89
all 8596
imp 8597 89
* 1 8594
+ 8599 17
= 464 8600
imp 8601 89
all 8602
imp 8603 89
imp 8604 89
imp 8598 8605
imp 8606 89
= 7 8594
imp 8608 89
all 8609
imp 8610 89
+ 8599 5
= 464 8612
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
imp 8611 8617
imp 8618 89
imp 8619 119
imp 8607 8620
all 8621
= 184 480
imp 8623 89
all 8624
imp 8625 89
+ 8449 17
= 608 8627
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
imp 8626 8632
imp 8633 89
imp 8457 119
imp 8634 8635
all 8636
all 8637
= 615 558
imp 8639 89
all 8640
imp 8641 89
imp 8642 89
imp 556 8643
imp 8644 89
= 615 713
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
imp 712 8650
imp 8651 89
imp 8652 119
imp 8645 8653
all 8654
all 8655
all 8656
spec 726 17 1813
spec 8657 5 8658
spec 8638 657 8659
spec 8622 127 8660
spec 8592 667 8661
mp 8563 8662 1813
= 1568 659
imp 8664 89
all 8665
imp 8666 89
= 1923 869
imp 8668 89
all 8669
imp 8670 89
* 869 127
s 8672
= 7 8673
imp 8674 89
all 8675
imp 8676 89
* 1 8673
+ 8678 5
= 142 8679
imp 8680 89
all 8681
imp 8682 89
imp 8683 89
imp 8677 8684
imp 8685 89
+ 1643 1
= 8687 8565
imp 8688 89
all 8689
imp 8690 89
+ 8570 1642
= 142 8692
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
imp 8691 8697
imp 8698 89
imp 8686 8699
imp 8671 8700
imp 3562 8430
all 8702
spec 8703 142 1813
spec 8701 1 8704
spec 107 657 1813
mp 8667 8705 8706
mp 8328 8707 1813
mp 8551 8663 8708
mp 8308 8535 8709
intro 8710
mp 8311 8352 8711
intro 8712
mp 8351 1813 8713
intro 8714
gen 8715
mp 8330 8344 8716
intro 8717
dne 8718
intro 8719
mp 992 1813 1813
intro 8721
intro 8722
mp 994 1813 8723
intro 8724
dne 8725
mp 992 8720 8726
intro 8727
mp 876 1813 1813
intro 8729
intro 8730
mp 994 1813 8731
intro 8732
dne 8733
mp 876 8728 8734
intro 8735
mp 995 1813 1813
intro 8737
intro 8738
mp 997 1813 8739
intro 8740
dne 8741
mp 995 8736 8742
intro 8743
mp 276 1813 1813
intro 8745
intro 8746
mp 997 1813 8747
intro 8748
dne 8749
mp 276 8744 8750
intro 8751
mp 998 8752 1813
mp 8314 1813 8753
intro 8754
gen 8755
mp 1000 1813 8756
intro 8757
dne 8758
mp 8307 1813 8759
intro 8760
gen 8761
mp 1003 1813 8762
intro 8763
dne 8764
intro 8765
gen 8766
gen 8767
mp 1049 8306 8768
intro 8769
= 5 51
= 17 51
= 658 8401
imp 8773 89
all 8774
imp 8775 89
+ 8406 142
= 127 8777
imp 8778 89
all 8779
imp 8780 89
imp 8781 89
imp 8776 8782
imp 8783 89
= 7 8401
imp 8785 89
all 8786
imp 8787 89
+ 8406 5
= 127 8789
imp 8790 89
all 8791
imp 8792 89
imp 8793 89
imp 8788 8794
imp 8795 89
imp 8796 5767
imp 8784 8797
* 51 127
s 8799
= 184 8800
imp 8801 89
all 8802
imp 8803 89
* 1 8800
+ 8805 17
= 142 8806
imp 8807 89
all 8808
imp 8809 89
imp 8810 89
imp 8804 8811
imp 8812 89
= 7 8800
imp 8814 89
all 8815
imp 8816 89
+ 8805 5
= 142 8818
imp 8819 89
all 8820
imp 8821 89
imp 8822 89
imp 8817 8823
imp 8824 89
imp 8825 119
imp 8813 8826
all 8827
= 608 558
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
imp 556 8833
imp 8834 89
= 608 713
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
imp 712 8840
imp 8841 89
imp 8842 119
imp 8835 8843
all 8844
all 8845
all 8846
spec 726 5 1813
spec 8847 1 8848
spec 724 0 8849
spec 8828 17 8850
spec 8798 51 8851
mp 966 8852 1813
mp 276 8853 1813
intro 8854
mp 966 1813 1813
intro 8856
intro 8857
mp 968 1813 8858
intro 8859
dne 8860
mp 966 8855 8861
intro 8862
mp 318 1813 1813
intro 8864
intro 8865
mp 968 1813 8866
intro 8867
dne 8868
mp 318 8863 8869
intro 8870
mp 969 1813 1813
intro 8872
intro 8873
mp 971 1813 8874
intro 8875
dne 8876
mp 969 8871 8877
intro 8878
mp 971 1813 8747
intro 8880
dne 8881
mp 276 8879 8882
intro 8883
mp 972 8884 1813
mp 8772 1813 8885
intro 8886
gen 8887
mp 974 1813 8888
intro 8889
dne 8890
mp 8771 1813 8891
intro 8892
gen 8893
mp 977 1813 8894
intro 8895
dne 8896
intro 8897
gen 8898
mp 980 8770 8899
intro 8900
= 51 1
imp 8902 89
imp 943 8903
spec 204 51 1813
spec 8904 1 8905
mp 943 1813 1813
intro 8907
intro 8908
mp 950 1813 8909
intro 8910
dne 8911
mp 943 8906 8912
subst 945 1 51 1813 3656
mp 8902 8913 8914
intro 8915
spec 938 1 1813
mp 936 8917 1813
mp 937 8916 8918
intro 8919
intro 8920
gen 8921
mp 954 8901 8922
intro 8923
spec 931 1 1813
spec 930 51 8925
mp 936 8926 1813
mp 97 8927 4377
intro 8928
gen 8929
mp 939 8924 8930
intro 8931
imp 379 1316
imp 136 8933
spec 229 5 1813
spec 8934 1 8935
imp 207 136
imp 1148 8937
spec 921 5 1813
spec 8938 1 8939
mp 918 8940 1813
mp 207 8941 1813
mp 123 8936 8942
spec 921 1 1813
spec 920 5 8944
mp 383 8945 1813
mp 4405 8946 1813
mp 219 8943 8947
mp 119 1813 8948
intro 8949
subst 119 0 5 4678 1813
intro 8951
= 48 17
imp 8953 89
all 8954
imp 8955 89
spec 927 5 1813
subst 512 1 0 1813 1813
mp 8956 8957 8958
mp 1099 8952 8959
subst 945 1 5 8960 3656
mp 119 1813 8961
intro 8962
mp 207 8950 8963
intro 8964
dne 8965
mp 119 1813 8966
intro 8967
subst 1316 0 1 6318 1813
intro 8969
spec 927 1 1813
subst 383 5 0 1813 1813
mp 926 8971 8972
mp 206 8970 8973
mp 119 1813 8974
intro 8975
mp 4405 8968 8976
intro 8977
dne 8978
intro 8979
intro 8980
gen 8981
gen 8982
mp 932 8932 8983
intro 8984
spec 49 1 1813
= 1 5719
refl 48
law 8988
subst 8987 48 5 1813 8989
subst 1316 48 0 8986 8990
mp 1099 1813 8991
intro 8992
gen 8993
mp 925 1813 8994
intro 8995
dne 8996
intro 8997
gen 8998
mp 928 8985 8999
intro 9000
= 5461 17
imp 9002 89
all 9003
imp 9004 89
= 128 163
imp 9006 89
all 9007
imp 9008 89
= 143 161
imp 9010 89
all 9011
imp 9012 89
= 162 5
imp 9014 89
all 9015
imp 9016 89
imp 9017 731
imp 9013 9018
imp 123 4010
imp 7731 9020
all 9021
spec 140 17 1813
spec 9022 70 9023
spec 9019 5 9024
= 143 1204
imp 9026 89
all 9027
imp 9028 89
imp 344 9029
spec 374 17 1813
spec 9030 1 9031
mp 344 9032 6254
mp 9009 9025 9033
imp 6729 9017
spec 125 70 1813
spec 9035 5 9036
mp 915 9037 1813
mp 9005 9034 9038
intro 9039
= 163 353
subst 9041 1 0 1813 4345
subst 6729 5501 0 5517 9042
subst 1316 70 0 9043 6742
mp 1099 1813 9044
intro 9045
mp 207 9040 9046
mp 132 1813 9047
intro 9048
gen 9049
mp 917 1813 9050
intro 9051
dne 9052
intro 9053
intro 9054
gen 9055
gen 9056
mp 922 9001 9057
intro 9058
imp 1004 89
all 9060
imp 9061 89
imp 913 9062
all 9063
imp 978 89
all 9065
imp 9066 89
ind 913
spec 9065 51 1813
mp 330 9069 1813
intro 9070
mp 9067 9068 9071
imp 3617 89
all 9073
imp 9074 89
spec 9073 58 1813
* 659 127
s 9077
+ 9078 1
= 9079 3568
imp 9080 89
all 9081
imp 9082 89
+ 3573 9077
= 17 9084
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
imp 9083 9089
imp 9090 89
imp 9091 89
imp 3565 9092
imp 9093 89
imp 9094 89
imp 276 9095
imp 9096 89
imp 9097 89
all 9098
imp 9099 89
imp 9100 89
all 9101
imp 9102 89
imp 1038 9103
spec 909 5 1813
spec 9104 1 9105
mp 868 9106 1813
mp 907 9076 9107
intro 9108
mp 9075 1813 9109
intro 9110
gen 9111
mp 912 1813 9112
intro 9113
dne 9114
intro 9115
gen 9116
mp 9064 9072 9117
mp 914 9059 9118
intro 9119
* 659 142
s 9121
+ 9122 1
= 9123 3568
imp 9124 89
all 9125
imp 9126 89
+ 3573 9121
= 17 9128
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
imp 9127 9133
imp 9134 89
imp 9135 89
imp 3565 9136
imp 9137 89
imp 9138 89
imp 276 9139
imp 9140 89
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
* 869 464
s 9148
+ 9149 1
= 9150 3681
imp 9151 89
all 9152
imp 9153 89
+ 3686 9148
= 17 9155
imp 9156 89
all 9157
imp 9158 89
imp 9159 89
imp 9154 9160
imp 9161 89
imp 9162 89
imp 3678 9163
imp 9164 89
imp 9165 89
imp 276 9166
imp 9167 89
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
all 9172
imp 9173 89
= 7 477
imp 9175 89
all 9176
imp 9177 89
* 1 477
+ 9179 5
= 608 9180
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
imp 9178 9185
imp 9186 89
imp 9187 295
imp 3675 9188
all 9189
all 9190
imp 9191 89
imp 9162 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
all 9198
imp 624 295
imp 3775 9200
all 9201
all 9202
imp 9203 89
imp 3794 9204
imp 9205 89
imp 9206 89
all 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
* 398 17
= 819 788
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
imp 785 9218
imp 9219 89
imp 9220 295
imp 779 9221
all 9222
all 9223
imp 9224 89
imp 775 9225
imp 9226 89
imp 9227 89
all 9228
imp 9229 89
imp 9230 89
all 9231
imp 9232 89
all 9233
all 9234
spec 811 5 1813
spec 9235 1 9236
spec 809 398 9237
spec 9212 9213 9238
* 1544 608
s 9240
+ 9241 1
= 9242 3781
imp 9243 89
all 9244
imp 9245 89
+ 3786 9240
= 17 9247
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
imp 9246 9252
imp 9253 89
imp 9254 89
imp 3778 9255
imp 9256 89
imp 9257 89
imp 276 9258
imp 9259 89
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
all 9264
imp 9265 89
= 184 1955
imp 9267 89
all 9268
imp 9269 89
imp 9270 315
all 9271
all 9272
* 1744 615
s 9274
+ 9275 1
s 1744
* 9277 5
s 9278
= 9276 9279
imp 9280 89
all 9281
imp 9282 89
* 1 9279
+ 9284 9274
= 17 9285
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
imp 9283 9290
imp 9291 89
imp 9292 89
imp 9273 9293
imp 9294 89
imp 9295 89
imp 276 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
= 127 269
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
imp 267 9309
imp 9310 89
= 464 307
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
imp 305 9316
imp 9317 89
imp 8337 9318
imp 3775 9319
all 9320
all 9321
= 127 9247
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
imp 9246 9327
imp 9328 89
imp 9329 89
imp 9322 9330
imp 9331 89
imp 9332 89
imp 9311 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
spec 9302 5 1813
spec 9336 1 1813
= 261 8800
imp 9341 89
all 9342
imp 9343 89
+ 8805 51
= 142 9345
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
imp 9344 9350
imp 9351 89
= 331 869
imp 9353 89
all 9354
imp 9355 89
= 331 1544
imp 9357 89
all 9358
imp 9359 89
* 51 142
s 9361
= 7 9362
imp 9363 89
all 9364
imp 9365 89
* 1 9362
+ 9367 5
= 464 9368
imp 9369 89
all 9370
imp 9371 89
imp 9372 89
imp 9366 9373
imp 9374 89
imp 9375 8796
imp 9360 9376
spec 9190 0 1813
spec 9377 51 9378
spec 335 464 1813
mp 9356 9379 9380
mp 9352 9381 1813
mp 276 1813 9382
= 5 615
imp 9384 89
* 299 464
s 9386
= 298 9387
imp 9388 89
all 9389
imp 9390 89
* 1 9387
+ 9392 296
= 608 9393
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
imp 9391 9398
imp 9399 89
+ 299 1
= 9401 1744
imp 9402 89
all 9403
imp 9404 89
+ 8459 1
= 9406 1709
imp 9407 89
all 9408
imp 9409 89
* 8459 608
s 9411
= 7 9412
imp 9413 89
all 9414
imp 9415 89
* 1 9412
+ 9417 5
= 615 9418
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
imp 9416 9423
imp 9424 89
* 8459 142
s 9426
= 7 9427
imp 9428 89
all 9429
imp 9430 89
* 1 9427
+ 9432 5
= 464 9433
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
imp 9431 9438
imp 9439 89
imp 9425 9440
imp 9410 9441
imp 795 9187
imp 9270 9443
all 9444
spec 9445 6 1813
spec 9442 58 9446
= 9406 6
imp 9448 89
all 9449
imp 9450 89
imp 5105 9451
spec 190 6 1813
spec 9452 615 9453
mp 1638 9454 1813
mp 9405 9447 9455
* 398 608
s 9457
= 7 9458
imp 9459 89
all 9460
imp 9461 89
* 1 9458
+ 9463 5
= 615 9464
imp 9465 89
all 9466
imp 9467 89
imp 9468 89
imp 9462 9469
imp 9470 89
= 8458 9412
imp 9472 89
all 9473
imp 9474 89
+ 9417 3396
= 615 9476
imp 9477 89
all 9478
imp 9479 89
imp 9480 89
imp 9475 9481
imp 9482 89
imp 9471 9483
imp 5847 9484
* 299 615
s 9486
= 298 9487
imp 9488 89
all 9489
imp 9490 89
* 1 9487
+ 9492 296
= 786 9493
imp 9494 89
all 9495
imp 9496 89
imp 9497 89
imp 9491 9498
imp 9499 89
imp 795 9500
imp 1740 9501
all 9502
spec 9503 5 1813
spec 9485 1 9504
mp 1638 9505 1813
all 9445
= 184 2334
imp 9508 89
all 9509
imp 9510 89
imp 9511 829
all 9512
all 9513
= 761 1709
imp 9515 89
all 9516
imp 9517 89
imp 720 9471
imp 9518 9519
imp 9514 9520
= 184 1607
imp 9522 89
all 9523
imp 9524 89
* 183 819
s 9526
= 7 9527
imp 9528 89
all 9529
imp 9530 89
* 1 9527
+ 9532 5
= 1558 9533
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
imp 9531 9538
imp 9539 89
imp 9540 795
imp 9525 9541
all 9542
all 9543
imp 9187 795
imp 9270 9545
imp 9544 9546
all 9547
* 183 1558
s 9549
= 7 9550
imp 9551 89
all 9552
imp 9553 89
* 1 9550
+ 9555 5
= 1701 9556
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
imp 9554 9561
imp 9562 89
imp 9563 828
imp 607 9564
all 9565
all 9566
imp 624 828
imp 836 9568
imp 9567 9569
all 9570
all 9571
* 183 1701
s 9573
= 7 9574
imp 9575 89
all 9576
imp 9577 89
* 1 9574
+ 9579 5
= 1606 9580
imp 9581 89
all 9582
imp 9583 89
imp 9584 89
imp 9578 9585
imp 9586 89
= 1558 617
imp 9588 89
all 9589
imp 9590 89
imp 9591 89
imp 614 9592
imp 9593 89
imp 9587 9594
imp 607 9595
all 9596
all 9597
= 786 739
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
imp 737 9603
imp 9604 89
imp 9605 9540
imp 836 9606
imp 9598 9607
all 9608
all 9609
all 9610
* 183 1606
s 9612
= 7 9613
imp 9614 89
all 9615
imp 9616 89
* 1 9613
+ 9618 5
= 1569 9619
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
imp 9617 9624
imp 9625 89
imp 9626 624
imp 607 9627
all 9628
all 9629
imp 843 9563
imp 836 9631
imp 9630 9632
all 9633
all 9634
all 9635
all 9636
= 1598 821
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
imp 818 9642
imp 9643 89
imp 9644 624
imp 607 9645
all 9646
all 9647
= 1606 617
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
imp 614 9653
imp 9654 89
imp 843 9655
imp 836 9656
imp 9648 9657
all 9658
all 9659
all 9660
all 9661
all 9662
spec 852 464 1813
spec 9663 142 9664
spec 9637 127 9665
spec 9611 17 9666
spec 9572 1544 9667
spec 9548 5 9668
spec 9521 1 9669
mp 9507 9670 1813
mp 3675 9671 1813
mp 295 9672 1813
mp 9187 9506 9673
mp 9400 9456 9674
intro 9675
= 25 786
imp 9677 89
all 9678
imp 9679 89
imp 1317 5105
imp 136 9681
spec 225 5 1813
spec 9682 615 9683
= 761 6
imp 9685 89
all 9686
imp 9687 89
imp 9688 136
spec 367 5 1813
spec 9689 615 9690
mp 3675 9691 1813
mp 9680 9684 9692
mp 9385 9693 1813
mp 1638 9676 9694
mp 314 1813 9695
intro 9696
* 6 17
s 9698
+ 9699 1
s 6
* 9701 142
s 9702
= 9700 9703
imp 9704 89
all 9705
imp 9706 89
* 1 9703
+ 9708 9698
= 464 9709
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
imp 9707 9714
imp 9715 89
subst 1100 5 615 1813 4677
+ 1711 1
s 1709
* 9719 142
s 9720
= 9718 9721
imp 9722 89
all 9723
imp 9724 89
* 1 9721
+ 9726 1710
= 464 9727
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
imp 9725 9732
imp 9733 89
* 1744 127
s 9735
= 7 9736
imp 9737 89
all 9738
imp 9739 89
* 1 9736
+ 9741 5
= 142 9742
imp 9743 89
all 9744
imp 9745 89
imp 9746 89
imp 9740 9747
imp 9748 89
= 1545 9736
imp 9750 89
all 9751
imp 9752 89
+ 9741 615
= 142 9754
imp 9755 89
all 9756
imp 9757 89
imp 9758 89
imp 9753 9759
imp 9760 89
* 1709 142
s 9762
= 1887 9763
imp 9764 89
all 9765
imp 9766 89
* 1 9763
+ 9768 786
= 464 9769
imp 9770 89
all 9771
imp 9772 89
imp 9773 89
imp 9767 9774
imp 9775 89
= 7 9763
imp 9777 89
all 9778
imp 9779 89
+ 9768 5
= 464 9781
imp 9782 89
all 9783
imp 9784 89
imp 9785 89
imp 9780 9786
imp 9787 89
imp 9788 3228
imp 9776 9789
* 1955 464
s 9791
= 184 9792
imp 9793 89
all 9794
imp 9795 89
* 1 9792
+ 9797 17
= 608 9798
imp 9799 89
all 9800
imp 9801 89
imp 9802 89
imp 9796 9803
imp 9804 89
= 7 9792
imp 9806 89
all 9807
imp 9808 89
+ 9797 5
= 608 9810
imp 9811 89
all 9812
imp 9813 89
imp 9814 89
imp 9809 9815
imp 9816 89
imp 9817 119
imp 9805 9818
all 9819
= 184 9458
imp 9821 89
all 9822
imp 9823 89
+ 9463 17
= 615 9825
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
imp 9824 9830
imp 9831 89
imp 9471 119
imp 9832 9833
all 9834
all 9835
= 786 558
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
imp 556 9841
imp 9842 89
= 786 713
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
imp 712 9848
imp 9849 89
imp 9850 119
imp 9843 9851
all 9852
all 9853
all 9854
spec 726 127 1813
spec 9855 17 9856
spec 9836 615 9857
spec 9820 608 9858
spec 9790 1 9859
* 1744 464
s 9861
= 1545 9862
imp 9863 89
all 9864
imp 9865 89
* 1 9862
+ 9867 615
= 608 9868
imp 9869 89
all 9870
imp 9871 89
imp 9872 89
imp 9866 9873
imp 9874 89
= 1887 1744
imp 9876 89
all 9877
imp 9878 89
= 1903 1709
imp 9880 89
all 9881
imp 9882 89
* 1709 608
s 9884
= 7 9885
imp 9886 89
all 9887
imp 9888 89
* 1 9885
+ 9890 5
= 615 9891
imp 9892 89
all 9893
imp 9894 89
imp 9895 89
imp 9889 9896
imp 9897 89
imp 9898 9788
imp 9883 9899
spec 9445 615 1813
spec 9900 608 9901
spec 107 1544 1813
mp 9879 9902 9903
mp 9875 9904 1813
mp 9761 9860 9905
= 184 521
imp 9907 89
all 9908
imp 9909 89
* 1 521
+ 9911 17
= 464 9912
imp 9913 89
all 9914
imp 9915 89
imp 9916 89
imp 9910 9917
imp 9918 89
subst 9919 5 615 1813 1813
mp 9749 9906 9920
subst 9734 608 1 9921 1813
subst 9716 615 5 9717 9922
mp 314 1813 9923
intro 9924
mp 9385 9697 9925
intro 9926
dne 9927
intro 9928
intro 9929
gen 9930
gen 9931
mp 3678 1813 9932
mp 9162 9933 1813
intro 9934
mp 9165 9383 9935
intro 9936
mp 9168 9340 9937
intro 9938
mp 9338 9339 9939
intro 9940
intro 9941
mp 9191 1813 1813
intro 9943
intro 9944
mp 9193 1813 9945
intro 9946
dne 9947
mp 9191 9942 9948
intro 9949
mp 9162 1813 1813
intro 9951
intro 9952
mp 9193 1813 9953
intro 9954
dne 9955
mp 9162 9950 9956
intro 9957
mp 9194 9958 1813
mp 9304 1813 9959
intro 9960
gen 9961
mp 9196 1813 9962
intro 9963
dne 9964
mp 9266 1813 9965
intro 9966
gen 9967
mp 9199 9239 9968
intro 9969
dne 9970
intro 9971
mp 775 1813 1813
intro 9973
intro 9974
mp 858 1813 9975
intro 9976
dne 9977
mp 775 9972 9978
intro 9979
mp 856 1813 1813
intro 9981
intro 9982
mp 858 1813 9983
intro 9984
dne 9985
mp 856 9980 9986
intro 9987
mp 859 1813 1813
intro 9989
intro 9990
mp 861 1813 9991
intro 9992
dne 9993
mp 859 9988 9994
intro 9995
mp 861 1813 8747
intro 9997
dne 9998
mp 276 9996 9999
intro 10000
mp 862 10001 1813
mp 9174 1813 10002
intro 10003
gen 10004
mp 864 1813 10005
intro 10006
dne 10007
mp 9147 1813 10008
intro 10009
gen 10010
mp 867 1813 10011
intro 10012
dne 10013
intro 10014
gen 10015
gen 10016
mp 910 9120 10017
intro 10018
* 398 615
s 10020
= 7 10021
imp 10022 89
all 10023
imp 10024 89
* 1 10021
+ 10026 5
= 786 10027
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
imp 10025 10032
imp 10033 89
imp 10034 89
all 10035
imp 828 89
all 10037
imp 10038 89
= 1558 288
imp 10040 89
all 10041
imp 10042 89
imp 10043 89
imp 286 10044
imp 10045 89
imp 10046 89
all 10047
imp 10048 89
all 10049
spec 435 608 1813
spec 10050 464 10051
spec 10039 5 10052
= 184 10021
imp 10054 89
all 10055
imp 10056 89
+ 10026 17
= 786 10058
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
imp 10057 10063
imp 10064 89
* 657 786
s 10066
= 7 10067
imp 10068 89
all 10069
imp 10070 89
* 1 10067
+ 10072 5
= 819 10073
imp 10074 89
all 10075
imp 10076 89
imp 10077 89
imp 10071 10078
imp 10079 89
* 657 608
s 10081
= 184 10082
imp 10083 89
all 10084
imp 10085 89
* 1 10082
+ 10087 17
= 615 10088
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
imp 10086 10093
imp 10094 89
= 7 10082
imp 10096 89
all 10097
imp 10098 89
+ 10087 5
= 615 10100
imp 10101 89
all 10102
imp 10103 89
imp 10104 89
imp 10099 10105
imp 10106 89
imp 10107 119
imp 10095 10108
* 659 615
s 10110
= 184 10111
imp 10112 89
all 10113
imp 10114 89
* 1 10111
+ 10116 17
= 786 10117
imp 10118 89
all 10119
imp 10120 89
imp 10121 89
imp 10115 10122
imp 10123 89
= 7 10111
imp 10125 89
all 10126
imp 10127 89
+ 10116 5
= 786 10129
imp 10130 89
all 10131
imp 10132 89
imp 10133 89
imp 10128 10134
imp 10135 89
imp 10136 119
imp 10124 10137
all 10138
* 398 786
s 10140
= 184 10141
imp 10142 89
all 10143
imp 10144 89
* 1 10141
+ 10146 17
= 819 10147
imp 10148 89
all 10149
imp 10150 89
imp 10151 89
imp 10145 10152
imp 10153 89
= 7 10141
imp 10155 89
all 10156
imp 10157 89
+ 10146 5
= 819 10159
imp 10160 89
all 10161
imp 10162 89
imp 10163 89
imp 10158 10164
imp 10165 89
imp 10166 119
imp 10154 10167
all 10168
all 10169
= 1558 558
imp 10171 89
all 10172
imp 10173 89
imp 10174 89
imp 556 10175
imp 10176 89
= 1558 713
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
imp 712 10182
imp 10183 89
imp 10184 119
imp 10177 10185
all 10186
all 10187
all 10188
spec 726 464 1813
spec 10189 142 10190
spec 10170 17 10191
spec 10139 1 10192
spec 10109 5 10193
= 761 142
imp 10195 89
all 10196
imp 10197 89
= 658 464
imp 10199 89
all 10200
imp 10201 89
imp 10080 10107
imp 10202 10203
imp 779 9541
all 10205
spec 10206 17 1813
spec 10204 1 10207
mp 10198 10208 1813
mp 10034 10209 1813
mp 8457 10194 10210
mp 8634 10211 1813
subst 10080 1 5 10212 1813
mp 10065 1813 10213
intro 10214
gen 10215
mp 10036 10053 10216
intro 10217
dne 10218
intro 10219
intro 10220
intro 10221
gen 10222
gen 10223
gen 10224
gen 10225
gen 10226
gen 10227
gen 10228
mp 853 10019 10229
intro 10230
imp 463 383
imp 344 10232
all 10233
+ 464 17
+ 10235 1
= 10236 5
imp 10237 89
all 10238
imp 10239 89
imp 10240 89
imp 10234 10241
imp 10242 89
imp 10243 89
imp 344 10244
imp 10245 89
imp 10246 89
all 10247
+ 608 127
+ 10249 1
= 10250 5
imp 10251 89
all 10252
imp 10253 89
imp 10254 89
imp 386 10255
imp 10256 89
imp 10257 89
imp 344 10258
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
spec 396 128 1813
spec 10263 5 10264
imp 828 295
imp 1008 10266
all 10267
all 10268
imp 10269 89
imp 1526 10270
imp 10271 89
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
all 10276
imp 10277 89
imp 795 746
imp 779 10279
all 10280
all 10281
imp 10282 89
all 10283
= 8 464
imp 10285 89
all 10286
imp 10287 89
imp 10288 383
imp 344 10289
all 10290
imp 828 746
imp 1008 10292
all 10293
all 10294
imp 10295 89
all 10296
imp 10297 89
imp 4020 10298
imp 10291 10299
imp 344 10300
= 2980 5
imp 10302 89
all 10303
imp 10304 89
imp 9540 746
imp 607 10306
all 10307
all 10308
imp 10309 89
all 10310
imp 10311 89
imp 10305 10312
imp 386 10313
imp 344 10314
all 10315
= 1701 617
imp 10317 89
all 10318
imp 10319 89
imp 10320 89
imp 614 10321
imp 10322 89
imp 10323 746
imp 607 10324
all 10325
all 10326
imp 10327 89
all 10328
imp 10329 89
imp 8504 10330
imp 386 10331
imp 344 10332
all 10333
all 10334
spec 759 142 1813
spec 10335 127 10336
spec 10316 17 10337
spec 10301 1 10338
mp 344 10339 1813
mp 10234 10340 1813
= 4002 10235
imp 10342 89
all 10343
imp 10344 89
= 1552 10249
imp 10346 89
all 10347
imp 10348 89
imp 10254 4020
imp 10349 10350
= 2980 17
imp 10352 89
all 10353
imp 10354 89
imp 123 10305
imp 10355 10356
all 10357
spec 140 142 1813
spec 10358 7579 10359
spec 10351 1 10360
= 7579 7579
spec 10343 5 1813
refl 7579
law 10364
mp 10362 10363 10365
intro 10366
mp 10345 10361 10367
mp 10240 10368 1813
mp 4010 10341 10369
= 1568 1643
imp 10371 89
all 10372
imp 10373 89
+ 1648 464
= 17 10375
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
imp 10374 10380
imp 10381 89
imp 9540 295
imp 1638 10383
all 10384
all 10385
imp 10386 89
imp 10382 10387
imp 10388 89
imp 10389 89
all 10390
imp 10391 89
imp 10392 89
all 10393
imp 10394 89
= 658 9078
imp 10396 89
all 10397
imp 10398 89
* 1 9078
+ 10400 142
= 5 10401
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
imp 10399 10406
imp 10407 89
= 142 9180
imp 10409 89
all 10410
imp 10411 89
imp 10412 89
imp 9178 10413
imp 10414 89
= 127 9180
imp 10416 89
all 10417
imp 10418 89
imp 10419 89
imp 9178 10420
imp 10421 89
imp 10415 10422
imp 1008 10423
all 10424
all 10425
imp 10426 89
imp 10408 10427
imp 10428 89
imp 10429 89
all 10430
imp 10288 512
imp 344 10432
all 10433
imp 6037 593
imp 344 10435
all 10436
* 869 142
s 10438
= 184 10439
imp 10440 89
all 10441
imp 10442 89
* 1 10439
+ 10444 17
= 5 10445
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
imp 10443 10450
imp 10451 89
= 464 617
imp 10453 89
all 10454
imp 10455 89
imp 10456 89
imp 614 10457
imp 10458 89
imp 10459 631
imp 1638 10460
all 10461
all 10462
imp 10463 89
imp 10452 10464
imp 10465 89
imp 10466 89
all 10467
imp 10468 89
imp 379 10469
imp 10437 10470
imp 589 10471
imp 379 468
imp 344 10473
all 10474
= 5 8627
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
imp 8626 10480
imp 10481 89
= 608 788
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
imp 785 10487
imp 10488 89
= 127 788
imp 10490 89
all 10491
imp 10492 89
imp 10493 89
imp 785 10494
imp 10495 89
imp 10489 10496
imp 607 10497
all 10498
all 10499
imp 10500 89
imp 10482 10501
imp 10502 89
imp 10503 89
all 10504
imp 10505 89
imp 463 10506
imp 10475 10507
imp 459 10508
all 10509
spec 647 1 1813
spec 646 5 10511
spec 10510 127 10512
spec 10472 17 10513
mp 340 10514 1813
mp 10434 10515 1813
= 10250 17
imp 10517 89
all 10518
imp 10519 89
= 128 10249
imp 10521 89
all 10522
imp 10523 89
= 143 2118
imp 10525 89
all 10526
imp 10527 89
+ 2118 1
= 10529 5
imp 10530 89
all 10531
imp 10532 89
imp 10533 731
imp 10528 10534
spec 9022 10235 9023
spec 10535 5 10536
+ 17 464
= 10538 10235
spec 10522 464 1813
spec 7234 464 7235
mp 10539 10540 10541
intro 10542
mp 10524 10537 10543
mp 10520 10544 1813
mp 132 10516 10545
= 1923 2068
imp 10547 89
all 10548
imp 10549 89
+ 2073 608
= 17 10551
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
imp 10550 10556
imp 10557 89
imp 9563 295
imp 2063 10559
all 10560
all 10561
imp 10562 89
imp 10558 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
all 10569
imp 10570 89
spec 10569 1 1813
imp 828 10422
imp 1008 10573
all 10574
all 10575
imp 10576 89
imp 10408 10577
imp 10578 89
spec 10390 17 1813
mp 10408 1813 1813
= 464 9464
imp 10582 89
all 10583
imp 10584 89
imp 10585 89
imp 9462 10586
imp 10587 89
= 142 9464
imp 10589 89
all 10590
imp 10591 89
imp 10592 89
imp 9462 10593
imp 10594 89
imp 10588 10595
imp 5821 10596
= 464 788
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
imp 785 10602
imp 10603 89
imp 10489 10604
imp 2063 10605
all 10606
spec 10607 5 1813
spec 10597 1 10608
mp 1008 10609 1813
* 398 819
s 10611
= 7 10612
imp 10613 89
all 10614
imp 10615 89
* 1 10612
+ 10617 5
= 1558 10618
imp 10619 89
all 10620
imp 10621 89
imp 10622 89
imp 10616 10623
imp 10624 89
imp 10625 10588
imp 5821 10626
imp 9563 10489
imp 2063 10628
all 10629
spec 10630 5 1813
spec 10627 1 10631
mp 1008 10632 1813
mp 828 10633 1813
mp 10415 10610 10634
intro 10635
intro 10636
gen 10637
gen 10638
mp 10576 10581 10639
intro 10640
mp 10579 10580 10641
intro 10642
mp 10392 10572 10643
intro 10644
intro 10645
mp 10426 1813 1813
intro 10647
intro 10648
mp 10428 1813 10649
intro 10650
dne 10651
mp 10426 10646 10652
intro 10653
intro 10581
intro 10655
mp 10428 1813 10656
intro 10657
dne 10658
mp 10408 10654 10659
intro 10660
mp 10429 10661 1813
mp 10571 1813 10662
intro 10663
gen 10664
mp 10431 10546 10665
intro 10666
dne 10667
mp 10395 1813 10668
intro 10669
gen 10670
mp 10284 10370 10671
intro 10672
dne 10673
intro 10674
mp 10240 1813 1813
intro 10676
intro 10677
mp 10242 1813 10678
intro 10679
dne 10680
mp 10240 10675 10681
intro 10682
mp 10234 1813 1813
intro 10684
intro 10685
mp 10242 1813 10686
intro 10687
dne 10688
mp 10234 10683 10689
intro 10690
mp 10243 1813 1813
intro 10692
intro 10693
mp 10245 1813 10694
intro 10695
dne 10696
mp 10243 10691 10697
intro 10698
mp 344 1813 1813
intro 10700
intro 10701
mp 10245 1813 10702
intro 10703
dne 10704
mp 344 10699 10705
intro 10706
mp 10246 10707 1813
mp 10278 1813 10708
intro 10709
gen 10710
mp 10248 10265 10711
intro 10712
dne 10713
gen 10714
gen 10715
gen 10716
gen 10717
mp 812 10231 10718
intro 10719
imp 795 10422
imp 1359 10721
all 10722
all 10723
imp 10724 89
all 10725
imp 10726 89
imp 379 10727
all 10728
spec 10728 5 1813
mp 4978 10730 5000
intro 10731
= 184 657
imp 10733 89
all 10734
imp 10735 89
imp 10736 10721
all 10737
all 10738
imp 10739 89
all 10740
imp 10741 89
imp 519 10742
imp 10728 10743
all 10744
= 2 17
imp 10746 89
all 10747
imp 10748 89
imp 280 747
all 10750
all 10751
imp 10752 89
all 10753
imp 10754 89
imp 10749 10755
ind 10728
= 0 288
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
imp 286 10762
imp 10763 89
imp 9187 10764
imp 280 10765
all 10766
all 10767
spec 10753 0 1813
= 184 17
imp 10770 89
all 10771
imp 10772 89
spec 196 5 1813
= 761 0
imp 10775 89
all 10776
imp 10777 89
imp 112 5105
imp 10778 10779
spec 8513 0 8514
spec 10780 5 10781
mp 280 10782 1813
spec 112 5 1813
mp 10749 10783 10784
mp 10773 10774 10785
intro 10786
dne 10787
intro 10788
intro 10789
gen 10790
gen 10791
mp 10768 10769 10792
intro 10793
intro 10794
mp 10756 10757 10795
mp 379 1813 1813
= 184 659
imp 10798 89
all 10799
imp 10800 89
imp 828 631
imp 10801 10802
all 10803
all 10804
imp 10805 89
all 10806
imp 10807 89
imp 9471 89
all 10809
imp 795 89
all 10811
imp 10812 89
= 819 288
imp 10814 89
all 10815
imp 10816 89
imp 10817 89
imp 286 10818
imp 10819 89
imp 10820 89
all 10821
imp 10822 89
all 10823
spec 435 464 1813
spec 10824 142 10825
spec 10813 5 10826
imp 9540 10496
imp 873 10828
all 10829
all 10830
imp 10831 89
all 10832
imp 10833 89
* 657 464
s 10835
= 184 10836
imp 10837 89
all 10838
imp 10839 89
* 1 10836
+ 10841 17
= 5 10842
imp 10843 89
all 10844
imp 10845 89
imp 10846 89
imp 10840 10847
imp 10848 89
imp 10604 10496
imp 779 10850
all 10851
all 10852
imp 10853 89
imp 10849 10854
imp 10855 89
imp 10856 89
all 10857
imp 10288 1426
imp 344 10859
all 10860
* 659 608
s 10862
= 184 10863
imp 10864 89
all 10865
imp 10866 89
* 1 10863
+ 10868 17
= 5 10869
imp 10870 89
all 10871
imp 10872 89
imp 10873 89
imp 10867 10874
imp 10875 89
= 608 821
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
imp 818 10881
imp 10882 89
= 127 821
imp 10884 89
all 10885
imp 10886 89
imp 10887 89
imp 818 10888
imp 10889 89
imp 10883 10890
imp 1008 10891
all 10892
all 10893
imp 10894 89
imp 10876 10895
imp 10896 89
imp 10897 89
all 10898
imp 10899 89
imp 10288 10900
imp 10861 10901
imp 5166 10902
imp 379 1824
imp 344 10904
all 10905
= 5 10058
imp 10907 89
all 10908
imp 10909 89
imp 10910 89
imp 10057 10911
imp 10912 89
= 615 9533
imp 10914 89
all 10915
imp 10916 89
imp 10917 89
imp 9531 10918
imp 10919 89
= 127 9533
imp 10921 89
all 10922
imp 10923 89
imp 10924 89
imp 9531 10925
imp 10926 89
imp 10920 10927
imp 607 10928
all 10929
all 10930
imp 10931 89
imp 10913 10932
imp 10933 89
imp 10934 89
all 10935
imp 10936 89
imp 6037 10937
imp 10906 10938
imp 5195 10939
all 10940
= 786 617
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
imp 614 10946
imp 10947 89
imp 10948 631
imp 607 10949
all 10950
all 10951
imp 10952 89
imp 603 10953
imp 10954 89
imp 10955 89
all 10956
imp 10957 89
imp 379 10958
imp 596 10959
imp 589 10960
all 10961
all 10962
spec 647 5 1813
spec 10963 127 10964
spec 10941 17 10965
spec 10903 1 10966
mp 459 10967 1813
= 8 615
imp 10969 89
all 10970
imp 10971 89
imp 10972 1426
imp 344 10973
spec 10974 1 1813
mp 344 10975 1813
= 143 608
imp 10977 89
all 10978
imp 10979 89
imp 4010 123
imp 5076 10981
spec 140 1 1813
spec 139 127 10983
spec 10982 464 10984
mp 463 10985 1813
mp 10980 10986 1813
mp 6037 10976 10987
intro 10988
intro 10989
gen 10990
mp 471 10968 10991
= 2980 142
imp 10993 89
all 10994
imp 10995 89
imp 8504 123
imp 9680 10997
spec 139 608 10983
spec 10998 127 10999
* 657 615
s 11001
= 7 11002
imp 11003 89
all 11004
imp 11005 89
* 1 11002
+ 11007 5
= 786 11008
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
imp 11006 11013
imp 11014 89
= 8 786
imp 11016 89
all 11017
imp 11018 89
imp 11015 11019
= 8 819
imp 11021 89
all 11022
imp 11023 89
imp 828 11024
all 11025
= 8 1558
imp 11027 89
all 11028
imp 11029 89
imp 10046 11030
all 11031
all 11032
spec 652 608 1813
spec 11033 464 11034
spec 11026 17 11035
spec 11020 1 11036
mp 9471 11037 1813
mp 10972 11000 11038
mp 10996 11039 1813
mp 463 10992 11040
imp 9563 10890
imp 3562 11042
all 11043
all 11044
imp 11045 89
all 11046
imp 11047 89
spec 11046 1 1813
= 5 464
imp 11050 89
= 761 615
imp 11052 89
all 11053
imp 11054 89
= 608 10159
imp 11056 89
all 11057
imp 11058 89
imp 11059 89
imp 10158 11060
imp 11061 89
= 142 10159
imp 11063 89
all 11064
imp 11065 89
imp 11066 89
imp 10158 11067
imp 11068 89
imp 11062 11069
imp 11055 11070
= 464 9533
imp 11072 89
all 11073
imp 11074 89
imp 11075 89
imp 9531 11076
imp 11077 89
imp 10920 11078
imp 1638 11079
all 11080
spec 11081 5 1813
spec 11071 1 11082
mp 779 11083 1813
* 398 1558
s 11085
= 7 11086
imp 11087 89
all 11088
imp 11089 89
* 1 11086
+ 11091 5
= 1701 11092
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
imp 11090 11097
imp 11098 89
imp 11099 11062
imp 11055 11100
imp 9587 10920
imp 1638 11102
all 11103
spec 11104 5 1813
spec 11101 1 11105
mp 779 11106 1813
mp 9540 11107 1813
mp 10604 11084 11108
intro 11109
spec 9682 464 9683
spec 9689 464 9690
mp 873 11112 1813
mp 5081 11111 11113
mp 11051 11114 1813
mp 779 11110 11115
mp 10496 1813 11116
intro 11117
* 6 786
s 11119
= 184 11120
imp 11121 89
all 11122
imp 11123 89
* 1 11120
+ 11125 17
= 142 11126
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
imp 11124 11131
imp 11132 89
subst 1100 5 464 1813 4677
* 869 819
s 11135
= 7 11136
imp 11137 89
all 11138
imp 11139 89
* 1 11136
+ 11141 5
= 1558 11142
imp 11143 89
all 11144
imp 11145 89
imp 11146 89
imp 11140 11147
imp 11148 89
* 1544 786
s 11150
= 7 11151
imp 11152 89
all 11153
imp 11154 89
* 1 11151
+ 11156 5
= 142 11157
imp 11158 89
all 11159
imp 11160 89
imp 11161 89
imp 11155 11162
imp 11163 89
= 658 11136
imp 11165 89
all 11166
imp 11167 89
+ 11141 142
= 1558 11169
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
imp 11168 11174
imp 11175 89
* 1544 1558
s 11177
= 1568 11178
imp 11179 89
all 11180
imp 11181 89
* 1 11178
+ 11183 464
= 1701 11184
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
imp 11182 11189
imp 11190 89
= 7 11178
imp 11192 89
all 11193
imp 11194 89
+ 11183 5
= 1701 11196
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
imp 11195 11201
imp 11202 89
imp 11203 3820
imp 11191 11204
* 1744 1701
s 11206
= 184 11207
imp 11208 89
all 11209
imp 11210 89
* 1 11207
+ 11212 17
= 1606 11213
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
imp 11211 11218
imp 11219 89
= 7 11207
imp 11221 89
all 11222
imp 11223 89
+ 11212 5
= 1606 11225
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
imp 11224 11230
imp 11231 89
imp 11232 119
imp 11220 11233
all 11234
* 398 1606
s 11236
= 184 11237
imp 11238 89
all 11239
imp 11240 89
* 1 11237
+ 11242 17
= 1569 11243
imp 11244 89
all 11245
imp 11246 89
imp 11247 89
imp 11241 11248
imp 11249 89
= 7 11237
imp 11251 89
all 11252
imp 11253 89
+ 11242 5
= 1569 11255
imp 11256 89
all 11257
imp 11258 89
imp 11259 89
imp 11254 11260
imp 11261 89
imp 11262 119
imp 11250 11263
all 11264
all 11265
= 1598 558
imp 11267 89
all 11268
imp 11269 89
imp 11270 89
imp 556 11271
imp 11272 89
= 1598 713
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
imp 712 11278
imp 11279 89
imp 11280 119
imp 11273 11281
all 11282
all 11283
all 11284
spec 726 819 1813
spec 11285 786 11286
spec 11266 464 11287
spec 11235 127 11288
spec 11205 1 11289
mp 11176 11290 1813
mp 11149 11291 1813
subst 11164 127 1 11292 1813
intro 11293
* 6 1558
s 11295
= 184 11296
imp 11297 89
all 11298
imp 11299 89
* 1 11296
+ 11301 17
= 1701 11302
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
imp 11300 11307
imp 11308 89
subst 3269 464 5 11134 3330
subst 11309 5 464 11310 1813
mp 11149 11294 11311
subst 11133 464 5 11134 11312
mp 10496 1813 11313
intro 11314
mp 11051 11118 11315
intro 11316
dne 11317
intro 11318
intro 11319
gen 11320
gen 11321
mp 10831 11049 11322
intro 11323
intro 11324
mp 10853 1813 1813
intro 11326
intro 11327
mp 10855 1813 11328
intro 11329
dne 11330
mp 10853 11325 11331
intro 11332
mp 10849 1813 1813
intro 11334
intro 11335
mp 10855 1813 11336
intro 11337
dne 11338
mp 10849 11333 11339
intro 11340
mp 10856 11341 1813
mp 11048 1813 11342
intro 11343
gen 11344
mp 10858 11041 11345
intro 11346
dne 11347
mp 10834 1813 11348
intro 11349
gen 11350
mp 10810 10827 11351
intro 11352
dne 11353
mp 10808 1813 11354
intro 11355
gen 11356
mp 10726 10797 11357
intro 11358
dne 11359
intro 11360
= 25 183
imp 11362 89
all 11363
imp 11364 89
imp 201 123
imp 11365 11366
spec 139 208 10983
spec 11367 17 11368
spec 117 1 1813
mp 117 11369 11370
mp 519 11371 1813
mp 379 11361 11372
intro 11373
intro 11374
gen 11375
mp 10745 10796 11376
mp 10729 10732 11377
intro 11378
intro 11379
intro 11380
gen 11381
gen 11382
gen 11383
gen 11384
mp 760 10720 11385
intro 11386
+ 566 5
= 11388 464
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
imp 712 11393
imp 11394 89
+ 566 17
= 11396 464
imp 11397 89
all 11398
imp 11399 89
imp 11400 89
imp 556 11401
imp 11402 89
= 761 10836
imp 11404 89
all 11405
imp 11406 89
* 10836 1
+ 11408 127
= 11409 608
imp 11410 89
all 11411
imp 11412 89
imp 11413 89
imp 11407 11414
imp 11415 89
= 7 10836
imp 11417 89
all 11418
imp 11419 89
+ 11408 5
= 11421 608
imp 11422 89
all 11423
imp 11424 89
imp 11425 89
imp 11420 11426
imp 11427 89
imp 11428 1316
imp 11416 11429
* 10863 1
+ 11431 17
= 11432 615
imp 11433 89
all 11434
imp 11435 89
imp 11436 89
imp 10867 11437
imp 11438 89
= 7 10863
imp 11440 89
all 11441
imp 11442 89
+ 11431 5
= 11444 615
imp 11445 89
all 11446
imp 11447 89
imp 11448 89
imp 11443 11449
imp 11450 89
imp 11451 119
imp 11439 11452
all 11453
= 683 786
imp 11455 89
all 11456
imp 11457 89
imp 11458 89
imp 682 11459
imp 11460 89
= 404 786
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
imp 402 11466
imp 11467 89
imp 11468 119
imp 11461 11469
all 11470
all 11471
spec 702 142 1813
spec 11472 281 11473
spec 11454 5 11474
spec 11430 1 11475
+ 10841 5
= 608 11477
imp 11478 89
all 11479
imp 11480 89
imp 11481 89
imp 11420 11482
imp 11483 89
imp 11484 11428
* 610 1
+ 11486 5
= 11487 615
imp 11488 89
all 11489
imp 11490 89
imp 11491 89
imp 614 11492
imp 11493 89
imp 624 11494
all 11495
= 786 288
imp 11497 89
all 11498
imp 11499 89
imp 11500 89
imp 286 11501
imp 11502 89
= 418 786
imp 11504 89
all 11505
imp 11506 89
imp 11507 89
imp 286 11508
imp 11509 89
imp 11503 11510
all 11511
all 11512
spec 707 142 1813
spec 11513 127 11514
spec 11496 17 11515
spec 11485 5 11516
mp 565 11517 1813
mp 11403 11476 11518
spec 11485 1 11516
mp 720 11520 1813
mp 11395 11519 11521
intro 11522
intro 11523
gen 11524
gen 11525
gen 11526
gen 11527
gen 11528
mp 727 11387 11529
intro 11530
mp 286 1813 1813
intro 11532
intro 11533
mp 294 1813 11534
intro 11535
dne 11536
mp 286 1813 11537
mp 292 1813 1813
intro 11539
intro 11540
mp 294 1813 11541
intro 11542
dne 11543
spec 11398 1 1813
* 524 5
+ 11546 17
= 11547 1
subst 3334 142 288 1813 3450
= 11547 42
= 566 557
spec 66 282 1813
spec 11551 1 11552
refl 418
law 11554
subst 11550 417 287 11553 11555
subst 11548 288 142 11549 11556
mp 419 11545 11557
intro 11558
mp 11400 1813 11559
intro 11560
gen 11561
mp 291 11544 11562
intro 11563
dne 11564
mp 422 11538 11565
intro 11566
intro 11567
gen 11568
gen 11569
gen 11570
gen 11571
mp 708 11531 11572
intro 11573
imp 669 89
all 11575
+ 664 17
= 665 11577
= 3425 7233
= 142 127
imp 11579 11580
spec 3434 17 3435
spec 11581 664 11582
+ 3821 142
= 11584 1
+ 3807 127
+ 3821 127
= 11586 11587
= 761 659
imp 11589 89
all 11590
imp 11591 89
= 658 869
imp 11593 89
all 11594
imp 11595 89
+ 1012 127
= 11597 608
+ 3807 142
= 11599 608
imp 11600 219
imp 11598 11601
imp 11596 11602
= 1568 1544
imp 11604 89
all 11605
imp 11606 89
+ 1642 142
= 11608 615
* 869 1
+ 11610 464
= 11611 615
imp 11612 219
imp 11609 11613
imp 11607 11614
all 11615
= 1923 1744
imp 11617 89
all 11618
imp 11619 89
+ 2067 464
= 11621 786
* 1544 1
+ 11623 17
= 11624 786
imp 11625 219
imp 11622 11626
imp 11620 11627
all 11628
all 11629
= 658 1709
imp 11631 89
all 11632
imp 11633 89
+ 1745 127
= 11635 819
* 1744 1
+ 11637 17
= 11638 819
imp 11639 219
imp 11636 11640
imp 11634 11641
all 11642
all 11643
all 11644
all 6085
spec 677 464 1813
spec 11646 142 11647
spec 11645 17 11648
spec 11630 127 11649
spec 11616 1 11650
spec 11603 5 11651
mp 11592 11652 1813
mp 669 11653 1813
mp 666 11654 1813
mp 123 8936 11655
= 1568 869
imp 11657 89
all 11658
imp 11659 89
= 11584 608
= 11586 608
imp 11662 379
imp 11661 11663
imp 11660 11664
= 1923 1544
imp 11666 89
all 11667
imp 11668 89
+ 1642 464
= 11670 615
+ 11610 142
= 11672 615
imp 11673 219
imp 11671 11674
imp 11669 11675
all 11676
= 1545 1744
imp 11678 89
all 11679
imp 11680 89
+ 2067 608
= 11682 786
imp 11683 11626
imp 11681 11684
all 11685
all 11686
spec 11645 127 11648
spec 11687 17 11688
spec 11677 5 11689
spec 11665 1 11690
mp 663 11691 1813
mp 666 11692 1813
mp 669 11693 1813
mp 219 11656 11694
subst 1100 5 1 11695 4677
subst 945 1 5 11696 3656
refl 11577
law 11698
subst 11588 5 1 11697 11699
= 1 11597
refl 668
law 11702
subst 11701 668 464 1813 11703
subst 3318 668 11577 11700 11704
subst 11585 464 11577 11705 1813
mp 11578 11583 11706
mp 3819 1813 11707
intro 11708
gen 11709
mp 11576 1813 11710
intro 11711
dne 11712
mp 37 1813 11713
intro 11714
gen 11715
mp 686 1813 11716
intro 11717
dne 11718
intro 11719
mp 694 1813 1813
intro 11721
intro 11722
mp 696 1813 11723
intro 11724
dne 11725
mp 694 11720 11726
intro 11727
mp 402 1813 1813
intro 11729
intro 11730
mp 696 1813 11731
intro 11732
dne 11733
mp 402 11728 11734
intro 11735
mp 697 11736 1813
intro 11737
mp 687 1813 1813
intro 11739
intro 11740
mp 689 1813 11741
intro 11742
dne 11743
mp 687 11738 11744
intro 11745
intro 8237
intro 11747
mp 689 1813 11748
intro 11749
dne 11750
mp 682 11746 11751
intro 11752
mp 690 11753 1813
intro 11754
intro 11755
gen 11756
gen 11757
gen 11758
gen 11759
mp 703 11574 11760
intro 11761
s 11584
+ 11763 1
= 11764 11584
imp 11765 89
all 11766
imp 11767 89
spec 196 665 1813
+ 11597 1
= 11770 11584
imp 11771 89
all 11772
imp 11773 89
= 11764 11597
imp 11775 89
all 11776
imp 11777 89
+ 8672 464
s 11779
+ 11780 1
* 869 17
+ 11782 142
= 11781 11783
imp 11784 89
all 11785
imp 11786 89
+ 11783 1
= 11788 5
imp 11789 89
all 11790
imp 11791 89
= 11781 5
imp 11793 89
all 11794
imp 11795 89
imp 11792 11796
imp 11787 11797
* 1544 142
+ 11799 608
s 11800
+ 11801 1
= 11802 17
imp 11803 89
all 11804
imp 11805 89
= 11802 5
imp 11807 89
all 11808
imp 11809 89
imp 123 11810
imp 11806 11811
all 11812
s 665
spec 140 11814 1813
spec 11813 668 11815
spec 11798 665 11816
+ 3821 659
+ 11818 1
= 11819 11597
imp 11820 89
all 11821
imp 11822 89
= 11764 11818
imp 11824 89
all 11825
imp 11826 89
+ 8672 869
= 11781 11828
imp 11829 89
all 11830
imp 11831 89
+ 11828 1
= 11833 5
imp 11834 89
all 11835
imp 11836 89
imp 11837 11796
imp 11832 11838
+ 664 657
spec 11813 11840 11815
spec 11839 668 11841
+ 3821 657
+ 11843 1
= 11844 11818
imp 11845 89
all 11846
imp 11847 89
= 11764 11843
imp 11849 89
all 11850
imp 11851 89
+ 8672 659
= 11781 11853
imp 11854 89
all 11855
imp 11856 89
+ 11853 1
= 11858 5
imp 11859 89
all 11860
imp 11861 89
imp 11862 11796
imp 11857 11863
+ 664 398
spec 11813 11865 11815
spec 11864 11840 11866
= 11814 11865
= 11763 1
imp 11869 11796
spec 125 11814 1813
spec 11870 11865 11871
= 1 11843
addS 664 127
law 11874
refl 11865
law 11876
subst 11873 11865 11814 11875 11877
mp 11868 11872 11878
mp 11852 11867 11879
+ 3821 1
= 11881 3821
imp 11882 89
all 11883
imp 11884 89
+ 8672 1
= 11886 8672
imp 11887 89
all 11888
imp 11889 89
+ 8672 5
= 11858 11891
imp 11892 89
all 11893
imp 11894 89
imp 6211 11895
imp 11890 11896
+ 11799 1
= 11898 11799
imp 11899 89
all 11900
imp 11901 89
+ 11799 17
+ 11903 1
+ 11799 5
= 11904 11905
imp 11906 89
all 11907
imp 11908 89
imp 123 11909
imp 11902 11910
all 11911
+ 9861 1
= 11913 127
imp 11914 89
all 11915
imp 11916 89
+ 9861 17
+ 11918 1
= 11919 150
imp 11920 89
all 11921
imp 11922 89
imp 123 11923
imp 11917 11924
all 11925
all 11926
spec 159 664 1813
spec 11927 664 11928
spec 11912 398 11929
spec 11897 657 11930
spec 107 664 1813
mp 11885 11931 11932
mp 663 11933 1813
mp 11848 11880 11934
mp 11827 11842 11935
+ 1012 1
= 11937 11597
imp 11938 89
all 11939
imp 11940 89
= 11819 1012
imp 11942 89
all 11943
imp 11944 89
= 11833 11782
imp 11946 89
all 11947
imp 11948 89
+ 11782 1
= 11950 5
imp 11951 89
all 11952
imp 11953 89
imp 11954 11837
imp 11949 11955
+ 11799 1544
+ 11957 1
= 11958 17
imp 11959 89
all 11960
imp 11961 89
= 11958 5
imp 11963 89
all 11964
imp 11965 89
imp 123 11966
imp 11962 11967
all 11968
spec 140 11840 1813
spec 11969 667 11970
spec 11956 668 11971
* 659 183
+ 11973 1
= 11974 1012
imp 11975 89
all 11976
imp 11977 89
= 11819 11973
imp 11979 89
all 11980
imp 11981 89
* 869 398
= 11833 11983
imp 11984 89
all 11985
imp 11986 89
+ 11983 1
= 11988 5
imp 11989 89
all 11990
imp 11991 89
imp 11992 11837
imp 11987 11993
* 657 6
spec 11969 11995 11970
spec 11994 667 11996
= 11840 11995
= 11818 1
imp 11999 11837
spec 125 11840 1813
spec 12000 11995 12001
= 1 11973
mulS 657 5
law 12004
refl 11995
law 12006
subst 12003 11995 11840 12005 12007
mp 11998 12002 12008
mp 11982 11997 12009
= 11988 1642
imp 12011 89
all 12012
imp 12013 89
imp 5105 12014
imp 8671 12015
= 1545 1544
imp 12017 89
all 12018
imp 12019 89
* 1544 17
+ 12021 1
= 12022 2067
imp 12023 89
all 12024
imp 12025 89
imp 123 12026
imp 12020 12027
all 12028
= 1887 127
imp 12030 89
all 12031
imp 12032 89
* 1744 17
+ 12034 1
= 12035 163
imp 12036 89
all 12037
imp 12038 89
imp 123 12039
imp 12033 12040
all 12041
all 12042
spec 172 657 1813
spec 12043 657 12044
spec 12029 6 12045
spec 12016 1 12046
mp 8667 12047 8706
mp 201 12048 1813
mp 11978 12010 12049
mp 11945 11972 12050
= 668 668
spec 11939 17 1813
mp 12052 12053 11703
intro 12054
mp 11941 12051 12055
mp 11823 11936 12056
mp 11778 11817 12057
= 668 665
= 11597 1
imp 12060 11792
spec 125 668 1813
spec 12061 665 12062
= 1 11584
refl 665
law 12065
subst 12064 665 464 1813 12066
subst 12060 464 665 12067 1813
mp 12059 12063 12068
mp 11774 12058 12069
mp 11768 11769 12070
intro 12071
imp 219 89
spec 655 1 1813
spec 654 5 12074
mp 12073 12075 1813
mp 201 12072 12076
intro 12077
dne 12078
intro 12079
intro 12080
intro 12081
gen 12082
gen 12083
gen 12084
gen 12085
gen 12086
gen 12087
mp 678 11762 12088
intro 12089
imp 945 89
spec 225 1 1813
spec 224 5 12092
mp 219 12093 7950
imp 1316 136
spec 125 5 1813
spec 12095 1 12096
subst 945 1 5 1813 3656
mp 119 12097 12098
mp 123 1813 12099
intro 12100
mp 12091 12094 12101
intro 12102
gen 12103
gen 12104
mp 656 12090 12105
intro 12106
+ 5 287
= 12108 142
spec 5074 287 1813
* 5 524
+ 17 12111
= 12112 1
spec 5639 287 5640
subst 12113 288 142 11549 12114
mp 12109 12110 12115
intro 12116
mp 5076 1813 12117
intro 12118
gen 12119
mp 291 11544 12120
intro 12121
dne 12122
intro 12123
gen 12124
gen 12125
gen 12126
gen 12127
mp 653 12107 12128
intro 12129
s 6109
* 12131 1
* 10836 17
s 12133
= 12132 12134
imp 12135 89
all 12136
imp 12137 89
imp 1268 12138
all 12139
imp 12140 89
all 12141
imp 219 468
imp 344 12143
all 12144
* 6 608
s 12146
* 12147 1
* 9458 17
s 12149
= 12148 12150
imp 12151 89
all 12152
imp 12153 89
imp 519 12154
all 12155
imp 12156 89
all 12157
imp 12158 89
imp 12145 12159
imp 459 12160
spec 538 17 1813
spec 12161 5 12162
mp 589 12163 1813
mp 596 12164 1813
+ 10841 127
= 5 12166
imp 12167 89
all 12168
imp 12169 89
imp 12170 89
imp 11407 12171
imp 12172 89
imp 795 10496
imp 779 12174
all 12175
all 12176
imp 12177 89
imp 12173 12178
imp 12179 89
imp 12180 89
all 12181
imp 12182 89
s 11546
* 523 464
+ 12185 17
* 12184 12186
+ 464 12187
= 12188 558
imp 12189 89
all 12190
imp 12191 89
imp 12192 89
imp 556 12193
imp 12194 89
* 10863 127
s 12196
* 10862 615
+ 12198 142
* 12197 12199
+ 615 12200
= 12201 617
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
imp 614 12206
imp 12207 89
imp 624 12208
imp 607 12209
all 12210
all 12211
imp 12212 89
imp 12195 12213
imp 12214 89
s 417
* 281 142
+ 12217 5
* 12216 12218
+ 142 12219
spec 12181 12220 1813
= 25 523
imp 12222 89
all 12223
imp 12224 89
imp 136 9688
spec 190 5 1813
spec 12226 281 12227
= 143 523
imp 12229 89
all 12230
imp 12231 89
imp 4010 136
imp 6029 12233
imp 123 731
imp 1805 12235
all 12236
spec 140 5 1813
spec 12237 127 12238
spec 12234 281 12239
mp 1800 12240 1813
+ 9361 1
= 12242 523
imp 12243 89
all 12244
imp 12245 89
= 143 9361
imp 12247 89
all 12248
imp 12249 89
* 51 464
= 4002 12251
imp 12252 89
all 12253
imp 12254 89
+ 12251 1
= 12256 5
imp 12257 89
all 12258
imp 12259 89
imp 12260 4010
imp 12255 12261
spec 4023 8799 4024
spec 12262 281 12263
= 127 8799
spec 7821 8799 7822
= 1 9361
spec 56 127 1813
refl 8799
law 12269
subst 12267 8799 127 12268 12270
mp 12265 12266 12271
mp 12250 12264 12272
= 143 142
imp 12274 89
all 12275
imp 12276 89
= 12256 664
imp 12278 89
all 12279
imp 12280 89
imp 4010 12281
imp 5981 12282
= 331 659
imp 12284 89
all 12285
imp 12286 89
+ 8400 1
= 12288 1012
imp 12289 89
all 12290
imp 12291 89
imp 123 12292
imp 12287 12293
all 12294
= 12288 163
imp 12296 89
all 12297
imp 12298 89
imp 123 12299
imp 589 12300
all 12301
all 12302
spec 172 51 1813
spec 12303 183 12304
spec 12295 127 12305
spec 12283 127 12306
spec 335 17 1813
mp 5977 12307 12308
spec 107 127 1813
mp 12277 12309 12310
mp 12246 12273 12311
mp 12232 12241 12312
mp 12225 12228 12313
mp 556 1813 12314
* 1 12218
+ 12316 142
* 12317 282
+ 12318 5
= 12220 12319
spec 12190 12317 1813
s 566
* 12322 12186
+ 464 12323
* 1 12186
+ 12325 464
* 12326 524
+ 12327 17
= 12324 12328
s 11408
* 10835 608
+ 12331 5
* 12330 12332
+ 608 12333
* 1 12332
+ 12335 608
* 12336 10836
+ 12337 5
= 12334 12338
all 12339
s 11431
* 10862 17
+ 12342 5
* 12341 12343
+ 17 12344
* 1 12343
+ 12346 17
* 12347 10863
+ 12348 5
= 12345 12349
all 12350
all 12351
spec 551 281 1813
spec 12352 142 12353
spec 12340 5 12354
spec 12329 1 12355
mp 12320 12321 12356
intro 12357
mp 12192 12315 12358
intro 12359
mp 12195 1813 12360
= 11486 12200
imp 12362 89
all 12363
imp 12364 89
* 10021 1
= 12366 5
imp 12367 89
all 12368
imp 12369 89
+ 786 5
= 12371 10058
imp 12372 89
all 12373
imp 12374 89
imp 12375 89
imp 10057 12376
imp 12377 89
imp 12370 12378
imp 10065 12379
+ 12331 127
* 12134 12381
= 184 10067
imp 12383 89
all 12384
imp 12385 89
+ 10072 17
= 819 12387
imp 12388 89
all 12389
imp 12390 89
imp 12391 89
imp 12386 12392
imp 12393 89
* 10067 1
= 12395 5
imp 12396 89
all 12397
imp 12398 89
+ 819 5
= 12400 12387
imp 12401 89
all 12402
imp 12403 89
imp 12404 89
imp 12386 12405
imp 12406 89
imp 12399 12407
imp 12394 12408
all 12409
= 184 10612
imp 12411 89
all 12412
imp 12413 89
+ 10617 17
= 1558 12415
imp 12416 89
all 12417
imp 12418 89
imp 12419 89
imp 12414 12420
imp 12421 89
* 10612 1
= 12423 5
imp 12424 89
all 12425
imp 12426 89
+ 1558 5
= 12428 12415
imp 12429 89
all 12430
imp 12431 89
imp 12432 89
imp 12414 12433
imp 12434 89
imp 12427 12435
imp 12422 12436
all 12437
all 12438
= 1701 558
imp 12440 89
all 12441
imp 12442 89
imp 12443 89
imp 556 12444
imp 12445 89
+ 1701 5
= 12447 558
imp 12448 89
all 12449
imp 12450 89
imp 12451 89
imp 556 12452
imp 12453 89
imp 570 12454
imp 12446 12455
all 12456
all 12457
all 12458
spec 584 608 1813
spec 12459 464 12460
spec 12439 5 12461
spec 12410 1 12462
spec 12380 12382 12463
mp 624 12464 1813
= 11486 12197
imp 12466 89
all 12467
imp 12468 89
* 869 615
s 12470
* 12471 142
s 12472
= 12366 12473
imp 12474 89
all 12475
imp 12476 89
* 12473 5
= 12366 12478
imp 12479 89
all 12480
imp 12481 89
imp 12477 12482
= 12395 17
imp 12484 89
all 12485
imp 12486 89
= 12395 69
imp 12488 89
all 12489
imp 12490 89
imp 12487 12491
all 12492
spec 364 12131 1813
spec 12493 12134 12494
spec 12483 12381 12495
* 6 615
s 12497
* 12498 1
= 12499 12473
imp 12500 89
all 12501
imp 12502 89
imp 5568 12503
spec 12504 5 1813
mp 607 12505 1813
mp 12469 12496 12506
mp 12365 12465 12507
intro 12508
intro 12509
gen 12510
gen 12511
mp 12212 12361 12512
intro 12513
mp 12215 12221 12514
intro 12515
mp 12183 1813 12516
intro 12517
gen 12518
mp 12142 12165 12519
intro 12520
dne 12521
intro 12522
intro 12523
intro 12524
gen 12525
gen 12526
gen 12527
gen 12528
mp 648 12130 12529
intro 12530
mp 556 1813 1813
intro 12532
intro 12533
mp 564 1813 12534
intro 12535
dne 12536
mp 556 1813 12537
mp 562 1813 1813
intro 12539
intro 12540
mp 564 1813 12541
intro 12542
dne 12543
+ 608 17
= 12545 12166
imp 12546 89
all 12547
imp 12548 89
= 11408 17
imp 12550 89
all 12551
+ 615 127
+ 10868 142
= 12553 12554
imp 12555 89
all 12556
imp 12557 89
* 8 10836
+ 12559 127
= 12545 12560
spec 12556 8 1813
* 18 10863
+ 12563 142
= 7233 12564
* 5 10836
+ 12566 127
subst 3155 608 12567 1813 3264
* 17 10863
+ 12569 142
+ 12570 1
= 12571 12564
* 10863 5
= 1 12573
refl 11408
law 12575
subst 12574 11408 17 1813 12576
subst 1080 17 11408 12577 3830
+ 12570 12573
= 12579 1
* 1 4496
* 5 4496
+ 3040 127
+ 12582 12583
+ 5 12584
+ 3266 12585
+ 12581 12586
+ 1 12587
= 1 12564
= 12564 1
+ 12582 3040
+ 5 12591
+ 3266 12592
+ 12581 12593
+ 1 12594
+ 12595 127
* 5 4562
* 17 4562
+ 12598 3042
+ 17 12599
+ 6952 12600
+ 12597 12601
+ 5 12602
+ 12603 142
= 12604 1
+ 12594 127
+ 1 12606
+ 12602 142
+ 5 12608
= 12609 8
= 12608 1
+ 12593 127
+ 12581 12612
+ 12601 142
+ 12597 12614
+ 12597 1
= 12615 12616
= 12614 1
+ 12592 127
+ 3266 12619
+ 12600 142
+ 6952 12621
+ 6952 1
= 12622 12623
= 12621 1
+ 12591 127
+ 5 12626
+ 12599 142
+ 17 12628
= 12629 25
+ 12599 1
+ 3042 1
+ 12598 12632
= 12631 12633
* 608 615
* 127 12635
+ 12636 5
+ 12637 1
+ 12636 8
= 12638 12639
all 12640
spec 23 12582 1813
spec 12641 3040 12642
spec 12634 127 12643
refl 12627
law 12645
subst 12630 12626 12584 12644 12646
+ 12600 1
+ 17 12631
= 12648 12649
+ 127 8
= 174 12651
all 12652
spec 23 5 1813
spec 12653 12591 12654
spec 12650 127 12655
subst 12625 12627 12585 12647 12656
refl 12620
law 12658
subst 12624 12619 12585 12657 12659
+ 12601 1
+ 6952 12648
= 12661 12662
+ 6954 5
+ 12664 1
+ 6954 8
= 12665 12666
all 12667
spec 23 3266 1813
spec 12668 12592 12669
spec 12663 127 12670
subst 12618 12620 12586 12660 12671
refl 12613
law 12673
subst 12617 12612 12586 12672 12674
+ 12602 1
+ 12597 12661
= 12676 12677
* 17 12635
+ 12679 5
+ 12680 1
+ 12679 8
= 12681 12682
all 12683
spec 23 12581 1813
spec 12684 12593 12685
spec 12678 127 12686
subst 12611 12613 12587 12675 12687
refl 12607
law 12689
subst 12610 12606 12587 12688 12690
+ 12603 1
+ 5 12676
= 12692 12693
spec 23 1 1813
spec 22 12594 12695
spec 12694 127 12696
subst 12605 12607 12588 12691 12697
= 12564 3425
= 12563 1
+ 4496 464
+ 51 12701
* 13 12702
+ 4562 608
+ 51 12704
* 7655 12705
= 12706 1
+ 12581 3266
+ 1 12708
+ 12709 12592
+ 12597 6952
+ 5 12711
+ 12712 12600
= 12713 1
+ 12708 12592
+ 1 12715
+ 12711 12600
+ 5 12717
= 12718 8
+ 12711 1
+ 12597 12623
= 12720 12721
spec 12684 3266 12685
spec 12722 12592 12723
refl 12716
law 12725
subst 12719 12715 12594 12724 12726
+ 12712 1
+ 5 12720
= 12728 12729
spec 22 12708 12695
spec 12730 12592 12731
subst 12714 12716 12595 12727 12732
* 1 12702
* 5 12702
+ 12734 12735
* 5 12705
* 17 12705
+ 12737 12738
= 12739 1
+ 12709 12735
+ 12712 12738
= 12742 12728
= 12738 1
* 5 51
* 5 12701
+ 12745 12746
* 17 12704
+ 4255 12748
= 12749 1
+ 5 12746
+ 17 12748
= 12752 25
+ 4562 1
* 17 12754
+ 12598 70
= 12755 12756
* 127 8
+ 163 353
= 12758 12759
all 12760
spec 74 5 1813
spec 12761 4496 12762
spec 12757 464 12763
refl 12751
law 12765
subst 12753 12746 12591 12764 12766
+ 1 12748
= 12749 12768
spec 53 5 1813
refl 12747
law 12771
subst 12769 12745 5 12770 12772
subst 12750 12751 12592 12767 12773
* 17 331
+ 4255 70
= 12775 12776
spec 12761 51 12762
spec 12777 12701 12778
subst 12744 12747 12592 12774 12779
refl 12741
law 12781
subst 12743 12735 12592 12780 12782
+ 1 12738
= 12739 12784
= 12737 1
* 1 12701
+ 52 12787
* 5 12704
+ 12745 12789
= 12790 1
+ 1 12787
+ 5 12789
= 12793 8
* 5 12754
+ 12597 59
= 12795 12796
spec 74 1 1813
spec 73 4496 12798
spec 12797 464 12799
refl 12792
law 12801
subst 12794 12787 12708 12800 12802
+ 1 12789
= 12790 12804
spec 53 1 1813
refl 12788
law 12807
subst 12805 52 1 12806 12808
subst 12791 12792 12709 12803 12809
* 5 331
+ 12745 59
= 12811 12812
spec 73 51 12798
spec 12813 12701 12814
subst 12786 12788 12709 12810 12815
refl 12736
law 12817
subst 12785 12734 12709 12816 12818
subst 12740 12741 12710 12783 12819
* 7655 1
+ 59 70
= 12821 12822
spec 80 1 1813
spec 79 5 12824
spec 12823 12702 12825
subst 12707 12736 12710 12820 12826
subst 12707 12710 12595 12733 12827
* 13 10836
* 7655 10863
= 12830 12821
= 10863 1
+ 12701 51
+ 12704 51
= 12834 1
+ 51 464
+ 4496 12836
+ 4562 331
+ 51 12754
= 12838 12839
+ 12635 8
+ 12635 1
+ 5 12842
= 12841 12843
all 12844
spec 34 4496 1813
spec 12845 51 12846
spec 12840 464 12847
+ 464 51
+ 4496 12849
+ 608 51
+ 4562 12851
= 12852 12754
spec 7305 51 7306
refl 12850
law 12855
subst 12853 12849 12836 12854 12856
+ 12704 1
+ 4562 1552
= 12858 12859
+ 12635 5
+ 12861 1
= 12862 12841
all 12863
spec 23 4496 1813
spec 12864 464 12865
spec 12860 51 12866
subst 12835 12850 12837 12857 12867
subst 12835 12837 12702 12848 12868
s 12701
= 1 12834
+ 12701 0
s 12872
+ 12704 0
s 12874
= 12875 208
add0 12701
law 12877
refl 12873
law 12879
subst 12876 12872 12701 12878 12880
addS 12701 0
law 12882
subst 12835 12873 12870 12881 12883
refl 12833
law 12885
subst 12871 12833 12870 12884 12886
= 10863 208
= 10862 1
+ 51 142
* 12890 464
* 12836 608
= 12892 1
+ 464 4496
spec 7305 4496 7306
+ 12251 4496
* 51 608
+ 12897 4562
+ 1 4562
= 12898 12899
spec 56 464 1813
refl 12896
law 12902
subst 12900 12251 464 12901 12903
* 12836 1
+ 55 1173
= 12905 12906
+ 51 5
* 12908 1
+ 55 59
= 12909 12910
all 12911
spec 80 51 1813
spec 12912 142 12913
spec 12907 464 12914
subst 12893 12896 12894 12904 12915
subst 12893 12894 12701 12895 12916
= 10862 3015
= 659 1
+ 142 51
spec 6944 51 6945
= 1 12849
= 12849 1
+ 142 0
s 12924
+ 464 0
s 12926
= 12927 208
add0 142
law 12929
refl 12925
law 12931
subst 12928 12924 142 12930 12932
addS 142 0
law 12934
subst 12923 12925 657 12933 12935
refl 12920
law 12937
subst 12922 12920 657 12936 12938
subst 12919 12920 12890 12921 12939
refl 10835
law 12941
subst 12918 657 12890 12940 12942
subst 12889 12891 12701 12917 12943
refl 10836
law 12945
subst 12888 10835 12701 12944 12946
subst 12832 12870 12833 12887 12947
subst 12832 12833 12702 12869 12948
refl 12829
law 12950
subst 12831 10836 12702 12949 12951
= 12563 10868
refl 12559
law 12954
subst 12953 8 13 7677 12955
subst 12700 12829 12703 12952 12956
subst 12700 12703 12595 12828 12957
refl 12560
law 12959
subst 12699 12559 12595 12958 12960
subst 12590 12596 12588 12698 12961
subst 12589 12560 12588 12962 12960
+ 12585 12709
+ 3042 142
+ 12598 12965
+ 17 12966
+ 12967 12712
= 12968 1
+ 3266 12584
+ 12581 12970
+ 1 12971
+ 5 12972
+ 6952 12966
+ 12597 12974
+ 5 12975
+ 17 12976
= 12977 1
+ 5 12971
+ 1 12979
+ 17 12975
+ 5 12981
= 12982 8
= 12981 1
+ 5 12970
+ 12581 12985
+ 17 12974
+ 12597 12987
= 12988 12616
+ 17 12623
+ 6952 25
= 12990 12991
+ 5 128
= 12651 12993
all 12994
spec 34 5 1813
spec 12995 3266 12996
spec 12992 12584 12997
refl 12986
law 12999
subst 12989 12985 12586 12998 13000
+ 17 12616
+ 12597 25
= 13002 13003
spec 12995 12581 12996
spec 13004 12970 13005
subst 12984 12986 12587 13001 13006
refl 12980
law 13008
subst 12983 12979 12587 13007 13009
spec 12995 1 12996
spec 32 12971 13011
subst 12978 12980 12588 13010 13012
+ 12584 12709
+ 5 13014
+ 12966 12712
+ 17 13016
= 13017 25
= 13016 1
+ 3266 12583
+ 12581 13020
+ 1 13021
+ 12582 13022
+ 6952 12965
+ 12597 13024
+ 5 13025
+ 12598 13026
= 13027 1
+ 12582 13021
+ 1 13029
+ 12598 13025
+ 5 13031
= 13032 8
= 13031 1
+ 12582 13020
+ 12581 13035
+ 12598 13024
+ 12597 13037
= 13038 12616
+ 12598 12623
+ 12598 1
+ 6952 13041
= 13040 13042
+ 12636 1
+ 5 13044
= 12639 13045
all 13046
spec 34 12582 1813
spec 13047 3266 13048
spec 13043 12583 13049
refl 13036
law 13051
subst 13039 13035 12970 13050 13052
+ 12598 12616
+ 12597 13041
= 13054 13055
spec 13047 12581 13048
spec 13056 13020 13057
subst 13034 13036 12971 13053 13058
refl 13030
law 13060
subst 13033 13029 12971 13059 13061
+ 12598 8
+ 5 13041
= 13063 13064
spec 13047 1 13048
spec 13065 13021 13066
subst 13028 13030 12972 13062 13067
+ 12583 12709
+ 12582 13069
+ 12965 12712
+ 12598 13071
= 13072 13041
= 13071 1
+ 3266 127
+ 12581 13075
+ 1 13076
+ 3040 13077
+ 6952 142
+ 12597 13079
+ 5 13080
+ 3042 13081
= 13082 1
+ 3040 13076
+ 1 13084
+ 3042 13080
+ 5 13086
= 13087 8
= 13086 1
+ 3040 13075
+ 12581 13090
+ 3042 13079
+ 12597 13092
= 13093 12616
+ 3042 12623
+ 6952 12632
= 13095 13096
+ 6882 8
+ 6882 1
+ 5 13099
= 13098 13100
all 13101
spec 34 3040 1813
spec 13102 3266 13103
spec 13097 127 13104
refl 13091
law 13106
subst 13094 13090 13020 13105 13107
+ 3042 12616
+ 12597 12632
= 13109 13110
spec 13102 12581 13103
spec 13111 13075 13112
subst 13089 13091 13021 13108 13113
refl 13085
law 13115
subst 13088 13084 13021 13114 13116
+ 3042 8
+ 5 12632
= 13118 13119
spec 13102 1 13103
spec 13120 13076 13121
subst 13083 13085 13022 13117 13122
+ 127 12709
+ 3040 13124
+ 142 12712
+ 3042 13126
= 13127 12632
= 13126 1
+ 127 12708
+ 1 13130
+ 142 12711
+ 5 13132
= 13133 8
= 13132 1
+ 127 3266
+ 12581 13136
+ 142 6952
+ 12597 13138
= 13139 12616
spec 6826 3266 6827
refl 13137
law 13142
subst 13140 13136 13075 13141 13143
+ 142 12616
+ 12597 143
= 13145 13146
+ 464 8
+ 5 4002
= 13148 13149
all 13150
spec 34 127 1813
spec 13151 12581 13152
spec 13147 3266 13153
subst 13135 13137 13076 13144 13154
refl 13131
law 13156
subst 13134 13130 13076 13155 13157
+ 142 8
+ 5 143
= 13159 13160
spec 13151 1 13152
spec 13161 12708 13162
subst 13129 13131 13077 13158 13163
refl 13125
law 13165
subst 13128 13124 13077 13164 13166
+ 12965 1
+ 3042 143
= 13168 13169
+ 6882 5
+ 13171 1
= 13172 13098
all 13173
spec 23 3040 1813
spec 13174 127 13175
spec 13170 12709 13176
subst 13074 13125 13078 13167 13177
subst 13074 13078 13022 13123 13178
refl 13070
law 13180
subst 13073 13069 13022 13179 13181
+ 12966 1
+ 12598 13168
= 13183 13184
spec 12641 12583 12642
spec 13185 12709 13186
subst 13019 13070 13023 13182 13187
subst 13019 13023 12972 13068 13188
refl 13015
law 13190
subst 13018 13014 12972 13189 13191
+ 12967 1
+ 17 13183
= 13193 13194
spec 12653 12584 12654
spec 13195 12709 13196
subst 12969 13015 12973 13192 13197
subst 12969 12973 12588 13013 13198
+ 12585 11408
+ 12967 12573
= 13201 13193
= 12573 1
* 12702 1
* 12705 5
= 13205 1
* 12701 1
+ 55 13207
* 12704 5
+ 262 13209
= 13210 1
+ 1 13207
+ 5 13209
= 13213 8
= 13209 1
+ 4778 1173
* 4562 5
+ 13217 4573
= 13218 1
+ 12581 1173
+ 12597 4573
= 13221 12616
spec 3034 1 3035
refl 13220
law 13224
subst 13222 1173 3266 13223 13225
= 13218 7966
= 13217 1
* 142 3266
* 464 6952
= 13230 1
* 4751 464
* 3040 1
* 5 1173
= 13233 13234
spec 85 142 4848
spec 13235 464 13236
* 1206 464
* 1171 608
= 13239 3015
spec 4731 1 4732
refl 13238
law 13242
subst 13240 1206 4751 13241 13243
= 1 13239
spec 4948 1 4949
spec 4763 464 13246
subst 13245 13238 13229 13247 13243
subst 13231 13238 13232 13244 13248
subst 13231 13232 12581 13237 13249
* 464 4573
= 13251 1173
refl 4779
law 13253
subst 13252 1173 3266 13223 13254
* 4562 1
* 464 2027
= 13256 13257
spec 4948 464 4949
spec 13258 1 13259
subst 13228 4779 13229 13255 13260
subst 13228 13229 12581 13250 13261
refl 13216
law 13263
subst 13227 4778 12581 13262 13264
subst 13219 13220 12708 13226 13265
* 12704 1
+ 13256 2027
= 13267 13268
* 12861 1
* 12635 1
+ 13271 59
= 13270 13272
all 13273
spec 80 4496 1813
spec 13274 464 13275
spec 13269 1 13276
subst 13215 13216 12708 13266 13277
refl 13212
law 13279
subst 13214 13207 12708 13278 13280
+ 1 13209
= 13210 13282
spec 56 1 1813
refl 13208
law 13285
subst 13283 55 1 13284 13286
subst 13211 13212 12709 13281 13287
* 12705 1
+ 55 13267
= 13289 13290
spec 12912 12701 12913
spec 13291 1 13292
subst 13206 13208 12709 13288 13293
= 12573 64
subst 13295 10836 12702 12949 12576
subst 13203 13204 12709 13294 13296
refl 13200
law 13298
subst 13202 11408 12709 13297 13299
+ 1 12573
= 12579 13301
= 12570 1
= 12570 3425
= 12569 1
= 12569 70
refl 12566
law 13307
subst 13306 10836 12702 12949 13308
subst 13305 12735 12592 12780 13309
refl 12567
law 13311
subst 13304 12566 12592 13310 13312
subst 13303 12619 12585 12657 13313
+ 12567 11408
refl 13315
law 13316
subst 13302 12567 12585 13314 13317
subst 12580 13200 12964 13300 13318
subst 12580 12964 12588 13199 13319
subst 12580 12588 12560 12963 13320
subst 12572 11408 17 12578 13321
subst 12565 12567 608 12568 13322
mp 12561 12562 13323
intro 13324
mp 12558 1813 13325
intro 13326
gen 13327
mp 12552 1813 13328
intro 13329
dne 13330
mp 12549 1813 13331
intro 13332
gen 13333
mp 561 12544 13334
intro 13335
dne 13336
mp 575 12538 13337
intro 13338
intro 13339
intro 13340
gen 13341
gen 13342
gen 13343
gen 13344
gen 13345
mp 585 12531 13346
intro 13347
* 762 1301
+ 127 13349
= 13350 1
* 1 4453
* 127 127
* 17 13353
* 1 13354
+ 17 1446
+ 5 13356
+ 13355 13357
+ 4831 13358
+ 13352 13359
+ 64 13360
* 5 1301
+ 13362 127
* 13363 657
+ 13364 17
= 1 13365
= 13365 1
+ 13355 13356
+ 4831 13368
+ 13352 13369
+ 64 13370
+ 13371 5
* 5 1441
* 142 142
* 127 13374
* 5 13375
+ 127 4192
+ 13376 13377
+ 4735 13378
+ 13373 13379
+ 3003 13380
+ 13381 17
= 13382 1
+ 13370 5
+ 64 13384
+ 13380 17
+ 3003 13386
+ 3003 1
= 13387 13388
= 13386 1
+ 13369 5
+ 13352 13391
+ 13379 17
+ 13373 13393
+ 13373 1
= 13394 13395
= 13393 1
+ 13368 5
+ 4831 13398
+ 13378 17
+ 4735 13400
+ 4735 1
= 13401 13402
= 13400 1
+ 13356 5
+ 13355 13405
+ 13377 17
+ 13376 13407
+ 13376 1
= 13408 13409
= 13407 1
+ 5 1446
+ 17 13412
+ 127 25
+ 17 128
= 13414 13415
all 13161
spec 34 17 1813
spec 13417 5 13418
spec 13416 1446 13419
+ 1446 5
+ 17 13421
+ 4192 17
+ 127 13423
= 13424 128
+ 4192 1
+ 1 4192
= 13426 13427
spec 15 1446 1813
spec 13428 5 13429
refl 13422
law 13431
subst 13425 13421 13412 13430 13432
+ 13377 1
+ 127 13426
= 13434 13435
= 7712 13159
all 13437
spec 23 17 1813
spec 13438 1446 13439
spec 13436 5 13440
subst 13411 13422 13413 13433 13441
subst 13411 13413 13357 13420 13442
refl 13406
law 13444
subst 13410 13405 13357 13443 13445
+ 13378 1
+ 13376 13434
= 13447 13448
* 464 464
* 142 13450
* 17 13451
+ 13452 5
+ 13453 1
+ 13452 8
= 13454 13455
all 13456
spec 23 13355 1813
spec 13457 13356 13458
spec 13449 5 13459
subst 13404 13406 13358 13446 13460
refl 13399
law 13462
subst 13403 13398 13358 13461 13463
+ 13379 1
+ 4735 13447
= 13465 13466
* 17 4496
+ 13468 5
+ 13469 1
+ 13468 8
= 13470 13471
all 13472
spec 23 4831 1813
spec 13473 13368 13474
spec 13467 5 13475
subst 13397 13399 13359 13464 13476
refl 13392
law 13478
subst 13396 13391 13359 13477 13479
+ 13380 1
+ 13373 13465
= 13481 13482
* 17 4411
+ 13484 5
+ 13485 1
+ 13484 8
= 13486 13487
all 13488
spec 23 13352 1813
spec 13489 13369 13490
spec 13483 5 13491
subst 13390 13392 13360 13480 13492
refl 13385
law 13494
subst 13389 13384 13360 13493 13495
+ 13381 1
+ 3003 13481
= 13497 13498
+ 13421 1
+ 1446 8
= 13500 13501
all 13502
spec 23 64 1813
spec 13503 13370 13504
spec 13499 5 13505
subst 13383 13385 13361 13496 13506
= 13365 42
= 13364 1
+ 4831 17
+ 64 13510
+ 51 127
* 13511 13512
+ 4735 127
+ 3003 13514
* 13515 12890
= 13516 1
+ 64 13352
+ 13518 13369
+ 3003 13373
+ 13520 1
+ 3003 13395
= 13521 13522
spec 13503 13352 13504
spec 13523 13369 13524
* 64 13512
* 13510 13512
+ 13526 13527
* 3003 12890
* 13514 12890
+ 13529 13530
= 13531 1
+ 13518 13527
+ 13520 13530
= 13534 13521
= 13530 1
+ 4831 13355
+ 13537 13356
+ 4735 13376
+ 13539 1
+ 4735 13409
= 13540 13541
spec 13473 13355 13474
spec 13542 13356 13543
* 4831 13512
* 17 13512
+ 13545 13546
* 4735 12890
* 127 12890
+ 13548 13549
= 13550 1
+ 13537 13546
+ 13539 13549
= 13553 13540
= 13549 1
+ 4255 1446
* 127 51
+ 13557 4192
= 13558 13427
refl 13556
law 13560
subst 13559 4255 17 4256 13561
* 127 331
+ 13557 353
= 13563 13564
* 142 8
+ 1204 1206
= 13566 13567
all 13568
spec 74 17 1813
spec 13569 51 13570
spec 13565 127 13571
subst 13555 13556 13356 13562 13572
refl 13552
law 13574
subst 13554 13546 13356 13573 13575
+ 1 13549
= 13550 13577
= 13548 1
* 4831 51
* 4831 127
+ 13580 13581
* 4735 51
* 4735 142
+ 13583 13584
= 13585 1
+ 4831 13581
+ 4735 13584
= 13588 13402
= 13584 1
* 1446 127
* 1 13591
* 4192 142
* 5 13593
= 13594 59
spec 4898 127 4899
refl 13592
law 13597
subst 13595 13591 13354 13596 13598
* 4735 1
* 5 4896
= 13600 13601
spec 85 1446 4848
spec 13602 127 13603
subst 13590 13592 13355 13599 13604
refl 13587
law 13606
subst 13589 13581 13355 13605 13607
+ 1 13584
= 13585 13609
spec 53 4831 1813
refl 13582
law 13612
subst 13610 13580 4831 13611 13613
subst 13586 13587 13537 13608 13614
* 4735 331
+ 13583 13600
= 13616 13617
* 13468 8
* 13468 5
* 13468 1
+ 13620 13621
= 13619 13622
all 13623
spec 74 4831 1813
spec 13624 51 13625
spec 13618 127 13626
subst 13579 13582 13537 13615 13627
refl 13547
law 13629
subst 13578 13545 13537 13628 13630
subst 13551 13552 13538 13576 13631
* 13514 1
+ 13600 353
= 13633 13634
* 13469 1
+ 13621 59
= 13636 13637
all 13638
spec 80 4831 1813
spec 13639 17 13640
spec 13635 13512 13641
subst 13536 13547 13538 13632 13642
subst 13536 13538 13369 13544 13643
refl 13533
law 13645
subst 13535 13527 13369 13644 13646
+ 1 13530
= 13531 13648
= 13529 1
* 64 51
* 64 127
+ 13651 13652
* 3003 51
* 3003 142
+ 13654 13655
= 13656 1
+ 64 13652
+ 3003 13655
= 13659 13388
* 3003 1
* 5 70
= 13661 13662
spec 85 5 4848
spec 13663 127 13664
refl 13658
law 13666
subst 13660 13652 13352 13665 13667
+ 1 13655
= 13656 13669
spec 53 64 1813
refl 13653
law 13672
subst 13670 13651 64 13671 13673
subst 13657 13658 13518 13668 13674
* 3003 331
+ 13654 13661
= 13676 13677
* 1446 8
* 1446 5
+ 13680 3005
= 13679 13681
all 13682
spec 74 64 1813
spec 13683 51 13684
spec 13678 127 13685
subst 13650 13653 13518 13675 13686
refl 13528
law 13688
subst 13649 13526 13518 13687 13689
subst 13532 13533 13519 13647 13690
* 13515 1
+ 13661 13633
= 13692 13693
* 13421 1
+ 3005 59
= 13695 13696
all 13697
spec 80 64 1813
spec 13698 13510 13699
spec 13694 13512 13700
subst 13517 13528 13519 13691 13701
subst 13517 13519 13371 13525 13702
* 13511 398
* 13515 657
= 13705 13692
= 657 1
+ 127 51
spec 6826 51 6827
= 1 12920
= 12920 1
s 5512
= 12925 208
refl 13712
law 13714
subst 13713 5512 127 5514 13715
addS 127 0
law 13717
subst 13711 13712 398 13716 13718
refl 13708
law 13720
subst 13710 13708 398 13719 13721
subst 13707 13708 13512 13709 13722
refl 13704
law 13724
subst 13706 398 13512 13723 13725
* 1 657
= 13364 13727
= 13363 1
+ 64 4831
+ 13730 17
+ 3003 4735
+ 13732 1
+ 3003 13402
= 13733 13734
spec 13503 4831 13504
spec 13735 17 13736
= 13363 7233
= 13362 1
* 1 13412
* 5 25
+ 3003 59
= 13741 13742
spec 73 5 12798
spec 13743 1446 13744
= 13362 59
= 1301 1
= 1301 42
refl 541
law 13749
subst 13748 448 1446 4840 13750
subst 13747 13421 13412 13430 13751
refl 544
law 13753
subst 13746 541 13412 13752 13754
subst 13739 13740 13730 13745 13755
refl 545
law 13757
subst 13738 544 13730 13756 13758
subst 13729 13731 13511 13737 13759
refl 546
law 13761
subst 13728 545 13511 13760 13762
subst 13509 13704 13513 13726 13763
subst 13509 13513 13371 13703 13764
refl 547
law 13766
subst 13508 546 13371 13765 13767
subst 13367 13372 13361 13507 13768
subst 13366 547 13361 13769 13767
+ 13355 13412
+ 4831 13771
+ 13352 13772
+ 64 13773
+ 17 13774
+ 17 4192
+ 13376 13776
+ 4735 13777
+ 13373 13778
+ 3003 13779
+ 127 13780
= 13781 1
+ 17 13773
+ 64 13783
+ 127 13779
+ 3003 13785
= 13786 13388
= 13785 1
+ 17 13772
+ 13352 13789
+ 127 13778
+ 13373 13791
= 13792 13395
= 13791 1
+ 17 13771
+ 4831 13795
+ 127 13777
+ 4735 13797
= 13798 13402
= 13797 1
+ 13355 13413
+ 127 13776
+ 13376 13802
= 13803 13409
refl 13801
law 13805
subst 13804 13413 13357 13420 13806
+ 127 13409
+ 13376 128
= 13808 13809
spec 13417 13355 13418
spec 13810 13412 13811
subst 13800 13801 13358 13807 13812
refl 13796
law 13814
subst 13799 13795 13358 13813 13815
+ 127 13402
+ 4735 128
= 13817 13818
spec 13417 4831 13418
spec 13819 13771 13820
subst 13794 13796 13359 13816 13821
refl 13790
law 13823
subst 13793 13789 13359 13822 13824
+ 127 13395
+ 13373 128
= 13826 13827
spec 13417 13352 13418
spec 13828 13772 13829
subst 13788 13790 13360 13825 13830
refl 13784
law 13832
subst 13787 13783 13360 13831 13833
+ 127 13388
+ 3003 128
= 13835 13836
spec 13417 64 13418
spec 13837 13773 13838
subst 13782 13784 13361 13834 13839
= 13350 128
= 13349 1
+ 1 3017
+ 51 13843
* 13844 13412
+ 5 4454
+ 51 13846
* 13847 13776
= 13848 1
+ 13352 13537
+ 64 13850
+ 13412 13851
+ 13373 13539
+ 3003 13853
+ 13776 13854
= 13855 1
+ 13355 1446
+ 4831 13857
+ 13352 13858
+ 64 13859
+ 5 13860
+ 13376 4192
+ 4735 13862
+ 13373 13863
+ 3003 13864
+ 17 13865
= 13866 1
+ 5 13859
+ 64 13868
+ 17 13864
+ 3003 13870
= 13871 13388
= 13870 1
+ 5 13858
+ 13352 13874
+ 17 13863
+ 13373 13876
= 13877 13395
= 13876 1
+ 5 13857
+ 4831 13880
+ 17 13862
+ 4735 13882
= 13883 13402
+ 17 13409
+ 13376 25
= 13885 13886
spec 12995 13355 12996
spec 13887 1446 13888
refl 13881
law 13890
subst 13884 13880 13771 13889 13891
+ 17 13402
+ 4735 25
= 13893 13894
spec 12995 4831 12996
spec 13895 13857 13896
subst 13879 13881 13772 13892 13897
refl 13875
law 13899
subst 13878 13874 13772 13898 13900
+ 17 13395
+ 13373 25
= 13902 13903
spec 12995 13352 12996
spec 13904 13858 13905
subst 13873 13875 13773 13901 13906
refl 13869
law 13908
subst 13872 13868 13773 13907 13909
+ 17 13388
+ 3003 25
= 13911 13912
spec 12995 64 12996
spec 13913 13859 13914
subst 13867 13869 13774 13910 13915
+ 1446 13851
+ 5 13917
+ 4192 13854
+ 17 13919
= 13920 25
= 13919 1
+ 1446 13850
+ 64 13923
+ 4192 13853
+ 3003 13925
= 13926 13388
= 13925 1
+ 1446 13537
+ 13352 13929
+ 4192 13539
+ 13373 13931
= 13932 13395
= 13931 1
+ 1446 13355
+ 4831 13935
+ 4192 13376
+ 4735 13937
= 13938 13402
spec 13428 13355 13429
refl 13936
law 13941
subst 13939 13935 13857 13940 13942
+ 4192 13402
+ 4735 13426
= 13944 13945
+ 4496 8
+ 4496 1
+ 5 13948
= 13947 13949
all 13950
spec 34 1446 1813
spec 13951 4831 13952
spec 13946 13355 13953
subst 13934 13936 13858 13943 13954
refl 13930
law 13956
subst 13933 13929 13858 13955 13957
+ 4192 13395
+ 13373 13426
= 13959 13960
spec 13951 13352 13952
spec 13961 13537 13962
subst 13928 13930 13859 13958 13963
refl 13924
law 13965
subst 13927 13923 13859 13964 13966
+ 4192 13388
+ 3003 13426
= 13968 13969
spec 13951 64 13952
spec 13970 13850 13971
subst 13922 13924 13860 13967 13972
refl 13918
law 13974
subst 13921 13917 13860 13973 13975
+ 13776 1
+ 17 13426
= 13977 13978
spec 12653 1446 12654
spec 13979 13851 13980
subst 13856 13918 13861 13976 13981
subst 13856 13861 13774 13916 13982
* 51 13412
* 13843 13412
+ 13984 13985
* 51 13776
* 13846 13776
+ 13987 13988
= 13989 1
+ 13412 13985
+ 13776 13988
= 13992 13977
= 13988 1
+ 13352 13355
+ 13730 13995
+ 13373 13376
+ 13732 13997
= 13998 1
+ 4831 13995
+ 64 14000
+ 4735 13997
+ 3003 14002
= 14003 13388
+ 4735 13395
+ 13373 13402
= 14005 14006
+ 13468 1
+ 5 14008
= 13471 14009
all 14010
spec 34 4831 1813
spec 14011 13352 14012
spec 14007 13355 14013
refl 14001
law 14015
subst 14004 14000 13850 14014 14016
spec 13735 13995 13736
subst 13999 14001 13851 14017 14018
* 3017 13412
+ 13740 14020
* 5 13776
* 4454 13776
+ 14022 14023
= 14024 1
+ 13730 14020
+ 13732 14023
= 14027 13733
= 14023 1
* 3017 5
* 3017 1446
+ 14030 14031
* 4454 17
* 4454 4192
+ 14033 14034
= 14035 1
+ 13352 14031
+ 13373 14034
= 14038 13395
= 14034 1
* 127 1446
* 1 14041
* 142 4192
* 5 14043
= 14044 59
= 14043 1
* 448 127
* 1300 142
= 14048 4751
refl 14047
law 14050
subst 14049 448 1446 4840 14051
= 1 14048
* 142 353
= 4818 14054
spec 4764 17 4765
spec 14055 127 14056
subst 14053 14047 14041 14057 14051
subst 14046 14047 13591 14052 14058
subst 14046 13591 13354 13596 14059
refl 14042
law 14061
subst 14045 14041 13354 14060 14062
spec 4847 1446 4849
subst 14040 14042 13355 14063 14064
refl 14037
law 14066
subst 14039 14031 13355 14065 14067
+ 1 14034
= 14035 14069
= 14033 1
* 1 163
* 5 161
= 14073 59
refl 14072
law 14075
subst 14074 163 4453 4754 14076
spec 4847 5 4849
subst 14071 14072 13352 14077 14078
refl 14032
law 14080
subst 14070 14030 13352 14079 14081
subst 14036 14037 13995 14068 14082
* 4454 25
+ 14033 4845
= 14084 14085
* 1436 8
* 1436 5
* 1436 1
+ 14088 14089
= 14087 14090
all 14091
spec 74 3017 1813
spec 14092 5 14093
spec 14086 1446 14094
subst 14029 14032 13995 14083 14095
refl 14026
law 14097
subst 14028 14020 13995 14096 14098
+ 1 14023
= 14024 14100
refl 14021
law 14102
subst 14101 13740 13730 13745 14103
subst 14025 14026 13996 14099 14104
* 13846 1
+ 59 4845
= 14106 14107
spec 79 3017 12824
spec 14108 13412 14109
subst 13994 14021 13996 14105 14110
subst 13994 13996 13851 14019 14111
refl 13991
law 14113
subst 13993 13985 13851 14112 14114
+ 1 13988
= 13989 14116
= 13987 1
* 51 1446
+ 262 14119
* 51 4192
+ 8400 14121
= 14122 1
+ 5 14119
+ 17 14121
= 14125 25
spec 56 1446 1813
refl 14124
law 14128
subst 14126 14119 1446 14127 14129
+ 1 14121
= 14122 14131
spec 56 5 1813
refl 14120
law 14134
subst 14132 262 5 14133 14135
subst 14123 14124 13412 14130 14136
* 51 25
+ 8400 55
= 14138 14139
* 51 8
+ 262 55
= 14141 14142
all 14143
spec 74 51 1813
spec 14144 5 14145
spec 14140 1446 14146
subst 14118 14120 13412 14137 14147
refl 13986
law 14149
subst 14117 13984 13412 14148 14150
subst 13990 13991 13852 14115 14151
* 13847 1
+ 55 14106
= 14153 14154
spec 12912 13843 12913
spec 14155 13412 14156
subst 13849 13986 13852 14152 14157
subst 13849 13852 13774 13983 14158
* 13844 541
* 13847 1301
= 14161 14153
refl 14160
law 14163
subst 14162 541 13412 13752 14164
* 1 1301
= 13349 14166
= 762 1
+ 13843 51
+ 13846 51
= 14170 1
+ 51 3017
+ 1 14172
+ 5 331
+ 51 8
= 14174 14175
spec 34 1 1813
spec 33 51 14177
spec 14176 3017 14178
+ 3017 51
+ 1 14180
+ 4454 51
+ 5 14182
= 14183 8
+ 4454 1
+ 1 4454
= 14185 14186
spec 15 3017 1813
spec 14187 51 14188
refl 14181
law 14190
subst 14184 14180 14172 14189 14191
+ 13846 1
+ 5 14185
= 14193 14194
spec 22 3017 12695
spec 14195 51 14196
subst 14171 14181 14173 14192 14197
subst 14171 14173 13844 14179 14198
s 13843
= 1 14170
+ 13843 0
s 14202
+ 13846 0
s 14204
= 14205 208
add0 13843
law 14207
refl 14203
law 14209
subst 14206 14202 13843 14208 14210
addS 13843 0
law 14212
subst 14171 14203 14200 14211 14213
refl 14169
law 14215
subst 14201 14169 14200 14214 14216
= 762 208
= 664 1
* 13512 1
* 12890 5
= 14221 1
+ 55 353
+ 262 1204
= 14224 1
+ 1 353
+ 5 1204
= 14227 8
refl 14226
law 14229
subst 14228 353 3017 4854 14230
+ 1 1204
= 14224 14232
refl 14223
law 14234
subst 14233 55 1 13284 14235
subst 14225 14226 13843 14231 14236
* 12890 1
+ 55 1206
= 14238 14239
spec 12912 127 12913
spec 14240 1 14241
subst 14222 14223 13843 14237 14242
= 664 64
refl 403
law 14245
subst 14244 398 13512 13723 14246
subst 14219 14220 13843 14243 14247
refl 540
law 14249
subst 14218 403 13843 14248 14250
subst 14168 14200 14169 14217 14251
subst 14168 14169 13844 14199 14252
refl 542
law 14254
subst 14167 540 13844 14253 14255
subst 13842 14160 13845 14165 14256
subst 13842 13845 13774 14159 14257
refl 543
law 14259
subst 13841 542 13774 14258 14260
subst 13351 13775 13361 13840 14261
subst 13351 13361 547 13770 14262
gen 14263
gen 14264
gen 14265
gen 14266
mp 552 13348 14267
intro 14268
imp 519 12138
all 14270
imp 14271 89
all 14272
imp 14273 89
imp 219 14274
all 14275
spec 14275 1 1813
spec 107 1 1813
mp 107 14277 14278
intro 14279
imp 402 12138
all 14281
imp 14282 89
all 14283
imp 14284 89
imp 475 14285
imp 14275 14286
all 14287
= 7 0
imp 14289 89
all 14290
imp 14291 89
imp 14292 530
all 14293
imp 14294 89
all 14295
imp 14296 89
imp 112 14297
ind 14275
s 6046
* 14300 1
* 282 0
s 14302
= 14301 14303
imp 14304 89
all 14305
imp 14306 89
imp 14292 14307
all 14308
spec 14295 0 1813
spec 196 1 1813
imp 112 201
imp 280 14312
spec 5108 0 5109
spec 14313 1 14314
mp 14292 14315 1813
mp 112 14316 6249
mp 195 14311 14317
intro 14318
dne 14319
intro 14320
gen 14321
mp 14309 14310 14322
intro 14323
intro 14324
mp 14298 14299 14325
spec 11367 5 11368
mp 117 14327 11370
mp 475 14328 1813
mp 219 1813 14329
* 10863 17
s 14331
= 12148 14332
imp 14333 89
all 14334
imp 14335 89
imp 5089 14336
all 14337
imp 14338 89
all 14339
imp 14340 89
* 480 5
= 14342 12330
imp 14343 89
all 14344
imp 14345 89
imp 14346 89
all 14347
* 610 5
= 14349 12341
imp 14350 89
all 14351
imp 14352 89
imp 14353 89
all 14354
imp 14355 89
imp 1268 14356
imp 12277 14357
imp 10861 14358
imp 5166 14359
imp 6037 1824
imp 344 14361
all 14362
* 781 5
s 12366
= 14364 14365
imp 14366 89
all 14367
imp 14368 89
imp 14369 89
all 14370
imp 14371 89
imp 475 14372
imp 5076 14373
imp 14363 14374
imp 5195 14375
all 14376
imp 463 1857
imp 344 14378
all 14379
* 814 5
* 10141 1
s 14382
= 14381 14383
imp 14384 89
all 14385
imp 14386 89
imp 14387 89
all 14388
imp 14389 89
imp 475 14390
imp 249 14391
imp 14380 14392
imp 5232 14393
all 14394
all 14395
spec 496 127 1813
spec 14396 17 14397
spec 14377 17 14398
spec 14360 5 14399
mp 459 14400 1813
mp 471 14401 1813
spec 107 17 1813
mp 4982 14402 14403
mp 836 14404 1813
* 12471 17
s 14406
= 12499 14407
imp 14408 89
all 14409
imp 14410 89
imp 8221 14411
all 14412
imp 14413 89
all 14414
imp 14415 89
= 7 869
imp 14417 89
all 14418
imp 14419 89
* 11120 1
* 11151 17
s 14422
= 14421 14423
imp 14424 89
all 14425
imp 14426 89
imp 14420 14427
all 14428
imp 14429 89
all 14430
imp 14431 89
* 142 14407
+ 14433 17
* 12471 14434
s 14435
= 12499 14436
imp 14437 89
all 14438
imp 14439 89
imp 8221 14440
all 14441
* 17 12330
+ 14443 1
spec 14430 14444 1813
* 814 1
= 14446 5
imp 14447 89
all 14448
imp 14449 89
s 12573
* 12197 14451
* 127 14451
+ 14453 5
* 10863 14454
s 14455
= 1 14436
* 12471 1
s 14458
* 142 14459
+ 14460 1
* 12471 14461
s 14462
* 12473 14459
= 14463 14464
* 11151 1
s 14466
* 5 14467
+ 14468 1
* 11151 14469
s 14470
* 11151 5
s 14472
* 14473 14467
= 14471 14474
all 14475
spec 507 10863 1813
spec 14476 127 14477
spec 14465 5 14478
refl 14456
law 14480
subst 14457 14456 14452 14479 14481
imp 5422 89
* 12473 14407
= 12499 14484
imp 14485 89
all 14486
imp 14487 89
* 11151 464
s 14489
= 14446 14490
imp 14491 89
all 14492
imp 14493 89
* 14490 5
= 14446 14495
imp 14496 89
all 14497
imp 14498 89
imp 14494 14499
= 12423 17
imp 14501 89
all 14502
imp 14503 89
= 12423 69
imp 14505 89
all 14506
imp 14507 89
imp 14504 14508
all 14509
* 208 608
s 14511
spec 364 14512 1813
spec 14510 12197 14513
spec 14500 14451 14514
= 14421 14490
imp 14516 89
all 14517
imp 14518 89
imp 5568 14519
spec 14520 1 1813
spec 224 142 12092
spec 366 142 5090
mp 8221 14523 1813
mp 10288 14522 14524
mp 14483 14525 1813
mp 1309 14521 14526
mp 12503 14515 14527
mp 14488 1813 14528
intro 14529
* 11151 127
s 14531
* 14490 14532
= 14421 14533
imp 14534 89
all 14535
imp 14536 89
subst 945 1 142 1813 3656
* 869 786
s 14539
* 14540 1
= 14541 5
imp 14542 89
all 14543
imp 14544 89
* 14451 12197
= 1 14484
* 12473 1
* 1 12473
= 14548 14549
spec 66 12197 1813
spec 14550 14451 14551
refl 14452
law 14553
subst 14547 14452 14546 14552 14554
* 10111 1
= 14556 14407
imp 14557 89
all 14558
imp 14559 89
= 14541 14532
imp 14561 89
all 14562
imp 14563 89
* 14532 5
= 14541 14565
imp 14566 89
all 14567
imp 14568 89
imp 14564 14569
* 1544 819
s 14571
* 14572 1
= 14573 17
imp 14574 89
all 14575
imp 14576 89
= 14573 69
imp 14578 89
all 14579
imp 14580 89
imp 14577 14581
all 14582
spec 364 10082 1813
spec 14583 14451 14584
spec 14570 12197 14585
* 10082 17
= 14587 14451
spec 14558 17 1813
mp 14588 14589 1813
intro 14590
mp 14560 14586 14591
subst 14545 14546 14452 14555 14592
subst 14537 142 1 14538 14593
mp 14488 1813 14594
intro 14595
mp 14483 14530 14596
intro 14597
dne 14598
subst 14450 14452 14456 14482 14599
intro 14600
gen 14601
mp 14442 14445 14602
intro 14603
mp 14432 1813 14604
intro 14605
gen 14606
mp 14345 1813 14607
intro 14608
dne 14609
mp 14416 1813 14610
intro 14611
gen 14612
mp 14348 14405 14613
intro 14614
dne 14615
mp 14341 1813 14616
intro 14617
gen 14618
mp 14273 14330 14619
intro 14620
dne 14621
intro 14622
intro 14623
gen 14624
mp 14288 14326 14625
mp 14276 14280 14626
intro 14627
intro 14628
gen 14629
gen 14630
mp 539 14269 14631
intro 14632
s 163
* 17 14634
+ 14635 5
* 127 14636
s 14637
= 14638 1
* 17 17
* 5 14640
* 1 14641
+ 4339 3003
+ 14642 14643
+ 51 14644
s 448
* 14646 14634
= 1 14647
= 14647 1
+ 51 3003
+ 51 4339
* 14650 14651
+ 51 1446
+ 51 4453
* 14653 14654
= 14655 1
+ 14642 3003
+ 14651 14657
* 5 13354
+ 14659 1446
+ 14654 14660
= 14661 1
+ 4339 14657
+ 51 14663
+ 4453 14660
+ 51 14665
= 14666 331
+ 14659 1
+ 4453 14668
+ 4453 1
+ 14659 14670
= 14669 14671
+ 1441 8
+ 1441 1
+ 5 14674
= 14673 14675
all 14676
spec 34 4339 1813
spec 14677 14642 14678
spec 14672 3003 14679
refl 14664
law 14681
subst 14667 14663 14644 14680 14682
+ 14654 1
+ 51 14670
= 14684 14685
+ 12908 1
= 14687 14175
all 14688
spec 23 51 1813
spec 14689 4339 14690
spec 14686 14657 14691
subst 14662 14664 14645 14683 14692
* 51 14651
* 3003 14651
+ 14694 14695
* 51 14654
* 1446 14654
+ 14697 14698
= 14699 1
+ 14651 14695
+ 14654 14698
= 14702 14684
= 14698 1
+ 3003 14642
+ 1446 1
+ 1 1446
= 14706 14707
spec 15 3003 1813
spec 14708 14642 14709
* 3003 4339
+ 13654 14711
* 1446 51
* 1446 4453
+ 14713 14714
= 14715 1
+ 3003 14711
+ 1446 14714
= 14718 14706
= 14714 1
* 1 14640
* 5 14721
* 5 13353
* 17 14723
= 14724 1
* 64 14640
spec 13663 14640 13664
* 59 14640
* 69 13353
* 1 13353
= 14729 14730
= 70 4339
spec 66 5 1813
spec 14732 1 14733
refl 14728
law 14735
subst 14731 59 64 14734 14736
= 1 14729
spec 3011 1 3012
spec 84 14640 14739
subst 14738 14728 14722 14740 14736
subst 14725 14728 14726 14737 14741
subst 14725 14726 14642 14727 14742
* 17 4339
* 5 14744
* 127 4453
* 17 14746
= 14747 70
= 14746 1
* 4339 17
spec 4876 17 4877
* 70 17
* 163 127
= 14753 3017
refl 14752
law 14755
subst 14754 70 4339 4343 14756
= 1 14753
spec 3010 17 4887
subst 14758 14752 14744 14759 14756
subst 14749 14752 14750 14757 14760
subst 14749 14750 14721 14751 14761
refl 14745
law 14763
subst 14748 14744 14721 14762 14764
spec 3007 4339 3013
subst 14720 14745 14722 14765 14766
subst 14720 14722 14642 14743 14767
refl 14717
law 14769
subst 14719 14711 14642 14768 14770
+ 1 14714
= 14715 14772
spec 53 3003 1813
refl 14712
law 14775
subst 14773 13654 3003 14774 14776
subst 14716 14717 14705 14771 14777
* 1446 331
+ 14713 3005
= 14779 14780
* 4192 8
+ 4737 4896
= 14782 14783
all 14784
spec 74 3003 1813
spec 14785 51 14786
spec 14781 4339 14787
subst 14704 14712 14705 14778 14788
subst 14704 14705 14657 14710 14789
refl 14701
law 14791
subst 14703 14695 14657 14790 14792
+ 1 14698
= 14699 14794
= 14697 1
* 51 51
* 51 4339
+ 14797 14798
* 51 4453
+ 14797 14800
= 14801 1
+ 51 14798
+ 51 14800
= 14804 331
spec 56 4339 1813
refl 14803
law 14807
subst 14805 14798 4339 14806 14808
+ 1 14800
= 14801 14810
spec 56 51 1813
refl 14799
law 14813
subst 14811 14797 51 14812 14814
subst 14802 14803 14651 14809 14815
* 51 331
+ 14797 55
= 14817 14818
spec 14144 51 14145
spec 14819 4339 14820
subst 14796 14799 14651 14816 14821
refl 14696
law 14823
subst 14795 14694 14651 14822 14824
subst 14700 14701 14658 14793 14825
* 14653 1
+ 55 3005
= 14827 14828
spec 12912 3003 12913
spec 14829 14651 14830
subst 14656 14696 14658 14826 14831
subst 14656 14658 14645 14693 14832
* 14650 498
* 14653 14634
= 14835 14827
= 14634 1
+ 4339 51
+ 1 4453
= 14670 14839
spec 15 4339 1813
spec 14840 51 14841
s 4339
+ 4453 51
= 1 14844
= 14844 1
+ 4339 0
s 14847
+ 4453 0
s 14849
= 14850 208
add0 4339
law 14852
refl 14848
law 14854
subst 14851 14847 4339 14853 14855
addS 4339 0
law 14857
subst 14846 14848 14843 14856 14858
refl 14838
law 14860
subst 14845 14838 14843 14859 14861
= 14634 208
refl 498
law 14864
subst 14863 70 4339 4343 14865
subst 14837 14843 14838 14862 14866
subst 14837 14838 14651 14842 14867
refl 14834
law 14869
subst 14836 498 14651 14868 14870
* 1 14634
= 14647 14872
= 14646 1
+ 3003 51
spec 14708 51 14709
s 3003
+ 1446 51
= 1 14878
= 14878 1
+ 3003 0
s 14881
+ 1446 0
s 14883
= 14884 208
add0 3003
law 14886
refl 14882
law 14888
subst 14885 14881 3003 14887 14889
addS 3003 0
law 14891
subst 14880 14882 14877 14890 14892
refl 14875
law 14894
subst 14879 14875 14877 14893 14895
= 14646 208
refl 503
law 14898
subst 14897 69 3003 3020 14899
subst 14874 14877 14875 14896 14900
subst 14874 14875 14650 14876 14901
refl 504
law 14903
subst 14873 503 14650 14902 14904
subst 14649 14834 14652 14871 14905
subst 14649 14652 14645 14833 14906
subst 14648 504 14645 14907 14904
+ 14644 51
+ 4453 1446
+ 14659 14910
+ 14911 51
= 14912 1
+ 51 14643
+ 14642 14914
+ 14659 331
+ 51 14668
= 14916 14917
* 17 13375
+ 14919 8
+ 14919 1
+ 5 14921
= 14920 14922
all 14923
spec 34 14642 1813
spec 14924 51 14925
spec 14918 14643 14926
+ 14643 51
+ 14642 14928
+ 14910 51
+ 14659 14930
= 14931 14668
= 14930 1
+ 4339 14650
+ 4453 331
= 14935 14685
spec 14677 51 14678
spec 14936 3003 14937
+ 4339 14875
+ 4453 14878
= 14940 14670
refl 14939
law 14942
subst 14941 14875 14650 14876 14943
+ 14910 1
+ 4453 14706
= 14945 14946
+ 1441 5
+ 14948 1
= 14949 14673
all 14950
spec 23 4339 1813
spec 14951 3003 14952
spec 14947 51 14953
subst 14933 14939 14934 14944 14954
subst 14933 14934 14914 14938 14955
refl 14929
law 14957
subst 14932 14928 14914 14956 14958
+ 14911 1
+ 14659 14945
= 14960 14961
+ 14919 5
+ 14963 1
= 14964 14920
all 14965
spec 23 14642 1813
spec 14966 14643 14967
spec 14962 51 14968
subst 14913 14929 14915 14959 14969
subst 14913 14915 14645 14927 14970
s 14644
= 1 14912
+ 14644 0
s 14974
+ 14911 0
s 14976
= 14977 208
add0 14644
law 14979
refl 14975
law 14981
subst 14978 14974 14644 14980 14982
addS 14644 0
law 14984
subst 14913 14975 14972 14983 14985
refl 14909
law 14987
subst 14973 14909 14972 14986 14988
= 14638 208
= 14637 1
* 1 3003
+ 14992 5
+ 1 14993
* 17 14994
* 5 1446
+ 14996 17
+ 5 14997
* 127 14998
= 14999 1
* 17 14993
+ 70 15001
* 127 14997
+ 163 15003
= 15004 1
+ 4339 15001
+ 4453 15003
= 15007 14670
= 15003 1
* 17 14992
+ 15010 69
* 127 14996
+ 15012 448
= 15013 1
+ 14642 69
+ 14659 448
= 15016 14668
refl 15015
law 15018
subst 15017 69 3003 3020 15019
+ 1 448
= 15013 15021
= 15012 1
* 17 3003
* 1 15024
* 5 14041
= 15026 59
= 14041 1
* 3003 17
spec 3007 17 3013
* 69 17
= 14047 3017
refl 15031
law 15033
subst 15032 69 3003 3020 15034
= 1 14047
spec 6966 17 6967
subst 15036 15031 15024 15037 15034
subst 15028 15031 15029 15035 15038
subst 15028 15029 14641 15030 15039
refl 15025
law 15041
subst 15027 15024 14641 15040 15042
* 4339 3003
spec 4876 3003 4877
* 70 3003
* 163 1446
= 15047 4831
refl 15046
law 15049
subst 15048 70 4339 4343 15050
= 1 15047
spec 3010 3003 4887
subst 15052 15046 15010 15053 15050
subst 15023 15046 15044 15051 15054
subst 15023 15044 15025 15045 15055
subst 15023 15025 14642 15043 15056
refl 15011
law 15058
subst 15022 15010 14642 15057 15059
subst 15014 15015 14657 15020 15060
+ 14996 1
* 127 15062
+ 15012 353
= 15063 15064
spec 13569 14992 13570
spec 15065 5 15066
subst 15009 15011 14657 15061 15067
refl 15006
law 15069
subst 15008 15001 14657 15068 15070
+ 1 15003
= 15004 15072
refl 15002
law 15074
subst 15073 70 4339 4343 15075
subst 15005 15006 14663 15071 15076
spec 13569 1 13570
spec 12760 14993 15078
subst 15000 15002 14663 15077 15079
subst 15000 14663 14644 14680 15080
= 14637 353
= 14636 1
+ 14993 1
+ 14997 5
= 15085 1
+ 14992 13
+ 14996 8
+ 5 15062
= 15088 15089
* 17 4192
+ 15091 8
+ 15091 1
+ 5 15093
= 15092 15094
all 15095
spec 34 14992 1813
spec 15096 1 15097
spec 15090 5 15098
+ 14992 8
+ 14996 18
= 15101 15062
refl 15100
law 15103
subst 15102 8 13 7677 15104
+ 14997 1
+ 14996 25
= 15106 15107
+ 15091 5
+ 15109 1
= 15110 15092
all 15111
spec 23 14992 1813
spec 15112 5 15113
spec 15108 1 15114
subst 15086 15100 15087 15105 15115
subst 15086 15087 14994 15099 15116
= 14636 13
= 14635 1
* 5 14651
* 17 14654
= 15121 1
+ 5 14992
spec 5639 14992 5640
* 5 4339
+ 12745 15125
* 17 4453
+ 4255 15127
= 15128 1
+ 5 15125
+ 17 15127
= 15131 25
= 15127 1
* 64 17
spec 13663 17 13664
* 59 17
* 69 127
= 15137 3017
refl 15136
law 15139
subst 15138 59 64 14734 15140
= 1 15137
spec 84 17 14739
subst 15142 15136 15125 15143 15140
subst 15133 15136 15134 15141 15144
subst 15133 15134 14992 15135 15145
refl 15130
law 15147
subst 15132 15125 14992 15146 15148
+ 1 15127
= 15128 15150
refl 15126
law 15152
subst 15151 12745 5 12770 15153
subst 15129 15130 15123 15149 15154
spec 12777 4339 12778
subst 15122 15126 15123 15155 15156
subst 15122 15123 14993 15124 15157
= 14635 70
refl 499
law 15160
subst 15159 498 14651 14868 15161
subst 15119 15120 14993 15158 15162
refl 500
law 15164
subst 15118 499 14993 15163 15165
subst 15083 15084 14994 15117 15166
refl 501
law 15168
subst 15082 500 14994 15167 15169
subst 14991 14995 14644 15081 15170
refl 502
law 15172
subst 14990 501 14644 15171 15173
subst 14639 14972 14909 14989 15174
subst 14639 14909 14645 14971 15175
subst 14639 14645 504 14908 15176
gen 15177
gen 15178
gen 15179
mp 508 14633 15180
intro 15181
* 9458 5
* 10082 1
s 15184
= 15183 15185
imp 15186 89
all 15187
imp 15188 89
imp 15189 89
all 15190
imp 15191 89
= 58 464
imp 15193 89
all 15194
spec 10860 208 1813
spec 335 1 1813
mp 335 15196 15197
spec 5097 127 5110
+ 208 5
= 15200 17
spec 517 5 1813
+ 6 17
= 15203 1
+ 51 13
+ 183 5
= 1 15206
= 15206 1
+ 51 17
+ 15209 5
= 15210 1
+ 51 18
= 15212 331
refl 14175
law 15214
subst 15213 8 13 7677 15215
+ 15209 1
+ 51 25
= 15217 15218
spec 14689 5 14690
spec 15219 1 15220
subst 15211 14175 15205 15216 15221
= 15206 13
= 183 1
+ 5 51
spec 5639 51 5640
+ 17 51
= 1 15227
= 15227 1
s 6744
+ 17 0
s 15231
= 15232 208
refl 15230
law 15234
subst 15233 6744 5 6746 15235
addS 5 0
law 15237
subst 15229 15230 6 15236 15238
refl 15225
law 15240
subst 15228 15225 6 15239 15241
subst 15224 15225 12908 15226 15242
refl 7
law 15244
subst 15223 6 12908 15243 15245
subst 15208 14687 15205 15222 15246
subst 15207 7 15205 15247 15245
+ 331 5
spec 14689 1 14690
spec 14688 5 15250
= 15203 42
= 6 1
+ 1 51
spec 15 1 1813
spec 14 51 15255
= 1 15225
= 15225 1
+ 1 0
s 15259
= 15230 208
add0 1
law 15262
refl 15260
law 15264
subst 15261 15259 1 15263 15265
addS 1 0
law 15267
subst 15258 15260 208 15266 15268
refl 15254
law 15270
subst 15257 15254 208 15269 15271
subst 15253 15254 331 15256 15272
refl 15200
law 15274
subst 15252 208 331 15273 15275
subst 15204 15249 15205 15251 15276
subst 15204 15205 7 15248 15277
subst 15204 7 17 1813 15278
mp 15201 15202 15279
intro 15280
mp 519 15199 15281
mp 1790 15282 1813
mp 1268 15198 15283
* 11002 5
s 14556
= 15285 15286
imp 15287 89
all 15288
imp 15289 89
imp 15290 89
all 15291
imp 15292 89
* 9458 1
* 9457 9457
* 9457 15295
s 15296
= 15294 15297
imp 15298 89
all 15299
= 331 9457
imp 15301 89
all 15302
imp 15303 89
spec 446 476 1813
= 331 664
imp 15306 89
all 15307
imp 15308 89
imp 344 15309
imp 5981 15310
spec 351 183 1813
spec 15311 464 15312
mp 5977 15313 12308
mp 5195 15314 1813
mp 15304 15305 15315
* 659 786
s 15317
* 15318 5
s 14541
= 15319 15320
imp 15321 89
all 15322
imp 15323 89
imp 15324 89
all 15325
imp 15326 89
* 657 11001
* 4061 15328
+ 15329 5
* 11002 15330
= 15331 15286
imp 15332 89
all 15333
imp 15334 89
* 398 9457
* 3396 15336
+ 15337 1
spec 15325 15338 1813
* 9458 15338
* 10082 15337
s 15341
= 15340 15342
spec 15333 15337 1813
= 15331 1
* 9458 15337
+ 15346 15294
* 11002 15329
+ 15348 15285
= 15349 1
+ 15346 15297
* 11001 11001
* 11001 15352
s 15353
+ 15348 15354
= 15355 1
* 609 15337
s 15357
+ 15346 15358
* 10020 15329
s 15360
+ 15348 15361
= 15362 1
+ 9458 609
* 15364 15337
s 15365
+ 11002 10020
* 15367 15329
s 15368
* 1 15329
s 15370
= 15369 15371
= 1 10111
= 10111 1
+ 398 183
* 15375 608
s 15376
+ 657 398
* 15378 615
s 15379
= 15380 1
+ 9457 609
s 15382
= 1 15367
+ 11002 1
+ 11001 1
s 15386
= 15385 15387
spec 11 9457 1813
spec 15388 609 15389
refl 15364
law 15391
subst 15384 15364 15383 15390 15392
= 15380 208
* 15378 1
+ 667 403
= 15395 15396
+ 659 5
* 15398 1
+ 3807 59
= 15399 15400
all 15401
spec 80 398 1813
spec 15402 183 15403
spec 15397 608 15404
refl 15377
law 15406
subst 15394 15376 15382 15405 15407
subst 15381 15383 15364 15393 15408
s 6837
= 10111 15410
+ 398 17
s 15412
= 1 15378
addS 398 17
law 15415
refl 15375
law 15417
subst 15414 15375 15413 15416 15418
= 659 208
+ 657 127
= 1 15421
refl 15412
law 15423
subst 15422 15412 142 1813 15424
refl 657
law 15426
subst 15420 142 15412 15425 15427
subst 12919 15413 15375 15419 15428
refl 10082
law 15430
subst 15411 657 15375 15429 15431
subst 15374 15377 15364 15409 15432
subst 15373 10082 15364 15433 15431
refl 15366
law 15435
subst 15372 15364 10082 15434 15436
+ 15346 15357
s 15438
+ 15348 15360
s 15440
= 15441 208
= 1 15368
* 15367 1
* 11002 1
* 10020 1
+ 15445 15446
= 15444 15447
+ 15318 5
* 15449 1
* 15318 1
+ 15451 59
= 15450 15452
all 15453
spec 80 9458 1813
spec 15454 609 15455
spec 15448 15337 15456
refl 15365
law 15458
subst 15443 15365 15438 15457 15459
refl 15439
law 15461
subst 15442 15438 15365 15460 15462
addS 15346 15357
law 15464
subst 15363 15439 15366 15463 15465
subst 15363 15366 15342 15437 15466
+ 15348 208
= 15355 15468
= 1 15360
= 15360 1
* 183 3396
* 608 15336
* 15472 15473
* 615 15328
* 1 15475
= 15476 15353
* 398 4061
= 1 15478
= 15478 1
* 398 296
* 657 9213
= 15482 667
refl 15481
law 15484
subst 15483 296 608 1813 15485
+ 14996 4453
+ 3003 15487
+ 5 15488
= 1 15482
= 15482 1
+ 5 3003
* 13512 15492
* 12890 13356
= 15494 1
+ 15492 15487
+ 13356 1
+ 17 14706
= 15497 15498
spec 12653 3003 12654
spec 15499 15487 15500
* 51 15492
* 127 15492
+ 15502 15503
* 51 13356
* 142 13356
+ 15505 15506
= 15507 1
+ 15492 15503
+ 13356 15506
= 15510 15497
= 15506 1
+ 4453 14996
+ 1 1441
= 14674 15514
spec 15 4453 1813
spec 15515 14996 15516
* 127 3003
+ 163 15518
* 142 1446
+ 161 15520
= 15521 1
+ 4453 15518
+ 1441 15520
= 15524 14674
= 15520 1
* 5 448
* 17 1300
= 15528 70
refl 15527
law 15530
subst 15529 448 1446 4840 15531
* 4453 17
spec 4746 17 4747
* 163 17
* 161 127
= 15536 3017
refl 15535
law 15538
subst 15537 163 4453 4754 15539
= 1 15536
spec 4760 17 4766
subst 15541 15535 15518 15542 15539
subst 15526 15535 15533 15540 15543
subst 15526 15533 15527 15534 15544
subst 15526 15527 14996 15532 15545
refl 15523
law 15547
subst 15525 15518 14996 15546 15548
+ 1 15520
= 15521 15550
refl 15519
law 15552
subst 15551 163 4453 4754 15553
subst 15522 15523 15513 15549 15554
* 142 25
+ 161 1206
= 15556 15557
* 464 8
+ 1171 1173
= 15559 15560
all 15561
spec 74 127 1813
spec 15562 5 15563
spec 15558 3003 15564
subst 15512 15519 15513 15555 15565
subst 15512 15513 15487 15517 15566
refl 15509
law 15568
subst 15511 15503 15487 15567 15569
+ 1 15506
= 15507 15571
= 15505 1
* 51 3003
+ 262 15574
+ 8400 14119
= 15576 1
+ 5 15574
+ 17 14119
= 15579 25
spec 56 3003 1813
refl 15578
law 15582
subst 15580 15574 3003 15581 15583
+ 1 14119
= 15576 15585
refl 15575
law 15587
subst 15586 262 5 14133 15588
subst 15577 15578 15492 15584 15589
spec 14140 3003 14146
subst 15573 15575 15492 15590 15591
refl 15504
law 15593
subst 15572 15502 15492 15592 15594
subst 15508 15509 15496 15570 15595
spec 14240 15492 14241
subst 15495 15504 15496 15596 15597
subst 15495 15496 15489 15501 15598
* 13512 296
* 12890 9213
= 15601 14238
= 9213 1
* 15209 5
* 13512 17
= 15605 1
+ 262 69
+ 8400 448
= 15608 1
+ 5 69
+ 17 448
= 15611 25
refl 15610
law 15613
subst 15612 69 3003 3020 15614
= 15608 15021
refl 15607
law 15617
subst 15616 262 5 14133 15618
subst 15609 15610 15492 15615 15619
= 14220 14223
spec 12912 17 12913
spec 15621 5 15622
subst 15606 15607 15492 15620 15623
= 9213 4339
= 398 1
spec 7234 51 7235
= 1 13708
= 13708 1
= 13712 208
add0 17
law 15631
refl 15232
law 15633
subst 15630 15231 17 15632 15634
addS 17 0
law 15636
subst 15629 15232 183 15635 15637
refl 15227
law 15639
subst 15628 15227 183 15638 15640
subst 15626 15227 15209 15627 15641
refl 296
law 15643
subst 15625 183 15209 15642 15644
subst 15603 15604 15492 15624 15645
refl 15600
law 15647
subst 15602 296 15492 15646 15648
* 1 9213
= 15482 15650
subst 15651 398 13512 13723 15485
subst 15491 15600 15493 15649 15652
subst 15491 15493 15489 15599 15653
subst 15490 15481 15489 15654 15485
+ 5 4453
* 15209 15656
+ 17 1441
* 13512 15658
= 15659 1
+ 3003 14996
+ 15656 15661
+ 1446 15091
+ 15658 15663
= 15664 1
+ 4453 15661
+ 5 15666
+ 1441 15663
+ 17 15668
= 15669 25
= 15668 1
+ 3003 15513
+ 1441 15091
+ 1446 15673
= 15674 14706
refl 15672
law 15676
subst 15675 15513 15487 15517 15677
+ 1441 14706
+ 1446 14674
= 15679 15680
+ 4411 8
+ 4411 1
+ 5 15683
= 15682 15684
all 15685
spec 34 4453 1813
spec 15686 3003 15687
spec 15681 14996 15688
subst 15671 15672 15488 15678 15689
refl 15667
law 15691
subst 15670 15666 15488 15690 15692
+ 15658 1
+ 17 14674
= 15694 15695
spec 12653 4453 12654
spec 15696 15661 15697
subst 15665 15667 15489 15693 15698
* 51 15656
* 17 15656
+ 15700 15701
* 51 15658
* 127 15658
+ 15703 15704
= 15705 1
+ 15656 15701
+ 15658 15704
= 15708 15694
= 15704 1
+ 69 15127
* 127 1441
+ 448 15712
= 15713 1
+ 3003 15127
+ 1446 15712
= 15716 14706
= 15712 1
* 3003 127
spec 3007 127 3013
* 448 142
= 15721 4751
refl 15137
law 15723
subst 15722 69 3003 3020 15724
= 1 15721
spec 6966 127 6967
subst 15726 15137 15127 15727 15724
subst 15718 15137 15719 15725 15728
subst 15718 15719 14996 15720 15729
refl 15715
law 15731
subst 15717 15127 14996 15730 15732
+ 1 15712
= 15713 15734
refl 15711
law 15736
subst 15735 69 3003 3020 15737
subst 15714 15715 15661 15733 15738
* 127 25
+ 448 353
= 15740 15741
spec 13569 5 13570
spec 15742 4453 15743
subst 15710 15711 15661 15739 15744
refl 15707
law 15746
subst 15709 15701 15661 15745 15747
+ 1 15704
= 15705 15749
= 15703 1
+ 262 14800
* 51 1441
+ 8400 15753
= 15754 1
+ 5 14800
+ 17 15753
= 15757 25
spec 56 4453 1813
refl 15756
law 15760
subst 15758 14800 4453 15759 15761
+ 1 15753
= 15754 15763
refl 15752
law 15765
subst 15764 262 5 14133 15766
subst 15755 15756 15656 15762 15767
spec 14140 4453 14146
subst 15751 15752 15656 15768 15769
refl 15702
law 15771
subst 15750 15700 15656 15770 15772
subst 15706 15707 15662 15748 15773
spec 15621 15656 15622
subst 15660 15702 15662 15774 15775
subst 15660 15662 15489 15699 15776
* 15209 3396
* 13512 4061
= 15779 14220
= 4061 1
* 13512 5
* 12890 17
= 15783 1
+ 262 163
+ 8400 161
= 15786 1
+ 5 163
+ 17 161
= 15789 25
refl 15788
law 15791
subst 15790 163 4453 4754 15792
+ 1 161
= 15786 15794
refl 15785
law 15796
subst 15795 262 5 14133 15797
subst 15787 15788 15656 15793 15798
spec 14240 5 14241
subst 15784 15785 15656 15799 15800
= 4061 4339
refl 3396
law 15803
subst 15802 398 13512 13723 15804
subst 15781 15782 15656 15801 15805
refl 15778
law 15807
subst 15780 3396 15656 15806 15808
* 1 4061
= 15478 15810
refl 15472
law 15812
subst 15811 183 15209 15642 15813
subst 15480 15778 15657 15809 15814
subst 15480 15657 15489 15777 15815
subst 15480 15489 15481 15655 15816
subst 15480 15481 9457 15486 15817
subst 15479 15472 9457 15818 15813
* 11001 1
= 15820 15353
= 1 15475
= 15475 1
* 608 398
* 15824 9457
* 615 657
* 15826 11001
* 1 11001
= 15827 15828
spec 6838 398 6839
refl 15825
law 15831
subst 15829 15824 9457 15830 15832
= 1 15827
* 15826 1
* 615 667
= 15835 15836
spec 6862 398 6863
spec 15837 9457 15838
subst 15834 15825 15473 15839 15832
subst 15823 15825 15295 15833 15840
refl 15473
law 15842
subst 15822 15473 15295 15841 15843
refl 15296
law 15845
subst 15821 15295 15473 15844 15846
subst 15477 9457 15472 15819 15847
* 4061 1
* 10020 15849
* 15478 2036
= 15850 15851
* 10066 59
* 664 5375
= 15853 15854
all 15855
* 3821 59
* 1012 70
= 15857 15858
all 15859
all 15860
spec 454 183 1813
spec 15861 608 15862
spec 15856 3396 15863
spec 15852 15336 15864
subst 15471 15474 15296 15848 15865
refl 15357
law 15867
subst 15470 15357 15296 15866 15868
refl 15351
law 15870
subst 15469 15296 15357 15869 15871
subst 15356 15359 15342 15467 15872
+ 15348 1
= 15349 15874
refl 15347
law 15876
subst 15875 15294 15297 1813 15877
subst 15350 15351 15342 15873 15878
+ 15329 1
* 11002 15880
+ 15348 15445
= 15881 15882
* 15318 8
+ 15319 15451
= 15884 15885
all 15886
spec 74 9458 1813
spec 15887 15337 15888
spec 15883 1 15889
subst 15345 15347 15342 15879 15890
mp 15343 15344 15891
intro 15892
mp 15335 15339 15893
intro 15894
mp 15327 1813 15895
intro 15896
gen 15897
mp 15300 15316 15898
intro 15899
dne 15900
mp 15293 1813 15901
intro 15902
gen 15903
mp 15195 15284 15904
intro 15905
dne 15906
mp 15192 1813 15907
intro 15908
gen 15909
mp 474 1813 15910
intro 15911
dne 15912
intro 15913
intro 15914
intro 15915
intro 15916
gen 15917
gen 15918
gen 15919
gen 15920
mp 497 15182 15921
intro 15922
* 1300 69
= 15924 1
* 127 83
* 127 69
* 142 15927
= 15928 1
* 127 13662
* 161 163
= 1 15931
spec 4760 70 4766
refl 450
law 15934
subst 15932 450 15930 15933 15935
= 15928 1206
= 15927 1
* 17 163
= 1 15939
= 15939 1
= 15939 70
refl 13662
law 15943
subst 15942 70 4339 4343 15944
subst 15941 15125 14992 15146 15945
subst 15940 13662 14992 15946 15944
* 17 64
= 15518 1
* 1 69
= 15527 59
refl 15950
law 15952
subst 15951 69 3003 3020 15953
* 4339 5
spec 4876 5 4877
* 70 5
= 15535 4339
refl 15957
law 15959
subst 15958 70 4339 4343 15960
= 1 15535
spec 3010 5 4887
subst 15962 15957 15948 15963 15960
subst 15949 15957 15955 15961 15964
subst 15949 15955 15950 15956 15965
subst 15949 15950 14992 15954 15966
= 15927 353
refl 83
law 15969
subst 15968 59 64 14734 15970
subst 15938 15948 14992 15967 15971
subst 15938 14992 13662 15947 15972
refl 15926
law 15974
subst 15937 83 13662 15973 15975
subst 15929 15930 450 15936 15976
spec 14055 59 14056
subst 15925 15926 450 15977 15978
gen 15979
gen 15980
gen 15981
gen 15982
mp 455 15923 15983
intro 15984
* 17 14640
s 15986
= 1039 15987
imp 15988 89
all 15989
imp 15990 89
s 59
* 6 15992
= 15993 441
spec 15989 15992 1813
s 64
* 208 15996
* 1 1
* 1 15998
s 15999
= 15997 16000
* 6 5
s 16002
* 9701 16003
= 16004 1
+ 15998 15999
+ 15998 16006
+ 15998 16007
+ 1 16008
+ 1 16009
+ 1 16010
+ 51 16011
+ 51 16012
* 208 208
* 208 16014
s 16015
* 6 6
* 6 16017
s 16018
= 1 16019
= 16019 1
+ 16012 51
+ 439 440
+ 439 16023
+ 439 16024
+ 5 16025
+ 5 16026
+ 5 16027
+ 51 16028
+ 16029 51
= 16030 1
+ 16011 51
+ 51 16032
+ 16028 51
+ 51 16034
= 16035 331
= 16034 1
+ 51 16010
+ 1 16038
spec 14176 16010 14178
+ 16010 51
+ 1 16041
+ 16027 51
+ 5 16043
= 16044 8
= 16043 1
+ 51 16009
+ 1 16047
spec 14176 16009 14178
+ 16009 51
+ 1 16050
+ 16026 51
+ 5 16052
= 16053 8
= 16052 1
+ 51 16008
+ 1 16056
spec 14176 16008 14178
+ 16008 51
+ 1 16059
+ 16025 51
+ 5 16061
= 16062 8
= 16061 1
+ 51 16007
+ 15998 16065
+ 439 331
+ 439 1
+ 51 16068
= 16067 16069
+ 14640 8
+ 14640 1
+ 5 16072
= 16071 16073
all 16074
spec 34 15998 1813
spec 16075 51 16076
spec 16070 16007 16077
+ 16007 51
+ 15998 16079
+ 16024 51
+ 439 16081
= 16082 16068
= 16081 1
+ 51 16006
+ 15998 16085
spec 16070 16006 16077
+ 16006 51
+ 15998 16088
+ 16023 51
+ 439 16090
= 16091 16068
= 16090 1
+ 51 15999
+ 15998 16094
spec 16070 15999 16077
+ 15999 51
+ 15998 16097
+ 440 51
+ 439 16099
= 16100 16068
+ 440 1
+ 1 440
= 16102 16103
spec 15 15999 1813
spec 16104 51 16105
refl 16098
law 16107
subst 16101 16097 16094 16106 16108
+ 16023 1
+ 439 16102
= 16110 16111
+ 14640 5
+ 16113 1
= 16114 16071
all 16115
spec 23 15998 1813
spec 16116 15999 16117
spec 16112 51 16118
subst 16093 16098 16095 16109 16119
subst 16093 16095 16085 16096 16120
refl 16089
law 16122
subst 16092 16088 16085 16121 16123
+ 16024 1
+ 439 16110
= 16125 16126
spec 16116 16006 16117
spec 16127 51 16128
subst 16084 16089 16086 16124 16129
subst 16084 16086 16065 16087 16130
refl 16080
law 16132
subst 16083 16079 16065 16131 16133
+ 16025 1
+ 439 16125
= 16135 16136
spec 16116 16007 16117
spec 16137 51 16138
subst 16064 16080 16066 16134 16139
subst 16064 16066 16056 16078 16140
refl 16060
law 16142
subst 16063 16059 16056 16141 16143
+ 16026 1
+ 5 16135
= 16145 16146
spec 22 16008 12695
spec 16147 51 16148
subst 16055 16060 16057 16144 16149
subst 16055 16057 16047 16058 16150
refl 16051
law 16152
subst 16054 16050 16047 16151 16153
+ 16027 1
+ 5 16145
= 16155 16156
spec 22 16009 12695
spec 16157 51 16158
subst 16046 16051 16048 16154 16159
subst 16046 16048 16038 16049 16160
refl 16042
law 16162
subst 16045 16041 16038 16161 16163
+ 16028 1
+ 5 16155
= 16165 16166
spec 22 16010 12695
spec 16167 51 16168
subst 16037 16042 16039 16164 16169
subst 16037 16039 16012 16040 16170
refl 16033
law 16172
subst 16036 16032 16012 16171 16173
+ 16029 1
+ 51 16165
= 16175 16176
spec 14689 16011 14690
spec 16177 51 16178
subst 16031 16033 16013 16174 16179
s 16012
= 1 16030
+ 16012 0
s 16183
+ 16029 0
s 16185
= 16186 208
add0 16012
law 16188
refl 16184
law 16190
subst 16187 16183 16012 16189 16191
addS 16012 0
law 16193
subst 16031 16184 16181 16192 16194
refl 16022
law 16196
subst 16182 16022 16181 16195 16197
= 16019 208
= 16018 1
+ 1 15998
+ 1 16201
+ 51 16202
* 331 16203
+ 5 439
+ 5 16205
+ 51 16206
* 12908 16207
= 16208 1
+ 1 16007
+ 16203 16210
+ 5 16024
+ 16207 16212
= 16213 1
+ 16202 16210
+ 51 16215
+ 16206 16212
+ 51 16217
= 16218 331
= 16217 1
+ 16201 16210
+ 1 16221
+ 16205 16212
+ 5 16223
= 16224 8
= 16223 1
+ 15998 16210
+ 1 16227
+ 439 16212
+ 5 16229
= 16230 8
+ 439 8
+ 5 16068
= 16232 16233
spec 16075 1 16076
spec 16234 16007 16235
refl 16228
law 16237
subst 16231 16227 16009 16236 16238
+ 16205 1
= 16240 16233
spec 22 15998 12695
spec 16241 16210 16242
subst 16226 16228 16010 16239 16243
refl 16222
law 16245
subst 16225 16221 16010 16244 16246
+ 16206 1
+ 5 16240
= 16248 16249
spec 22 16201 12695
spec 16250 16210 16251
subst 16220 16222 16011 16247 16252
refl 16216
law 16254
subst 16219 16215 16011 16253 16255
+ 16207 1
+ 51 16248
= 16257 16258
spec 14689 16202 14690
spec 16259 16210 16260
subst 16214 16216 16012 16256 16261
* 51 16203
* 1 16203
+ 16263 16264
* 51 16207
* 5 16207
+ 16266 16267
= 16268 1
+ 16203 16264
+ 16207 16267
= 16271 16257
= 16267 1
* 1 16202
+ 52 16274
* 5 16206
+ 12745 16276
= 16277 1
+ 1 16274
+ 5 16276
= 16280 8
= 16276 1
* 1 16201
+ 15998 16283
* 5 16205
+ 439 16285
= 16286 16068
* 5 8
+ 439 59
= 16288 16289
spec 73 1 12798
spec 16290 15998 16291
refl 16284
law 16293
subst 16287 16283 16006 16292 16294
spec 16290 16201 16291
subst 16282 16284 16007 16295 16296
refl 16279
law 16298
subst 16281 16274 16007 16297 16299
+ 1 16276
= 16277 16301
refl 16275
law 16303
subst 16302 52 1 12806 16304
subst 16278 16279 16210 16300 16305
spec 12813 16202 12814
subst 16273 16275 16210 16306 16307
refl 16270
law 16309
subst 16272 16264 16210 16308 16310
+ 1 16267
= 16268 16312
= 16266 1
* 51 16202
+ 14797 16315
* 51 16206
+ 14797 16317
= 16318 1
+ 51 16315
+ 51 16317
= 16321 331
= 16317 1
* 51 16201
+ 55 16324
* 51 16205
+ 262 16326
= 16327 1
+ 1 16324
+ 5 16326
= 16330 8
= 16326 1
* 51 15998
+ 55 16333
* 51 439
+ 262 16335
= 16336 1
+ 1 16333
+ 5 16335
= 16339 8
spec 56 15998 1813
refl 16338
law 16342
subst 16340 16333 15998 16341 16343
+ 1 16335
= 16336 16345
refl 16334
law 16347
subst 16346 55 1 13284 16348
subst 16337 16338 16201 16344 16349
spec 14144 1 14145
spec 14143 15998 16351
subst 16332 16334 16201 16350 16352
refl 16329
law 16354
subst 16331 16324 16201 16353 16355
+ 1 16326
= 16327 16357
refl 16325
law 16359
subst 16358 55 1 13284 16360
subst 16328 16329 16202 16356 16361
spec 14143 16201 16351
subst 16323 16325 16202 16362 16363
refl 16320
law 16365
subst 16322 16315 16202 16364 16366
+ 1 16317
= 16318 16368
refl 16316
law 16370
subst 16369 14797 51 14812 16371
subst 16319 16320 16203 16367 16372
spec 14819 16202 14820
subst 16314 16316 16203 16373 16374
refl 16265
law 16376
subst 16313 16263 16203 16375 16377
subst 16269 16270 16211 16311 16378
spec 12912 1 12913
spec 12911 16203 16380
subst 16209 16265 16211 16379 16381
subst 16209 16211 16012 16262 16382
* 331 16014
* 12908 16017
= 16385 12909
= 16017 1
* 331 331
* 12908 12908
= 16389 1
+ 331 16201
spec 14688 16201 15250
* 1 331
+ 14817 16393
* 51 12908
* 5 12908
+ 16395 16396
= 16397 1
+ 331 16393
+ 12908 16396
= 16400 14687
= 16396 1
+ 52 15998
+ 12745 439
+ 1 439
= 16404 16405
refl 16403
law 16407
subst 16406 52 1 12806 16408
spec 12813 1 12814
subst 16402 16403 16201 16409 16410
refl 16399
law 16412
subst 16401 16393 16201 16411 16413
+ 1 16396
= 16397 16415
= 16395 1
+ 14797 262
= 16418 1
+ 51 55
+ 51 262
= 16421 331
refl 16420
law 16423
subst 16422 55 1 13284 16424
+ 1 262
= 16418 16426
refl 14818
law 16428
subst 16427 14797 51 14812 16429
subst 16419 16420 331 16425 16430
spec 14819 1 14820
subst 16417 14818 331 16431 16432
refl 16394
law 16434
subst 16416 14817 331 16433 16435
subst 16398 16399 16391 16414 16436
spec 12911 331 16380
subst 16390 16394 16391 16437 16438
subst 16390 16391 16203 16392 16439
* 331 208
* 12908 6
= 16442 12909
refl 16441
law 16444
subst 16443 208 331 15273 16445
* 1 6
= 16017 16447
refl 16014
law 16449
subst 16448 208 331 15273 16450
subst 16387 16441 16388 16446 16451
subst 16387 16388 16203 16440 16452
refl 16384
law 16454
subst 16386 16014 16203 16453 16455
* 1 16017
= 16018 16457
refl 16015
law 16459
subst 16458 208 331 15273 16460
subst 16200 16384 16204 16456 16461
subst 16200 16204 16012 16383 16462
refl 16016
law 16464
subst 16199 16015 16012 16463 16465
subst 16021 16181 16022 16198 16466
subst 16021 16022 16013 16180 16467
subst 16020 16016 16013 16468 16465
+ 51 331
+ 51 16201
* 16470 16471
+ 51 12908
+ 51 16205
* 16473 16474
= 16475 1
+ 1 16210
+ 51 16477
+ 16471 16478
+ 5 16212
+ 51 16480
+ 16474 16481
= 16482 1
+ 16201 16478
+ 51 16484
+ 16205 16481
+ 51 16486
= 16487 331
= 16486 1
+ 15998 16478
+ 1 16490
+ 439 16481
+ 5 16492
= 16493 8
= 16492 1
+ 15998 16477
+ 51 16496
+ 439 16480
+ 51 16498
= 16499 331
= 16498 1
spec 16234 16210 16235
subst 16501 16228 16010 16239 16502
refl 16497
law 16504
subst 16500 16496 16010 16503 16505
spec 16070 16477 16077
subst 16495 16497 16038 16506 16507
refl 16491
law 16509
subst 16494 16490 16038 16508 16510
spec 16241 16478 16242
subst 16489 16491 16039 16511 16512
subst 16489 16039 16012 16040 16513
refl 16485
law 16515
subst 16488 16484 16012 16514 16516
+ 16474 1
+ 51 16240
= 16518 16519
spec 14689 16201 14690
spec 16520 16478 16521
subst 16483 16485 16013 16517 16522
* 51 16471
* 331 16471
+ 16524 16525
* 51 16474
* 12908 16474
+ 16527 16528
= 16529 1
+ 16471 16525
+ 16474 16528
= 16532 16518
= 16528 1
+ 1 16006
+ 16471 16535
+ 5 16023
+ 16474 16537
= 16538 1
+ 16201 16535
+ 51 16540
+ 16205 16537
+ 51 16542
= 16543 331
= 16542 1
+ 15998 16535
+ 1 16546
+ 439 16537
+ 5 16548
= 16549 8
spec 16234 16006 16235
refl 16547
law 16552
subst 16550 16546 16210 16551 16553
spec 16241 16535 16242
subst 16545 16547 16477 16554 16555
refl 16541
law 16557
subst 16544 16540 16477 16556 16558
spec 16520 16535 16521
subst 16539 16541 16478 16559 16560
* 1 16471
+ 16524 16562
* 5 16474
+ 16527 16564
= 16565 1
+ 16471 16562
+ 16474 16564
= 16568 16518
= 16564 1
+ 52 16283
+ 12745 16285
= 16572 1
+ 1 16283
+ 5 16285
= 16575 8
refl 16574
law 16577
subst 16576 16283 16006 16292 16578
+ 1 16285
= 16572 16580
refl 16571
law 16582
subst 16581 52 1 12806 16583
subst 16573 16574 16535 16579 16584
spec 12813 16201 12814
subst 16570 16571 16535 16585 16586
refl 16567
law 16588
subst 16569 16562 16535 16587 16589
+ 1 16564
= 16565 16591
= 16527 1
+ 14797 16324
+ 14797 16326
= 16595 1
+ 51 16324
+ 51 16326
= 16598 331
refl 16597
law 16600
subst 16599 16324 16201 16353 16601
= 16595 16357
refl 16594
law 16604
subst 16603 14797 51 14812 16605
subst 16596 16597 16471 16602 16606
spec 14819 16201 14820
subst 16593 16594 16471 16607 16608
refl 16563
law 16610
subst 16592 16524 16471 16609 16611
subst 16566 16567 16536 16590 16612
spec 12911 16471 16380
subst 16534 16563 16536 16613 16614
subst 16534 16536 16478 16561 16615
refl 16531
law 16617
subst 16533 16525 16478 16616 16618
+ 1 16528
= 16529 16620
refl 16526
law 16622
subst 16621 16524 16471 16609 16623
subst 16530 16531 16479 16619 16624
* 16473 1
+ 55 12909
= 16626 16627
spec 12912 331 12913
spec 16628 16471 16629
subst 16476 16526 16479 16625 16630
subst 16476 16479 16013 16523 16631
* 208 1
s 16633
* 16470 16634
* 16473 16003
= 16636 16626
= 16003 1
+ 16201 51
+ 16205 51
= 16640 1
+ 51 15998
+ 1 16642
spec 14176 15998 14178
+ 15998 51
+ 1 16645
+ 439 51
+ 5 16647
= 16648 8
= 16068 16405
spec 15 15998 1813
spec 16650 51 16651
refl 16646
law 16653
subst 16649 16645 16642 16652 16654
spec 16241 51 16242
subst 16641 16646 16643 16655 16656
subst 16641 16643 16471 16644 16657
s 16201
= 1 16640
+ 16201 0
s 16661
+ 16205 0
s 16663
= 16664 208
add0 16201
law 16666
refl 16662
law 16668
subst 16665 16661 16201 16667 16669
addS 16201 0
law 16671
subst 16641 16662 16659 16670 16672
refl 16639
law 16674
subst 16660 16639 16659 16673 16675
= 16003 208
= 16002 1
* 331 1
* 12908 5
= 16680 1
+ 55 15998
+ 262 439
= 16683 16405
refl 16682
law 16685
subst 16684 55 1 13284 16686
spec 12911 1 16380
subst 16681 16682 16201 16687 16688
= 16002 64
refl 16633
law 16691
subst 16690 208 331 15273 16692
subst 16678 16679 16201 16689 16693
refl 16634
law 16695
subst 16677 16633 16201 16694 16696
subst 16638 16659 16639 16676 16697
subst 16638 16639 16471 16658 16698
refl 16635
law 16700
subst 16637 16634 16471 16699 16701
* 1 16003
= 16004 16703
s 208
= 9701 1
+ 331 51
+ 12908 51
= 16708 1
+ 51 15254
+ 51 15225
= 16711 331
refl 16710
law 16713
subst 16712 15254 331 15256 16714
spec 14688 51 15250
subst 16709 16710 16470 16715 16716
s 331
= 1 16708
+ 331 0
s 16720
+ 12908 0
s 16722
= 16723 208
add0 331
law 16725
refl 16721
law 16727
subst 16724 16720 331 16726 16728
addS 331 0
law 16730
subst 16709 16721 16718 16729 16731
refl 16707
law 16733
subst 16719 16707 16718 16732 16734
= 9701 208
refl 16705
law 16737
subst 16736 208 331 15273 16738
subst 16706 16718 16707 16735 16739
subst 16706 16707 16470 16717 16740
* 16705 16634
refl 16742
law 16743
subst 16704 16705 16470 16741 16744
subst 16005 16635 16472 16702 16745
subst 16005 16472 16013 16632 16746
subst 16005 16013 16016 16469 16747
subst 16001 208 5 8190 16748
mp 15994 15995 16749
intro 16750
mp 15991 1813 16751
intro 16752
gen 16753
mp 211 8183 16754
intro 16755
dne 16756
intro 16757
gen 16758
mp 447 15985 16759
intro 16760
spec 213 1 1813
mp 207 16762 6320
intro 16763
gen 16764
mp 438 16761 16765
intro 16766
imp 425 89
all 16768
= 11388 17
imp 16770 89
all 16771
imp 16772 89
imp 16773 89
imp 712 16774
imp 16775 89
imp 16776 89
all 16777
imp 16778 89
* 208 5
spec 415 16780 1813
spec 16779 17 16781
imp 720 89
all 16783
imp 16784 89
spec 16783 1 1813
imp 11395 720
* 477 1
+ 16788 5
= 16789 608
imp 16790 89
all 16791
imp 16792 89
imp 16793 89
imp 9178 16794
imp 16795 89
imp 16796 9187
all 16797
= 418 615
imp 16799 89
all 16800
imp 16801 89
imp 16802 89
imp 286 16803
imp 16804 89
= 615 288
imp 16806 89
all 16807
imp 16808 89
imp 16809 89
imp 286 16810
imp 16811 89
imp 16805 16812
all 16813
all 16814
spec 429 127 1813
spec 16815 17 16816
spec 16798 5 16817
spec 16787 1 16818
mp 425 16819 1813
mp 295 16786 16820
intro 16821
mp 16785 1813 16822
intro 16823
gen 16824
mp 16769 16782 16825
intro 16826
dne 16827
gen 16828
gen 16829
gen 16830
mp 436 16767 16831
intro 16832
mp 424 1813 11534
intro 16834
dne 16835
mp 286 1813 16836
mp 422 1813 1813
intro 16838
intro 16839
mp 424 1813 16840
intro 16841
dne 16842
spec 560 1 1813
= 1 11547
subst 16845 418 142 1813 11555
subst 3359 418 288 11556 16846
mp 289 16844 16847
intro 16848
mp 562 1813 16849
intro 16850
gen 16851
mp 421 16843 16852
intro 16853
dne 16854
mp 292 16837 16855
intro 16856
intro 16857
gen 16858
gen 16859
gen 16860
gen 16861
mp 430 16833 16862
intro 16863
= 404 183
imp 16865 89
all 16866
imp 16867 89
imp 16868 89
imp 402 16869
imp 16870 89
imp 16871 89
all 16872
imp 16873 89
imp 414 16874
all 16875
= 8195 0
imp 16877 89
all 16878
imp 16879 89
imp 16880 89
imp 8194 16881
imp 16882 89
imp 16883 89
all 16884
imp 16885 89
ind 414
+ 58 0
= 16888 0
imp 16889 89
all 16890
imp 16891 89
imp 16892 89
imp 335 16893
imp 16894 89
spec 16884 0 1813
mp 335 1813 15197
* 208 0
+ 16898 0
= 16899 0
spec 16890 0 1813
* 6 0
+ 16902 0
= 16903 1
mul0 208
law 16905
add0 16898
law 16907
subst 16904 16898 0 16906 16908
mp 16900 16901 16909
intro 16910
mp 16892 16897 16911
intro 16912
mp 16895 16896 16913
intro 16914
mp 16886 16887 16915
+ 667 5
= 16917 398
imp 16918 89
all 16919
imp 16920 89
imp 16921 89
imp 5089 16922
imp 16923 89
imp 16924 89
all 16925
imp 16926 89
mp 408 1813 1813
intro 16928
intro 16929
mp 410 1813 16930
intro 16931
dne 16932
+ 3807 5
= 16934 657
imp 16935 89
all 16936
imp 16937 89
imp 16938 89
imp 8221 16939
imp 16940 89
imp 16941 89
all 16942
imp 16943 89
= 6 398
imp 16945 89
= 9401 657
imp 16947 89
all 16948
imp 16949 89
+ 667 183
= 16951 398
imp 16952 89
all 16953
imp 16954 89
imp 16955 89
imp 16950 16956
imp 16957 89
spec 16942 6 1813
imp 15224 89
= 9406 5
imp 16961 89
all 16962
imp 16963 89
imp 16960 16964
imp 5105 16965
spec 225 6 1813
spec 16966 398 16967
mp 10736 16968 1813
mp 16946 16969 1813
mp 16950 1813 16970
+ 403 6
= 16972 183
spec 16953 1 1813
+ 664 183
= 16975 1
s 404
s 11577
= 16978 208
refl 16977
law 16980
subst 16979 404 17 1813 16981
addS 403 5
law 16983
subst 16976 16977 183 16982 16984
mp 16973 16974 16985
intro 16986
mp 16955 16971 16987
intro 16988
mp 16958 16959 16989
intro 16990
mp 16944 1813 16991
intro 16992
+ 667 0
= 16994 398
imp 16995 89
all 16996
imp 16997 89
imp 16998 89
imp 5981 16999
imp 17000 89
spec 16942 0 1813
spec 335 127 1813
mp 5981 1813 17003
* 398 208
+ 17005 0
= 17006 183
spec 16996 208 1813
+ 11995 0
= 17009 1
+ 403 398
= 11840 1
+ 64 1
+ 64 183
= 17013 17014
= 1 657
= 1 183
refl 6
law 17018
subst 17017 6 398 1813 17019
refl 398
law 17021
subst 17016 398 6 17020 17022
+ 58 6
refl 17024
law 17025
subst 17015 6 398 17023 17026
subst 17012 16972 183 16985 17027
mulS 398 1
law 17029
add0 17005
law 17031
subst 17010 17005 17011 17030 17032
subst 17010 17011 183 17028 17033
mp 17007 17008 17034
intro 17035
mp 16998 17004 17036
intro 17037
mp 17001 17002 17038
intro 17039
mp 16944 1813 17040
intro 17041
mp 16946 16993 17042
intro 17043
dne 17044
mp 16944 1813 17045
intro 17046
gen 17047
mp 407 16933 17048
intro 17049
dne 17050
intro 17051
mp 410 1813 11731
intro 17053
dne 17054
mp 402 17052 17055
mp 16927 1813 17056
intro 17057
gen 17058
mp 413 1813 17059
intro 17060
dne 17061
intro 17062
gen 17063
mp 16876 16916 17064
gen 17065
mp 416 16864 17066
intro 17067
= 8 398
imp 17069 89
all 17070
imp 17071 89
imp 17072 383
imp 344 17073
all 17074
imp 17075 387
imp 17076 89
imp 17077 89
imp 344 17078
imp 17079 89
imp 17080 89
all 17081
imp 17082 89
imp 395 17083
all 17084
imp 1052 383
imp 344 17086
all 17087
imp 17088 215
imp 17089 89
imp 17090 89
imp 344 17091
imp 17092 89
imp 17093 89
all 17094
imp 17095 89
ind 395
= 59 183
imp 17098 89
all 17099
imp 17100 89
imp 1052 17101
imp 344 17102
all 17103
imp 117 89
imp 17104 17105
imp 17106 89
imp 17107 89
imp 335 17108
imp 17109 89
spec 17094 208 1813
= 331 0
imp 17112 89
all 17113
imp 17114 89
spec 196 0 1813
spec 5990 1 5991
spec 5989 0 17117
mp 344 17118 1813
mp 1052 17119 1813
mp 17115 17116 17120
intro 17121
dne 17122
intro 17123
intro 17124
gen 17125
mp 17104 1813 17126
mp 117 17127 11370
intro 17128
mp 17107 16897 17129
intro 17130
mp 17110 17111 17131
intro 17132
mp 17096 17097 17133
= 8 657
imp 17135 89
all 17136
imp 17137 89
imp 17138 383
imp 344 17139
all 17140
imp 731 89
imp 17141 17142
imp 17143 89
imp 17144 89
imp 344 17145
imp 17146 89
imp 17147 89
all 17148
imp 17149 89
* 5 183
= 331 17151
imp 17152 89
all 17153
imp 17154 89
* 17 398
= 59 17156
imp 17157 89
all 17158
imp 17159 89
imp 17072 17160
imp 344 17161
all 17162
= 128 17151
imp 17164 89
all 17165
imp 17166 89
imp 17167 89
imp 17163 17168
imp 17169 89
imp 17170 89
imp 17155 17171
imp 17172 89
spec 17148 16447 1813
spec 351 1 1813
spec 350 6 17175
mp 344 17176 1813
spec 335 5 1813
mp 6340 17177 17178
mp 17155 1813 17179
imp 17017 89
spec 4240 183 4242
imp 463 512
imp 344 17183
spec 17184 1 1813
mp 344 17185 1813
spec 366 17 5090
spec 224 183 12092
mp 17072 17188 1813
mp 17181 17189 1813
mp 402 17187 17190
mp 379 17186 17191
mp 383 17182 17192
mp 17160 1813 17193
intro 17194
= 64 17151
spec 17158 5 1813
= 4339 17156
subst 945 1 183 1813 3656
* 1 398
= 403 17200
spec 66 183 1813
spec 17201 5 17202
subst 17198 183 1 17199 17203
mp 17196 17197 17204
intro 17205
mp 17160 1813 17206
intro 17207
mp 17181 17195 17208
intro 17209
dne 17210
intro 17211
intro 17212
gen 17213
mp 17163 1813 17214
= 8 17151
imp 17216 89
all 17217
imp 17218 89
spec 9022 1 9023
spec 12236 16447 17220
mp 136 17221 1813
spec 374 1 1813
spec 373 6 17223
mp 6340 17224 17178
mp 17219 17222 17225
mp 17167 17215 17226
intro 17227
mp 17170 17180 17228
intro 17229
mp 17173 17174 17230
intro 17231
intro 17232
mp 136 1813 1813
intro 17234
intro 17235
mp 388 1813 17236
intro 17237
dne 17238
mp 136 17233 17239
intro 17240
mp 386 1813 1813
intro 17242
intro 17243
mp 388 1813 17244
intro 17245
dne 17246
mp 386 17241 17247
intro 17248
mp 389 1813 1813
intro 17250
intro 17251
mp 391 1813 17252
intro 17253
dne 17254
mp 389 17249 17255
intro 17256
mp 391 1813 10702
intro 17258
dne 17259
mp 344 17257 17260
intro 17261
mp 392 17262 1813
mp 17150 1813 17263
intro 17264
gen 17265
mp 394 1813 17266
intro 17267
dne 17268
intro 17269
gen 17270
mp 17085 17134 17271
gen 17272
mp 397 17068 17273
intro 17274
+ 4255 1
= 17276 69
imp 17277 89
all 17278
imp 17279 89
= 25 4255
imp 17281 89
all 17282
imp 17283 89
= 128 13557
imp 17285 89
all 17286
imp 17287 89
+ 13557 1
= 17289 5
imp 17290 89
all 17291
imp 17292 89
imp 17293 136
imp 17288 17294
spec 12237 12745 12238
spec 17295 59 17296
= 5 12745
spec 12095 12745 12096
= 1 4255
refl 12745
law 17301
subst 17300 12745 5 12770 17302
mp 17298 17299 17303
mp 17284 17297 17304
= 17289 163
imp 17306 89
all 17307
imp 17308 89
imp 344 17309
imp 4982 17310
= 162 1204
imp 17312 89
all 17313
imp 17314 89
imp 123 17315
imp 12277 17316
all 17317
= 5569 163
imp 17319 89
all 17320
imp 17321 89
imp 123 17322
imp 6033 17323
all 17324
all 17325
spec 172 5 1813
spec 17326 5 17327
spec 17318 51 17328
spec 17311 1 17329
mp 4978 17330 5000
mp 344 17331 1813
mp 17280 17305 17332
intro 17333
gen 17334
gen 17335
mp 375 17275 17336
intro 17337
+ 15227 1
= 17339 15225
imp 17340 89
all 17341
imp 17342 89
= 7712 18
imp 17344 89
all 17345
imp 17346 89
imp 17347 1805
all 17348
spec 181 5 1813
spec 17349 1 17350
spec 179 51 17351
= 184 15225
imp 17353 89
all 17354
imp 17355 89
= 17339 183
imp 17357 89
all 17358
imp 17359 89
+ 13708 1
= 17361 398
imp 17362 89
all 17363
imp 17364 89
= 17361 5
imp 17366 89
all 17367
imp 17368 89
imp 5105 17369
imp 17365 17370
+ 12920 1
= 17372 17
imp 17373 89
all 17374
imp 17375 89
= 17372 5
imp 17377 89
all 17378
imp 17379 89
imp 123 17380
imp 17376 17381
all 17382
spec 140 15225 1813
spec 17383 6 17384
spec 17371 15254 17385
= 15225 6
imp 15229 17369
spec 125 15225 1813
spec 17388 6 17389
subst 17017 6 12908 15243 17019
subst 15229 12908 6 17391 15226
mp 17387 17390 17392
mp 17360 17386 17393
= 7 15225
imp 17395 89
all 17396
imp 17397 89
imp 201 5105
imp 6045 17399
spec 8513 208 8514
spec 17400 15254 17401
mp 188 17402 1813
= 208 15254
imp 15253 201
spec 125 208 1813
spec 17405 15254 17406
subst 15257 15254 331 15256 15271
subst 15253 331 15254 17408 15273
mp 17404 17407 17409
mp 17398 17403 17410
mp 17356 17394 17411
mp 17343 17352 17412
intro 17413
gen 17414
gen 17415
mp 368 17338 17416
intro 17417
= 1206 448
imp 17419 89
all 17420
imp 17421 89
* 127 64
= 17423 69
spec 17420 64 1813
* 142 3003
= 17426 1
* 353 5
* 1204 17
= 17429 4339
refl 17428
law 17431
subst 17430 353 17 1813 17432
= 1 17429
spec 4860 5 4861
subst 17434 17428 17423 17435 17432
subst 17427 17428 69 17433 17436
mp 17424 17425 17437
intro 17438
mp 17422 1813 17439
intro 17440
gen 17441
mp 356 1813 17442
intro 17443
dne 17444
intro 17445
gen 17446
gen 17447
gen 17448
mp 365 17418 17449
intro 17450
+ 14797 1
= 17452 69
imp 17453 89
all 17454
imp 17455 89
= 331 14797
imp 17457 89
all 17458
imp 17459 89
= 17452 5
imp 17461 89
all 17462
imp 17463 89
imp 17464 344
imp 17460 17465
spec 5990 14797 5991
spec 17466 59 17467
= 51 14797
imp 8902 344
spec 125 51 1813
spec 17470 14797 17471
= 1 14797
refl 14797
law 17474
subst 17473 14797 51 14812 17475
mp 17469 17472 17476
mp 17460 17468 17477
= 17452 163
imp 17479 89
all 17480
imp 17481 89
imp 344 17482
imp 589 17483
= 12288 1204
imp 17485 89
all 17486
imp 17487 89
imp 123 17488
imp 459 17489
all 17490
spec 12303 5 12304
spec 17491 51 17492
spec 17484 1 17493
mp 340 17494 1813
mp 344 17495 1813
mp 17456 17478 17496
intro 17497
intro 17498
gen 17499
gen 17500
mp 352 17451 17501
intro 17502
gen 6346
mp 336 17503 17504
intro 17505
= 51 269
imp 17507 89
all 17508
imp 17509 89
imp 17510 89
imp 267 17511
imp 17512 89
= 51 288
imp 17514 89
all 17515
imp 17516 89
imp 17517 89
imp 286 17518
imp 17519 89
= 51 307
imp 17521 89
all 17522
imp 17523 89
imp 17524 89
imp 305 17525
imp 17526 89
imp 17520 17527
imp 280 17528
all 17529
all 17530
imp 17513 89
imp 17531 17532
imp 17533 89
imp 17534 89
imp 17513 17535
imp 17536 89
imp 17537 89
all 17538
imp 17539 89
spec 328 51 1813
s 14797
= 261 17542
imp 17543 89
all 17544
imp 17545 89
* 1 17542
+ 17547 51
= 51 17548
imp 17549 89
all 17550
imp 17551 89
imp 17552 89
imp 17546 17553
imp 17554 89
* 183 51
s 17556
= 7 17557
imp 17558 89
all 17559
imp 17560 89
* 1 17557
+ 17562 5
= 51 17563
imp 17564 89
all 17565
imp 17566 89
imp 17567 89
imp 17561 17568
imp 17569 89
* 299 51
s 17571
= 298 17572
imp 17573 89
all 17574
imp 17575 89
* 1 17572
+ 17577 296
= 51 17578
imp 17579 89
all 17580
imp 17581 89
imp 17582 89
imp 17576 17583
imp 17584 89
imp 17570 17585
imp 280 17586
all 17587
all 17588
imp 17555 89
imp 17589 17590
imp 17591 89
imp 17592 89
imp 17555 17593
imp 17594 89
spec 17538 51 1813
+ 260 0
= 17597 17542
spec 17544 0 1813
= 17597 1
+ 51 51
= 1 17542
= 17542 1
= 1 17601
= 17601 1
+ 51 0
s 17606
= 17607 208
add0 51
law 17609
refl 17607
law 17611
subst 17608 17606 51 17610 17612
addS 51 0
law 17614
subst 17605 17607 260 17613 17615
refl 17601
law 17617
subst 17604 17601 260 17616 17618
= 17542 208
refl 17542
law 17621
subst 17620 14797 51 14812 17622
subst 17603 260 17601 17619 17623
subst 17602 17542 17601 17624 17622
+ 17601 0
add0 17601
law 17627
= 17597 15259
refl 17597
law 17630
subst 17629 260 17601 17619 17631
subst 17600 17626 17601 17628 17632
subst 17600 17601 17542 17625 17633
mp 17598 17599 17634
intro 17635
mp 17546 1813 17636
* 0 17542
+ 17638 51
= 51 17639
spec 17550 0 1813
= 1 17639
= 17639 1
+ 0 51
spec 3 51 1813
= 17639 15254
= 17638 1
* 0 17601
spec 49 17601 1813
= 17638 48
refl 17638
law 17651
subst 17650 17542 17601 17624 17652
subst 17647 17648 0 17649 17653
refl 17639
law 17655
subst 17646 17638 0 17654 17656
subst 17643 17644 51 17645 17657
subst 17642 17639 51 17658 17656
mp 17640 17641 17659
intro 17660
mp 17552 17637 17661
intro 17662
mp 17555 1813 17663
mp 17589 1813 10792
mp 17555 17665 17663
intro 17666
mp 17592 17664 17667
intro 17668
mp 17595 17596 17669
intro 17670
mp 17540 17541 17671
intro 17672
mp 330 17506 17673
intro 17674
imp 1790 246
imp 147 206
imp 17677 89
imp 17676 17678
imp 17679 89
imp 17680 89
all 17681
imp 17682 89
spec 17681 1 1813
mp 250 1813 8289
mp 132 1813 1813
intro 17686
dne 17687
intro 17688
mp 251 17685 17689
intro 17690
mp 254 17684 17691
intro 17692
mp 17683 1813 17693
intro 17694
gen 17695
mp 218 7950 17696
intro 17697
dne 17698
mp 257 1813 17699
intro 17700
= 15259 5
imp 219 17702
imp 123 6296
imp 17704 89
imp 17703 17705
imp 17706 89
spec 255 0 1813
= 6744 1
spec 228 5 8299
mp 219 17710 1813
mp 123 17711 1813
subst 17709 1 5 17712 15263
intro 17713
mp 17703 1813 17714
mp 17704 17715 6312
intro 17716
mp 17707 17708 17717
intro 17718
mp 257 1813 17719
intro 17720
mp 215 17701 17721
intro 17722
dne 17723
gen 17724
gen 17725
mp 259 17675 17726
intro 17727
imp 132 89
= 236 235
= 235 4711
imp 17731 5161
imp 1790 17732
= 4711 236
imp 17734 1315
imp 1805 17735
all 17736
spec 241 5 1813
spec 17737 17 17738
spec 17733 1 17739
imp 17142 463
spec 221 17 1813
spec 17741 5 17742
mp 17729 17743 1813
mp 249 17740 17744
* 127 6
= 1 17746
refl 235
law 17748
subst 17747 235 236 1813 17749
mp 17730 17745 17750
subst 1100 5 17 17751 4677
mp 37 1813 17752
intro 17753
= 4711 235
imp 17755 3819
imp 147 17756
* 142 208
= 17758 236
imp 17759 5789
imp 7731 17760
all 17761
spec 241 17 1813
spec 17762 5 17763
spec 17757 1 17764
mp 132 17765 1813
mp 237 17766 1813
mp 37 1813 17767
intro 17768
mp 17729 17754 17769
intro 17770
dne 17771
intro 17772
gen 17773
gen 17774
gen 17775
mp 245 17728 17776
intro 17777
= 16447 0
= 142 143
= 1 12924
refl 5512
law 17782
subst 17781 5512 127 5514 17783
subst 17780 0 1 6318 17784
subst 3820 128 17 1813 17785
intro 17786
= 17013 0
= 13388 0
imp 17789 206
spec 233 64 1813
spec 17790 1 17791
+ 3003 5
= 17793 1
= 1 17151
mulS 1 5
law 17796
refl 16447
law 17798
subst 17795 16447 17013 17797 17799
subst 17794 16447 0 1813 17800
mp 17788 17792 17801
mp 206 17787 17802
intro 17803
+ 17746 16447
+ 17746 0
= 17805 17806
+ 1 17151
= 17808 15259
= 17151 0
imp 17809 17810
+ 1 17156
= 17812 13
= 17156 5
imp 17813 17814
all 17815
spec 46 16447 1813
spec 17816 0 17817
spec 17811 17746 17818
* 142 183
+ 17820 17151
= 17821 1
* 128 6
* 7579 183
= 17824 1
* 17 6
* 127 183
= 17827 1
+ 17820 0
= 1 17829
add0 17746
law 17831
refl 17806
law 17833
subst 17830 17806 17746 17832 17834
= 1 17820
refl 17746
law 17837
subst 17836 17746 17826 1813 17838
subst 17828 17746 17806 17835 17839
* 1 183
= 17824 17841
refl 17823
law 17843
subst 17842 128 17 1813 17844
subst 17825 17826 17806 17840 17845
+ 4453 127
+ 64 17847
+ 1 17848
= 1 17824
* 7233 12908
+ 5 142
* 17852 15209
= 17853 1
+ 1 64
+ 17855 17847
+ 15492 1
+ 5 13388
= 17857 17858
spec 22 64 12695
spec 17859 17847 17860
* 1 12908
* 127 12908
+ 17862 17863
* 5 15209
* 142 15209
+ 17865 17866
= 17867 1
+ 17855 17863
+ 15492 17866
= 17870 17857
= 17866 1
+ 127 4453
spec 6826 4453 6827
+ 13557 163
+ 4287 161
= 17876 1
+ 127 163
+ 142 161
= 17879 143
refl 17878
law 17881
subst 17880 163 4453 4754 17882
= 17876 15794
spec 53 127 1813
refl 17875
law 17886
subst 17884 13557 127 17885 17887
subst 17877 17878 17873 17883 17888
* 142 331
+ 4287 1206
= 17890 17891
spec 15562 51 15563
spec 17892 5 17893
subst 17872 17875 17873 17889 17894
subst 17872 17873 17847 17874 17895
refl 17869
law 17897
subst 17871 17863 17847 17896 17898
+ 1 17866
= 17867 17900
= 17865 1
+ 52 64
+ 12745 3003
+ 1 3003
= 17904 17905
refl 17903
law 17907
subst 17906 52 1 12806 17908
spec 12813 5 12814
subst 17902 17903 17855 17909 17910
refl 17864
law 17912
subst 17901 17862 17855 17911 17913
subst 17868 17869 17856 17899 17914
* 17852 1
+ 59 1206
= 17916 17917
spec 79 127 12824
spec 17918 12908 17919
subst 17854 17864 17856 17915 17920
subst 17854 17856 17849 17861 17921
* 7233 6
* 17852 183
= 17924 17916
refl 17923
law 17926
subst 17925 6 12908 15243 17927
spec 6826 1 6827
subst 17842 128 7233 17929 17844
subst 17825 17923 17851 17928 17930
subst 17825 17851 17849 17922 17931
subst 17850 17823 17849 17932 17844
+ 17847 17855
+ 1441 142
+ 17935 15492
= 17936 1
+ 64 127
+ 1 17938
+ 4453 17939
+ 3003 142
+ 5 17941
+ 1441 17942
= 17943 1
+ 4453 17938
+ 1 17945
+ 1441 17941
+ 5 17947
= 17948 8
+ 1441 13388
+ 3003 14674
= 17950 17951
spec 15686 64 15687
spec 17952 127 17953
refl 17946
law 17955
subst 17949 17945 17848 17954 17956
spec 15686 1 15687
spec 14676 17938 17958
subst 17944 17946 17849 17957 17959
+ 127 17855
+ 4453 17961
+ 142 15492
+ 1441 17963
= 17964 14674
= 17963 1
+ 127 64
+ 1 17967
+ 142 3003
+ 5 17969
= 17970 8
spec 6826 64 6827
refl 17968
law 17973
subst 17971 17967 17938 17972 17974
spec 13161 64 13162
subst 17966 17968 17939 17975 17976
refl 17962
law 17978
subst 17965 17961 17939 17977 17979
+ 17935 1
+ 1441 143
= 17981 17982
+ 4411 5
+ 17984 1
= 17985 15682
all 17986
spec 23 4453 1813
spec 17987 127 17988
spec 17983 17855 17989
subst 17937 17962 17940 17980 17990
subst 17937 17940 17849 17960 17991
+ 17847 16447
+ 17935 17151
= 17994 17981
= 17151 1
= 17151 59
subst 17997 6 12908 15243 17799
subst 17996 17862 17855 17911 17998
refl 17993
law 18000
subst 17995 16447 17855 17999 18001
= 17821 17808
= 17820 1
= 17820 1206
subst 18005 6 12908 15243 17838
subst 18004 17863 17847 17896 18006
refl 17805
law 18008
subst 18003 17746 17847 18007 18009
subst 17822 17993 17934 18002 18010
subst 17822 17934 17849 17992 18011
subst 17822 17849 17823 17933 18012
subst 17822 17823 17806 17846 18013
mp 17807 17819 18014
mp 17779 17804 18015
mp 3819 1813 18016
intro 18017
gen 18018
mp 131 1813 18019
intro 18020
dne 18021
intro 18022
intro 18023
gen 18024
gen 18025
gen 18026
mp 242 17778 18027
intro 18028
+ 5 208
= 18030 0
= 208 0
imp 18031 18032
imp 232 18033
all 18034
= 15259 0
imp 18036 6296
ind 232
mp 18037 18038 6312
= 9 0
nz 8
law 18041
s 18
= 18043 1
+ 17 6
= 1 18045
addS 5 1
law 18047
refl 18030
law 18049
subst 18046 18030 9 18048 18050
subst 18044 18030 0 1813 18051
mp 18040 18042 18052
intro 18053
dne 18054
intro 18055
intro 18056
gen 18057
mp 18035 18039 18058
gen 18059
mp 234 18029 18060
intro 18061
spec 8513 1 8514
spec 5107 5 18063
spec 9682 1 9683
mp 123 18065 1813
mp 202 18066 1813
mp 201 18064 18067
mp 219 18068 1813
mp 10773 10774 18069
intro 18070
dne 18071
intro 18072
intro 18073
gen 18074
gen 18075
mp 230 18062 18076
intro 18077
mp 207 16762 1813
= 658 127
imp 18080 89
all 18081
imp 18082 89
spec 18081 1 1813
+ 657 5
= 18085 1
= 1 148
refl 150
law 18088
subst 18087 150 17 1813 18089
subst 1080 17 150 18090 3830
= 18085 143
+ 51 7233
+ 127 208
+ 142 6
= 1 18095
= 18095 1
+ 127 331
+ 142 12908
= 18099 1
+ 51 128
+ 51 7579
= 18102 331
refl 18101
law 18104
subst 18103 128 7233 17929 18105
+ 142 331
+ 51 143
= 18107 18108
spec 13151 51 13152
spec 18109 1 18110
subst 18100 18101 18093 18106 18111
= 18095 143
refl 18094
law 18114
subst 18113 208 331 15273 18115
subst 18097 18098 18093 18112 18116
subst 18096 18094 18093 18117 18115
+ 13512 1
+ 12890 5
= 18120 1
+ 12890 1
= 18122 18108
spec 14689 127 14690
spec 18123 1 18124
subst 18121 18101 18093 18106 18125
= 18085 13
refl 761
law 18128
subst 18127 398 13512 13723 18129
subst 18086 18119 18093 18126 18130
subst 18086 18093 18094 18118 18131
subst 18092 208 5 8190 18132
subst 18086 150 17 18091 18133
mp 5098 18084 18134
intro 18135
mp 18083 1813 18136
intro 18137
gen 18138
mp 211 18079 18139
intro 18140
dne 18141
mp 5101 1813 18142
intro 18143
= 127 128
= 1 5512
refl 15231
law 18147
subst 18146 15231 17 15632 18148
subst 18145 0 1 6318 18149
subst 5767 25 5 1813 18150
mp 37 1813 18151
intro 18152
dne 18153
mp 5101 1813 18154
intro 18155
mp 207 18144 18156
intro 18157
dne 18158
mp 5101 1813 18159
intro 18160
gen 18161
mp 122 1813 18162
intro 18163
dne 18164
intro 18165
intro 18166
gen 18167
gen 18168
mp 226 18078 18169
intro 18170
imp 201 89
= 8 183
imp 18173 89
all 18174
imp 18175 89
imp 18172 18176
all 18177
imp 221 18178
all 18179
imp 112 89
imp 18181 1052
all 18182
ind 221
mp 112 1813 6249
intro 18185
dne 18186
intro 18187
gen 18188
mp 18183 18184 18189
spec 190 1 1813
spec 189 17 18191
spec 17741 1 1813
imp 731 6013
spec 190 17 1813
spec 18194 1 18195
mp 136 18196 1813
subst 5985 208 5 8190 18197
mp 5101 1813 18198
intro 18199
mp 387 18193 18200
mp 379 18192 18201
subst 17138 208 5 8190 18202
mp 5009 1813 18203
intro 18204
gen 18205
mp 211 18079 18206
intro 18207
dne 18208
mp 18176 1813 18209
intro 18210
spec 112 6 1813
subst 17072 0 1 6318 18212
mp 18176 1813 18213
intro 18214
mp 207 18211 18215
intro 18216
dne 18217
intro 18218
gen 18219
intro 18220
gen 18221
mp 18180 18190 18222
mp 222 18171 18223
intro 18224
imp 18032 89
= 6 208
imp 18227 89
all 18228
imp 18229 89
imp 18226 18230
imp 213 18231
all 18232
imp 6296 89
= 0 208
imp 18235 89
all 18236
imp 18237 89
imp 18234 18238
ind 213
mp 6296 1813 5133
intro 18241
dne 18242
intro 18243
mp 18239 18240 18244
= 208 208
spec 18228 1 1813
refl 208
law 18248
mp 18246 18247 18249
intro 18250
intro 18251
intro 18252
gen 18253
mp 18233 18245 18254
mp 214 18225 18255
intro 18256
mp 201 18064 1813
spec 125 1 1813
spec 124 5 18259
subst 1100 5 1 1813 4677
mp 945 18260 18261
mp 219 18258 18262
mp 10773 10774 18263
intro 18264
intro 18265
gen 18266
gen 18267
mp 205 18257 18268
intro 18269
nz 1
law 18271
= 18030 6744
+ 1 6
= 18274 15259
= 6 0
imp 18275 18276
+ 1 183
= 18278 13
= 183 5
imp 18279 18280
all 18281
spec 46 208 1813
spec 18282 0 18283
spec 18277 5 18284
= 18045 1
= 1 15231
refl 6744
law 18288
subst 18287 6744 5 6746 18289
subst 15208 5 6744 18290 1813
+ 17 12908
= 18292 1
+ 17 331
= 18294 15218
spec 12995 51 12996
spec 18295 1 18296
subst 18293 14175 15205 15216 18297
= 18045 25
subst 18299 208 331 15273 18050
subst 18286 14174 15205 18298 18300
subst 18286 15205 7 15248 18301
subst 18286 7 6744 18291 18302
mp 18273 18285 18303
mp 18032 18272 18304
mp 89 1813 18305
intro 18306
gen 18307
mp 194 1813 18308
intro 18309
dne 18310
intro 18311
gen 18312
mp 197 18270 18313
intro 18314
spec 6043 1 1813
+ 398 5
= 18317 208
= 1 150
refl 25
law 18320
subst 18319 25 5 1813 18321
subst 1100 5 25 18322 4677
= 18317 1
+ 51 42
s 25
s 150
= 1 18327
= 18327 1
+ 42 51
+ 7198 51
= 18331 1
+ 1 15209
spec 14176 17 14178
+ 1 15227
+ 5 13708
= 18336 8
refl 18335
law 18338
subst 18337 15227 15209 15627 18339
+ 7198 1
= 18341 12993
spec 22 17 12695
spec 18342 51 18343
subst 18332 18335 18333 18340 18344
subst 18332 18333 18325 18334 18345
s 42
= 1 18331
+ 42 0
s 18349
+ 7198 0
s 18351
= 18352 208
add0 42
law 18354
refl 18350
law 18356
subst 18353 18349 42 18355 18357
addS 42 0
law 18359
subst 18332 18350 18347 18358 18360
refl 18330
law 18362
subst 18348 18330 18347 18361 18363
= 18327 208
refl 18326
law 18366
subst 18365 25 42 7236 18367
subst 18329 18347 18330 18364 18368
subst 18329 18330 18325 18346 18369
subst 18328 18326 18325 18370 18367
+ 13512 5
= 18372 1
+ 51 150
= 18374 331
refl 15218
law 18376
subst 18375 25 42 7236 18377
= 18119 18101
spec 14689 17 14690
spec 18379 1 18380
subst 18373 15218 18325 18378 18381
= 18317 13
refl 184
law 18384
subst 18383 183 15209 15642 18385
subst 18324 15217 18325 18382 18386
subst 18324 18325 18326 18371 18387
subst 18318 25 5 18323 18388
mp 185 18316 18389
intro 18390
mp 6045 1813 18391
intro 18392
gen 18393
mp 122 1813 18394
intro 18395
dne 18396
intro 18397
gen 18398
gen 18399
mp 191 18315 18400
intro 18401
spec 145 1 1813
+ 128 5
= 18404 18
= 7712 128
= 7579 127
imp 18406 18407
= 10236 8
= 10235 5
imp 18409 18410
all 18411
spec 40 128 1813
spec 18412 17 18413
spec 18408 5 18414
+ 7579 17
= 18416 1
+ 1 7198
+ 148 5
= 1 18419
= 18419 1
+ 7498 5
= 18422 1
+ 5 7233
spec 32 127 13011
+ 17 7579
= 18426 25
refl 12993
law 18428
subst 18427 128 7233 17929 18429
+ 7498 1
+ 17 143
= 18431 18432
spec 12653 127 12654
spec 18433 1 18434
subst 18423 12993 18424 18430 18435
subst 18423 18424 18418 18425 18436
= 18419 13
refl 174
law 18439
subst 18438 150 7198 7523 18440
subst 18421 18341 18418 18437 18441
subst 18420 174 18418 18442 18440
+ 7233 5
+ 17852 17
= 18445 1
+ 1 150
+ 5 148
= 18448 8
refl 18447
law 18450
subst 18449 150 7198 7523 18451
+ 17852 1
= 18453 13160
spec 22 127 12695
spec 18454 5 18455
subst 18446 18447 18418 18452 18456
= 18416 42
refl 18404
law 18459
subst 18458 128 7233 17929 18460
subst 18417 18444 18418 18457 18461
subst 18417 18418 174 18443 18462
subst 18417 174 18 1813 18463
mp 18405 18415 18464
mp 129 18403 18465
intro 18466
mp 147 1813 18467
intro 18468
gen 18469
mp 177 1813 18470
intro 18471
dne 18472
intro 18473
gen 18474
gen 18475
gen 18476
mp 182 18402 18477
intro 18478
+ 4715 1
= 18480 161
imp 18481 89
all 18482
imp 18483 89
* 608 142
+ 18485 1
= 18486 4715
imp 18487 89
all 18488
imp 18489 89
+ 4453 1206
+ 4715 18491
= 18492 161
spec 18488 18491 1813
+ 1441 64
+ 18485 18495
= 18496 3017
= 1 12545
refl 571
law 18499
subst 18498 571 142 1813 18500
subst 3334 142 571 18501 3450
* 12545 5
+ 1441 18503
+ 18485 18504
* 12545 1
= 18505 18506
= 1 7579
refl 128
law 18509
subst 18508 128 17 1813 18510
subst 1080 17 128 18511 3830
= 18505 1
+ 4453 4411
+ 3266 18514
+ 64 18515
* 571 128
* 12545 7579
= 1 18518
= 18518 1
+ 5 464
* 18521 7233
+ 17 608
* 18523 17852
= 18524 1
+ 64 4453
+ 3266 4411
+ 18526 18527
+ 3003 1441
+ 6952 4421
+ 18529 18530
= 18531 1
+ 4453 18527
+ 64 18533
+ 1441 18530
+ 3003 18535
= 18536 13388
+ 1441 12623
+ 6952 14674
= 18538 18539
spec 15686 3266 15687
spec 18540 4411 18541
refl 18534
law 18543
subst 18537 18533 18515 18542 18544
+ 18529 1
= 18546 17951
spec 13503 4453 13504
spec 18547 18527 18548
subst 18532 18534 18516 18545 18549
* 5 7233
* 464 7233
+ 18551 18552
* 17 17852
* 608 17852
+ 18554 18555
= 18556 1
+ 18526 18552
+ 18529 18555
= 18559 18546
= 18555 1
+ 1173 4715
+ 4573 18485
= 18563 1
+ 3266 4715
+ 6952 18485
= 18566 12623
spec 3034 127 3035
refl 18565
law 18569
subst 18567 4715 4411 18568 18570
+ 1 18485
= 18563 18572
refl 18562
law 18574
subst 18573 1173 3266 13223 18575
subst 18564 18565 18527 18571 18576
* 608 8
+ 4573 2027
= 18578 18579
spec 7997 1 7998
spec 18580 127 18581
subst 18561 18562 18527 18577 18582
refl 18558
law 18584
subst 18560 18552 18527 18583 18585
+ 1 18555
= 18556 18587
= 18554 1
+ 59 4453
+ 69 1441
= 18591 15514
refl 18590
law 18593
subst 18592 59 64 14734 18594
spec 12761 1 12762
spec 72 127 18596
subst 18589 18590 18526 18595 18597
refl 18553
law 18599
subst 18588 18551 18526 18598 18600
subst 18557 18558 18528 18586 18601
* 18523 1
+ 70 2027
= 18603 18604
* 150 1
+ 353 59
= 18606 18607
all 18608
spec 80 5 1813
spec 18609 464 18610
spec 18605 7233 18611
subst 18525 18553 18528 18602 18612
subst 18525 18528 18516 18550 18613
* 18521 128
* 18523 7579
= 18616 18603
refl 18615
law 18618
subst 18617 128 7233 17929 18619
* 1 7579
= 18518 18621
spec 7305 5 7306
refl 18517
law 18624
subst 18622 571 18521 18623 18625
subst 18520 18615 18522 18620 18626
subst 18520 18522 18516 18614 18627
subst 18519 18517 18516 18628 18625
+ 3266 4453
+ 64 18630
+ 4411 18631
+ 6952 1441
+ 3003 18633
+ 4421 18634
= 18635 1
+ 4411 18630
+ 64 18637
+ 4421 18633
+ 3003 18639
= 18640 13388
= 18639 1
+ 4411 4453
+ 3266 18643
+ 4421 1441
+ 6952 18645
= 18646 12623
+ 4421 1
+ 1 4421
= 18648 18649
spec 15 4411 1813
spec 18650 4453 18651
refl 18644
law 18653
subst 18647 18643 18514 18652 18654
+ 4421 12623
+ 6952 18648
= 18656 18657
+ 4525 8
+ 4525 1
+ 5 18660
= 18659 18661
all 18662
spec 34 4411 1813
spec 18663 3266 18664
spec 18658 4453 18665
subst 18642 18644 18515 18655 18666
refl 18638
law 18668
subst 18641 18637 18515 18667 18669
+ 4421 13388
+ 3003 18648
= 18671 18672
spec 18663 64 18664
spec 18673 18630 18674
subst 18636 18638 18516 18670 18675
* 571 1
+ 4453 18677
+ 4411 18678
+ 4421 18504
= 18680 18648
= 18504 1
+ 64 3266
+ 4453 18683
+ 3003 6952
+ 1441 18685
= 18686 1
+ 4453 3266
+ 64 18688
+ 1441 6952
+ 3003 18690
= 18691 13388
spec 15515 3266 15516
refl 18689
law 18694
subst 18692 18688 18630 18693 18695
spec 17952 3266 17953
subst 18687 18689 18631 18696 18697
= 18504 14674
= 18503 1
* 18521 1
* 18523 5
= 18702 1
+ 59 1173
+ 69 4573
= 18705 1
+ 64 1173
+ 3003 4573
= 18708 13388
refl 18707
law 18710
subst 18709 1173 3266 13223 18711
= 18705 7966
refl 18704
law 18714
subst 18713 59 64 14734 18715
subst 18706 18707 18683 18712 18716
spec 18605 1 18611
subst 18703 18704 18683 18717 18718
= 18503 64
refl 18677
law 18721
subst 18720 571 18521 18623 18722
subst 18700 18701 18683 18719 18723
refl 18678
law 18725
subst 18699 18677 18683 18724 18726
subst 18682 18684 18631 18698 18727
refl 18679
law 18729
subst 18681 18678 18631 18728 18730
+ 1 18504
= 18505 18732
+ 4715 18678
refl 18734
law 18735
subst 18733 4715 4411 18568 18736
subst 18513 18679 18632 18731 18737
subst 18513 18632 18516 18676 18738
subst 18513 18516 18517 18629 18739
subst 18507 128 17 18512 18740
subst 18497 571 142 18502 18741
mp 18493 18494 18742
intro 18743
mp 18490 1813 18744
intro 18745
gen 18746
mp 131 1813 18747
intro 18748
dne 18749
mp 18484 1813 18750
intro 18751
gen 18752
mp 146 1813 18753
intro 18754
dne 18755
intro 18756
intro 18757
gen 18758
gen 18759
gen 18760
gen 18761
mp 173 18479 18762
intro 18763
+ 1699 1
= 18765 148
imp 18766 89
all 18767
imp 18768 89
+ 608 142
+ 18770 1
= 18771 1699
imp 18772 89
all 18773
imp 18774 89
+ 1699 8
= 18776 148
spec 18773 8 1813
+ 18770 18
= 18779 7233
+ 12545 1
= 18779 18781
= 18779 1
+ 127 464
+ 5 18784
+ 1 18785
+ 571 128
+ 12545 7579
= 1 18788
= 18788 1
+ 18521 7233
+ 18523 17852
= 18792 1
+ 1 18784
+ 5 18794
spec 32 18784 13011
+ 464 7233
+ 5 18797
+ 608 17852
+ 17 18799
= 18800 25
= 18799 1
+ 1 1699
+ 5 18770
= 18804 8
spec 7305 127 7306
refl 18803
law 18807
subst 18805 1699 18784 18806 18808
+ 615 8
+ 5 2980
= 18810 18811
all 18812
spec 34 464 1813
spec 18813 1 18814
spec 7189 127 18815
subst 18802 18803 18794 18809 18816
refl 18798
law 18818
subst 18801 18797 18794 18817 18819
+ 18523 1
+ 17 1552
= 18821 18822
spec 12653 464 12654
spec 18823 7233 18824
subst 18793 18798 18795 18820 18825
subst 18793 18795 18786 18796 18826
+ 18521 128
+ 18523 7579
= 18829 18821
refl 18828
law 18831
subst 18830 128 7233 17929 18832
+ 1 7579
= 18788 18834
refl 18787
law 18836
subst 18835 571 18521 18623 18837
subst 18790 18828 18791 18833 18838
subst 18790 18791 18786 18827 18839
subst 18789 18787 18786 18840 18837
+ 18784 13
+ 142 608
+ 18843 7655
= 18844 1
+ 1 18521
+ 127 18846
+ 5 18523
+ 142 18848
= 18849 1
+ 127 18521
+ 1 18851
+ 142 18523
+ 5 18853
= 18854 8
+ 142 25
= 18856 18432
spec 13151 5 13152
spec 18857 464 18858
refl 18852
law 18860
subst 18855 18851 18785 18859 18861
spec 13161 18521 13162
subst 18850 18852 18786 18862 18863
+ 464 13
+ 127 18865
+ 608 7655
+ 142 18867
= 18868 143
= 18867 1
+ 1 571
+ 5 12545
= 18872 8
refl 18871
law 18874
subst 18873 571 18521 18623 18875
spec 7189 5 18815
subst 18870 18871 18846 18876 18877
refl 18866
law 18879
subst 18869 18865 18846 18878 18880
+ 18843 1
+ 142 1552
= 18882 18883
= 7723 13148
all 18885
spec 23 127 1813
spec 18886 464 18887
spec 18884 13 18888
subst 18845 18866 18847 18881 18889
subst 18845 18847 18786 18864 18890
+ 18784 8
+ 18843 18
= 18893 18882
refl 18892
law 18895
subst 18894 8 13 7677 18896
+ 1 18
= 18779 18898
refl 18776
law 18900
subst 18899 1699 18784 18806 18901
subst 18783 18892 18842 18897 18902
subst 18783 18842 18786 18891 18903
subst 18783 18786 18787 18841 18904
subst 18782 128 17 18512 18905
subst 18780 571 142 18502 18906
mp 18777 18778 18907
intro 18908
mp 18775 1813 18909
intro 18910
gen 18911
mp 131 1813 18912
intro 18913
dne 18914
mp 18769 1813 18915
intro 18916
gen 18917
mp 146 1813 18918
intro 18919
dne 18920
intro 18921
intro 18922
gen 18923
gen 18924
gen 18925
gen 18926
mp 160 18764 18927
intro 18928
= 13159 17
spec 6031 8 1813
+ 464 18
= 18932 1
= 18932 13
= 1 10235
subst 18935 7579 127 1813 10365
refl 127
law 18937
subst 5422 127 7579 18936 18938
+ 1 17852
+ 10235 5
= 1 18941
= 18941 1
+ 10538 5
= 18944 1
+ 5 3425
spec 32 142 13011
+ 17 571
= 18948 25
spec 6944 1 6945
refl 13160
law 18951
subst 18949 143 3425 18950 18952
+ 10538 1
+ 17 4002
= 18954 18955
spec 12653 142 12654
spec 18956 1 18957
subst 18945 13160 18946 18953 18958
subst 18945 18946 18940 18947 18959
= 18941 13
spec 6944 5 6945
refl 7712
law 18963
subst 18961 7579 17852 18962 18964
subst 18943 18453 18940 18960 18965
subst 18942 7712 18940 18966 18964
+ 142 13
+ 464 7655
= 18969 1
+ 5 10235
= 18971 8
refl 18834
law 18973
subst 18972 7579 17852 18962 18974
spec 7190 1 7191
spec 13150 5 18976
subst 18970 18834 18940 18975 18977
= 18932 4002
refl 13159
law 18980
subst 18979 8 13 7677 18981
subst 18933 18968 18940 18978 18982
subst 18933 18940 7712 18967 18983
subst 18934 7579 127 18939 18984
subst 18933 128 17 18512 18985
mp 18930 18931 18986
intro 18987
mp 6033 1813 18988
intro 18989
gen 18990
mp 131 1813 18991
intro 18992
dne 18993
mp 1805 1813 18994
intro 18995
gen 18996
mp 131 1813 18997
intro 18998
dne 18999
intro 19000
intro 19001
gen 19002
gen 19003
gen 19004
mp 141 18929 19005
intro 19006
spec 121 0 1813
= 15231 1
subst 19009 5 1 1813 6746
mp 17709 19008 19010
intro 19011
intro 19012
gen 19013
gen 19014
mp 126 19007 19015
intro 19016
= 15254 208
spec 115 51 1813
= 1 6
subst 19020 208 331 15273 18249
subst 15258 331 208 19021 15256
mp 19018 19019 19022
intro 19023
gen 19024
mp 118 19017 19025
intro 19026
spec 110 1 1813
mp 3 19028 5716
intro 19029
gen 19030
mp 113 19027 19031
intro 19032
= 15259 1
spec 105 0 1813
mp 19034 19035 15263
intro 19036
gen 19037
mp 108 19033 19038
intro 19039
* 1 0
= 19041 0
spec 100 0 1813
mul0 1
law 19044
mp 19042 19043 19045
intro 19046
gen 19047
mp 103 19040 19048
intro 19049
spec 95 1 1813
mp 56 19051 13284
intro 19052
gen 19053
mp 98 19050 19054
intro 19055
spec 90 51 1813
mp 53 19057 12806
intro 19058
gen 19059
mp 93 19056 19060
intro 19061
* 69 208
* 17 236
= 19063 19064
imp 84 19065
all 19066
* 59 0
* 5 19041
= 19068 19069
ind 84
* 69 0
= 19072 1
= 5501 70
= 1 6298
refl 19041
law 19076
subst 19075 19041 0 19045 19077
refl 6298
law 19079
subst 19074 0 19041 19078 19080
= 1 5501
mul0 5
law 19083
subst 19082 6298 0 19084 19080
subst 5124 6298 19069 19081 19085
mul0 59
law 19087
subst 19073 0 19069 19086 19088
mp 19070 19071 19089
* 448 6
= 19091 1
+ 82 69
* 448 5
+ 19094 448
= 19095 1
+ 83 69
+ 15927 448
= 19098 1
+ 59 5
* 17 19100
+ 69 17
* 127 19102
= 19103 353
= 1 17826
mulS 5 1
law 19106
refl 236
law 19108
subst 19105 236 19100 19107 19109
refl 19101
law 19111
subst 19104 19100 236 19110 19112
= 1 19103
* 127 1065
+ 15927 353
= 19115 19116
spec 13569 59 13570
spec 19117 5 19118
subst 19114 19101 19097 19119 19112
subst 19099 19101 19064 19113 19120
= 19095 15021
refl 19093
law 19123
subst 19122 82 83 1813 19124
subst 19096 19097 19064 19121 19125
mulS 69 1
law 19127
subst 19092 19093 19064 19126 19128
intro 19129
gen 19130
mp 19067 19090 19131
gen 19132
gen 19133
mp 87 19062 19134
intro 19135
* 7687 5
= 19137 1
* 1 18
* 5 7687
= 19140 1
+ 4339 64
+ 4453 3003
= 19143 1
+ 70 64
+ 163 3003
= 19146 5461
spec 66 1 1813
spec 65 5 19148
refl 19145
law 19150
subst 19147 64 59 19149 19151
= 19143 17905
spec 65 17 19148
refl 19142
law 19155
subst 19153 4339 70 19154 19156
subst 19144 19145 77 19152 19157
* 5 128
+ 4453 59
= 19159 19160
spec 73 17 12798
spec 19161 5 19162
subst 19141 19142 77 19158 19163
* 7687 1
* 1 7687
= 19165 19166
spec 66 18 1813
spec 19167 1 19168
subst 19138 19139 77 19164 19169
gen 19170
gen 19171
gen 19172
mp 81 19136 19173
intro 19174
* 17 18030
+ 69 235
= 19176 19177
imp 72 19178
all 19179
* 5 15259
+ 59 6298
= 19181 19182
ind 72
* 17 6744
= 19185 1
= 69 1
+ 59 0
+ 69 0
= 19189 1065
refl 19188
law 19191
subst 19190 0 6298 19085 19192
= 1 19189
add0 59
law 19195
subst 19194 19188 59 19196 19192
subst 19187 19188 19182 19193 19197
= 19185 70
refl 19181
law 19200
subst 19199 15259 1 15263 19201
subst 19186 59 19182 19198 19202
mp 19183 19184 19203
* 127 18045
= 19205 1
* 17 9
* 127 18043
= 19208 1
+ 68 17
* 127 18
+ 19211 127
= 19212 1
+ 71 17
+ 448 163
+ 19215 127
= 19216 1
+ 70 17
+ 69 19218
+ 163 127
+ 448 19220
= 19221 1269
mulS 17 1
law 19223
subst 17747 235 19218 19224 17749
refl 19219
law 19226
subst 19222 19218 235 19225 19227
+ 19215 1
+ 448 5461
= 19229 19230
+ 5770 1
+ 1300 8
= 19232 19233
all 19234
spec 23 69 1813
spec 19235 70 19236
spec 19231 17 19237
subst 19217 19219 19177 19228 19238
= 19212 7233
refl 19210
law 19241
subst 19240 68 71 1813 19242
subst 19213 19214 19177 19239 19243
mulS 17 8
law 19245
subst 19209 19210 19177 19244 19246
= 19205 353
refl 19176
law 19249
subst 19248 18030 9 18048 19250
subst 19206 19207 19177 19247 19251
intro 19252
gen 19253
mp 19180 19204 19254
gen 19255
gen 19256
mp 75 19175 19257
intro 19258
= 236 16780
imp 65 19260
all 19261
= 19041 48
ind 65
= 6298 1
subst 8987 48 0 8986 8989
subst 19265 0 48 19266 19045
mp 19263 19264 19267
= 17826 1
= 19102 1
+ 64 5
= 1 9698
spec 62 1 1813
spec 61 5 19273
refl 16780
law 19275
subst 19272 16780 19271 19274 19276
= 19102 42
refl 19100
law 19279
subst 19278 59 64 1813 19280
subst 19270 19271 16780 19277 19281
subst 19269 19100 16780 19282 19107
intro 19283
gen 19284
mp 19262 19268 19285
gen 19286
mp 67 19259 19287
intro 19288
* 6 208
+ 236 208
= 19290 19291
imp 61 19292
all 19293
+ 19041 0
= 16898 19295
ind 61
= 16902 1
+ 6298 0
= 1 19299
add0 19041
law 19301
refl 19295
law 19303
subst 19300 19295 19041 19302 19304
subst 5124 19041 19295 19305 19078
subst 19298 0 19295 19306 16906
mp 19296 19297 19307
* 183 6
= 19309 1
+ 296 183
= 19311 1
+ 60 6
+ 69 5
+ 19314 183
= 19315 1
+ 60 5
s 19317
+ 19314 17
s 19319
= 19320 1
+ 19100 1
s 19322
+ 19102 5
s 19324
= 19325 1
+ 19100 208
+ 19102 6
= 19328 18274
refl 19327
law 19330
subst 19329 19100 236 19110 19331
= 1 19328
addS 19100 1
law 19334
subst 19333 19327 19323 19335 19331
subst 19326 19327 19291 19332 19336
= 19320 208
+ 19314 1
+ 1065 5
= 19339 19340
+ 541 1
+ 1269 5
= 19342 19343
all 19344
spec 29 59 1813
spec 19345 1 19346
spec 19341 5 19347
refl 19318
law 19349
subst 19338 19317 19322 19348 19350
subst 19321 19323 19291 19337 19351
addS 60 5
law 19353
subst 19316 19318 19291 19352 19354
= 19311 18278
subst 19356 58 60 1813 17026
subst 19312 19313 19291 19355 19357
mulS 6 1
law 19359
subst 19310 17024 19291 19358 19360
intro 19361
gen 19362
mp 19294 19308 19363
gen 19364
mp 63 19289 19365
intro 19366
* 51 208
= 19368 208
imp 56 19369
all 19370
* 51 0
= 19372 0
ind 56
mul0 51
law 19375
mp 19373 19374 19376
* 51 6
= 19378 1
+ 55 51
+ 262 51
= 19381 1
+ 55 0
s 19383
+ 262 0
s 19385
= 19386 1
s 55
= 263 208
refl 19388
law 19390
subst 19389 55 1 1813 19391
= 19386 208
add0 55
law 19394
refl 19384
law 19396
subst 19393 19383 55 19395 19397
subst 19387 19388 208 19392 19398
addS 55 0
law 19400
subst 19382 19384 208 19399 19401
mulS 51 1
law 19403
subst 19379 19380 208 19402 19404
intro 19405
gen 19406
mp 19371 19377 19407
mp 57 19367 19408
intro 19409
= 12745 1
+ 19041 1
+ 6298 5
= 19413 1
= 19413 13
refl 19412
law 19416
subst 19415 19041 0 19045 19417
subst 19414 2 1 5716 19418
mulS 1 0
law 19420
subst 19411 19412 1 19419 19421
gen 19422
mp 54 19410 19423
intro 19424
* 0 208
= 19426 0
imp 49 19427
all 19428
* 0 0
= 19430 0
ind 49
mul0 0
law 19433
mp 19431 19432 19434
* 0 6
= 19436 1
+ 48 0
+ 5719 0
= 19439 1
add0 48
law 19441
subst 19440 48 0 1813 19442
mulS 0 1
law 19444
subst 19437 19438 0 19443 19445
intro 19446
gen 19447
mp 19429 19435 19448
mp 50 19425 19449
intro 19450
= 128 25
imp 19452 3819
= 143 8
imp 19454 5789
all 19455
spec 40 17 1813
spec 19456 5 19457
spec 19453 1 19458
= 150 1
= 7198 1
spec 14 5 15255
subst 19461 13 8 19462 1813
subst 19460 42 8 19463 7236
mp 36 19459 19464
intro 19465
gen 19466
gen 19467
gen 19468
mp 47 19451 19469
intro 19470
+ 17 208
= 19472 18030
imp 19473 37
imp 38 19474
all 19475
= 6744 15259
imp 19477 119
ind 38
subst 19009 15259 1 15263 1813
subst 1316 6744 1 19480 18290
intro 19481
mp 19478 19479 19482
= 18326 9
inj 25 8
law 19485
+ 127 6
= 19487 1
subst 19488 18030 9 18048 1813
= 1 19487
addS 17 1
law 19491
refl 19472
law 19493
subst 19490 19472 18326 19492 19494
subst 18329 19472 9 19489 19495
mp 19484 19486 19496
mp 36 1813 19497
intro 19498
intro 19499
gen 19500
mp 19476 19483 19501
gen 19502
gen 19503
mp 41 19471 19504
intro 19505
+ 127 18
= 19507 1
+ 7687 5
= 19509 1
+ 7655 1
+ 7777 1
= 19512 13415
spec 12653 17 12654
spec 19513 1 19514
= 19509 13
spec 7234 5 7235
refl 19
law 19518
subst 19516 18 7655 19517 19519
subst 19510 19511 31 19515 19520
= 1 19509
+ 7687 1
= 19523 13414
spec 13438 5 13439
spec 19524 1 19525
subst 19522 19 20 19526 19519
subst 19508 19 31 19521 19527
gen 19528
gen 19529
gen 19530
mp 35 19506 19531
intro 19532
+ 17 13
+ 150 17
= 1 19535
spec 13438 1 13439
spec 12652 5 19537
refl 26
law 19539
subst 19536 26 19534 19538 19540
= 19507 128
refl 20
law 19543
subst 19542 8 13 7677 19544
subst 19508 19534 26 19541 19545
subst 19510 20 26 19546 19526
gen 19547
gen 19548
gen 19549
mp 30 19533 19550
intro 19551
+ 18 208
+ 17 18030
= 19553 19554
imp 21 19555
all 19556
+ 8 0
+ 5 15259
= 19558 19559
ind 21
+ 18 0
= 19562 1
= 18 25
= 1 6744
refl 15259
law 19566
subst 19565 15259 1 15263 19567
refl 8
law 19569
subst 19564 1 15259 19568 19570
add0 8
law 19572
subst 19563 8 19559 19571 19573
mp 19560 19561 19574
+ 7687 6
= 19576 1
s 19
s 19509
= 19579 1
s 20
s 19507
= 19582 1
+ 17 9
+ 127 18043
= 19585 128
refl 19584
law 19587
subst 19586 9 18030 18051 19588
= 1 19585
addS 17 8
law 19591
subst 19590 19584 19581 19592 19588
subst 19583 19584 19554 19589 19593
= 19579 208
refl 19578
law 19596
subst 19595 19 20 1813 19597
subst 19580 19581 19554 19594 19598
addS 18 1
law 19600
subst 19577 19578 19554 19599 19601
intro 19602
gen 19603
mp 19557 19575 19604
gen 19605
gen 19606
mp 24 19552 19607
intro 19608
= 18030 15200
imp 14 19610
all 19611
= 15259 2
ind 14
= 1 7713
refl 2
law 19616
subst 19615 2 1 5716 19617
subst 17709 1 2 19618 15263
mp 19613 19614 19619
s 13
= 1 15203
spec 11 1 1813
spec 10 5 19623
subst 19622 15200 19621 19624 15275
= 18043 208
refl 9
law 19627
subst 19626 8 13 1813 19628
subst 18044 19621 15200 19625 19629
subst 18286 9 15200 19630 18048
intro 19631
gen 19632
mp 19612 19620 19633
gen 19634
mp 16 19609 19635
intro 19636
+ 6 208
s 18030
= 19638 19639
imp 10 19640
all 19641
+ 208 0
= 19643 15260
ind 10
+ 6 0
= 19646 1
subst 18227 1 15259 19568 18249
add0 208
law 19649
subst 19647 208 15260 19648 19650
mp 19644 19645 19651
+ 183 6
= 19653 1
s 7
s 15206
= 19656 1
s 9
s 18043
= 19659 208
refl 19658
law 19661
subst 19660 9 18030 18051 19662
= 19656 208
refl 19655
law 19665
subst 19664 7 9 1813 19666
subst 19657 19658 19639 19663 19667
addS 6 1
law 19669
subst 19654 19655 19639 19668 19670
intro 19671
gen 19672
mp 19642 19652 19673
gen 19674
mp 12 19637 19675
intro 19676
+ 0 208
= 19678 208
imp 3 19679
all 19680
+ 0 0
= 19682 0
ind 3
add0 0
law 19685
mp 19683 19684 19686
+ 0 6
= 19688 1
s 2
s 7713
= 19691 208
refl 19690
law 19693
subst 19692 2 1 1813 19694
addS 0 1
law 19696
subst 19689 19690 208 19695 19697
intro 19698
gen 19699
mp 19681 19687 19700
mp 4 19677 19701"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 12
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 11
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 6
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 12 result9
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 6 result11
    (link Peanis.Theory.pa target part11.rest 11 result12
    (link Peanis.Theory.pa target part12.rest 6 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n2) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (n4 = (Nat.succ 0))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n1 + n3) = n2)) → (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n2) + n4) = n1)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n2)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n2) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n3)) → (n4 = (Nat.succ 0))))))))))))) :=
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
