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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n3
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
= 12 5
imp 27 7
all 28
imp 29 7
imp 30 18
imp 17 31
all 32
* 5 3
= 34 11
imp 35 7
all 36
imp 37 7
imp 38 7
imp 33 39
imp 39 33
imp 41 7
imp 40 42
imp 43 7
imp 26 44
all 45
all 46"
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
= 5 1
= 25 5
imp 95 89
all 96
imp 97 89
imp 94 98
all 99
all 100
v n3
+ 102 1
= 103 17
imp 104 89
all 105
imp 106 89
= 103 5
imp 108 89
all 109
imp 110 89
imp 98 111
imp 107 112
all 113
all 114
all 115
= 7 5
imp 117 89
all 118
imp 119 89
imp 120 89
all 121
s 17
+ 123 1
= 124 5
imp 125 89
all 126
imp 127 89
imp 94 89
imp 128 129
all 130
all 131
= 70 5
imp 133 89
all 134
imp 135 89
imp 136 89
= 59 102
imp 138 89
all 139
imp 140 89
= 59 17
imp 142 89
all 143
imp 144 89
= 1 51
imp 145 146
imp 141 147
all 148
imp 137 149
imp 149 137
hyp
= 5 51
= 51 5
s 51
+ 155 1
= 156 17
imp 157 89
all 158
imp 159 89
= 156 5
imp 161 89
all 162
imp 163 89
= 51 1
imp 165 89
imp 164 166
spec 131 51 152
spec 167 5 168
imp 146 89
= 1 17
imp 170 171
imp 141 172
all 173
imp 174 89
imp 160 175
mp 160 152 152
intro 177
intro 178
mp 176 152 179
intro 180
dne 181
mp 160 169 182
refl 5
law 184
subst 171 5 51 152 185
mp 154 183 186
intro 187
= 70 17
imp 189 89
all 190
imp 191 89
spec 148 5 152
spec 92 5 152
mp 192 193 194
mp 136 195 152
mp 153 188 196
intro 197
intro 198
mp 151 152 199
* 102 1
= 201 17
imp 202 89
all 203
imp 204 89
v n4
= 59 206
imp 207 89
all 208
imp 209 89
= 1 102
imp 170 211
imp 210 212
= 156 102
imp 214 89
all 215
imp 216 89
all 213
imp 218 89
imp 217 219
mp 218 152 152
intro 221
intro 222
mp 220 152 223
intro 224
dne 225
spec 213 1 226
mp 141 227 152
mp 170 228 152
subst 141 1 17 229 152
mp 205 152 230
intro 231
dne 232
intro 233
intro 234
gen 235
intro 236
mp 150 200 237
intro 238
intro 239
gen 240
gen 241
intro 242
= 124 17
imp 244 89
all 245
imp 246 89
spec 121 5 152
= 8 17
imp 249 89
all 250
imp 251 89
s 102
+ 253 1
= 254 17
imp 255 89
all 256
imp 257 89
= 254 5
imp 259 89
all 260
imp 261 89
imp 98 262
imp 258 263
s 206
+ 265 1
= 266 17
imp 267 89
all 268
imp 269 89
= 266 5
imp 271 89
all 272
imp 273 89
imp 98 274
imp 270 275
all 276
spec 115 6 152
spec 277 1 278
spec 264 5 279
mp 128 280 152
= 1 5
spec 100 1 152
spec 99 5 283
subst 171 5 1 152 185
mp 282 284 285
mp 252 281 286
mp 247 248 287
intro 288
intro 289
gen 290
gen 291
mp 132 243 292
intro 293
s 1
= 295 0
nz 1
law 297
+ 5 295
+ 5 0
= 299 300
+ 1 6
+ 1 0
= 302 303
= 6 0
imp 304 305
+ 1 123
= 307 13
= 123 5
imp 308 309
all 310
spec 46 295 152
spec 311 0 312
spec 306 5 313
+ 17 6
= 315 1
+ 123 5
= 317 1
+ 17 0
= 1 319
add0 5
law 321
refl 300
law 323
subst 320 300 5 322 324
subst 318 5 300 325 152
+ 51 13
= 1 317
+ 51 5
+ 329 1
+ 51 17
+ 331 5
= 332 1
+ 51 8
+ 51 18
+ 51 1
= 335 336
= 25 42
spec 15 5 152
spec 338 1 339
refl 334
law 341
subst 337 8 13 340 342
+ 331 1
+ 51 25
= 344 345
= 330 334
all 347
spec 23 51 152
spec 348 5 349
spec 346 1 350
subst 333 334 327 343 351
= 317 13
= 123 1
+ 5 51
spec 338 51 339
+ 17 51
= 1 357
= 357 1
s 300
s 319
= 361 295
refl 360
law 363
subst 362 300 5 322 364
addS 5 0
law 366
subst 359 360 6 365 367
refl 355
law 369
subst 358 355 6 368 370
subst 354 355 329 356 371
refl 7
law 373
subst 353 6 329 372 374
subst 318 330 327 352 375
subst 328 7 327 376 374
+ 5 336
+ 17 329
= 379 1
+ 17 336
= 381 345
+ 102 8
+ 5 103
= 383 384
all 385
spec 34 5 152
spec 386 51 387
spec 382 1 388
subst 380 334 327 343 389
= 315 25
= 6 1
+ 1 51
spec 15 1 152
spec 14 51 394
= 1 355
= 355 1
s 303
= 360 295
add0 1
law 400
refl 398
law 402
subst 399 303 1 401 403
addS 1 0
law 405
subst 397 398 295 404 406
refl 393
law 408
subst 396 393 295 407 409
subst 392 393 336 395 410
refl 299
law 412
subst 391 295 336 411 413
subst 316 378 327 390 414
subst 316 327 7 377 415
subst 316 7 300 326 416
mp 301 314 417
mp 296 298 418
mp 89 152 419
intro 420
gen 421
mp 119 152 422
intro 423
dne 424
intro 425
gen 426
mp 122 294 427
intro 428
+ 206 1
= 430 17
imp 431 89
all 432
imp 433 89
v n5
+ 435 1
= 436 102
imp 437 89
all 438
imp 439 89
+ 206 8
= 441 17
spec 438 8 152
+ 435 18
= 444 1
+ 206 5
= 1 446
refl 103
law 448
subst 447 103 17 152 449
refl 17
law 451
subst 211 17 103 450 452
= 444 13
= 1 206
+ 435 17
= 1 456
refl 446
law 458
subst 457 446 102 152 459
refl 102
law 461
subst 455 102 446 460 462
+ 5 206
+ 1 464
+ 446 1
+ 456 5
= 1 467
= 467 1
+ 464 1
+ 17 435
+ 471 5
= 472 1
+ 1 206
+ 5 474
spec 386 1 387
spec 32 206 476
+ 5 430
+ 435 5
+ 17 479
= 480 25
+ 1 435
= 436 482
spec 15 206 152
spec 483 1 484
refl 478
law 486
subst 481 430 474 485 487
+ 471 1
+ 17 436
= 489 490
+ 102 5
+ 492 1
= 493 383
all 494
spec 23 5 152
spec 495 206 496
spec 491 1 497
subst 473 478 475 488 498
subst 473 475 465 477 499
= 467 13
spec 483 5 484
refl 466
law 503
subst 501 446 464 502 504
subst 469 470 465 500 505
subst 468 466 465 506 504
+ 206 13
+ 5 17
+ 435 509
= 510 1
+ 1 446
+ 5 456
= 513 8
refl 512
law 515
subst 514 446 464 502 516
+ 435 8
+ 5 436
= 518 519
v n6
+ 521 8
+ 521 1
+ 5 523
= 522 524
all 525
spec 34 206 152
spec 526 1 527
spec 520 5 528
subst 511 512 465 517 529
= 444 436
refl 441
law 532
subst 531 8 13 340 533
subst 445 508 465 530 534
subst 445 465 466 507 535
subst 454 446 102 463 536
subst 445 103 17 453 537
mp 442 443 538
intro 539
mp 440 152 540
intro 541
gen 542
mp 106 152 543
intro 544
dne 545
mp 434 152 546
intro 547
gen 548
mp 106 152 549
intro 550
dne 551
intro 552
intro 553
gen 554
gen 555
gen 556
mp 116 429 557
intro 558
= 300 1
spec 96 0 152
= 319 1
subst 562 5 1 152 322
mp 560 561 563
intro 564
intro 565
gen 566
gen 567
mp 101 559 568
intro 569
spec 90 51 152
spec 53 1 152
mp 53 571 572
intro 573
gen 574
mp 93 570 575
intro 576
* 69 295
* 5 295
* 17 579
= 578 580
imp 84 581
all 582
* 59 0
* 1 0
* 5 585
= 584 586
ind 84
* 69 0
= 589 1
= 0 1
* 5 0
* 17 0
= 593 70
= 1 592
mul0 1
law 596
refl 585
law 598
subst 595 585 0 597 599
refl 592
law 601
subst 594 0 585 600 602
= 1 593
mul0 5
law 605
subst 604 592 0 606 602
subst 591 592 586 603 607
mul0 59
law 609
subst 590 0 586 608 610
mp 587 588 611
* 102 17
* 613 6
= 614 1
+ 82 69
* 613 5
+ 617 613
= 618 1
+ 83 69
* 102 69
+ 621 613
= 622 1
+ 59 5
* 17 624
+ 69 17
* 102 626
= 627 201
* 17 6
= 1 629
mulS 5 1
law 631
refl 579
law 633
subst 630 579 624 632 634
refl 625
law 636
subst 628 624 579 635 637
= 1 627
+ 69 1
* 102 640
+ 621 201
= 641 642
* 206 8
* 206 5
* 206 1
+ 645 646
= 644 647
all 648
spec 74 17 152
spec 649 59 650
spec 643 5 651
subst 639 625 620 652 637
subst 623 625 580 638 653
+ 1 613
= 618 655
refl 616
law 657
subst 656 82 83 152 658
subst 619 620 580 654 659
mulS 69 1
law 661
subst 615 616 580 660 662
intro 663
gen 664
mp 583 612 665
gen 666
gen 667
mp 87 577 668
intro 669
+ 102 17
* 671 5
= 672 1
* 1 18
* 5 671
= 675 1
* 1 17
+ 677 64
* 5 102
* 5 17
+ 679 680
= 681 1
+ 70 64
* 102 5
+ 684 680
+ 684 1
= 685 686
spec 66 1 152
spec 65 5 688
refl 683
law 690
subst 687 64 59 689 691
+ 1 680
= 681 693
spec 65 17 688
refl 678
law 696
subst 694 677 70 695 697
subst 682 683 77 692 698
* 5 103
+ 679 59
= 700 701
spec 74 1 152
spec 73 17 703
spec 702 5 704
subst 676 678 77 699 705
* 671 1
* 1 671
= 707 708
spec 66 18 152
spec 709 1 710
subst 673 674 77 706 711
gen 712
gen 713
gen 714
mp 81 670 715
intro 716
* 17 299
* 17 295
+ 69 719
= 718 720
imp 72 721
all 722
* 5 303
+ 59 592
= 724 725
ind 72
* 17 300
= 728 1
= 69 1
+ 59 0
+ 69 0
= 732 640
refl 731
law 734
subst 733 0 592 607 735
= 1 732
add0 59
law 738
subst 737 731 59 739 735
subst 730 731 725 736 740
= 728 70
refl 724
law 743
subst 742 303 1 401 744
subst 729 59 725 741 745
mp 726 727 746
* 102 315
= 748 1
* 17 9
s 18
* 102 751
= 752 1
+ 68 17
* 102 18
+ 755 102
= 756 1
+ 71 17
+ 613 684
+ 759 102
= 760 1
+ 70 17
+ 69 762
+ 684 102
+ 613 764
+ 613 1
= 765 766
* 102 6
= 1 768
mulS 17 1
law 770
refl 719
law 772
subst 769 719 762 771 773
refl 763
law 775
subst 767 762 719 774 776
+ 759 1
+ 613 686
= 778 779
* 206 102
+ 781 5
+ 782 1
+ 781 8
= 783 784
all 785
spec 23 69 152
spec 786 70 787
spec 780 17 788
subst 761 763 720 777 789
+ 1 102
= 756 791
refl 754
law 793
subst 792 68 71 152 794
subst 757 758 720 790 795
mulS 17 8
law 797
subst 753 754 720 796 798
= 748 201
addS 5 1
law 801
refl 718
law 803
subst 800 299 9 802 804
subst 749 750 720 799 805
intro 806
gen 807
mp 723 747 808
gen 809
gen 810
mp 75 717 811
intro 812
* 295 5
= 579 814
imp 65 815
all 816
= 585 48
ind 65
= 592 1
* 0 5
= 1 821
spec 49 1 152
refl 48
law 824
subst 822 48 0 823 825
subst 820 0 48 826 597
mp 818 819 827
= 629 1
= 626 1
+ 64 5
* 6 17
= 1 832
spec 62 1 152
spec 61 5 834
refl 814
law 836
subst 833 814 831 835 837
= 626 42
refl 624
law 840
subst 839 59 64 152 841
subst 830 831 814 838 842
subst 829 624 814 843 632
intro 844
gen 845
mp 817 828 846
gen 847
mp 67 813 848
intro 849
* 6 295
+ 579 295
= 851 852
imp 61 853
all 854
* 295 0
+ 585 0
= 856 857
ind 61
* 6 0
= 860 1
+ 592 0
= 1 862
add0 585
law 864
refl 857
law 866
subst 863 857 585 865 867
subst 591 585 857 868 600
mul0 295
law 870
subst 861 0 857 869 871
mp 858 859 872
* 123 6
= 874 1
+ 58 6
* 123 5
+ 877 123
= 878 1
+ 60 6
+ 69 5
+ 881 123
= 882 1
+ 60 5
s 884
+ 881 17
s 886
= 887 1
+ 624 1
s 889
+ 626 5
s 891
= 892 1
+ 624 295
+ 626 6
= 895 302
refl 894
law 897
subst 896 624 579 635 898
= 1 895
addS 624 1
law 901
subst 900 894 890 902 898
subst 893 894 852 899 903
= 887 295
+ 881 1
+ 640 5
= 906 907
+ 613 5
+ 909 1
+ 766 5
= 910 911
all 912
spec 29 59 152
spec 913 1 914
spec 908 5 915
refl 885
law 917
subst 905 884 889 916 918
subst 888 890 852 904 919
addS 60 5
law 921
subst 883 885 852 920 922
= 878 307
refl 876
law 925
subst 924 58 60 152 926
subst 879 880 852 923 927
mulS 6 1
law 929
subst 875 876 852 928 930
intro 931
gen 932
mp 855 873 933
gen 934
mp 63 850 935
intro 936
* 51 295
= 938 295
imp 56 939
all 940
* 51 0
= 942 0
ind 56
mul0 51
law 945
mp 943 944 946
* 51 6
= 948 1
+ 55 51
* 51 5
+ 951 51
= 952 1
+ 55 0
s 954
+ 951 0
s 956
= 957 1
s 55
s 951
= 960 295
refl 959
law 962
subst 961 55 1 152 963
= 957 295
add0 55
law 966
refl 955
law 968
subst 965 954 55 967 969
subst 958 959 295 964 970
addS 55 0
law 972
subst 953 955 295 971 973
mulS 51 1
law 975
subst 949 950 295 974 976
intro 977
gen 978
mp 941 947 979
mp 57 937 980
intro 981
* 5 51
= 983 1
+ 585 1
+ 592 5
= 986 1
spec 3 1 152
= 986 13
refl 985
law 990
subst 989 585 0 597 991
subst 987 2 1 988 992
mulS 1 0
law 994
subst 984 985 1 993 995
gen 996
mp 54 982 997
intro 998
* 0 295
= 1000 0
imp 49 1001
all 1002
* 0 0
= 1004 0
ind 49
mul0 0
law 1007
mp 1005 1006 1008
* 0 6
= 1010 1
+ 48 0
+ 821 0
= 1013 1
add0 48
law 1015
subst 1014 48 0 152 1016
mulS 0 1
law 1018
subst 1011 1012 0 1017 1019
intro 1020
gen 1021
mp 1003 1009 1022
mp 50 999 1023
intro 1024
= 103 25
= 102 17
imp 1026 1027
= 430 8
= 206 5
imp 1029 1030
all 1031
spec 40 17 152
spec 1032 5 1033
spec 1028 1 1034
= 492 1
+ 5 102
= 1037 1
spec 14 5 394
subst 1038 13 8 1039 152
= 103 791
spec 15 17 152
spec 1041 1 1042
subst 1036 42 8 1040 1043
mp 36 1035 1044
intro 1045
gen 1046
gen 1047
gen 1048
mp 47 1025 1049
intro 1050
+ 17 295
= 1052 299
imp 1053 37
imp 38 1054
all 1055
= 300 303
imp 1057 94
ind 38
= 17 1
subst 562 303 1 401 152
subst 1060 300 1 1061 325
intro 1062
mp 1058 1059 1063
s 25
= 1065 9
inj 25 8
law 1067
s 492
= 1069 1
+ 102 6
= 1071 1
subst 1072 299 9 802 152
= 1 1071
addS 17 1
law 1075
refl 1052
law 1077
subst 1074 1052 1065 1076 1078
subst 1070 1052 9 1073 1079
mp 1066 1068 1080
mp 36 152 1081
intro 1082
intro 1083
gen 1084
mp 1056 1064 1085
gen 1086
gen 1087
mp 41 1051 1088
intro 1089
+ 102 18
= 1091 1
+ 671 5
= 1093 1
+ 509 1
+ 17 102
+ 1096 1
+ 17 103
= 1097 1098
spec 495 17 496
spec 1099 1 1100
= 1093 13
spec 1041 5 1042
refl 19
law 1104
subst 1102 18 509 1103 1105
subst 1094 1095 31 1101 1106
= 1 1093
+ 671 1
+ 102 25
= 1109 1110
= 466 441
all 1112
spec 23 17 152
spec 1113 5 1114
spec 1111 1 1115
subst 1108 19 20 1116 1105
subst 1092 19 31 1107 1117
gen 1118
gen 1119
gen 1120
mp 35 1090 1121
intro 1122
+ 17 13
+ 492 17
= 1 1125
spec 1113 1 1114
spec 494 5 1127
refl 26
law 1129
subst 1126 26 1124 1128 1130
= 1091 103
refl 20
law 1133
subst 1132 8 13 340 1134
subst 1092 1124 26 1131 1135
subst 1094 20 26 1136 1116
gen 1137
gen 1138
gen 1139
mp 30 1123 1140
intro 1141
+ 18 295
+ 17 299
= 1143 1144
imp 21 1145
all 1146
+ 8 0
+ 5 303
= 1148 1149
ind 21
+ 18 0
= 1152 1
= 18 25
= 1 300
refl 303
law 1156
subst 1155 303 1 401 1157
refl 8
law 1159
subst 1154 1 303 1158 1160
add0 8
law 1162
subst 1153 8 1149 1161 1163
mp 1150 1151 1164
+ 671 6
= 1166 1
s 19
s 1093
= 1169 1
s 20
s 1091
= 1172 1
+ 17 9
+ 102 751
= 1175 103
= 1 315
subst 1177 299 9 802 413
refl 1174
law 1179
subst 1176 9 299 1178 1180
= 1 1175
addS 17 8
law 1183
subst 1182 1174 1171 1184 1180
subst 1173 1174 1144 1181 1185
= 1169 295
refl 1168
law 1188
subst 1187 19 20 152 1189
subst 1170 1171 1144 1186 1190
addS 18 1
law 1192
subst 1167 1168 1144 1191 1193
intro 1194
gen 1195
mp 1147 1165 1196
gen 1197
gen 1198
mp 24 1142 1199
intro 1200
+ 295 5
= 299 1202
imp 14 1203
all 1204
= 303 2
ind 14
+ 0 5
= 1 1208
refl 2
law 1210
subst 1209 2 1 988 1211
subst 560 1 2 1212 401
mp 1206 1207 1213
= 751 1
s 13
+ 6 17
= 1 1217
spec 11 1 152
spec 10 5 1219
refl 1202
law 1221
subst 1218 1202 1216 1220 1222
= 751 295
refl 9
law 1225
subst 1224 8 13 152 1226
subst 1215 1216 1202 1223 1227
subst 316 9 1202 1228 802
intro 1229
gen 1230
mp 1205 1214 1231
gen 1232
mp 16 1201 1233
intro 1234
+ 6 295
s 299
= 1236 1237
imp 10 1238
all 1239
+ 295 0
= 1241 398
ind 10
+ 6 0
= 1244 1
= 6 295
refl 295
law 1247
subst 1246 1 303 1158 1248
add0 295
law 1250
subst 1245 295 398 1249 1251
mp 1242 1243 1252
+ 123 6
= 1254 1
s 7
s 317
= 1257 1
s 9
s 751
= 1260 295
refl 1259
law 1262
subst 1261 9 299 1178 1263
= 1257 295
refl 1256
law 1266
subst 1265 7 9 152 1267
subst 1258 1259 1237 1264 1268
addS 6 1
law 1270
subst 1255 1256 1237 1269 1271
intro 1272
gen 1273
mp 1240 1253 1274
gen 1275
mp 12 1235 1276
intro 1277
+ 0 295
= 1279 295
imp 3 1280
all 1281
+ 0 0
= 1283 0
ind 3
add0 0
law 1286
mp 1284 1285 1287
+ 0 6
= 1289 1
s 2
s 1208
= 1292 295
refl 1291
law 1294
subst 1293 2 1 152 1295
addS 0 1
law 1297
subst 1290 1291 295 1296 1298
intro 1299
gen 1300
mp 1282 1288 1301
mp 4 1278 1302"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → ((((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → False)) → (((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0)))))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → ((∃ n2 : Nat, ((n0 * n2) = n1)) → False)) ∧ (((∃ n2 : Nat, ((n0 * n2) = n1)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0)))))))))) :=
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
