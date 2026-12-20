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
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
s 5
+ 26 3
= 27 12
imp 28 7
all 29
imp 30 7
imp 16 7
imp 31 32
imp 10 33
all 34
imp 35 7
imp 10 36
imp 37 7
imp 25 38
imp 38 25
imp 40 7
imp 39 41
imp 42 7
all 43"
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
* 127 17
+ 133 1
* 112 5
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
= 7 5
imp 146 89
all 147
imp 148 89
imp 149 89
all 150
s 17
+ 152 1
= 153 5
imp 154 89
all 155
imp 156 89
imp 104 89
imp 157 158
all 159
all 160
= 1 0
imp 162 89
s 1
= 5 164
imp 165 89
all 166
imp 167 89
imp 163 168
all 169
imp 158 157
imp 108 171
all 172
all 173
= 70 5
imp 175 89
all 176
imp 177 89
= 5 51
imp 179 89
s 51
+ 181 1
= 182 5
imp 183 89
all 184
imp 185 89
= 59 17
imp 187 89
all 188
imp 189 89
= 1 51
imp 191 89
= 1 5
imp 192 193
imp 190 194
all 195
imp 196 89
imp 186 197
imp 198 89
imp 199 89
imp 158 200
imp 180 201
imp 178 202
all 203
all 204
= 182 17
imp 206 89
all 207
imp 208 89
imp 157 200
imp 209 210
imp 178 211
all 212
all 213
imp 193 89
imp 215 89
imp 192 216
imp 217 89
imp 218 89
imp 190 219
imp 220 89
imp 221 89
all 222
imp 223 89
imp 200 224
imp 186 225
all 226
= 48 5
imp 228 89
all 229
imp 230 89
imp 231 162
all 232
= 5 0
imp 234 89
imp 163 235
imp 178 236
all 237
all 238
+ 51 1
= 240 5
imp 241 89
all 242
imp 243 89
= 25 69
imp 245 89
all 246
imp 247 89
imp 244 248
all 249
all 250
imp 163 108
imp 178 252
all 253
all 254
= 7 17
imp 256 89
all 257
imp 258 89
imp 259 89
imp 186 260
imp 261 89
imp 262 89
imp 190 263
imp 264 89
imp 265 89
all 266
imp 267 89
imp 200 268
imp 186 269
all 270
imp 190 89
imp 259 272
imp 186 273
all 274
imp 275 89
imp 186 276
imp 277 89
imp 278 199
imp 199 278
hyp
mp 186 281 281
intro 282
intro 283
mp 198 281 284
intro 285
dne 286
mp 186 281 287
= 59 112
imp 289 89
all 290
imp 291 89
= 1 17
imp 192 293
imp 292 294
all 295
imp 296 89
imp 209 297
imp 298 89
spec 213 1 281
spec 212 5 300
mp 190 301 281
mp 186 302 281
mp 259 303 281
mp 299 304 281
intro 305
intro 306
intro 307
gen 308
mp 275 288 309
intro 310
intro 311
mp 280 281 312
spec 270 1 281
mp 186 314 281
mp 200 315 281
= 7 112
imp 317 89
all 318
imp 319 89
imp 292 89
imp 320 321
imp 186 322
spec 323 1 281
mp 186 324 281
mp 259 325 281
mp 190 326 281
intro 327
mp 259 281 281
intro 329
intro 330
mp 261 281 331
intro 332
dne 333
mp 259 328 334
intro 335
mp 261 281 284
intro 337
dne 338
mp 186 336 339
intro 340
mp 262 281 281
intro 342
intro 343
mp 264 281 344
intro 345
dne 346
mp 262 341 347
intro 348
mp 190 281 281
intro 350
intro 351
mp 264 281 352
intro 353
dne 354
mp 190 349 355
intro 356
mp 265 357 281
mp 89 281 358
intro 359
gen 360
mp 267 316 361
intro 362
dne 363
intro 364
dne 365
intro 366
mp 275 281 281
intro 368
intro 369
mp 277 281 370
intro 371
dne 372
mp 275 367 373
intro 374
mp 277 281 284
intro 376
dne 377
mp 186 375 378
intro 379
mp 278 380 281
intro 381
mp 279 313 382
intro 383
gen 384
intro 385
spec 226 1 281
mp 186 387 281
mp 200 388 281
imp 320 89
imp 186 390
imp 391 89
imp 392 89
imp 292 393
imp 394 89
imp 395 89
all 396
imp 397 89
spec 396 1 281
= 51 1
imp 400 89
imp 401 186
imp 244 402
spec 173 51 281
spec 403 1 404
= 0 1
imp 406 89
imp 407 244
imp 97 408
spec 173 0 281
spec 409 1 410
spec 97 1 281
mp 97 411 412
spec 238 1 281
spec 237 5 414
mp 190 415 281
= 0 5
= 240 17
imp 418 89
all 419
imp 420 89
imp 244 407
spec 160 0 281
spec 422 5 423
= 240 181
imp 425 89
all 426
imp 427 89
imp 186 244
imp 428 429
imp 108 244
imp 421 431
all 432
spec 125 51 281
spec 433 181 434
spec 430 5 435
spec 102 51 281
mp 428 436 437
mp 209 438 281
mp 421 424 439
refl 5
law 441
subst 293 5 0 281 442
mp 417 440 443
intro 444
mp 235 416 445
refl 0
law 447
subst 162 0 1 281 448
mp 162 446 449
intro 450
mp 407 413 451
mp 244 405 452
refl 51
law 454
subst 191 51 1 281 455
mp 191 281 456
intro 457
mp 401 453 458
mp 186 281 459
= 8 17
imp 461 89
all 462
imp 463 89
spec 173 1 281
spec 172 5 465
spec 254 1 281
spec 253 5 467
mp 190 468 281
mp 235 469 445
mp 464 466 470
mp 215 471 281
mp 259 460 472
intro 473
mp 262 350 474
intro 475
mp 265 399 476
intro 477
intro 478
mp 215 281 281
intro 480
intro 481
mp 217 281 482
intro 483
dne 484
mp 215 479 485
intro 486
mp 192 281 281
intro 488
intro 489
mp 217 281 490
intro 491
dne 492
mp 192 487 493
intro 494
mp 218 281 281
intro 496
intro 497
mp 220 281 498
intro 499
dne 500
mp 218 495 501
intro 502
mp 220 281 352
intro 504
dne 505
mp 190 503 506
intro 507
mp 221 508 281
mp 398 281 509
intro 510
gen 511
mp 223 389 512
intro 513
dne 514
intro 515
intro 516
gen 517
mp 271 386 518
intro 519
+ 135 1
= 521 17
imp 522 89
all 523
imp 524 89
= 113 135
imp 526 89
all 527
imp 528 89
= 128 133
imp 530 89
all 531
imp 532 89
= 134 5
imp 534 89
all 535
imp 536 89
= 128 5
imp 538 89
all 539
imp 540 89
imp 537 541
imp 533 542
v n5
+ 544 1
= 545 17
imp 546 89
all 547
imp 548 89
= 545 5
imp 550 89
all 551
imp 552 89
imp 108 553
imp 549 554
all 555
spec 125 17 281
spec 556 70 557
spec 543 5 558
* 127 5
= 128 560
imp 561 89
all 562
imp 563 89
imp 244 564
spec 250 17 281
spec 565 1 566
mp 162 281 449
intro 568
mp 407 413 569
mp 244 567 570
mp 529 559 571
= 135 1
imp 573 537
spec 110 70 281
spec 574 5 575
mp 175 576 281
mp 525 572 577
intro 578
= 17 1
* 17 0
mul0 17
law 582
* 112 1
= 135 584
refl 70
law 586
subst 585 1 0 281 587
subst 573 581 0 583 588
= 1 135
subst 590 70 5 281 587
subst 580 70 0 589 591
mp 234 281 592
intro 593
mp 163 579 594
mp 117 281 595
intro 596
gen 597
mp 177 281 598
intro 599
dne 600
intro 601
intro 602
gen 603
gen 604
mp 255 520 605
intro 606
* 17 51
+ 608 1
= 609 69
imp 610 89
all 611
imp 612 89
= 25 608
imp 614 89
all 615
imp 616 89
* 112 51
= 113 618
imp 619 89
all 620
imp 621 89
+ 618 1
= 623 5
imp 624 89
all 625
imp 626 89
imp 627 121
imp 622 628
= 128 17
imp 630 89
all 631
imp 632 89
imp 108 541
imp 633 634
all 635
* 5 51
spec 125 5 281
spec 636 637 638
spec 629 59 639
= 5 637
imp 580 121
spec 110 5 281
spec 642 637 643
= 1 608
spec 53 5 281
refl 637
law 647
subst 645 637 5 646 648
mp 641 644 649
mp 617 640 650
= 25 17
imp 652 89
all 653
imp 654 89
= 113 112
imp 656 89
all 657
imp 658 89
= 623 135
imp 660 89
all 661
imp 662 89
imp 244 663
imp 659 664
= 128 127
imp 666 89
all 667
imp 668 89
= 134 560
imp 670 89
all 671
imp 672 89
imp 108 673
imp 669 674
all 675
= 545 112
imp 677 89
all 678
imp 679 89
* 544 17
+ 681 1
= 682 135
imp 683 89
all 684
imp 685 89
imp 108 686
imp 680 687
all 688
all 689
spec 144 5 281
spec 690 5 691
spec 676 51 692
spec 665 1 693
spec 92 5 281
mp 655 694 695
mp 244 696 281
mp 613 651 697
intro 698
gen 699
gen 700
mp 251 607 701
intro 702
spec 232 1 281
subst 190 5 0 281 281
mp 231 704 705
mp 162 281 706
intro 707
intro 708
intro 709
gen 710
gen 711
mp 239 703 712
intro 713
spec 49 1 281
* 0 5
= 1 716
refl 48
law 718
subst 717 48 5 281 719
subst 580 48 0 715 720
mp 234 281 721
intro 722
gen 723
mp 230 281 724
intro 725
dne 726
intro 727
gen 728
mp 233 714 729
intro 730
imp 293 89
imp 732 89
imp 192 733
imp 734 89
imp 735 89
imp 292 736
imp 737 89
imp 738 89
all 739
imp 740 89
spec 739 1 281
mp 215 488 281
intro 743
mp 218 350 744
intro 745
mp 221 742 746
intro 747
mp 741 281 748
intro 749
dne 750
intro 751
intro 752
gen 753
mp 196 282 754
intro 755
mp 199 281 756
intro 757
dne 758
intro 759
intro 760
gen 761
mp 227 731 762
intro 763
= 584 5
imp 765 89
all 766
imp 767 89
= 17 51
imp 769 89
imp 580 89
imp 771 200
imp 770 772
imp 768 773
spec 204 5 281
spec 774 1 775
mp 178 776 281
= 51 5
imp 186 401
spec 160 51 281
spec 779 5 780
mp 209 781 281
subst 293 5 51 281 442
mp 778 782 783
intro 784
mp 180 777 785
s 112
+ 787 1
= 788 5
imp 789 89
all 790
imp 791 89
imp 792 771
spec 160 5 281
spec 793 1 794
mp 157 795 281
mp 158 786 796
intro 797
intro 798
intro 799
gen 800
gen 801
mp 214 764 802
intro 803
mp 196 281 281
intro 805
intro 806
mp 198 281 807
intro 808
dne 809
spec 195 5 810
mp 178 811 281
mp 180 812 281
mp 104 281 813
intro 814
intro 815
intro 816
intro 817
gen 818
gen 819
mp 205 804 820
intro 821
= 788 17
imp 823 89
all 824
imp 825 89
spec 169 1 281
mp 163 827 281
s 127
+ 829 1
= 830 112
imp 831 89
all 832
imp 833 89
spec 832 1 281
+ 829 5
= 836 1
+ 112 5
= 1 112
+ 127 17
= 1 840
refl 838
law 842
subst 841 838 17 281 843
refl 17
law 845
subst 839 17 838 844 846
= 836 128
subst 293 5 164 281 442
+ 1 112
+ 51 850
+ 112 164
+ 127 6
= 1 853
= 853 1
+ 112 240
+ 51 5
+ 127 857
= 858 1
+ 51 113
+ 127 5
+ 51 861
= 862 240
+ 1 127
= 128 864
spec 15 112 281
spec 865 1 866
refl 860
law 868
subst 863 113 850 867 869
+ 127 240
+ 51 128
= 871 872
+ 544 8
+ 5 545
= 874 875
all 876
spec 34 112 281
spec 877 51 878
spec 873 1 879
subst 859 860 851 870 880
= 853 128
= 6 1
+ 1 51
spec 15 1 281
spec 14 51 885
+ 5 51
= 1 887
= 887 1
+ 1 0
s 890
+ 5 0
s 892
= 893 164
add0 1
law 895
refl 891
law 897
subst 894 890 1 896 898
addS 1 0
law 900
subst 889 891 164 899 901
refl 884
law 903
subst 888 884 164 902 904
subst 883 884 240 886 905
refl 852
law 907
subst 882 164 240 906 908
subst 855 856 851 881 909
subst 854 852 851 910 908
+ 51 112
+ 912 1
+ 51 127
+ 914 5
= 915 1
+ 914 1
= 917 872
+ 857 1
+ 51 8
= 919 920
all 921
spec 23 51 281
spec 922 112 923
spec 918 1 924
subst 916 860 851 870 925
= 836 13
= 829 1
+ 112 51
spec 865 51 866
+ 127 51
= 1 931
= 931 1
+ 112 0
s 934
+ 127 0
s 936
= 937 164
add0 112
law 939
refl 935
law 941
subst 938 934 112 940 942
addS 112 0
law 944
subst 933 935 787 943 945
refl 929
law 947
subst 932 929 787 946 948
subst 928 929 912 930 949
refl 788
law 951
subst 927 787 912 950 952
subst 837 913 851 926 953
subst 837 851 852 911 954
subst 848 164 5 849 955
subst 837 838 17 847 956
mp 823 835 957
intro 958
mp 834 281 959
intro 960
gen 961
mp 167 828 962
intro 963
dne 964
mp 826 281 965
intro 966
= 112 1
= 112 113
refl 1
law 970
subst 193 1 0 281 971
= 1 934
+ 17 0
add0 17
law 975
refl 974
law 977
subst 973 974 17 976 978
subst 969 0 1 972 979
subst 968 25 5 281 980
mp 37 281 981
intro 982
dne 983
mp 826 281 984
intro 985
mp 163 967 986
intro 987
dne 988
mp 826 281 989
intro 990
gen 991
mp 107 281 992
intro 993
dne 994
intro 995
intro 996
gen 997
gen 998
mp 174 822 999
intro 1000
= 164 0
imp 1002 89
= 6 164
imp 1004 89
all 1005
imp 1006 89
imp 1003 1007
imp 169 1008
all 1009
= 0 0
imp 1011 89
= 0 164
imp 1013 89
all 1014
imp 1015 89
imp 1012 1016
ind 169
mp 1011 281 448
intro 1019
dne 1020
intro 1021
mp 1017 1018 1022
= 164 164
spec 1005 1 281
refl 164
law 1026
mp 1024 1025 1027
intro 1028
intro 1029
intro 1030
gen 1031
mp 1010 1023 1032
mp 170 1001 1033
intro 1034
= 153 17
imp 1036 89
all 1037
imp 1038 89
spec 150 5 281
imp 108 792
imp 826 1041
= 830 17
imp 1043 89
all 1044
imp 1045 89
= 830 5
imp 1047 89
all 1048
imp 1049 89
imp 108 1050
imp 1046 1051
all 1052
spec 125 6 281
spec 1053 1 1054
spec 1042 5 1055
mp 157 1056 281
spec 110 1 281
spec 109 5 1058
subst 293 5 1 281 442
mp 193 1059 1060
mp 464 1057 1061
mp 1039 1040 1062
intro 1063
intro 1064
gen 1065
gen 1066
mp 161 1035 1067
intro 1068
nz 1
law 1070
+ 5 164
= 1072 892
+ 1 6
= 1074 890
= 6 0
imp 1075 1076
+ 1 152
= 1078 13
= 152 5
imp 1079 1080
all 1081
spec 46 164 281
spec 1082 0 1083
spec 1077 5 1084
+ 17 6
= 1086 1
+ 152 5
= 1088 1
= 1 974
add0 5
law 1091
refl 892
law 1093
subst 1090 892 5 1092 1094
subst 1089 5 892 1095 281
+ 51 13
= 1 1088
+ 51 17
+ 1099 5
= 1100 1
+ 51 18
= 1102 240
= 25 42
spec 15 5 281
spec 1104 1 1105
refl 920
law 1107
subst 1103 8 13 1106 1108
+ 1099 1
+ 51 25
= 1110 1111
spec 922 5 923
spec 1112 1 1113
subst 1101 920 1097 1109 1114
= 1088 13
= 152 1
spec 1104 51 1105
+ 17 51
= 1 1119
= 1119 1
s 974
= 1122 164
refl 893
law 1124
subst 1123 892 5 1092 1125
addS 5 0
law 1127
subst 1121 893 6 1126 1128
refl 887
law 1130
subst 1120 887 6 1129 1131
subst 1117 887 857 1118 1132
refl 7
law 1134
subst 1116 6 857 1133 1135
subst 1089 919 1097 1115 1136
subst 1098 7 1097 1137 1135
+ 5 240
+ 17 857
= 1140 1
+ 17 240
= 1142 1111
+ 112 8
+ 5 113
= 1144 1145
all 1146
spec 34 5 281
spec 1147 51 1148
spec 1143 1 1149
subst 1141 920 1097 1109 1150
= 1086 25
refl 1072
law 1153
subst 1152 164 240 906 1154
subst 1087 1139 1097 1151 1155
subst 1087 1097 7 1138 1156
subst 1087 7 892 1096 1157
mp 1073 1085 1158
mp 1002 1071 1159
mp 89 281 1160
intro 1161
gen 1162
mp 148 281 1163
intro 1164
dne 1165
intro 1166
gen 1167
mp 151 1069 1168
intro 1169
* 544 112
+ 1171 1
= 1172 133
imp 1173 89
all 1174
imp 1175 89
v n6
* 1177 127
+ 1178 1
= 1179 1171
imp 1180 89
all 1181
imp 1182 89
* 5 112
* 127 1
+ 1184 1185
+ 1171 1186
= 1187 133
spec 1181 1186 281
* 17 127
+ 1190 64
+ 1178 1191
* 1 112
= 1192 1193
+ 544 5
= 1 544
+ 1177 17
= 1 1197
refl 1195
law 1199
subst 1198 1195 127 281 1200
refl 127
law 1202
subst 1196 127 1195 1201 1203
* 1197 5
+ 1190 1205
+ 1178 1206
* 1197 1
= 1207 1208
= 1 861
refl 113
law 1211
subst 1210 113 17 281 1212
subst 839 17 113 1213 846
= 1207 1
* 1 544
* 112 544
+ 1184 1217
+ 1216 1218
+ 64 1219
* 1195 113
* 1197 861
= 1 1222
= 1222 1
+ 5 544
* 1225 850
+ 17 1177
+ 5 127
* 1227 1228
= 1229 1
+ 64 1184
+ 1216 1217
+ 1231 1232
* 5 17
+ 1234 1190
* 5 1177
* 127 1177
+ 1236 1237
+ 1235 1238
= 1239 1
+ 1184 1232
+ 64 1241
+ 1190 1238
+ 1234 1243
+ 1234 1
= 1244 1245
+ 1236 1
+ 1190 1247
+ 1190 1
+ 1236 1249
= 1248 1250
+ 1217 8
+ 1217 1
+ 5 1253
= 1252 1254
all 1255
spec 34 1184 281
spec 1256 1216 1257
spec 1251 1217 1258
refl 1242
law 1260
subst 1246 1241 1219 1259 1261
+ 1235 1
+ 1234 1249
= 1263 1264
* 17 112
+ 1266 5
+ 1267 1
+ 1266 8
= 1268 1269
all 1270
spec 23 64 281
spec 1271 1184 1272
spec 1265 1232 1273
subst 1240 1242 1220 1262 1274
* 5 850
* 544 850
+ 1276 1277
* 17 1228
* 1177 1228
+ 1279 1280
= 1281 1
+ 1231 1277
+ 1235 1280
= 1284 1263
= 1280 1
* 544 1
+ 1287 1171
* 1177 5
+ 1289 1178
= 1290 1
+ 1216 1171
+ 1236 1178
= 1293 1247
* 1177 1
* 1 1177
= 1295 1296
spec 66 544 281
spec 1297 112 1298
refl 1292
law 1300
subst 1294 1171 1217 1299 1301
+ 1 1178
= 1290 1303
spec 1297 1 1298
refl 1288
law 1306
subst 1304 1287 1216 1305 1307
subst 1291 1292 1232 1302 1308
* 1177 8
+ 1289 1295
= 1310 1311
v n7
* 1313 8
* 1313 5
* 1313 1
+ 1315 1316
= 1314 1317
all 1318
spec 74 544 281
spec 1319 1 1320
spec 1312 112 1321
subst 1286 1288 1232 1309 1322
refl 1283
law 1324
subst 1285 1277 1232 1323 1325
+ 1 1280
= 1281 1327
= 1279 1
+ 59 1184
+ 69 1190
+ 1 1190
= 1331 1332
* 1 17
= 70 1334
spec 66 5 281
spec 1335 1 1336
refl 1330
law 1338
subst 1333 59 64 1337 1339
* 112 8
+ 135 584
= 1341 1342
all 1343
spec 74 5 281
spec 1344 1 1345
spec 72 112 1346
subst 1329 1330 1231 1340 1347
refl 1278
law 1349
subst 1328 1276 1231 1348 1350
subst 1282 1283 1233 1326 1351
* 1227 1
+ 70 1295
= 1353 1354
* 838 1
+ 584 59
= 1356 1357
all 1358
spec 80 5 281
spec 1359 544 1360
spec 1355 850 1361
subst 1230 1278 1233 1352 1362
subst 1230 1233 1220 1275 1363
* 1225 113
* 1227 861
= 1366 1353
refl 1365
law 1368
subst 1367 113 850 867 1369
* 1 861
= 1222 1371
+ 1177 1
+ 1 1177
= 1373 1374
spec 15 544 281
spec 1375 5 1376
refl 1221
law 1378
subst 1372 1195 1225 1377 1379
subst 1224 1365 1226 1370 1380
subst 1224 1226 1220 1364 1381
subst 1223 1221 1220 1382 1379
+ 1216 1184
+ 64 1384
+ 1217 1385
+ 1236 1190
+ 1234 1387
+ 1237 1388
= 1389 1
+ 1217 1384
+ 64 1391
+ 1237 1387
+ 1234 1393
= 1394 1245
= 1393 1
+ 1217 1184
+ 1216 1397
+ 1237 1190
+ 1236 1399
= 1400 1247
+ 1237 1
+ 1 1237
= 1402 1403
spec 15 1217 281
spec 1404 1184 1405
refl 1398
law 1407
subst 1401 1397 1218 1406 1408
+ 1237 1247
+ 1236 1402
= 1410 1411
* 544 1313
+ 1413 8
+ 1413 1
+ 5 1415
= 1414 1416
all 1417
spec 34 1217 281
spec 1418 1216 1419
spec 1412 1184 1420
subst 1396 1398 1219 1409 1421
refl 1392
law 1423
subst 1395 1391 1219 1422 1424
+ 1237 1245
+ 1234 1402
= 1426 1427
spec 1418 64 1419
spec 1428 1384 1429
subst 1390 1392 1220 1425 1430
* 1195 1
+ 1184 1432
+ 1217 1433
+ 1237 1206
= 1435 1402
= 1206 1
+ 64 1216
+ 1184 1438
+ 1234 1236
+ 1190 1440
= 1441 1
+ 1184 1216
+ 64 1443
+ 1190 1236
+ 1234 1445
= 1446 1245
= 1249 1332
spec 15 1184 281
spec 1448 1216 1449
refl 1444
law 1451
subst 1447 1443 1384 1450 1452
+ 1190 1245
= 1454 1264
spec 1256 64 1257
spec 1455 1216 1456
subst 1442 1444 1385 1453 1457
= 1206 1249
= 1205 1
* 1225 1
* 1227 5
= 1462 1
+ 59 1287
+ 69 1289
= 1465 1
+ 64 1287
+ 1234 1289
= 1468 1245
refl 1467
law 1470
subst 1469 1287 1216 1305 1471
+ 1 1289
= 1465 1473
refl 1464
law 1475
subst 1474 59 64 1337 1476
subst 1466 1467 1438 1472 1477
spec 1355 1 1361
subst 1463 1464 1438 1478 1479
= 1205 64
refl 1432
law 1482
subst 1481 1195 1225 1377 1483
subst 1460 1461 1438 1480 1484
refl 1433
law 1486
subst 1459 1432 1438 1485 1487
subst 1437 1439 1385 1458 1488
refl 1434
law 1490
subst 1436 1433 1385 1489 1491
+ 1 1206
= 1207 1493
+ 1171 1433
refl 1495
law 1496
subst 1494 1171 1217 1299 1497
subst 1215 1434 1386 1492 1498
subst 1215 1386 1220 1431 1499
subst 1215 1220 1221 1383 1500
subst 1209 113 17 1214 1501
subst 1194 1195 127 1204 1502
mp 1188 1189 1503
intro 1504
mp 1183 281 1505
intro 1506
gen 1507
mp 116 281 1508
intro 1509
dne 1510
mp 1176 281 1511
intro 1512
gen 1513
mp 131 281 1514
intro 1515
dne 1516
intro 1517
intro 1518
gen 1519
gen 1520
gen 1521
gen 1522
mp 145 1170 1523
intro 1524
+ 127 8
= 1526 17
spec 678 8 281
+ 544 18
= 1529 1
= 1529 13
= 1 127
+ 544 17
= 1 1533
refl 861
law 1535
subst 1534 861 112 281 1536
refl 112
law 1538
subst 1532 112 861 1537 1539
+ 1 1228
+ 861 1
+ 1533 5
= 1 1543
= 1543 1
+ 1228 1
+ 17 544
+ 1547 5
= 1548 1
+ 5 864
spec 1147 1 1148
spec 32 127 1551
+ 5 128
+ 17 1195
= 1554 25
+ 1 544
= 545 1556
spec 15 127 281
spec 1557 1 1558
refl 1553
law 1560
subst 1555 128 864 1559 1561
+ 1547 1
+ 17 545
= 1563 1564
+ 838 1
= 1566 1144
all 1567
spec 23 5 281
spec 1568 127 1569
spec 1565 1 1570
subst 1549 1553 1550 1562 1571
subst 1549 1550 1541 1552 1572
= 1543 13
spec 1557 5 1558
refl 1542
law 1576
subst 1574 861 1228 1575 1577
subst 1545 1546 1541 1573 1578
subst 1544 1542 1541 1579 1577
+ 127 13
+ 5 17
+ 544 1582
= 1583 1
+ 1 861
+ 5 1533
= 1586 8
refl 1585
law 1588
subst 1587 861 1228 1575 1589
+ 1177 8
+ 5 1373
= 1591 1592
all 1593
spec 34 127 281
spec 1594 1 1595
spec 876 5 1596
subst 1584 1585 1541 1590 1597
= 1529 545
refl 1526
law 1600
subst 1599 8 13 1106 1601
subst 1530 1581 1541 1598 1602
subst 1530 1541 1542 1580 1603
subst 1531 861 112 1540 1604
subst 1530 113 17 1214 1605
mp 1527 1528 1606
intro 1607
mp 680 281 1608
intro 1609
gen 1610
mp 116 281 1611
intro 1612
dne 1613
mp 633 281 1614
intro 1615
gen 1616
mp 116 281 1617
intro 1618
dne 1619
intro 1620
intro 1621
gen 1622
gen 1623
gen 1624
mp 126 1525 1625
intro 1626
= 892 1
spec 106 0 281
= 974 1
subst 1630 5 1 281 1092
mp 1628 1629 1631
intro 1632
intro 1633
gen 1634
gen 1635
mp 111 1627 1636
intro 1637
= 884 164
spec 100 51 281
= 1 6
subst 1641 164 240 906 1027
subst 889 240 164 1642 886
mp 1639 1640 1643
intro 1644
gen 1645
mp 103 1638 1646
intro 1647
spec 95 1 281
spec 3 1 281
mp 3 1649 1650
intro 1651
gen 1652
mp 98 1648 1653
intro 1654
= 890 1
spec 90 0 281
mp 1656 1657 896
intro 1658
gen 1659
mp 93 1655 1660
intro 1661
* 69 164
* 5 164
* 17 1664
= 1663 1665
imp 84 1666
all 1667
* 59 0
* 1 0
* 5 1670
= 1669 1671
ind 84
* 69 0
= 1674 1
* 5 0
= 581 70
= 1 1676
mul0 1
law 1679
refl 1670
law 1681
subst 1678 1670 0 1680 1682
refl 1676
law 1684
subst 1677 0 1670 1683 1685
= 1 581
mul0 5
law 1688
subst 1687 1676 0 1689 1685
subst 406 1676 1671 1686 1690
mul0 59
law 1692
subst 1675 0 1671 1691 1693
mp 1672 1673 1694
* 112 17
* 1696 6
= 1697 1
+ 82 69
* 1696 5
+ 1700 1696
= 1701 1
+ 83 69
* 112 69
+ 1704 1696
= 1705 1
+ 59 5
* 17 1707
+ 69 17
* 112 1709
= 1710 584
* 17 6
= 1 1712
mulS 5 1
law 1714
refl 1664
law 1716
subst 1713 1664 1707 1715 1717
refl 1708
law 1719
subst 1711 1707 1664 1718 1720
= 1 1710
+ 69 1
* 112 1723
+ 1704 584
= 1724 1725
* 127 8
+ 560 1185
= 1727 1728
all 1729
spec 74 17 281
spec 1730 59 1731
spec 1726 5 1732
subst 1722 1708 1703 1733 1720
subst 1706 1708 1665 1721 1734
+ 1 1696
= 1701 1736
refl 1699
law 1738
subst 1737 82 83 281 1739
subst 1702 1703 1665 1735 1740
mulS 69 1
law 1742
subst 1698 1699 1665 1741 1743
intro 1744
gen 1745
mp 1668 1695 1746
gen 1747
gen 1748
mp 87 1662 1749
intro 1750
+ 112 17
* 1752 5
= 1753 1
* 1 18
* 5 1752
= 1756 1
+ 1334 64
+ 1184 1234
= 1759 1
+ 70 64
+ 135 1234
= 1762 521
spec 66 1 281
spec 65 5 1764
refl 1761
law 1766
subst 1763 64 59 1765 1767
+ 1 1234
= 1759 1769
spec 65 17 1764
refl 1758
law 1772
subst 1770 1334 70 1771 1773
subst 1760 1761 77 1768 1774
* 5 113
+ 1184 59
= 1776 1777
spec 74 1 281
spec 73 17 1779
spec 1778 5 1780
subst 1757 1758 77 1775 1781
* 1752 1
* 1 1752
= 1783 1784
spec 66 18 281
spec 1785 1 1786
subst 1754 1755 77 1782 1787
gen 1788
gen 1789
gen 1790
mp 81 1751 1791
intro 1792
* 17 1072
* 17 164
+ 69 1795
= 1794 1796
imp 72 1797
all 1798
* 5 890
+ 59 1676
= 1800 1801
ind 72
* 17 892
= 1804 1
= 69 1
+ 59 0
+ 69 0
= 1808 1723
refl 1807
law 1810
subst 1809 0 1676 1690 1811
= 1 1808
add0 59
law 1814
subst 1813 1807 59 1815 1811
subst 1806 1807 1801 1812 1816
= 1804 70
refl 1800
law 1819
subst 1818 890 1 896 1820
subst 1805 59 1801 1817 1821
mp 1802 1803 1822
* 112 1086
= 1824 1
* 17 9
s 18
* 112 1827
= 1828 1
+ 68 17
* 112 18
+ 1831 112
= 1832 1
+ 71 17
+ 1696 135
+ 1835 112
= 1836 1
+ 70 17
+ 69 1838
+ 135 112
+ 1696 1840
+ 1696 1
= 1841 1842
* 112 6
= 1 1844
mulS 17 1
law 1846
refl 1795
law 1848
subst 1845 1795 1838 1847 1849
refl 1839
law 1851
subst 1843 1838 1795 1850 1852
+ 1835 1
+ 1696 521
= 1854 1855
* 127 112
+ 1857 5
+ 1858 1
+ 1857 8
= 1859 1860
all 1861
spec 23 69 281
spec 1862 70 1863
spec 1856 17 1864
subst 1837 1839 1796 1853 1865
= 1832 850
refl 1830
law 1868
subst 1867 68 71 281 1869
subst 1833 1834 1796 1866 1870
mulS 17 8
law 1872
subst 1829 1830 1796 1871 1873
= 1824 584
addS 5 1
law 1876
refl 1794
law 1878
subst 1875 1072 9 1877 1879
subst 1825 1826 1796 1874 1880
intro 1881
gen 1882
mp 1799 1823 1883
gen 1884
gen 1885
mp 75 1793 1886
intro 1887
* 164 5
= 1664 1889
imp 65 1890
all 1891
= 1670 48
ind 65
= 1676 1
subst 717 48 0 715 719
subst 1895 0 48 1896 1680
mp 1893 1894 1897
= 1712 1
= 1709 1
+ 64 5
* 6 17
= 1 1902
spec 62 1 281
spec 61 5 1904
refl 1889
law 1906
subst 1903 1889 1901 1905 1907
= 1709 42
refl 1707
law 1910
subst 1909 59 64 281 1911
subst 1900 1901 1889 1908 1912
subst 1899 1707 1889 1913 1715
intro 1914
gen 1915
mp 1892 1898 1916
gen 1917
mp 67 1888 1918
intro 1919
* 6 164
+ 1664 164
= 1921 1922
imp 61 1923
all 1924
* 164 0
+ 1670 0
= 1926 1927
ind 61
* 6 0
= 1930 1
+ 1676 0
= 1 1932
add0 1670
law 1934
refl 1927
law 1936
subst 1933 1927 1670 1935 1937
subst 406 1670 1927 1938 1683
mul0 164
law 1940
subst 1931 0 1927 1939 1941
mp 1928 1929 1942
* 152 6
= 1944 1
+ 58 6
* 152 5
+ 1947 152
= 1948 1
+ 60 6
+ 69 5
+ 1951 152
= 1952 1
+ 60 5
s 1954
+ 1951 17
s 1956
= 1957 1
+ 1707 1
s 1959
+ 1709 5
s 1961
= 1962 1
+ 1707 164
+ 1709 6
= 1965 1074
refl 1964
law 1967
subst 1966 1707 1664 1718 1968
= 1 1965
addS 1707 1
law 1971
subst 1970 1964 1960 1972 1968
subst 1963 1964 1922 1969 1973
= 1957 164
+ 1951 1
+ 1723 5
= 1976 1977
+ 1696 5
+ 1979 1
+ 1842 5
= 1980 1981
all 1982
spec 29 59 281
spec 1983 1 1984
spec 1978 5 1985
refl 1955
law 1987
subst 1975 1954 1959 1986 1988
subst 1958 1960 1922 1974 1989
addS 60 5
law 1991
subst 1953 1955 1922 1990 1992
= 1948 1078
refl 1946
law 1995
subst 1994 58 60 281 1996
subst 1949 1950 1922 1993 1997
mulS 6 1
law 1999
subst 1945 1946 1922 1998 2000
intro 2001
gen 2002
mp 1925 1943 2003
gen 2004
mp 63 1920 2005
intro 2006
* 51 164
= 2008 164
imp 56 2009
all 2010
* 51 0
= 2012 0
ind 56
mul0 51
law 2015
mp 2013 2014 2016
* 51 6
= 2018 1
+ 55 51
* 51 5
+ 2021 51
= 2022 1
+ 55 0
s 2024
+ 2021 0
s 2026
= 2027 1
s 55
s 2021
= 2030 164
refl 2029
law 2032
subst 2031 55 1 281 2033
= 2027 164
add0 55
law 2036
refl 2025
law 2038
subst 2035 2024 55 2037 2039
subst 2028 2029 164 2034 2040
addS 55 0
law 2042
subst 2023 2025 164 2041 2043
mulS 51 1
law 2045
subst 2019 2020 164 2044 2046
intro 2047
gen 2048
mp 2011 2017 2049
mp 57 2007 2050
intro 2051
= 637 1
+ 1670 1
+ 1676 5
= 2055 1
= 2055 13
refl 2054
law 2058
subst 2057 1670 0 1680 2059
subst 2056 2 1 1650 2060
mulS 1 0
law 2062
subst 2053 2054 1 2061 2063
gen 2064
mp 54 2052 2065
intro 2066
* 0 164
= 2068 0
imp 49 2069
all 2070
* 0 0
= 2072 0
ind 49
mul0 0
law 2075
mp 2073 2074 2076
* 0 6
= 2078 1
+ 48 0
+ 716 0
= 2081 1
add0 48
law 2083
subst 2082 48 0 281 2084
mulS 0 1
law 2086
subst 2079 2080 0 2085 2087
intro 2088
gen 2089
mp 2071 2077 2090
mp 50 2067 2091
intro 2092
= 113 25
= 112 17
imp 2094 2095
= 128 8
= 127 5
imp 2097 2098
all 2099
spec 40 17 281
spec 2100 5 2101
spec 2096 1 2102
= 838 1
+ 5 112
= 2105 1
spec 14 5 885
subst 2106 13 8 2107 281
= 113 850
spec 15 17 281
spec 2109 1 2110
subst 2104 42 8 2108 2111
mp 36 2103 2112
intro 2113
gen 2114
gen 2115
gen 2116
mp 47 2093 2117
intro 2118
+ 17 164
= 2120 1072
imp 2121 37
imp 38 2122
all 2123
= 892 890
imp 2125 104
ind 38
subst 1630 890 1 896 281
subst 580 892 1 2128 1095
intro 2129
mp 2126 2127 2130
s 25
= 2132 9
inj 25 8
law 2134
s 838
= 2136 1
+ 112 6
= 2138 1
subst 2139 1072 9 1877 281
= 1 2138
addS 17 1
law 2142
refl 2120
law 2144
subst 2141 2120 2132 2143 2145
subst 2137 2120 9 2140 2146
mp 2133 2135 2147
mp 36 281 2148
intro 2149
intro 2150
gen 2151
mp 2124 2131 2152
gen 2153
gen 2154
mp 41 2119 2155
intro 2156
+ 112 18
= 2158 1
+ 1752 5
= 2160 1
+ 1582 1
+ 17 112
+ 2163 1
+ 17 113
= 2164 2165
spec 1568 17 1569
spec 2166 1 2167
= 2160 13
spec 2109 5 2110
refl 19
law 2171
subst 2169 18 1582 2170 2172
subst 2161 2162 31 2168 2173
= 1 2160
+ 1752 1
+ 112 25
= 2176 2177
= 1542 1526
all 2179
spec 23 17 281
spec 2180 5 2181
spec 2178 1 2182
subst 2175 19 20 2183 2172
subst 2159 19 31 2174 2184
gen 2185
gen 2186
gen 2187
mp 35 2157 2188
intro 2189
+ 17 13
+ 838 17
= 1 2192
spec 2180 1 2181
spec 1567 5 2194
refl 26
law 2196
subst 2193 26 2191 2195 2197
= 2158 113
refl 20
law 2200
subst 2199 8 13 1106 2201
subst 2159 2191 26 2198 2202
subst 2161 20 26 2203 2183
gen 2204
gen 2205
gen 2206
mp 30 2190 2207
intro 2208
+ 18 164
+ 17 1072
= 2210 2211
imp 21 2212
all 2213
+ 8 0
+ 5 890
= 2215 2216
ind 21
+ 18 0
= 2219 1
= 18 25
= 1 892
refl 890
law 2223
subst 2222 890 1 896 2224
refl 8
law 2226
subst 2221 1 890 2225 2227
add0 8
law 2229
subst 2220 8 2216 2228 2230
mp 2217 2218 2231
+ 1752 6
= 2233 1
s 19
s 2160
= 2236 1
s 20
s 2158
= 2239 1
+ 17 9
+ 112 1827
= 2242 113
= 1 1086
subst 2244 1072 9 1877 1154
refl 2241
law 2246
subst 2243 9 1072 2245 2247
= 1 2242
addS 17 8
law 2250
subst 2249 2241 2238 2251 2247
subst 2240 2241 2211 2248 2252
= 2236 164
refl 2235
law 2255
subst 2254 19 20 281 2256
subst 2237 2238 2211 2253 2257
addS 18 1
law 2259
subst 2234 2235 2211 2258 2260
intro 2261
gen 2262
mp 2214 2232 2263
gen 2264
gen 2265
mp 24 2209 2266
intro 2267
+ 164 5
= 1072 2269
imp 14 2270
all 2271
= 890 2
ind 14
+ 0 5
= 1 2275
refl 2
law 2277
subst 2276 2 1 1650 2278
subst 1628 1 2 2279 896
mp 2273 2274 2280
= 1827 1
s 13
+ 6 17
= 1 2284
spec 11 1 281
spec 10 5 2286
refl 2269
law 2288
subst 2285 2269 2283 2287 2289
= 1827 164
refl 9
law 2292
subst 2291 8 13 281 2293
subst 2282 2283 2269 2290 2294
subst 1087 9 2269 2295 1877
intro 2296
gen 2297
mp 2272 2281 2298
gen 2299
mp 16 2268 2300
intro 2301
+ 6 164
s 1072
= 2303 2304
imp 10 2305
all 2306
+ 164 0
= 2308 891
ind 10
+ 6 0
= 2311 1
subst 1004 1 890 2225 1027
add0 164
law 2314
subst 2312 164 891 2313 2315
mp 2309 2310 2316
+ 152 6
= 2318 1
s 7
s 1088
= 2321 1
s 9
s 1827
= 2324 164
refl 2323
law 2326
subst 2325 9 1072 2245 2327
= 2321 164
refl 2320
law 2330
subst 2329 7 9 281 2331
subst 2322 2323 2304 2328 2332
addS 6 1
law 2334
subst 2319 2320 2304 2333 2335
intro 2336
gen 2337
mp 2307 2317 2338
gen 2339
mp 12 2302 2340
intro 2341
+ 0 164
= 2343 164
imp 3 2344
all 2345
+ 0 0
= 2347 0
ind 3
add0 0
law 2350
mp 2348 2349 2351
+ 0 6
= 2353 1
s 2
s 2275
= 2356 164
refl 2355
law 2358
subst 2357 2 1 281 2359
addS 0 1
law 2361
subst 2354 2355 164 2360 2362
intro 2363
gen 2364
mp 2346 2352 2365
mp 4 2342 2366"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False)) → ((((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False))))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))))))) :=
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
