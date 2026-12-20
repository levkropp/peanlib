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
= 3 0
imp 27 7
s 11
+ 29 3
= 30 5
imp 31 7
all 32
imp 33 7
s 13
+ 35 3
= 36 5
imp 37 7
all 38
imp 39 7
imp 40 27
+ 5 3
= 42 13
imp 43 7
all 44
imp 45 7
v n5
+ 47 13
v n6
= 48 49
* 1 11
s 51
= 4 52
imp 53 7
all 54
imp 55 7
* 3 52
+ 57 1
= 5 58
imp 59 7
all 60
imp 61 7
imp 62 7
imp 56 63
imp 64 7
s 5
+ 66 3
v n11
= 67 68
imp 69 7
all 70
imp 71 7
* 66 13
s 73
= 30 74
imp 75 7
all 76
imp 77 7
v n4
* 3 74
+ 80 11
= 79 81
imp 82 7
all 83
imp 84 7
imp 85 7
imp 78 86
imp 87 7
* 66 11
s 89
+ 90 3
s 66
* 92 13
s 93
= 91 94
imp 95 7
all 96
imp 97 7
* 3 94
+ 99 89
= 79 100
imp 101 7
all 102
imp 103 7
imp 104 7
imp 98 105
imp 106 7
imp 88 107
imp 72 108
all 109
all 110
s 47
+ 112 3
v n9
s 114
* 115 11
s 116
= 113 117
imp 118 7
all 119
imp 120 7
* 3 117
+ 122 47
= 5 123
imp 124 7
all 125
imp 126 7
imp 127 7
imp 121 128
imp 129 7
imp 130 7
imp 111 131
imp 132 7
imp 133 7
imp 65 134
imp 135 7
imp 136 7
all 137
imp 138 7
imp 139 7
all 140
imp 141 7
v n10
= 67 143
imp 144 7
all 145
imp 146 7
imp 147 108
all 148
all 149
s 79
+ 151 3
v n8
s 153
* 154 11
s 155
= 152 156
imp 157 7
all 158
imp 159 7
* 3 156
+ 161 79
= 5 162
imp 163 7
all 164
imp 165 7
imp 166 7
imp 160 167
imp 168 7
imp 169 7
imp 150 170
imp 171 7
imp 172 7
imp 65 173
imp 174 7
imp 175 7
all 176
imp 177 7
imp 178 7
all 179
imp 180 7
= 67 153
imp 182 7
all 183
imp 184 7
imp 185 108
all 186
all 187
s 49
* 189 11
s 190
= 36 191
imp 192 7
all 193
imp 194 7
* 3 191
+ 196 13
= 5 197
imp 198 7
all 199
imp 200 7
imp 201 7
imp 195 202
imp 203 7
imp 204 7
imp 188 205
imp 206 7
imp 207 7
imp 65 208
imp 209 7
imp 210 7
all 211
imp 212 7
imp 213 7
all 214
imp 215 7
* 12 79
= 217 5
imp 218 7
imp 216 219
imp 220 7
imp 221 7
imp 181 222
imp 223 7
imp 224 7
imp 142 225
imp 226 7
imp 227 7
imp 50 228
imp 229 7
imp 230 7
all 231
imp 232 7
imp 233 7
all 234
imp 235 7
imp 236 7
all 237
imp 238 7
imp 239 7
all 240
imp 241 7
imp 46 242
imp 243 7
imp 41 244
imp 245 7
* 13 3
= 247 11
imp 248 7
all 249
imp 250 7
imp 246 251
all 252
imp 34 253
imp 28 254
imp 26 255
all 256
all 257"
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
imp 231 89
all 915
imp 916 89
imp 917 206
all 918
imp 383 383
imp 102 920
all 921
imp 922 89
imp 92 923
imp 924 89
imp 925 89
imp 102 926
imp 927 89
all 928
+ 69 1
= 930 127
imp 931 89
imp 519 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 937 89
all 938
imp 939 89
imp 344 940
all 941
all 942
= 17 0
= 1 127
imp 944 945
+ 353 5
= 947 142
imp 948 89
all 949
imp 950 89
imp 951 89
imp 519 952
imp 953 89
imp 589 954
imp 955 89
imp 946 956
imp 957 89
imp 934 958
all 959
all 960
all 961
all 962
= 5 0
= 1 17
imp 964 965
+ 70 5
= 967 127
imp 968 89
all 969
imp 970 89
imp 971 89
imp 475 972
imp 973 89
imp 340 974
imp 975 89
imp 966 976
imp 977 89
imp 978 89
all 979
imp 980 89
all 981
all 982
imp 512 383
imp 593 984
all 985
imp 986 89
imp 383 987
imp 988 89
imp 989 89
imp 512 990
imp 991 89
imp 593 383
imp 512 993
all 994
imp 995 89
imp 512 996
imp 997 89
imp 998 89
imp 383 999
imp 1000 89
imp 992 1001
all 1002
all 1003
all 1004
= 353 18
imp 1006 89
all 1007
imp 1008 89
= 353 5
imp 1010 89
all 1011
imp 1012 89
imp 1009 1013
imp 357 1014
all 1015
all 1016
all 1017
imp 1009 357
imp 1013 1019
all 1020
all 1021
all 1022
+ 17 163
+ 0 353
= 1024 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
= 70 5
imp 1033 89
all 1034
imp 1035 89
imp 1032 1036
all 1037
all 1038
* 464 5
+ 142 1040
* 464 1
+ 127 1042
= 1041 1043
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
+ 127 1040
+ 17 1042
= 1051 1052
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
= 1041 1052
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
imp 1059 1066
imp 1050 1067
all 1068
all 1069
all 1070
all 1071
* 142 5
+ 127 1073
* 142 1
+ 17 1075
= 1074 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
+ 17 1073
+ 127 1075
= 1084 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
imp 1083 1092
all 1093
all 1094
all 1095
= 1075 127
imp 1097 89
all 1098
imp 1099 89
imp 1083 1059
imp 1100 1101
all 1102
all 1103
all 1104
all 1105
imp 1036 1032
all 1107
all 1108
imp 468 383
imp 593 1110
all 1111
imp 1112 89
imp 593 1113
imp 1114 89
imp 1115 89
imp 512 1116
imp 1117 89
imp 512 1110
all 1119
imp 1120 89
imp 593 1121
imp 1122 89
imp 1123 89
imp 383 1124
imp 1125 89
imp 1118 1126
imp 1050 1127
all 1128
all 1129
all 1130
all 1131
imp 944 964
= 7 142
imp 1134 89
all 1135
imp 1136 89
+ 448 1
= 1138 142
imp 1139 89
imp 1137 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
imp 589 1145
imp 1146 89
imp 1133 1147
imp 1148 89
imp 934 1149
all 1150
all 1151
all 1152
all 1153
imp 964 206
imp 340 937
imp 1156 89
imp 1155 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
all 1162
all 1163
= 761 464
imp 1165 89
all 1166
imp 1167 89
* 142 127
+ 1169 17
= 1170 464
imp 1171 89
imp 1168 1172
imp 1173 89
= 7 464
imp 1175 89
all 1176
imp 1177 89
+ 1073 1
= 1179 464
imp 1180 89
imp 1178 1181
imp 1182 89
= 127 5
= 17 1
imp 1185 89
imp 1184 1186
imp 1187 89
imp 1183 1188
imp 1174 1189
all 1190
all 1191
all 1192
all 1193
all 1194
all 1195
imp 958 934
imp 1149 1197
imp 589 1198
all 1199
all 1200
all 1201
all 1202
imp 958 931
imp 1149 1204
all 1205
all 1206
all 1207
all 1208
+ 142 353
= 1024 1210
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 978 1217
all 1218
all 1219
all 1220
= 127 0
= 5 17
imp 1222 1223
= 184 142
imp 1225 89
all 1226
imp 1227 89
+ 1075 17
= 1229 127
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1228 1234
imp 1235 89
imp 459 1236
imp 1237 89
imp 1224 1238
imp 1239 89
imp 468 993
all 1241
imp 1242 89
imp 512 1243
imp 1244 89
imp 1245 89
imp 593 1246
imp 1247 89
imp 1126 1248
imp 1240 1249
all 1250
all 1251
all 1252
all 1253
imp 992 89
all 1255
imp 1256 89
imp 249 1257
all 1258
all 1259
all 1260
all 1257
all 1262
imp 1036 1013
imp 357 1264
all 1265
all 1266
all 1267
* 448 1
= 1269 163
imp 1270 89
all 1271
imp 1272 89
imp 1036 1273
all 1274
all 1275
all 1276
imp 944 89
imp 1273 1036
imp 1278 1279
all 1280
all 1281
all 1282
= 353 464
imp 1284 89
all 1285
imp 1286 89
= 353 142
imp 1288 89
all 1289
imp 1290 89
= 59 608
imp 1292 89
all 1293
imp 1294 89
imp 468 593
imp 1295 1296
all 1297
imp 1298 89
imp 1291 1299
imp 1300 89
imp 1301 89
imp 1287 1302
imp 1303 89
* 17 464
= 59 1305
imp 1306 89
all 1307
imp 1308 89
* 17 142
= 59 1310
imp 1311 89
all 1312
imp 1313 89
* 17 127
= 59 1315
imp 1316 89
all 1317
imp 1318 89
imp 1314 1319
imp 1309 1320
imp 1304 1321
all 1322
all 1323
all 1324
all 1325
all 1326
imp 119 1036
all 1328
all 1329
= 1 51
imp 383 1331
imp 512 1332
all 1333
= 55 17
imp 1335 89
all 1336
imp 1337 89
= 59 51
imp 1339 89
all 1340
imp 1341 89
imp 383 1342
imp 512 1343
all 1344
imp 1345 89
imp 97 1346
imp 1347 89
imp 1348 89
imp 1338 1349
imp 1350 89
imp 1334 1351
all 1352
all 1353
imp 512 1331
imp 383 1355
all 1356
= 59 448
imp 1358 89
all 1359
imp 1360 89
imp 1361 512
imp 512 1361
imp 1363 89
imp 1362 1364
imp 1365 89
imp 1357 1366
all 1367
all 1368
all 1369
imp 207 123
imp 1036 1371
all 1372
all 1373
= 48 5
imp 1375 89
all 1376
imp 1377 89
imp 1378 206
all 1379
imp 383 119
imp 1036 1381
all 1382
all 1383
imp 1342 1331
all 1385
= 261 5
imp 1387 89
all 1388
imp 1389 89
imp 1331 89
= 1 5
imp 1391 1392
imp 383 1393
all 1394
imp 1395 89
imp 1390 1396
imp 1397 89
imp 1342 89
imp 1398 1399
all 1400
= 761 263
imp 1402 89
all 1403
imp 1404 89
+ 268 127
= 17 1406
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
imp 1405 1411
imp 1412 89
imp 1413 89
imp 318 1414
imp 1415 89
imp 1416 89
imp 276 1417
imp 1418 89
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
imp 1425 1331
all 1426
= 761 882
imp 1428 89
all 1429
imp 1430 89
+ 887 127
= 17 1432
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 1431 1437
imp 1438 89
imp 1439 89
imp 876 1440
imp 1441 89
imp 1442 89
imp 276 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
= 184 615
imp 1452 89
all 1453
imp 1454 89
imp 1455 315
all 1456
all 1457
* 659 5
s 1459
= 761 1460
imp 1461 89
all 1462
imp 1463 89
* 1 1460
+ 1465 127
= 17 1466
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
imp 1464 1471
imp 1472 89
imp 1473 89
imp 1458 1474
imp 1475 89
imp 1476 89
imp 276 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
* 183 1
= 5 1486
imp 1487 89
imp 1485 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 1451 1493
all 1494
all 1495
imp 593 1331
imp 383 1497
all 1498
imp 1361 383
imp 383 1361
imp 1501 89
imp 1500 1502
imp 1503 89
imp 1499 1504
all 1505
all 1506
all 1507
imp 1013 132
imp 868 1509
all 1510
all 1511
imp 1398 1512
all 1513
= 658 1460
imp 1515 89
all 1516
imp 1517 89
+ 1465 142
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1518 1524
imp 1525 89
imp 1526 89
imp 1458 1527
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
imp 1485 119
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
imp 868 1036
imp 340 1786
all 1787
all 1788
+ 786 608
= 184 1790
imp 1791 89
all 1792
imp 1793 89
imp 1794 315
all 1795
all 1796
+ 608 142
s 1798
* 1799 5
s 1800
= 761 1801
imp 1802 89
all 1803
imp 1804 89
* 1 1801
+ 1806 127
= 17 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1805 1812
imp 1813 89
imp 1814 89
imp 1797 1815
imp 1816 89
imp 1817 89
imp 276 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 1013
all 1827
all 1828
imp 868 1829
all 1830
all 1831
= 658 1643
imp 1833 89
all 1834
imp 1835 89
+ 1648 142
= 17 1837
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
imp 1836 1842
imp 1843 89
imp 1844 89
imp 1641 1845
imp 1846 89
imp 1847 89
imp 276 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1485 1036
imp 1856 1857
all 1858
all 1859
imp 123 1860
all 1861
all 1862
imp 868 1013
all 1864
imp 123 1865
imp 340 1866
all 1867
all 1868
= 261 464
imp 1870 89
all 1871
imp 1872 89
= 1 464
imp 1391 1874
imp 1295 1875
all 1876
imp 1877 89
imp 1873 1878
imp 1879 89
= 658 464
imp 1881 89
all 1882
imp 1883 89
+ 464 1
= 1885 17
imp 1886 89
all 1887
imp 1888 89
+ 127 17
= 1890 5
imp 1228 206
= 143 17
imp 1893 89
all 1894
imp 1895 89
+ 615 127
= 1897 464
= 1568 1746
imp 1899 89
all 1900
imp 1901 89
+ 1751 464
= 17 1903
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
imp 1902 1908
imp 1909 89
imp 1910 89
imp 1743 1911
imp 1912 89
imp 1913 89
imp 276 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
= 184 1606
imp 1923 89
all 1924
imp 1925 89
imp 1926 315
all 1927
all 1928
s 1558
* 1930 5
s 1931
= 658 1932
imp 1933 89
all 1934
imp 1935 89
* 1 1932
+ 1937 142
= 17 1938
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
imp 1936 1943
imp 1944 89
imp 1945 89
imp 1929 1946
imp 1947 89
imp 1948 89
imp 276 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1773 89
imp 1668 1958
imp 1959 89
imp 1960 89
imp 1957 1961
imp 1962 89
imp 1963 89
imp 1922 1964
imp 1965 89
imp 1966 89
imp 1898 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
imp 1896 1981
imp 1982 89
imp 1892 1983
imp 1984 89
= 1042 5
imp 1986 89
all 1987
imp 1988 89
imp 1985 1989
imp 1891 1990
imp 1889 1991
imp 1168 1992
imp 1884 1993
imp 1880 1994
all 1995
all 1996
all 1997
all 1998
all 1999
= 261 127
imp 2001 89
all 2002
imp 2003 89
imp 1391 945
imp 593 2005
all 2006
imp 2007 89
imp 2004 2008
imp 2009 89
imp 132 120
imp 249 206
imp 2012 89
imp 2011 2013
imp 2014 89
imp 2015 1137
all 2016
imp 836 206
+ 608 127
= 2019 464
= 658 1711
imp 2021 89
all 2022
imp 2023 89
+ 1716 142
= 17 2025
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
imp 2024 2030
imp 2031 89
imp 2032 89
imp 1708 2033
imp 2034 89
imp 2035 89
imp 276 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 2044 1961
imp 2045 89
imp 2046 89
imp 1922 2047
imp 2048 89
imp 2049 89
imp 2020 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 132 2064
imp 2065 89
imp 2018 2066
imp 2067 89
= 1075 5
imp 2069 89
all 2070
imp 2071 89
imp 2068 2072
all 2073
imp 136 2074
imp 2017 2075
imp 836 2076
imp 2010 2077
all 2078
all 2079
all 2080
= 25 17
imp 2082 89
all 2083
imp 2084 89
imp 254 519
all 2086
= 261 17
imp 2088 89
all 2089
imp 2090 89
imp 1391 965
imp 512 2092
all 2093
imp 2094 89
imp 2091 2095
imp 2096 89
= 261 142
imp 2098 89
all 2099
imp 2100 89
= 1 142
imp 1391 2102
imp 468 2103
all 2104
imp 2105 89
imp 2101 2106
imp 2107 89
imp 2015 1178
all 2109
imp 2068 1989
all 2111
imp 731 2112
imp 2110 2113
imp 1228 2114
imp 2108 2115
all 2116
hyp
spec 2080 5 2118
spec 2117 1 2119
spec 2078 5 2120
mp 2097 2121 2118
mp 475 2122 2118
+ 51 5
+ 2124 1
= 2125 127
imp 2126 89
all 2127
imp 2128 89
= 7 2124
imp 2130 89
all 2131
imp 2132 89
+ 51 17
= 184 2134
imp 2135 89
all 2136
imp 2137 89
+ 2134 1
= 2139 5
imp 2140 89
all 2141
imp 2142 89
imp 2143 201
imp 2138 2144
= 761 17
imp 2146 89
all 2147
imp 2148 89
= 761 5
imp 2150 89
all 2151
imp 2152 89
imp 123 2153
imp 2149 2154
all 2155
spec 140 208 2118
spec 2156 331 2157
spec 2145 17 2158
= 208 331
= 6 1
imp 2161 201
spec 125 208 2118
spec 2162 331 2163
+ 1 51
spec 15 1 2118
spec 14 51 2166
+ 5 51
= 1 2168
= 2168 1
+ 1 0
s 2171
+ 5 0
s 2173
= 2174 208
add0 1
law 2176
refl 2172
law 2178
subst 2175 2171 1 2177 2179
addS 1 0
law 2181
subst 2170 2172 208 2180 2182
refl 2165
law 2184
subst 2169 2165 208 2183 2185
subst 2161 2165 331 2167 2186
mp 2160 2164 2187
mp 2133 2159 2188
= 19 127
imp 2190 89
all 2191
imp 2192 89
= 2125 18
imp 2194 89
all 2195
imp 2196 89
= 2139 1890
imp 2198 89
all 2199
imp 2200 89
+ 1890 1
= 2202 5
imp 2203 89
all 2204
imp 2205 89
imp 2206 2143
imp 2201 2207
+ 51 127
+ 2209 1
= 2210 17
imp 2211 89
all 2212
imp 2213 89
= 2210 5
imp 2215 89
all 2216
imp 2217 89
imp 123 2218
imp 2214 2219
all 2220
spec 140 331 2118
spec 2221 8 2222
spec 2208 17 2223
= 2139 150
imp 2225 89
all 2226
imp 2227 89
imp 123 2228
imp 589 2229
+ 142 5
= 2139 2231
imp 2232 89
all 2233
imp 2234 89
imp 123 2235
imp 459 2236
all 2237
all 2230
all 2239
spec 159 51 2118
spec 2240 5 2241
spec 2238 1 2242
spec 2230 1 2243
= 0 5
imp 2245 89
= 2 17
imp 2247 89
all 2248
imp 2249 89
= 0 1
imp 2251 89
imp 2252 344
imp 112 2253
spec 225 0 2118
spec 2254 5 2255
spec 112 5 2118
mp 2250 2256 2257
refl 0
law 2259
subst 206 0 5 2118 2260
mp 964 2118 2261
intro 2262
mp 2246 2258 2263
mp 340 2244 2264
spec 107 1 2118
mp 107 2265 2266
mp 2197 2224 2267
= 18 1
imp 2269 2206
spec 125 8 2118
spec 2270 17 2271
mp 250 2118 2118
intro 2273
intro 2274
mp 253 2118 2275
intro 2276
dne 2277
= 25 183
imp 2279 89
all 2280
imp 2281 89
= 128 398
imp 2283 89
all 2284
imp 2285 89
imp 2153 136
imp 2286 2287
imp 123 731
imp 1896 2289
all 2290
spec 140 5 2118
spec 2291 6 2292
spec 2288 17 2293
spec 117 5 2118
mp 2282 2294 2295
mp 836 2296 2118
mp 249 2278 2297
mp 216 2272 2298
mp 2193 2268 2299
mp 2129 2189 2300
intro 2301
gen 2302
mp 2087 2123 2303
spec 107 5 2118
mp 2085 2304 2305
intro 2306
intro 2307
intro 2308
gen 2309
gen 2310
intro 2311
imp 147 129
= 128 142
imp 2314 89
all 2315
imp 2316 89
imp 2317 206
imp 2318 89
imp 2313 2319
imp 2320 89
imp 2321 89
all 2322
= 25 142
imp 2324 89
all 2325
imp 2326 89
imp 2327 376
imp 1896 206
imp 2329 89
imp 2328 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
spec 258 5 2118
spec 2335 17 2336
= 1042 17
imp 2338 89
all 2339
imp 2340 89
= 761 142
imp 2342 89
all 2343
imp 2344 89
imp 2345 964
= 1897 608
* 59 464
= 2348 17
imp 2349 89
imp 1668 2350
imp 2351 89
imp 2352 89
imp 1957 2353
imp 2354 89
imp 2355 89
imp 1736 2356
imp 2357 89
imp 2358 89
imp 2347 2359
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
imp 147 2373
imp 2374 89
imp 2346 2375
imp 2376 89
= 1885 127
imp 2378 89
all 2379
imp 2380 89
= 261 608
imp 2382 89
all 2383
imp 2384 89
= 59 615
imp 2386 89
all 2387
imp 2388 89
= 1 608
imp 1391 2390
imp 2389 2391
all 2392
imp 2393 89
imp 2385 2394
imp 2395 89
= 1568 608
imp 2397 89
all 2398
imp 2399 89
= 1552 142
imp 2401 89
all 2402
imp 2403 89
= 2231 127
imp 1884 206
= 1885 142
imp 2407 89
all 2408
imp 2409 89
+ 786 127
= 2411 615
= 1568 1932
imp 2413 89
all 2414
imp 2415 89
+ 1937 464
= 17 2417
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
imp 2416 2422
imp 2423 89
imp 2424 89
imp 1929 2425
imp 2426 89
imp 2427 89
imp 276 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
= 184 1569
imp 2437 89
all 2438
imp 2439 89
imp 2440 315
all 2441
all 2442
s 1701
* 2444 5
s 2445
= 658 2446
imp 2447 89
all 2448
imp 2449 89
* 1 2446
+ 2451 142
= 17 2452
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
imp 2450 2457
imp 2458 89
imp 2459 89
imp 2443 2460
imp 2461 89
imp 2462 89
imp 276 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 1961
imp 2472 89
imp 2473 89
imp 2436 2474
imp 2475 89
imp 2476 89
imp 2412 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2410 2491
imp 2492 89
imp 2406 2493
imp 2494 89
* 608 1
= 2496 5
imp 2497 89
all 2498
imp 2499 89
imp 2495 2500
imp 2405 2501
imp 2404 2502
imp 779 2503
imp 2400 2504
imp 2396 2505
= 261 615
imp 2507 89
all 2508
imp 2509 89
= 59 786
imp 2511 89
all 2512
imp 2513 89
= 1 615
imp 1391 2515
imp 2514 2516
all 2517
imp 2518 89
imp 2510 2519
imp 2520 89
+ 869 1
= 2522 615
imp 2523 89
all 2524
imp 2525 89
= 761 615
imp 2527 89
all 2528
imp 2529 89
+ 615 1
= 2531 17
imp 2532 89
all 2533
imp 2534 89
+ 464 17
= 2536 5
imp 779 206
= 1552 17
imp 2539 89
all 2540
imp 2541 89
= 1557 464
imp 1634 1961
imp 2544 89
imp 2545 89
imp 1922 2546
imp 2547 89
imp 2548 89
imp 2543 2549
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
imp 2560 89
all 2561
imp 2562 89
imp 2542 2563
imp 2564 89
imp 2538 2565
imp 2566 89
* 615 1
= 2568 5
imp 2569 89
all 2570
imp 2571 89
imp 2567 2572
imp 2537 2573
imp 2535 2574
imp 2530 2575
imp 2526 2576
imp 2521 2577
all 2578
= 261 786
imp 2580 89
all 2581
imp 2582 89
= 59 819
imp 2584 89
all 2585
imp 2586 89
= 1 786
imp 1391 2588
imp 2587 2589
all 2590
imp 2591 89
imp 2583 2592
imp 2593 89
= 1545 786
imp 2595 89
all 2596
imp 2597 89
= 761 786
imp 2599 89
all 2600
imp 2601 89
+ 786 1
= 2603 17
imp 2604 89
all 2605
imp 2606 89
+ 608 17
= 2608 5
imp 1455 206
+ 1558 127
= 2611 464
= 658 1572
imp 2613 89
all 2614
imp 2615 89
+ 1577 142
= 17 2617
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
imp 2616 2622
imp 2623 89
imp 2624 89
imp 1567 2625
imp 2626 89
imp 2627 89
imp 276 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 1961
imp 2637 89
imp 2638 89
imp 1922 2639
imp 2640 89
imp 2641 89
imp 2612 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2535 2656
imp 2657 89
imp 2610 2658
imp 2659 89
* 786 1
= 2661 5
imp 2662 89
all 2663
imp 2664 89
imp 2660 2665
imp 2609 2666
imp 2607 2667
imp 2602 2668
imp 2598 2669
imp 2594 2670
all 2671
all 2672
= 261 819
imp 2674 89
all 2675
imp 2676 89
= 59 1558
imp 2678 89
all 2679
imp 2680 89
= 1 819
imp 1391 2682
imp 2681 2683
all 2684
imp 2685 89
imp 2677 2686
imp 2687 89
= 658 819
imp 2689 89
all 2690
imp 2691 89
= 761 819
imp 2693 89
all 2694
imp 2695 89
+ 819 1
= 2697 17
imp 2698 89
all 2699
imp 2700 89
* 819 1
= 2702 5
imp 2703 89
all 2704
imp 2705 89
imp 1985 2706
imp 1891 2707
imp 2701 2708
imp 2696 2709
imp 2692 2710
imp 2688 2711
all 2712
all 2713
all 2714
spec 1999 142 2118
spec 2715 127 2716
spec 2673 1 2717
spec 2579 17 2718
spec 2506 5 2719
mp 1880 2720 2118
mp 1884 2721 2118
imp 2410 144
= 143 464
imp 2724 89
all 2725
imp 2726 89
imp 2727 206
imp 2728 89
imp 2723 2729
imp 2730 89
= 7 608
imp 2732 89
all 2733
imp 2734 89
imp 2731 2735
spec 2736 1 2118
mp 2321 2737 2118
mp 1178 2722 2738
mp 2381 2739 2118
mp 2313 2118 2118
intro 2741
intro 2742
mp 2320 2118 2743
intro 2744
dne 2745
= 658 127
imp 2747 89
all 2748
imp 2749 89
= 143 657
imp 2751 89
all 2752
imp 2753 89
= 1885 659
imp 2755 89
all 2756
imp 2757 89
= 1568 5
imp 2759 89
all 2760
imp 2761 89
= 1885 5
imp 2763 89
all 2764
imp 2765 89
imp 2762 2766
imp 2758 2767
= 1552 5
imp 2769 89
all 2770
imp 2771 89
imp 123 2772
imp 2542 2773
all 2774
spec 140 127 2118
spec 2775 398 2776
spec 2768 17 2777
spec 117 127 2118
mp 2754 2778 2779
imp 2772 2762
imp 2400 2781
= 2522 17
imp 2783 89
all 2784
imp 2785 89
= 2522 5
imp 2787 89
all 2788
imp 2789 89
imp 123 2790
imp 2786 2791
all 2792
spec 140 398 2118
spec 2793 142 2794
spec 2782 17 2795
mp 1884 2796 2118
mp 2381 2797 2118
mp 2750 2780 2798
mp 147 2746 2799
mp 129 2740 2800
mp 2377 2801 2118
mp 2341 2118 2802
intro 2803
gen 2804
mp 2323 2337 2805
intro 2806
dne 2807
intro 2808
gen 2809
intro 2810
intro 2811
intro 2812
intro 2813
gen 2814
gen 2815
gen 2816
mp 2081 2312 2817
intro 2818
imp 1485 89
all 2820
spec 913 5 2118
= 2496 17
imp 2823 89
all 2824
imp 2825 89
= 761 1746
imp 2827 89
all 2828
imp 2829 89
+ 1751 127
= 17 2831
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
imp 2830 2836
imp 2837 89
imp 2838 89
imp 1743 2839
imp 2840 89
imp 2841 89
imp 276 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
all 2851
spec 913 142 2118
= 2568 127
imp 2854 89
all 2855
imp 2856 89
= 2661 142
imp 2858 89
all 2859
imp 2860 89
= 2661 1073
imp 2862 89
all 2863
imp 2864 89
imp 2865 2861
imp 2861 2865
imp 2867 89
imp 2866 2868
imp 2587 1332
all 2870
* 464 17
= 59 2872
imp 2873 89
all 2874
imp 2875 89
imp 2876 468
imp 468 2876
imp 2878 89
imp 2877 2879
imp 2880 89
imp 1357 2881
* 608 17
= 59 2883
imp 2884 89
all 2885
imp 2886 89
imp 2887 1295
imp 1295 2887
imp 2889 89
imp 2888 2890
imp 2891 89
imp 1357 2892
all 2893
spec 1369 127 2118
spec 2894 1 2895
spec 2882 615 2896
= 2702 17
imp 2898 89
all 2899
imp 2900 89
= 1545 615
imp 2902 89
all 2903
imp 2904 89
spec 196 608 2118
= 2697 615
imp 2907 89
all 2908
imp 2909 89
= 1545 819
imp 2911 89
all 2912
imp 2913 89
+ 1744 1
= 2915 1558
imp 2916 89
all 2917
imp 2918 89
+ 1558 1
= 2920 5
imp 2921 89
all 2922
imp 2923 89
= 2915 5
imp 2925 89
all 2926
imp 2927 89
imp 2924 2928
imp 2919 2929
+ 1709 1
= 2931 17
imp 2932 89
all 2933
imp 2934 89
= 2931 5
imp 2936 89
all 2937
imp 2938 89
imp 123 2939
imp 2935 2940
all 2941
spec 140 869 2118
spec 2942 786 2943
spec 2930 608 2944
mp 2914 2945 2118
= 761 1932
imp 2947 89
all 2948
imp 2949 89
+ 1937 127
= 17 2951
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
imp 2950 2956
imp 2957 89
imp 2958 89
imp 1929 2959
imp 2960 89
imp 2961 89
imp 276 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
* 1558 1
= 2971 5
imp 2972 89
all 2973
imp 2974 89
= 2920 786
imp 2976 89
all 2977
imp 2978 89
imp 2975 2979
imp 2970 2980
* 1701 1
= 2982 5
imp 2983 89
all 2984
imp 2985 89
+ 1701 1
= 2987 17
imp 2988 89
all 2989
imp 2990 89
imp 2986 2991
imp 868 2992
all 2993
spec 1513 786 2118
mp 2688 2995 2118
spec 2994 608 2996
spec 2981 5 2997
mp 2044 2998 2118
mp 2901 2999 2118
mp 2910 2946 3000
mp 2905 2906 3001
intro 3002
mp 2685 2118 2118
intro 3004
intro 3005
mp 2687 2118 3006
intro 3007
dne 3008
spec 2684 1 3009
mp 2587 3010 2118
mp 1391 3011 2118
subst 512 1 786 3012 2118
mp 2901 3003 3013
intro 3014
dne 3015
intro 3016
intro 3017
gen 3018
mp 2871 2897 3019
mp 2866 2118 2118
intro 3021
intro 3022
mp 2869 3020 3023
intro 3024
dne 3025
* 1073 17
= 2661 3027
imp 3028 89
all 3029
imp 3030 89
imp 3031 2865
imp 2865 3031
imp 3033 89
imp 3032 3034
imp 2587 1355
all 3036
* 2872 127
= 59 3038
imp 3039 89
all 3040
imp 3041 89
imp 3042 2876
imp 2876 3042
imp 3044 89
imp 3043 3045
imp 3046 89
imp 1499 3047
* 608 127
* 3049 17
= 59 3050
imp 3051 89
all 3052
imp 3053 89
= 59 3049
imp 3055 89
all 3056
imp 3057 89
imp 3054 3058
imp 3058 3054
imp 3060 89
imp 3059 3061
imp 3062 89
imp 1357 3063
all 3064
spec 1369 353 2118
spec 3065 5 3066
spec 3048 615 3067
= 2702 127
imp 3069 89
all 3070
imp 3071 89
= 2915 786
imp 3073 89
all 3074
imp 3075 89
spec 196 615 2118
= 2697 786
imp 3078 89
all 3079
imp 3080 89
= 2915 819
imp 3082 89
all 3083
imp 3084 89
= 2931 1558
imp 3086 89
all 3087
imp 3088 89
imp 2924 2939
imp 3089 3090
+ 1930 1
= 3092 17
imp 3093 89
all 3094
imp 3095 89
= 3092 5
imp 3097 89
all 3098
imp 3099 89
imp 123 3100
imp 3096 3101
all 3102
spec 140 1544 2118
spec 3103 786 3104
spec 3091 615 3105
mp 3085 3106 2118
= 761 2446
imp 3108 89
all 3109
imp 3110 89
+ 2451 127
= 17 3112
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
imp 3111 3117
imp 3118 89
imp 3119 89
imp 2443 3120
imp 3121 89
imp 3122 89
imp 276 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
= 2920 819
imp 3132 89
all 3133
imp 3134 89
imp 2975 3135
imp 3131 3136
spec 2994 615 2996
spec 3137 17 3138
mp 2436 3139 2118
mp 3072 3140 2118
mp 3081 3107 3141
mp 3076 3077 3142
intro 3143
subst 593 1 786 3012 2118
mp 3072 3144 3145
intro 3146
dne 3147
intro 3148
intro 3149
gen 3150
mp 3037 3068 3151
mp 3032 2118 2118
intro 3153
intro 3154
mp 3035 3152 3155
intro 3156
dne 3157
* 59 127
* 353 5
* 69 142
= 3161 1
* 5 127
* 1 3163
= 1 3027
= 3027 1
* 1 127
* 3167 5
* 5 142
* 3169 17
= 3170 1
* 1 163
* 5 161
= 3173 59
* 1 142
= 1075 3175
spec 66 127 2118
spec 3176 5 3177
refl 3172
law 3179
subst 3174 163 3163 3178 3180
* 3169 1
* 5 1075
= 3182 3183
spec 86 1 2118
spec 85 127 3185
spec 3184 5 3186
subst 3171 3172 3164 3181 3187
* 1 17
= 3027 3189
spec 3176 1 3177
refl 3160
law 3192
subst 3190 353 3167 3191 3193
subst 3166 3168 3164 3188 3194
subst 3165 3160 3164 3195 3193
* 64 127
* 5 17
* 3198 1
* 5 70
= 3199 3200
spec 85 5 3185
spec 3201 127 3202
= 3161 3175
= 70 3189
spec 66 5 2118
spec 3205 1 3206
refl 3159
law 3208
subst 3204 59 64 3207 3209
subst 3162 3197 3164 3203 3210
subst 3162 3164 3160 3196 3211
= 1 3161
= 184 819
imp 3214 89
all 3215
imp 3216 89
imp 3217 315
all 3218
all 3219
* 1544 5
s 3221
= 1568 3222
imp 3223 89
all 3224
imp 3225 89
* 1 3222
+ 3227 464
= 17 3228
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
imp 3226 3233
imp 3234 89
imp 3235 89
imp 3220 3236
imp 3237 89
imp 3238 89
imp 276 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
+ 608 464
= 3248 142
= 1568 615
imp 3250 89
all 3251
imp 3252 89
imp 3253 1222
= 2531 464
imp 3255 89
all 3256
imp 3257 89
= 2611 786
= 1568 2446
imp 3260 89
all 3261
imp 3262 89
+ 2451 464
= 17 3264
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
imp 3263 3269
imp 3270 89
imp 3271 89
imp 2443 3272
imp 3273 89
imp 3274 89
imp 276 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
* 59 615
= 3284 17
imp 3285 89
imp 1668 3286
imp 3287 89
imp 3288 89
imp 2636 3289
imp 3290 89
imp 3291 89
imp 3283 3292
imp 3293 89
imp 3294 89
imp 3259 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 3258 3309
imp 3310 89
imp 3254 3311
imp 3312 89
= 2522 786
imp 3314 89
all 3315
imp 3316 89
imp 3317 1550
= 2603 608
imp 3319 89
all 3320
imp 3321 89
+ 1701 127
= 3323 819
= 1568 1609
imp 3325 89
all 3326
imp 3327 89
+ 1614 464
= 17 3329
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
imp 3328 3334
imp 3335 89
imp 3336 89
imp 1605 3337
imp 3338 89
imp 3339 89
imp 276 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
all 3346
imp 3347 89
v n16
= 184 3349
imp 3350 89
all 3351
imp 3352 89
imp 3353 315
all 3354
all 3355
s 1598
* 3357 5
s 3358
= 658 3359
imp 3360 89
all 3361
imp 3362 89
* 1 3359
+ 3364 142
= 17 3365
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
imp 3363 3370
imp 3371 89
imp 3372 89
imp 3356 3373
imp 3374 89
imp 3375 89
imp 276 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3384 1674
imp 3385 89
imp 3386 89
imp 3348 3387
imp 3388 89
imp 3389 89
imp 3324 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3322 3404
imp 3405 89
imp 3318 3406
imp 3407 89
+ 615 608
= 3409 464
= 2522 1746
imp 3411 89
all 3412
imp 3413 89
+ 1751 608
= 17 3415
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
imp 3414 3420
imp 3421 89
imp 3422 89
imp 1743 3423
imp 3424 89
imp 3425 89
imp 276 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
= 761 1711
imp 3435 89
all 3436
imp 3437 89
+ 1716 127
= 17 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 3438 3444
imp 3445 89
imp 3446 89
imp 1708 3447
imp 3448 89
imp 3449 89
imp 276 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
* 70 142
= 3459 127
imp 3458 3460
imp 2436 3461
imp 3434 3462
imp 3410 3463
imp 3408 3464
= 464 0
imp 2914 3466
+ 1606 127
= 3468 1558
v n17
= 184 3470
imp 3471 89
all 3472
imp 3473 89
imp 3474 315
all 3475
all 3476
s 1560
* 3478 5
s 3479
= 658 3480
imp 3481 89
all 3482
imp 3483 89
* 1 3480
+ 3485 142
= 17 3486
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
imp 3484 3491
imp 3492 89
imp 3493 89
imp 3477 3494
imp 3495 89
imp 3496 89
imp 276 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
* 59 819
= 3506 17
imp 3507 89
imp 1668 3508
imp 3509 89
imp 3510 89
imp 3505 3511
imp 3512 89
imp 3513 89
imp 1597 3514
imp 3515 89
imp 3516 89
imp 3469 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 2910 3531
imp 3532 89
imp 3467 3533
imp 3534 89
+ 786 615
= 3536 608
= 1545 1711
imp 3538 89
all 3539
imp 3540 89
+ 1716 615
= 17 3542
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 3541 3547
imp 3548 89
imp 3549 89
imp 1708 3550
imp 3551 89
imp 3552 89
imp 276 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
= 2348 142
imp 2970 3562
imp 2471 3563
imp 3561 3564
imp 3537 3565
imp 3535 3566
all 3567
= 608 0
imp 2919 3569
+ 1569 127
= 3571 1701
= 1568 3359
imp 3573 89
all 3574
imp 3575 89
+ 3364 464
= 17 3577
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
imp 3576 3582
imp 3583 89
imp 3584 89
imp 3356 3585
imp 3586 89
imp 3587 89
imp 276 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
v n18
= 184 3597
imp 3598 89
all 3599
imp 3600 89
imp 3601 315
all 3602
all 3603
s 3349
* 3605 5
s 3606
= 658 3607
imp 3608 89
all 3609
imp 3610 89
* 1 3607
+ 3612 142
= 17 3613
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
imp 3611 3618
imp 3619 89
imp 3620 89
imp 3604 3621
imp 3622 89
imp 3623 89
imp 276 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
* 59 1558
= 3633 17
imp 3634 89
imp 1668 3635
imp 3636 89
imp 3637 89
imp 3632 3638
imp 3639 89
imp 3640 89
imp 3596 3641
imp 3642 89
imp 3643 89
imp 3572 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 2979 3658
imp 3659 89
imp 3570 3660
imp 3661 89
+ 819 786
= 3663 615
* 59 608
= 3665 17
imp 3131 3666
imp 1634 3667
imp 2436 3668
imp 3664 3669
imp 3662 3670
all 3671
all 3672
= 2931 1701
imp 3674 89
all 3675
imp 3676 89
= 615 0
imp 3677 3678
= 2987 819
imp 3680 89
all 3681
imp 3682 89
+ 1598 127
= 3684 1606
= 1568 3480
imp 3686 89
all 3687
imp 3688 89
+ 3485 464
= 17 3690
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
imp 3689 3695
imp 3696 89
imp 3697 89
imp 3477 3698
imp 3699 89
imp 3700 89
imp 276 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
v n19
= 184 3710
imp 3711 89
all 3712
imp 3713 89
imp 3714 315
all 3715
all 3716
s 3470
* 3718 5
s 3719
= 658 3720
imp 3721 89
all 3722
imp 3723 89
* 1 3720
+ 3725 142
= 17 3726
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
imp 3724 3731
imp 3732 89
imp 3733 89
imp 3717 3734
imp 3735 89
imp 3736 89
imp 276 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
* 59 1701
= 3746 17
imp 3747 89
imp 1668 3748
imp 3749 89
imp 3750 89
imp 3745 3751
imp 3752 89
imp 3753 89
imp 3709 3754
imp 3755 89
imp 3756 89
imp 3685 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3683 3771
imp 3772 89
imp 3679 3773
imp 3774 89
imp 1668 3285
imp 2636 3776
imp 3283 3777
imp 3259 3778
imp 3775 3779
all 3780
all 3781
all 3782
= 3092 1606
imp 3784 89
all 3785
imp 3786 89
imp 3787 1550
+ 1606 1
= 3789 1558
imp 3790 89
all 3791
imp 3792 89
+ 1560 127
= 3794 1569
= 1568 3607
imp 3796 89
all 3797
imp 3798 89
+ 3612 464
= 17 3800
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
imp 3799 3805
imp 3806 89
imp 3807 89
imp 3604 3808
imp 3809 89
imp 3810 89
imp 276 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
v n20
= 184 3820
imp 3821 89
all 3822
imp 3823 89
imp 3824 315
all 3825
all 3826
s 3597
* 3828 5
s 3829
= 658 3830
imp 3831 89
all 3832
imp 3833 89
* 1 3830
+ 3835 142
= 17 3836
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
imp 3834 3841
imp 3842 89
imp 3843 89
imp 3827 3844
imp 3845 89
imp 3846 89
imp 276 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3855 1674
imp 3856 89
imp 3857 89
imp 3819 3858
imp 3859 89
imp 3860 89
imp 3795 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3793 3875
imp 3876 89
imp 3788 3877
imp 3878 89
imp 3384 1774
imp 3348 3880
imp 3324 3881
imp 3879 3882
all 3883
all 3884
all 3885
all 3886
+ 2444 1
= 3888 608
imp 3889 89
all 3890
imp 3891 89
imp 3892 1550
= 1552 1701
imp 3894 89
all 3895
imp 3896 89
= 1557 1598
= 1568 3720
imp 3899 89
all 3900
imp 3901 89
+ 3725 464
= 17 3903
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
imp 3902 3908
imp 3909 89
imp 3910 89
imp 3717 3911
imp 3912 89
imp 3913 89
imp 276 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3922 1677
imp 3923 89
imp 3924 89
imp 3898 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3897 3939
imp 3940 89
imp 3893 3941
imp 3942 89
= 1699 1558
imp 1597 1775
imp 3944 3945
imp 3943 3946
all 3947
all 3948
all 3949
all 3950
all 3951
spec 1784 142 2118
spec 3952 608 3953
spec 3887 127 3954
spec 3783 464 3955
spec 3673 17 3956
spec 3568 5 3957
spec 3465 1 3958
mp 3313 3959 2118
mp 3249 3960 2118
mp 3247 3961 2118
mp 2044 3962 2118
mp 2850 3963 2118
subst 3213 3159 17 3964 3209
imp 2850 2706
= 2603 464
imp 3967 89
all 3968
imp 3969 89
= 331 786
imp 3971 89
all 3972
imp 3973 89
= 331 819
imp 3975 89
all 3976
imp 3977 89
= 2697 5
imp 3979 89
all 3980
imp 3981 89
imp 868 2975
all 3983
imp 3982 3984
imp 3978 3985
spec 1868 615 2118
spec 3986 142 3987
= 331 260
imp 3989 89
all 3990
imp 3991 89
imp 1390 344
imp 3992 3993
imp 123 344
imp 340 3995
all 3996
spec 140 51 2118
spec 3997 260 3998
spec 3994 615 3999
spec 117 51 2118
mp 3992 4000 4001
mp 2583 2118 2118
intro 4003
intro 4004
mp 2593 2118 4005
intro 4006
dne 4007
mp 2583 4002 4008
mp 3974 3988 4009
mp 3970 4010 2118
spec 3966 17 4011
mp 3247 4012 2118
subst 2706 17 3159 3965 4013
subst 2706 3159 3160 3212 4014
mp 3031 3158 4015
mp 2865 3026 4016
mp 2861 2118 4017
intro 4018
gen 4019
mp 2852 2853 4020
intro 4021
dne 4022
mp 2857 2118 4023
intro 4024
gen 4025
mp 2852 2853 4026
intro 4027
dne 4028
mp 2826 2118 4029
intro 4030
gen 4031
mp 2821 2822 4032
intro 4033
dne 4034
intro 4035
intro 4036
intro 4037
intro 4038
intro 4039
intro 4040
gen 4041
gen 4042
gen 4043
gen 4044
gen 4045
mp 2000 2819 4046
intro 4047
imp 1668 89
all 4049
spec 913 17 2118
= 1075 17
imp 4052 89
all 4053
imp 4054 89
imp 1036 1989
imp 2341 4056
imp 1036 2500
imp 2826 4058
all 4059
spec 1267 127 2118
spec 4060 1 4061
spec 4057 5 4062
= 331 464
imp 4064 89
all 4065
imp 4066 89
= 761 3222
imp 4068 89
all 4069
imp 4070 89
+ 3227 127
= 17 4072
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
imp 4071 4077
imp 4078 89
imp 4079 89
imp 3220 4080
imp 4081 89
imp 4082 89
imp 276 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 4091 1989
imp 4067 4092
spec 1788 127 2118
spec 4093 1 4094
mp 459 4095 2118
mp 1668 4096 2118
mp 2072 4063 4097
= 658 3222
imp 4099 89
all 4100
imp 4101 89
+ 3227 142
= 17 4103
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
imp 4102 4108
imp 4109 89
imp 4110 89
imp 3220 4111
imp 4112 89
imp 4113 89
imp 276 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 1668 1036
imp 4122 4123
imp 4091 1036
imp 1771 4125
all 4126
imp 2044 1857
all 4128
all 4129
imp 2766 4130
spec 1862 127 2118
spec 4131 17 4132
mp 147 4133 2118
spec 4127 1 4134
spec 4124 5 4135
mp 1668 4136 2118
mp 1538 4137 2118
mp 383 4098 4138
mp 4055 2118 4139
intro 4140
gen 4141
mp 4050 4051 4142
intro 4143
dne 4144
intro 4145
gen 4146
intro 4147
intro 4148
gen 4149
gen 4150
mp 1869 4048 4151
intro 4152
+ 819 464
= 184 4154
imp 4155 89
all 4156
imp 4157 89
imp 4158 315
all 4159
all 4160
s 1897
* 4162 5
s 4163
= 658 4164
imp 4165 89
all 4166
imp 4167 89
* 1 4164
+ 4169 142
= 17 4170
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 4168 4175
imp 4176 89
imp 4177 89
imp 4161 4178
imp 4179 89
imp 4180 89
imp 276 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
+ 1558 608
= 184 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 315
all 4195
all 4196
+ 786 142
s 4198
* 4199 5
s 4200
= 761 4201
imp 4202 89
all 4203
imp 4204 89
* 1 4201
+ 4206 127
= 17 4207
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
imp 4205 4212
imp 4213 89
imp 4214 89
imp 4197 4215
imp 4216 89
imp 4217 89
imp 276 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 4226 2072
+ 1701 608
= 184 4228
imp 4229 89
all 4230
imp 4231 89
imp 4232 315
all 4233
all 4234
+ 819 142
s 4236
* 4237 5
s 4238
= 761 4239
imp 4240 89
all 4241
imp 4242 89
* 1 4239
+ 4244 127
= 17 4245
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
imp 4243 4250
imp 4251 89
imp 4252 89
imp 4235 4253
imp 4254 89
imp 4255 89
imp 276 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4264 1989
all 4265
+ 1606 608
= 184 4267
imp 4268 89
all 4269
imp 4270 89
imp 4271 315
all 4272
all 4273
+ 1558 142
s 4275
* 4276 5
s 4277
= 761 4278
imp 4279 89
all 4280
imp 4281 89
* 1 4278
+ 4283 127
= 17 4284
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
imp 4282 4289
imp 4290 89
imp 4291 89
imp 4274 4292
imp 4293 89
imp 4294 89
imp 276 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4303 1013
all 4304
all 4305
imp 2850 4306
spec 1831 142 2118
spec 4307 17 4308
mp 3247 4309 2118
spec 4266 1 4310
spec 4227 5 4311
imp 607 315
all 4313
all 4314
* 398 5
s 4316
= 1568 4317
imp 4318 89
all 4319
imp 4320 89
* 1 4317
+ 4322 464
= 17 4323
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
imp 4321 4328
imp 4329 89
imp 4330 89
imp 4315 4331
imp 4332 89
imp 4333 89
imp 276 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
= 1 571
refl 143
law 4344
subst 4343 143 127 2118 4345
subst 4342 127 143 4346 2118
mp 4189 4312 4347
mp 357 2118 4348
intro 4349
gen 4350
mp 146 2118 4351
intro 4352
dne 4353
intro 4354
intro 4355
gen 4356
gen 4357
intro 4358
gen 4359
gen 4360
mp 1863 4153 4361
intro 4362
+ 786 869
= 184 4364
imp 4365 89
all 4366
imp 4367 89
imp 4368 315
all 4369
all 4370
+ 608 657
s 4372
* 4373 5
s 4374
= 761 4375
imp 4376 89
all 4377
imp 4378 89
* 1 4375
+ 4380 127
= 17 4381
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
imp 4379 4386
imp 4387 89
imp 4388 89
imp 4371 4389
imp 4390 89
imp 4391 89
imp 276 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4400 1013
all 4401
imp 1828 4402
all 4403
+ 615 0
= 184 4405
imp 4406 89
all 4407
imp 4408 89
imp 4409 315
all 4410
all 4411
+ 464 0
s 4413
* 4414 5
s 4415
= 761 4416
imp 4417 89
all 4418
imp 4419 89
* 1 4416
+ 4421 127
= 17 4422
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
imp 4420 4427
imp 4428 89
imp 4429 89
imp 4412 4430
imp 4431 89
imp 4432 89
imp 276 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 1036
all 4442
ind 1828
imp 1185 1013
spec 1329 5 2118
spec 4445 1 4446
= 1568 1643
imp 4448 89
all 4449
imp 4450 89
+ 1648 464
= 17 4452
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 4451 4457
imp 4458 89
imp 4459 89
imp 1641 4460
imp 4461 89
imp 4462 89
imp 276 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 1668 1185
imp 4471 4472
imp 4091 119
imp 4122 4474
all 4475
spec 1542 17 2118
spec 4476 5 4477
spec 4473 1 4478
mp 1538 4479 2118
= 658 4317
imp 4481 89
all 4482
imp 4483 89
+ 4322 142
= 17 4485
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 4484 4490
imp 4491 89
imp 4492 89
imp 4315 4493
imp 4494 89
imp 4495 89
imp 276 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
+ 17 0
add0 17
law 4506
subst 4504 4505 17 4507 2118
mp 1485 4480 4508
mp 119 4447 4509
intro 4510
gen 4511
mp 4443 4444 4512
+ 819 615
= 184 4514
imp 4515 89
all 4516
imp 4517 89
imp 4518 315
all 4519
all 4520
+ 615 464
s 4522
* 4523 5
s 4524
= 761 4525
imp 4526 89
all 4527
imp 4528 89
* 1 4525
+ 4530 127
= 17 4531
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
imp 4529 4536
imp 4537 89
imp 4538 89
imp 4521 4539
imp 4540 89
imp 4541 89
imp 276 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
s 148
* 4551 1
= 5 4552
imp 4553 89
imp 4550 4554
imp 4555 89
imp 4556 89
all 4557
s 1790
= 184 4559
imp 4560 89
all 4561
imp 4562 89
imp 4563 315
all 4564
all 4565
s 1799
* 4567 5
s 4568
= 761 4569
imp 4570 89
all 4571
imp 4572 89
* 1 4569
+ 4574 127
= 17 4575
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
imp 4573 4580
imp 4581 89
imp 4582 89
imp 4566 4583
imp 4584 89
imp 4585 89
imp 276 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
s 4514
= 184 4595
imp 4596 89
all 4597
imp 4598 89
imp 4599 315
all 4600
all 4601
s 4523
* 4603 5
s 4604
= 761 4605
imp 4606 89
all 4607
imp 4608 89
* 1 4605
+ 4610 127
= 17 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 4609 4616
imp 4617 89
imp 4618 89
imp 4602 4619
imp 4620 89
imp 4621 89
imp 276 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
+ 1558 786
= 184 4631
imp 4632 89
all 4633
imp 4634 89
imp 4635 315
all 4636
all 4637
* 4559 5
s 4639
= 761 4640
imp 4641 89
all 4642
imp 4643 89
* 1 4640
+ 4645 127
= 17 4646
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
imp 4644 4651
imp 4652 89
imp 4653 89
imp 4638 4654
imp 4655 89
imp 4656 89
imp 276 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
s 1699
* 4666 1
= 5 4667
imp 4668 89
imp 4665 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4630 4674
spec 1495 150 2118
spec 4675 1 4676
+ 127 6
s 150
+ 142 183
= 4680 1
+ 5 127
+ 51 4682
= 1 4551
= 4551 1
+ 4682 51
+ 17 142
+ 4687 51
= 4688 1
+ 5 2209
+ 17 331
+ 51 25
= 4691 4692
+ 127 8
+ 5 128
= 4694 4695
all 4696
spec 34 5 2118
spec 4697 51 4698
spec 4693 127 4699
+ 127 51
+ 5 4701
+ 142 51
+ 17 4703
= 4704 25
+ 1 142
= 143 4706
spec 15 127 2118
spec 4707 51 4708
refl 4702
law 4710
subst 4705 4701 2209 4709 4711
+ 4687 1
+ 17 143
= 4713 4714
= 174 4694
all 4716
spec 23 5 2118
spec 4717 127 4718
spec 4715 51 4719
subst 4689 4702 4690 4712 4720
subst 4689 4690 4683 4700 4721
s 4682
= 1 4688
+ 4682 0
s 4725
+ 4687 0
s 4727
= 4728 208
add0 4682
law 4730
refl 4726
law 4732
subst 4729 4725 4682 4731 4733
addS 4682 0
law 4735
subst 4689 4726 4723 4734 4736
refl 4686
law 4738
subst 4724 4686 4723 4737 4739
= 4551 208
spec 4707 5 4708
refl 4679
law 4743
subst 4741 150 4682 4742 4744
subst 4685 4723 4686 4740 4745
subst 4685 4686 4683 4722 4746
subst 4684 4679 4683 4747 4744
+ 127 2124
+ 142 2134
= 4750 1
+ 51 150
+ 51 148
= 4753 331
refl 4752
law 4755
subst 4754 150 4682 4742 4756
+ 142 331
+ 51 143
= 4758 4759
+ 464 8
+ 5 1885
= 4761 4762
all 4763
spec 34 127 2118
spec 4764 51 4765
spec 4760 5 4766
subst 4751 4752 4683 4757 4767
= 4680 143
= 183 1
= 25 42
spec 15 5 2118
spec 4771 51 4772
+ 17 51
= 1 4774
= 4774 1
s 4505
= 4777 208
add0 5
law 4779
refl 2174
law 4781
subst 4778 2173 5 4780 4782
addS 5 0
law 4784
subst 4776 2174 6 4783 4785
refl 2168
law 4787
subst 4775 2168 6 4786 4788
subst 4770 2168 2124 4773 4789
refl 4678
law 4791
subst 4769 6 2124 4790 4792
subst 4681 4749 4683 4768 4793
subst 4681 4683 4679 4748 4794
subst 4504 4678 4679 4795 2118
mp 4594 4677 4796
refl 5
law 4798
subst 965 5 4552 2118 4799
* 1 4551
* 5 4666
= 4802 1
+ 3189 3175
+ 1 4804
* 4666 5
= 1 4806
= 4806 1
+ 51 4687
* 4809 1
+ 127 464
+ 51 4811
* 4812 5
= 4813 1
* 4687 1
+ 55 4815
* 4811 5
+ 262 4817
= 4818 1
+ 1 4815
+ 5 4817
= 4821 8
= 4817 1
+ 70 1075
+ 163 1040
= 4825 1
+ 3189 1075
+ 3163 1040
+ 3163 1
= 4828 4829
* 1 464
= 1042 4831
spec 66 142 2118
spec 4832 1 4833
refl 4827
law 4835
subst 4830 1075 3175 4834 4836
+ 1 1040
= 4825 4838
= 353 3167
spec 66 17 2118
spec 4840 1 4841
refl 4824
law 4843
subst 4839 70 3189 4842 4844
subst 4826 4827 4804 4837 4845
* 4811 1
+ 353 1042
= 4847 4848
* 2231 1
+ 1075 59
= 4850 4851
all 4852
spec 80 17 2118
spec 4853 142 4854
spec 4849 1 4855
subst 4823 4824 4804 4846 4856
refl 4820
law 4858
subst 4822 4815 4804 4857 4859
+ 1 4817
= 4818 4861
spec 56 1 2118
refl 4816
law 4864
subst 4862 55 1 4863 4865
subst 4819 4820 4805 4860 4866
* 4812 1
+ 55 4847
= 4868 4869
* 2124 1
+ 55 59
= 4871 4872
all 4873
spec 80 51 2118
spec 4874 4687 4875
spec 4870 1 4876
subst 4814 4816 4805 4867 4877
= 4806 64
= 4666 1
+ 4811 51
= 4881 1
+ 51 142
+ 17 4883
+ 127 331
+ 51 128
= 4885 4886
+ 142 8
+ 5 143
= 4888 4889
all 4890
spec 34 17 2118
spec 4891 51 4892
spec 4887 142 4893
+ 464 51
+ 127 4895
= 4896 128
+ 1 464
= 1885 4898
spec 15 142 2118
spec 4899 51 4900
refl 4704
law 4902
subst 4897 4703 4883 4901 4903
+ 4811 1
+ 127 1885
= 4905 4906
+ 2231 1
= 4908 4888
all 4909
spec 23 17 2118
spec 4910 142 4911
spec 4907 51 4912
subst 4882 4704 4884 4904 4913
subst 4882 4884 4809 4894 4914
s 4687
= 1 4881
+ 4811 0
s 4918
= 4919 208
add0 4687
law 4921
refl 4728
law 4923
subst 4920 4727 4687 4922 4924
addS 4687 0
law 4926
subst 4882 4728 4916 4925 4927
refl 4688
law 4929
subst 4917 4688 4916 4928 4930
= 4666 208
spec 4899 17 4900
refl 4551
law 4934
subst 4932 148 4687 4933 4935
subst 4880 4916 4688 4931 4936
subst 4880 4688 4809 4915 4937
refl 4552
law 4939
subst 4879 4551 4809 4938 4940
subst 4808 4810 4805 4878 4941
subst 4807 4552 4805 4942 4940
* 1 4809
* 5 4812
= 4945 1
* 1 4687
+ 52 4947
* 5 51
* 5 4811
+ 4949 4950
= 4951 1
+ 1 4947
+ 5 4950
= 4954 8
* 5 128
+ 3163 59
= 4956 4957
spec 74 1 2118
spec 73 17 4959
spec 4958 142 4960
refl 4953
law 4962
subst 4955 4947 4804 4961 4963
+ 1 4950
= 4951 4965
spec 53 1 2118
refl 4948
law 4968
subst 4966 52 1 4967 4969
subst 4952 4953 4805 4964 4970
* 5 331
+ 4949 59
= 4972 4973
spec 73 51 4959
spec 4974 4687 4975
subst 4946 4948 4805 4971 4976
= 4802 59
refl 4801
law 4979
subst 4978 4551 4809 4938 4980
subst 4803 4944 4805 4977 4981
subst 4803 4805 4552 4943 4982
= 1042 69
imp 4984 89
all 4985
imp 4986 89
imp 2341 4987
= 2496 69
imp 4989 89
all 4990
imp 4991 89
imp 2826 4992
all 4993
spec 364 127 2118
spec 4994 1 4995
spec 4988 4551 4996
imp 4665 1989
spec 4998 1 2118
mp 4550 4999 2118
mp 2072 4997 5000
subst 1989 4801 4552 4983 5001
subst 1989 4552 5 4800 5002
intro 5003
mp 4553 2118 2118
intro 5005
intro 5006
mp 4555 2118 5007
intro 5008
dne 5009
mp 4553 5004 5010
intro 5011
mp 4550 2118 2118
intro 5013
intro 5014
mp 4555 2118 5015
intro 5016
dne 5017
mp 4550 5012 5018
intro 5019
mp 4556 5020 2118
mp 4055 2118 5021
intro 5022
gen 5023
mp 4558 4797 5024
intro 5025
dne 5026
intro 5027
gen 5028
intro 5029
gen 5030
mp 4404 4513 5031
intro 5032
gen 5033
gen 5034
mp 1832 4363 5035
intro 5036
= 17 208
imp 5038 89
all 5039
spec 437 5 2118
mp 340 5041 2118
= 17 58
imp 5043 89
imp 868 5044
imp 5045 89
imp 5046 89
all 5047
= 184 659
imp 5049 89
all 5050
imp 5051 89
imp 5052 315
all 5053
all 5054
s 398
* 5056 5
s 5057
= 658 5058
imp 5059 89
all 5060
imp 5061 89
* 1 5058
+ 5063 142
= 17 5064
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
imp 5062 5069
imp 5070 89
imp 5071 89
imp 5055 5072
imp 5073 89
imp 5074 89
imp 276 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
spec 1495 1 2118
spec 1494 5 5084
subst 4342 17 208 2118 2118
mp 5083 5085 5086
spec 1098 1 2118
= 1073 1
refl 17
law 5090
subst 945 17 58 2118 5091
= 1073 64
refl 353
law 5094
subst 5093 127 6 2118 5095
subst 5089 58 17 5092 5096
mp 354 5088 5097
intro 5098
intro 5099
mp 5043 2118 2118
intro 5101
intro 5102
mp 5045 2118 5103
intro 5104
dne 5105
mp 5043 5100 5106
intro 5107
mp 868 2118 2118
intro 5109
intro 5110
mp 5045 2118 5111
intro 5112
dne 5113
mp 868 5108 5114
intro 5115
mp 5046 5116 2118
mp 1100 2118 5117
intro 5118
gen 5119
mp 5048 5087 5120
intro 5121
dne 5122
mp 357 2118 5123
intro 5124
gen 5125
mp 5040 5042 5126
intro 5127
dne 5128
intro 5129
intro 5130
gen 5131
gen 5132
mp 1789 5037 5133
intro 5134
mp 1695 2118 2118
intro 5136
intro 5137
mp 1697 2118 5138
intro 5139
dne 5140
spec 1554 127 2118
mp 1700 5142 2118
intro 5143
mp 1556 5141 5144
* 69 464
= 5146 127
* 448 608
= 5148 142
* 1169 615
= 5150 464
* 464 142
* 5152 786
= 5153 608
* 608 464
* 5155 819
= 5156 1
= 2931 1572
imp 5158 89
all 5159
imp 5160 89
+ 1577 819
= 17 5162
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
imp 5161 5167
imp 5168 89
imp 5169 89
imp 1567 5170
imp 5171 89
imp 5172 89
imp 276 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
= 3092 3359
imp 5182 89
all 5183
imp 5184 89
+ 3364 1558
= 17 5186
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
imp 5185 5191
imp 5192 89
imp 5193 89
imp 3356 5194
imp 5195 89
imp 5196 89
imp 276 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
= 761 3359
imp 5206 89
all 5207
imp 5208 89
+ 3364 127
= 17 5210
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
imp 5209 5215
imp 5216 89
imp 5217 89
imp 3356 5218
imp 5219 89
imp 5220 89
imp 276 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
= 615 1
imp 5229 5230
imp 5205 5231
= 761 3480
imp 5233 89
all 5234
imp 5235 89
+ 3485 127
= 17 5237
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
imp 5236 5242
imp 5243 89
imp 5244 89
imp 3477 5245
imp 5246 89
imp 5247 89
imp 276 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 5256 119
imp 3505 5257
all 5258
spec 1542 1558 2118
spec 5259 608 5260
spec 5232 17 5261
mp 5181 5262 2118
mp 1597 5263 2118
refl 608
law 5265
subst 2515 608 17 5264 5266
* 4831 819
= 5268 127
= 2915 1609
imp 5270 89
all 5271
imp 5272 89
+ 1614 786
= 17 5274
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
imp 5273 5279
imp 5280 89
imp 5281 89
imp 1605 5282
imp 5283 89
imp 5284 89
imp 276 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
= 761 1572
imp 5294 89
all 5295
imp 5296 89
+ 1577 127
= 17 5298
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
imp 5297 5303
imp 5304 89
imp 5305 89
imp 1567 5306
imp 5307 89
imp 5308 89
imp 276 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
= 608 1
imp 5317 5318
imp 5181 5319
imp 5229 119
imp 3384 5321
all 5322
spec 1542 819 2118
spec 5323 464 5324
spec 5320 5 5325
mp 5293 5326 2118
mp 1634 5327 2118
refl 464
law 5329
subst 2390 464 5 5328 5330
* 70 819
= 5332 127
= 1545 1932
imp 5334 89
all 5335
imp 5336 89
+ 1937 615
= 17 5338
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
imp 5337 5343
imp 5344 89
imp 5345 89
imp 1929 5346
imp 5347 89
imp 5348 89
imp 276 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
= 2915 2446
imp 5358 89
all 5359
imp 5360 89
+ 2451 786
= 17 5362
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
imp 5361 5367
imp 5368 89
imp 5369 89
imp 2443 5370
imp 5371 89
imp 5372 89
imp 276 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
= 464 1
imp 3131 5382
imp 5381 5383
= 761 1609
imp 5385 89
all 5386
imp 5387 89
+ 1614 127
= 17 5389
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
imp 5388 5394
imp 5395 89
imp 5396 89
imp 1605 5397
imp 5398 89
imp 5399 89
imp 276 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 5408 119
imp 1634 5409
all 5410
spec 1542 615 2118
spec 5411 142 5412
spec 5384 1 5413
mp 5357 5414 2118
= 1557 4514
+ 1 786
= 4706 5417
= 142 786
imp 5418 5419
= 4898 13
= 464 5
imp 5421 5422
all 5423
spec 46 127 2118
spec 5424 615 5425
spec 5420 819 5426
= 4275 1
= 1 4631
refl 4514
law 5430
subst 5429 4514 1558 2118 5431
subst 5428 1558 4514 5432 2118
mp 5416 5427 5433
subst 4504 127 615 5434 2118
mp 2970 5415 5435
refl 142
law 5437
subst 1874 142 1 5436 5438
subst 5333 1 142 5439 2118
subst 5269 5 464 5331 5440
subst 5157 17 608 5267 5441
intro 5442
mp 1670 2118 2118
intro 5444
intro 5445
mp 1672 2118 5446
intro 5447
dne 5448
mp 1670 5443 5449
intro 5450
mp 1668 2118 2118
intro 5452
intro 5453
mp 1672 2118 5454
intro 5455
dne 5456
mp 1668 5451 5457
intro 5458
mp 1673 2118 2118
intro 5460
intro 5461
mp 1675 2118 5462
intro 5463
dne 5464
mp 1673 5459 5465
intro 5466
mp 1634 2118 2118
intro 5468
intro 5469
mp 1675 2118 5470
intro 5471
dne 5472
mp 1634 5467 5473
intro 5474
mp 1676 2118 2118
intro 5476
intro 5477
mp 1678 2118 5478
intro 5479
dne 5480
mp 1676 5475 5481
intro 5482
mp 1597 2118 2118
intro 5484
intro 5485
mp 1678 2118 5486
intro 5487
dne 5488
mp 1597 5483 5489
intro 5490
mp 1679 2118 2118
intro 5492
intro 5493
mp 1681 2118 5494
intro 5495
dne 5496
mp 1679 5491 5497
intro 5498
mp 1559 2118 2118
intro 5500
intro 5501
mp 1681 2118 5502
intro 5503
dne 5504
mp 1559 5499 5505
intro 5506
mp 1682 5507 2118
mp 5154 2118 5508
intro 5509
gen 5510
mp 1684 2118 5511
intro 5512
dne 5513
mp 5151 2118 5514
intro 5515
gen 5516
mp 1687 2118 5517
intro 5518
dne 5519
mp 5149 2118 5520
intro 5521
gen 5522
mp 1690 2118 5523
intro 5524
dne 5525
mp 5147 2118 5526
intro 5527
gen 5528
mp 1693 5145 5529
intro 5530
dne 5531
intro 5532
intro 5533
intro 5534
intro 5535
intro 5536
gen 5537
gen 5538
gen 5539
gen 5540
gen 5541
gen 5542
gen 5543
mp 1785 5135 5544
intro 5545
= 184 1544
imp 5547 89
all 5548
imp 5549 89
imp 5550 315
all 5551
all 5552
s 659
* 5554 5
s 5555
= 658 5556
imp 5557 89
all 5558
imp 5559 89
* 1 5556
+ 5561 142
= 17 5562
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
imp 5560 5567
imp 5568 89
imp 5569 89
imp 5553 5570
imp 5571 89
imp 5572 89
imp 276 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
= 761 5556
imp 5582 89
all 5583
imp 5584 89
+ 5561 127
= 17 5586
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
imp 5585 5591
imp 5592 89
imp 5593 89
imp 5553 5594
imp 5595 89
imp 5596 89
imp 276 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 5605 119
imp 5581 5606
all 5607
all 5608
imp 1542 5609
all 5610
= 658 263
imp 5612 89
all 5613
imp 5614 89
+ 268 142
= 17 5616
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
imp 5615 5621
imp 5622 89
imp 5623 89
imp 318 5624
imp 5625 89
imp 5626 89
imp 276 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 1425 119
imp 5635 5636
all 5637
all 5638
ind 1542
spec 1426 1 2118
mp 1425 5641 2118
refl 1
law 5643
subst 1392 1 51 5642 5644
spec 1426 5 2118
mp 5635 5646 2118
subst 1185 51 1 5645 5647
intro 5648
intro 5649
gen 5650
gen 5651
mp 5639 5640 5652
= 17 403
imp 5654 89
imp 1668 5655
imp 5656 89
imp 5657 89
all 5658
= 184 1744
imp 5660 89
all 5661
imp 5662 89
imp 5663 315
all 5664
all 5665
s 869
* 5667 5
s 5668
= 761 5669
imp 5670 89
all 5671
imp 5672 89
* 1 5669
+ 5674 127
= 17 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 5673 5680
imp 5681 89
imp 5682 89
imp 5666 5683
imp 5684 89
imp 5685 89
imp 276 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
= 5 667
imp 5695 89
imp 4091 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5694 5701
spec 1495 17 2118
spec 5702 5 5703
mp 5581 5704 2118
= 17 667
imp 5706 89
imp 4091 5707
imp 5708 89
imp 5709 89
all 5710
= 658 5669
imp 5712 89
all 5713
imp 5714 89
+ 5674 142
= 17 5716
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
imp 5715 5721
imp 5722 89
imp 5723 89
imp 5666 5724
imp 5725 89
imp 5726 89
imp 276 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
= 184 1709
imp 5736 89
all 5737
imp 5738 89
imp 5739 315
all 5740
all 5741
s 1544
* 5743 5
s 5744
= 761 5745
imp 5746 89
all 5747
imp 5748 89
* 1 5745
+ 5750 127
= 17 5751
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
imp 5749 5756
imp 5757 89
imp 5758 89
imp 5742 5759
imp 5760 89
imp 5761 89
imp 276 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
* 659 1
= 5 5771
imp 5772 89
imp 2850 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
imp 5770 5778
spec 1495 127 2118
spec 5779 5 5780
mp 5735 5781 2118
= 127 17
= 142 1
* 659 17
= 5785 1
mp 5706 2118 2118
intro 5787
intro 5788
mp 5708 2118 5789
intro 5790
dne 5791
subst 945 17 667 5792 5091
= 5785 5771
imp 2850 1185
imp 1922 5795
imp 3458 119
imp 2044 5797
all 5798
spec 5799 5 2118
spec 5796 1 5800
= 127 664
imp 5802 89
imp 4122 5803
mp 4122 2118 2118
intro 5805
intro 5806
mp 5804 2118 5807
intro 5808
dne 5809
mp 4122 5801 5810
mp 4091 2118 2118
intro 5812
intro 5813
mp 5708 2118 5814
intro 5815
dne 5816
mp 4091 5811 5817
refl 664
law 5819
subst 5794 5 1 5818 5820
subst 5786 667 17 5793 5821
mp 5802 2118 2118
intro 5823
intro 5824
mp 5804 2118 5825
intro 5826
dne 5827
subst 5784 664 17 5822 5828
mp 5783 2118 5829
intro 5830
gen 5831
mp 5711 5782 5832
intro 5833
dne 5834
mp 37 2118 5835
intro 5836
gen 5837
mp 5659 5705 5838
intro 5839
dne 5840
intro 5841
intro 5842
gen 5843
gen 5844
intro 5845
gen 5846
mp 5611 5653 5847
mp 1543 5546 5848
intro 5849
= 128 183
imp 5851 89
all 5852
imp 5853 89
imp 1013 5854
imp 1451 5855
all 5856
imp 1511 5857
all 5858
= 25 0
imp 5860 89
all 5861
imp 5862 89
imp 1036 5863
imp 1425 5864
all 5865
ind 1511
= 70 51
imp 5868 89
all 5869
imp 5870 89
spec 1400 5 2118
mp 2097 5872 2118
subst 1013 1 51 5642 2118
mp 5871 5873 5874
intro 5875
dne 5876
intro 5877
intro 5878
gen 5879
mp 5866 5867 5880
= 5 403
imp 5882 89
imp 1668 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 5605 5888
spec 1495 5 2118
spec 5889 1 5890
mp 1451 5891 2118
= 143 398
imp 5893 89
all 5894
imp 5895 89
= 1075 398
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
imp 731 2766
imp 2410 5902
spec 2775 17 2776
spec 5903 183 5904
imp 1989 2410
imp 1668 5906
spec 5907 1 2118
mp 1485 5908 2118
= 1075 4316
imp 5910 89
all 5911
imp 5912 89
imp 5913 2072
imp 2072 5913
imp 5915 89
imp 5914 5916
= 59 657
imp 5918 89
all 5919
imp 5920 89
imp 5921 1331
imp 468 5922
all 5923
= 59 659
imp 5925 89
all 5926
imp 5927 89
imp 5928 1331
imp 383 5929
all 5930
* 657 17
= 59 5932
imp 5933 89
all 5934
imp 5935 89
imp 5936 383
imp 383 5936
imp 5938 89
imp 5937 5939
imp 5940 89
imp 5931 5941
= 59 869
imp 5943 89
all 5944
imp 5945 89
imp 5946 1331
imp 383 5947
all 5948
= 59 5785
imp 5950 89
all 5951
imp 5952 89
imp 5953 383
imp 383 5953
imp 5955 89
imp 5954 5956
imp 5957 89
imp 5949 5958
all 5959
spec 1507 183 2118
spec 5960 1 5961
spec 5942 127 5962
= 1042 657
imp 5964 89
all 5965
imp 5966 89
mp 1877 2118 2118
intro 5968
intro 5969
mp 1879 2118 5970
intro 5971
dne 5972
spec 1876 1 5973
mp 468 5974 2118
mp 1391 5975 2118
subst 5928 1 142 5976 2118
mp 5967 2118 5977
intro 5978
dne 5979
intro 5980
intro 5981
gen 5982
mp 5924 5963 5983
mp 5914 2118 2118
intro 5985
intro 5986
mp 5917 5984 5987
intro 5988
dne 5989
subst 1989 5 1486 2118 2118
mp 5913 5990 5991
mp 2072 5909 5992
mp 147 5905 5993
spec 117 17 2118
mp 2286 5994 5995
mp 5896 2118 5996
intro 5997
= 183 0
imp 5999 89
imp 207 2766
imp 1989 6001
spec 1373 127 2118
spec 6002 183 6003
mp 5900 6004 2118
nz 17
law 6006
mp 6000 6005 6007
mp 5896 2118 6008
intro 6009
mp 5901 5998 6010
intro 6011
dne 6012
intro 6013
mp 1487 2118 2118
intro 6015
intro 6016
mp 1489 2118 6017
intro 6018
dne 6019
mp 1487 6014 6020
intro 6021
mp 1485 2118 2118
intro 6023
intro 6024
mp 1489 2118 6025
intro 6026
dne 6027
mp 1485 6022 6028
intro 6029
mp 1490 6030 2118
mp 5896 2118 6031
intro 6032
gen 6033
mp 1492 5892 6034
intro 6035
dne 6036
intro 6037
intro 6038
gen 6039
intro 6040
gen 6041
mp 5859 5881 6042
intro 6043
gen 6044
mp 1514 5850 6045
intro 6046
imp 1319 383
imp 383 1319
imp 6049 89
imp 6048 6050
imp 468 1331
imp 383 6052
all 6053
* 127 142
= 59 6055
imp 6056 89
all 6057
imp 6058 89
imp 6059 512
imp 512 6059
imp 6061 89
imp 6060 6062
imp 6063 89
imp 6054 6064
= 59 161
imp 6066 89
all 6067
imp 6068 89
imp 6069 593
imp 593 6069
imp 6071 89
imp 6070 6072
imp 6073 89
imp 1357 6074
all 6075
spec 1369 5 2118
spec 6076 17 6077
spec 6065 1 6078
mp 1499 6079 2118
mp 6048 2118 2118
intro 6081
intro 6082
mp 6051 6080 6083
intro 6084
dne 6085
spec 4840 5 4841
subst 1036 69 3198 6087 2118
mp 1319 6086 6088
intro 6089
mp 1500 2118 6090
= 1 448
refl 69
law 6093
subst 6092 69 3198 6087 6094
= 70 127
imp 6096 89
all 6097
imp 6098 89
= 70 163
imp 6100 89
all 6101
imp 6102 89
imp 6099 6103
spec 364 1 2118
spec 363 5 6105
spec 6104 17 6106
mp 383 6107 2118
subst 1036 3198 69 6095 6108
intro 6109
mp 1501 6091 6110
intro 6111
intro 6112
gen 6113
gen 6114
gen 6115
mp 1508 6047 6116
intro 6117
imp 5659 89
= 127 667
imp 6120 89
imp 4091 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
s 5785
= 7 6127
imp 6128 89
all 6129
imp 6130 89
* 1 6127
+ 6132 5
= 127 6133
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
imp 6131 6138
imp 6139 89
imp 6140 89
all 6141
= 464 288
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
imp 286 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
all 6152
spec 435 5 2118
spec 6153 1 6154
spec 433 127 6155
= 142 5771
imp 6157 89
imp 2850 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
spec 6161 1 2118
= 142 269
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
imp 267 6169
imp 6170 89
= 608 288
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
imp 286 6176
imp 6177 89
= 608 307
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
imp 305 6183
imp 6184 89
imp 6178 6185
imp 1638 6186
all 6187
all 6188
= 184 1643
imp 6190 89
all 6191
imp 6192 89
+ 1648 17
= 142 6194
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
imp 6193 6199
imp 6200 89
imp 6201 89
imp 6189 6202
imp 6203 89
imp 6204 89
imp 6171 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
spec 4089 17 2118
* 51 17
s 6212
= 261 6213
imp 6214 89
all 6215
imp 6216 89
* 1 6213
+ 6218 51
= 127 6219
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
imp 6217 6224
imp 6225 89
* 299 142
s 6227
= 298 6228
imp 6229 89
all 6230
imp 6231 89
* 1 6228
+ 6233 296
= 464 6234
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
imp 6232 6239
imp 6240 89
imp 843 6241
imp 1455 6242
all 6243
all 6244
imp 6245 6141
imp 6246 89
imp 6247 89
imp 6226 6248
imp 6249 89
spec 6208 5 2118
mp 6226 2118 2118
= 761 1744
imp 6253 89
all 6254
imp 6255 89
= 7 480
imp 6257 89
all 6258
imp 6259 89
* 1 480
+ 6261 5
= 608 6262
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
imp 6260 6267
imp 6268 89
+ 4317 1
* 5056 464
s 6271
= 6270 6272
imp 6273 89
all 6274
imp 6275 89
* 1 6272
+ 6277 4316
= 608 6278
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
imp 6276 6283
imp 6284 89
imp 6269 6285
imp 6256 6286
* 299 608
s 6288
= 298 6289
imp 6290 89
all 6291
imp 6292 89
* 1 6289
+ 6294 296
= 615 6295
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
imp 6293 6300
imp 6301 89
imp 624 6302
imp 5739 6303
all 6304
spec 6305 5 2118
spec 6287 1 6306
= 2531 1544
imp 6308 89
all 6309
imp 6310 89
= 2603 5
imp 6312 89
all 6313
imp 6314 89
imp 6315 2153
imp 2602 6316
= 658 17
imp 6318 89
all 6319
imp 6320 89
= 658 5
imp 6322 89
all 6323
imp 6324 89
imp 123 6325
imp 6321 6326
all 6327
spec 140 6 2118
spec 6328 608 6329
spec 6317 869 6330
mp 1455 6331 2118
spec 117 608 2118
mp 6311 6332 6333
mp 5550 6307 6334
mp 843 6335 2118
intro 6336
intro 6337
gen 6338
gen 6339
mp 6245 2118 6340
mp 6140 6341 2118
intro 6342
mp 6247 6252 6343
intro 6344
mp 6250 6251 6345
intro 6346
mp 6210 6211 6347
intro 6348
mp 4091 2118 6349
+ 1460 1
* 5554 17
s 6352
= 6351 6353
imp 6354 89
all 6355
imp 6356 89
* 1 6353
+ 6358 1459
= 127 6359
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
imp 6357 6364
imp 6365 89
= 658 6353
imp 6367 89
all 6368
imp 6369 89
+ 6358 142
= 127 6371
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 6370 6376
imp 6377 89
* 5667 127
s 6379
= 1568 6380
imp 6381 89
all 6382
imp 6383 89
* 1 6380
+ 6385 464
= 142 6386
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
imp 6384 6391
imp 6392 89
= 7 6380
imp 6394 89
all 6395
imp 6396 89
+ 6385 5
= 142 6398
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
imp 6397 6403
imp 6404 89
imp 6405 5784
imp 6393 6406
* 5743 142
s 6408
= 184 6409
imp 6410 89
all 6411
imp 6412 89
* 1 6409
+ 6414 17
= 464 6415
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
imp 6413 6420
imp 6421 89
= 7 6409
imp 6423 89
all 6424
imp 6425 89
+ 6414 5
= 464 6427
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
imp 6426 6432
imp 6433 89
imp 6434 119
imp 6422 6435
all 6436
= 184 480
imp 6438 89
all 6439
imp 6440 89
+ 6261 17
= 608 6442
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
imp 6441 6447
imp 6448 89
imp 6269 119
imp 6449 6450
all 6451
all 6452
= 615 558
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
imp 556 6458
imp 6459 89
= 615 713
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
imp 712 6465
imp 6466 89
imp 6467 119
imp 6460 6468
all 6469
all 6470
all 6471
spec 726 17 2118
spec 6472 5 6473
spec 6453 657 6474
spec 6437 127 6475
spec 6407 667 6476
mp 6378 6477 2118
= 1568 659
imp 6479 89
all 6480
imp 6481 89
= 2522 869
imp 6483 89
all 6484
imp 6485 89
* 869 127
s 6487
= 7 6488
imp 6489 89
all 6490
imp 6491 89
* 1 6488
+ 6493 5
= 142 6494
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
imp 6492 6499
imp 6500 89
+ 1643 1
= 6502 6380
imp 6503 89
all 6504
imp 6505 89
+ 6385 1642
= 142 6507
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
imp 6506 6512
imp 6513 89
imp 6501 6514
imp 6486 6515
imp 5550 6242
all 6517
spec 6518 142 2118
spec 6516 1 6519
spec 107 657 2118
mp 6482 6520 6521
mp 6140 6522 2118
mp 6366 6478 6523
mp 6120 6350 6524
intro 6525
mp 6123 6164 6526
intro 6527
mp 6163 2118 6528
intro 6529
gen 6530
mp 6142 6156 6531
intro 6532
dne 6533
intro 6534
mp 1439 2118 2118
intro 6536
intro 6537
mp 1441 2118 6538
intro 6539
dne 6540
mp 1439 6535 6541
intro 6542
mp 876 2118 2118
intro 6544
intro 6545
mp 1441 2118 6546
intro 6547
dne 6548
mp 876 6543 6549
intro 6550
mp 1442 2118 2118
intro 6552
intro 6553
mp 1444 2118 6554
intro 6555
dne 6556
mp 1442 6551 6557
intro 6558
mp 276 2118 2118
intro 6560
intro 6561
mp 1444 2118 6562
intro 6563
dne 6564
mp 276 6559 6565
intro 6566
mp 1445 6567 2118
mp 6126 2118 6568
intro 6569
gen 6570
mp 1447 2118 6571
intro 6572
dne 6573
mp 6119 2118 6574
intro 6575
gen 6576
mp 1450 2118 6577
intro 6578
dne 6579
intro 6580
gen 6581
gen 6582
mp 1496 6118 6583
intro 6584
= 5 51
= 17 51
= 658 6213
imp 6588 89
all 6589
imp 6590 89
+ 6218 142
= 127 6592
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
imp 6591 6597
imp 6598 89
= 7 6213
imp 6600 89
all 6601
imp 6602 89
+ 6218 5
= 127 6604
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
imp 6603 6609
imp 6610 89
= 127 1
imp 6611 6612
imp 6599 6613
* 51 127
s 6615
= 184 6616
imp 6617 89
all 6618
imp 6619 89
* 1 6616
+ 6621 17
= 142 6622
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
imp 6620 6627
imp 6628 89
= 7 6616
imp 6630 89
all 6631
imp 6632 89
+ 6621 5
= 142 6634
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
imp 6633 6639
imp 6640 89
imp 6641 119
imp 6629 6642
all 6643
= 608 558
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
imp 556 6649
imp 6650 89
= 608 713
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
imp 712 6656
imp 6657 89
imp 6658 119
imp 6651 6659
all 6660
all 6661
all 6662
spec 726 5 2118
spec 6663 1 6664
spec 724 0 6665
spec 6644 17 6666
spec 6614 51 6667
mp 1413 6668 2118
mp 276 6669 2118
intro 6670
mp 1413 2118 2118
intro 6672
intro 6673
mp 1415 2118 6674
intro 6675
dne 6676
mp 1413 6671 6677
intro 6678
mp 318 2118 2118
intro 6680
intro 6681
mp 1415 2118 6682
intro 6683
dne 6684
mp 318 6679 6685
intro 6686
mp 1416 2118 2118
intro 6688
intro 6689
mp 1418 2118 6690
intro 6691
dne 6692
mp 1416 6687 6693
intro 6694
mp 1418 2118 6562
intro 6696
dne 6697
mp 276 6695 6698
intro 6699
mp 1419 6700 2118
mp 6587 2118 6701
intro 6702
gen 6703
mp 1421 2118 6704
intro 6705
dne 6706
mp 6586 2118 6707
intro 6708
gen 6709
mp 1424 2118 6710
intro 6711
dne 6712
intro 6713
gen 6714
mp 1427 6585 6715
intro 6716
= 51 1
imp 6718 89
imp 1390 6719
spec 204 51 2118
spec 6720 1 6721
mp 1390 2118 2118
intro 6723
intro 6724
mp 1397 2118 6725
intro 6726
dne 6727
mp 1390 6722 6728
subst 1392 1 51 2118 5644
mp 6718 6729 6730
intro 6731
spec 1385 1 2118
mp 1342 6733 2118
mp 1331 6732 6734
intro 6735
intro 6736
gen 6737
mp 1401 6717 6738
intro 6739
spec 1383 1 2118
spec 1382 51 6741
mp 1342 6742 2118
spec 97 1 2118
mp 97 6743 6744
intro 6745
gen 6746
mp 1386 6740 6747
intro 6748
imp 964 89
imp 379 1185
imp 136 6751
spec 229 5 2118
spec 6752 1 6753
imp 207 136
imp 1013 6755
spec 1373 5 2118
spec 6756 1 6757
mp 1036 6758 2118
mp 207 6759 2118
mp 123 6754 6760
spec 1373 1 2118
spec 1372 5 6762
mp 383 6763 2118
mp 6750 6764 2118
mp 219 6761 6765
mp 119 2118 6766
intro 6767
subst 965 5 0 2118 4799
subst 119 0 5 6769 2118
intro 6770
= 48 17
imp 6772 89
all 6773
imp 6774 89
spec 1379 5 2118
subst 512 1 0 2118 2118
mp 6775 6776 6777
mp 964 6771 6778
subst 1392 1 5 6779 5644
mp 119 2118 6780
intro 6781
mp 207 6768 6782
intro 6783
dne 6784
mp 119 2118 6785
intro 6786
subst 1392 1 0 2118 5644
subst 1185 0 1 6788 2118
intro 6789
spec 1379 1 2118
subst 383 5 0 2118 2118
mp 1378 6791 6792
mp 206 6790 6793
mp 119 2118 6794
intro 6795
mp 6750 6787 6796
intro 6797
dne 6798
intro 6799
intro 6800
gen 6801
gen 6802
mp 1384 6749 6803
intro 6804
spec 49 1 2118
* 0 5
= 1 6807
refl 48
law 6809
subst 6808 48 5 2118 6810
subst 1185 48 0 6806 6811
mp 964 2118 6812
intro 6813
gen 6814
mp 1377 2118 6815
intro 6816
dne 6817
intro 6818
gen 6819
mp 1380 6805 6820
intro 6821
+ 163 1
= 6823 17
imp 6824 89
all 6825
imp 6826 89
= 128 163
imp 6828 89
all 6829
imp 6830 89
= 143 161
imp 6832 89
all 6833
imp 6834 89
= 162 5
imp 6836 89
all 6837
imp 6838 89
imp 6839 731
imp 6835 6840
imp 123 2766
imp 1889 6842
all 6843
spec 140 17 2118
spec 6844 70 6845
spec 6841 5 6846
= 143 1073
imp 6848 89
all 6849
imp 6850 89
imp 344 6851
spec 374 17 2118
spec 6852 1 6853
spec 2254 1 2255
spec 112 1 2118
mp 112 6855 6856
subst 206 0 1 2118 2260
mp 206 2118 6858
intro 6859
mp 2252 6857 6860
mp 344 6854 6861
mp 6831 6847 6862
= 163 1
imp 6864 6839
spec 125 70 2118
spec 6865 5 6866
mp 1033 6867 2118
mp 6827 6863 6868
intro 6869
* 17 0
mul0 17
law 6872
= 163 353
refl 70
law 6875
subst 6874 1 0 2118 6876
subst 6864 6871 0 6873 6877
= 1 163
subst 6879 70 5 2118 6876
subst 1185 70 0 6878 6880
mp 964 2118 6881
intro 6882
mp 207 6870 6883
mp 132 2118 6884
intro 6885
gen 6886
mp 1035 2118 6887
intro 6888
dne 6889
intro 6890
intro 6891
gen 6892
gen 6893
mp 1374 6822 6894
intro 6895
* 17 51
spec 53 17 2118
= 59 163
imp 6899 89
all 6900
imp 6901 89
imp 512 1342
imp 383 6903
all 6904
imp 6905 89
imp 1338 6906
imp 6907 89
imp 6908 89
imp 97 6909
imp 6910 89
= 55 127
imp 6912 89
all 6913
imp 6914 89
imp 593 1342
imp 512 6916
all 6917
imp 6918 89
imp 6915 6919
imp 6920 89
imp 6921 89
imp 1338 6922
imp 6923 89
= 59 1169
imp 6925 89
all 6926
imp 6927 89
* 142 51
= 59 6929
imp 6930 89
all 6931
imp 6932 89
imp 6928 6933
imp 6069 6934
imp 6924 6935
= 55 142
imp 6937 89
all 6938
imp 6939 89
imp 468 1342
imp 593 6941
all 6942
imp 6943 89
imp 6940 6944
imp 6945 89
imp 6946 89
imp 6915 6947
imp 6948 89
= 59 6897
imp 6950 89
all 6951
imp 6952 89
imp 1314 6953
imp 1319 6954
imp 6949 6955
all 6956
imp 1295 593
imp 468 6958
all 6959
imp 6960 89
imp 1287 6961
imp 6962 89
imp 6963 89
imp 1291 6964
imp 6965 89
imp 1309 1319
imp 1314 6967
imp 6966 6968
all 6969
all 6970
spec 1326 1 2118
spec 1325 5 6972
spec 6971 51 6973
spec 6957 17 6974
spec 6936 1 6975
spec 1353 1 2118
spec 1352 5 6977
mp 1357 6978 2118
mp 6911 6976 6979
= 3189 70
spec 6900 17 2118
subst 6879 70 3189 4842 6876
mp 6981 6982 6983
intro 6984
mp 6902 6980 6985
mp 1361 6986 2118
subst 1036 6897 17 6898 6987
intro 6988
mp 1362 2118 6989
= 70 142
imp 6991 89
all 6992
imp 6993 89
= 70 1073
imp 6995 89
all 6996
imp 6997 89
imp 6994 6998
spec 363 17 6105
spec 6999 5 7000
mp 512 7001 2118
intro 7002
mp 1363 6990 7003
intro 7004
intro 7005
gen 7006
gen 7007
gen 7008
mp 1370 6896 7009
intro 7010
spec 97 5 2118
mp 1338 2118 7012
mp 97 2118 6744
spec 1329 1 2118
spec 1328 51 7015
imp 593 1355
spec 7017 1 2118
mp 512 7018 2118
mp 383 7019 2118
mp 1331 7016 7020
intro 7021
intro 7022
gen 7023
mp 1345 7014 7024
intro 7025
mp 1348 7013 7026
intro 7027
intro 7028
gen 7029
gen 7030
mp 1354 7011 7031
intro 7032
spec 92 5 2118
subst 1013 5 1 2118 7034
intro 7035
gen 7036
gen 7037
mp 1330 7033 7038
intro 7039
* 127 608
= 59 7041
imp 7042 89
all 7043
imp 7044 89
* 127 464
= 59 7046
imp 7047 89
all 7048
imp 7049 89
* 142 615
= 59 7051
imp 7052 89
all 7053
imp 7054 89
* 142 608
= 59 7056
imp 7057 89
all 7058
imp 7059 89
imp 7060 383
imp 7055 7061
all 7062
imp 7063 89
imp 7050 7064
imp 7065 89
imp 7066 89
imp 7045 7067
imp 7068 89
imp 7069 89
all 7070
* 464 786
= 59 7072
imp 7073 89
all 7074
imp 7075 89
imp 7076 984
all 7077
imp 7078 89
imp 383 7079
imp 7080 89
imp 7081 89
imp 7055 7082
imp 7083 89
imp 7084 89
all 7085
imp 7086 89
spec 1262 3169 2118
spec 7087 3163 7088
= 70 6055
imp 7090 89
all 7091
imp 7092 89
= 353 7046
imp 7094 89
all 7095
imp 7096 89
= 353 7041
imp 7098 89
all 7099
imp 7100 89
mp 7066 2118 2118
intro 7102
intro 7103
mp 7068 2118 7104
intro 7105
dne 7106
mp 7063 2118 2118
intro 7108
intro 7109
mp 7065 7107 7110
intro 7111
dne 7112
spec 7062 17 7113
= 1305 1305
spec 7099 464 2118
refl 1305
law 7117
mp 7115 7116 7118
intro 7119
mp 7101 7114 7120
= 1310 1310
spec 7095 142 2118
refl 1310
law 7124
mp 7122 7123 7125
intro 7126
mp 7097 7121 7127
* 142 464
= 353 7129
imp 7130 89
all 7131
imp 7132 89
= 70 7129
imp 7134 89
all 7135
imp 7136 89
imp 1013 2072
imp 1100 7138
all 4057
spec 1267 17 2118
spec 7140 5 7141
spec 7139 6055 7142
= 353 7056
imp 7144 89
all 7145
imp 7146 89
= 353 7051
imp 7148 89
all 7149
imp 7150 89
* 464 615
= 59 7152
imp 7153 89
all 7154
imp 7155 89
imp 7156 512
imp 7076 7157
= 70 7056
imp 7159 89
all 7160
imp 7161 89
all 7158
imp 7163 89
imp 7162 7164
= 70 7051
imp 7166 89
all 7167
imp 7168 89
imp 7165 89
imp 7170 89
imp 7169 7171
mp 7170 2118 2118
intro 7173
intro 7174
mp 7172 2118 7175
intro 7176
dne 7177
mp 7163 2118 2118
intro 7179
intro 7180
mp 7165 7178 7181
intro 7182
dne 7183
spec 7158 17 7184
mp 7151 7185 2118
mp 7147 7186 2118
mp 357 7143 7187
* 464 608
= 59 7189
imp 7190 89
all 7191
imp 7192 89
* 2872 1
= 7194 1040
imp 7195 89
all 7196
imp 7197 89
imp 1036 7198
* 2883 1
* 608 5
= 7200 7201
imp 7202 89
all 7203
imp 7204 89
imp 1036 7205
all 7206
spec 1276 127 2118
spec 7207 1 7208
spec 7199 142 7209
imp 2389 1295
imp 2514 7211
= 1042 608
imp 7213 89
all 7214
imp 7215 89
all 7212
imp 7217 89
imp 7216 7218
= 1042 615
imp 7220 89
all 7221
imp 7222 89
imp 7219 89
imp 7224 89
imp 7223 7225
mp 7224 2118 2118
intro 7227
intro 7228
mp 7226 2118 7229
intro 7230
dne 7231
mp 7217 2118 2118
intro 7233
intro 7234
mp 7219 7232 7235
intro 7236
dne 7237
spec 7212 1 7238
* 1073 1
= 7240 7051
imp 7241 89
all 7242
imp 7243 89
imp 1222 89
imp 1550 89
imp 7198 1036
imp 7246 7247
imp 3466 89
imp 7205 1036
imp 7249 7250
all 7251
spec 1282 127 2118
spec 7252 1 7253
spec 7248 608 7254
mp 7245 7255 2118
= 1 1073
subst 7257 353 5 2118 5095
mp 7169 2118 2118
intro 7259
intro 7260
mp 7172 2118 7261
intro 7262
dne 7263
subst 7076 5 353 7258 7264
mp 7244 7256 7265
mp 2389 7239 7266
= 7240 7056
imp 7268 89
all 7269
imp 7270 89
spec 7248 464 7254
mp 7245 7272 2118
mp 7162 2118 2118
intro 7274
intro 7275
mp 7165 7178 7276
intro 7277
dne 7278
subst 7156 5 353 7258 7279
mp 7271 7273 7280
mp 1295 7267 7281
mp 468 7210 7282
subst 7193 353 5 2118 7283
mp 7137 7188 7284
mp 7133 2118 7285
intro 7286
gen 7287
mp 1012 7128 7288
intro 7289
dne 7290
mp 7093 2118 7291
intro 7292
gen 7293
mp 7071 7089 7294
intro 7295
dne 7296
mp 1319 2118 7297
intro 7298
= 1 1315
= 3167 0
spec 49 17 2118
subst 7301 0 5 6769 7302
refl 3198
law 7304
subst 7300 3198 0 7303 7305
spec 102 1 2118
subst 1036 0 3198 7306 7307
mp 1319 2118 7308
intro 7309
mp 6750 7299 7310
intro 7311
dne 7312
intro 7313
intro 7314
intro 7315
gen 7316
gen 7317
gen 7318
gen 7319
gen 7320
mp 1327 7040 7321
intro 7322
spec 355 1 2118
= 142 208
imp 7325 89
all 7326
spec 213 127 2118
mp 7245 7328 2118
= 163 17
* 163 208
= 7331 235
* 161 208
* 127 208
= 7333 7334
= 161 127
imp 7335 7336
* 464 127
* 7338 208
= 7339 236
= 7338 5
imp 7340 7341
all 7342
spec 244 163 2118
spec 7343 17 7344
spec 7337 1 7345
* 161 1
= 7347 353
* 161 464
= 7349 1
* 1169 5
* 5152 17
= 7352 1
spec 4832 17 4833
subst 7353 161 1310 7354 2118
* 5 6055
= 1 7352
* 6055 5
* 7129 17
= 7359 1
* 127 3169
* 142 1305
= 7362 1
* 3163 142
* 1310 1
* 17 1075
= 7365 7366
* 163 1
* 127 59
= 7368 7369
all 7370
spec 86 5 2118
spec 7371 127 7372
spec 7367 142 7373
* 163 142
= 7349 4831
refl 7375
law 7377
subst 7376 163 3163 3178 7378
= 1 7349
* 142 70
= 7347 7381
* 1040 1
* 464 59
= 7383 7384
all 7385
spec 86 127 2118
spec 7386 5 7387
spec 7382 142 7388
subst 7380 7375 7361 7389 7378
subst 7363 7375 7364 7379 7390
subst 7363 7364 7356 7374 7391
* 127 1073
* 142 2872
= 7394 1075
spec 4832 5 4833
refl 7393
law 7397
subst 7395 1073 3169 7396 7398
* 7129 1
* 142 1042
= 7400 7401
spec 7386 142 7387
spec 7402 5 7403
subst 7360 7393 7361 7399 7404
subst 7360 7361 7356 7392 7405
= 7352 3189
spec 4832 127 4833
refl 7351
law 7409
subst 7407 1169 6055 7408 7410
subst 7353 7358 7356 7406 7411
subst 7357 7351 7356 7412 7410
subst 7350 7364 7356 7374 7379
subst 7350 7356 7351 7413 7414
subst 7350 7351 1310 7355 7415
subst 7348 142 208 2118 7416
mp 7332 7346 7417
mp 7330 2118 7418
intro 7419
gen 7420
mp 7327 7329 7421
intro 7422
dne 7423
mp 1033 7324 7424
intro 7425
mp 357 2118 7426
intro 7427
gen 7428
mp 1272 2118 7429
intro 7430
dne 7431
intro 7432
intro 7433
gen 7434
gen 7435
gen 7436
mp 1283 7323 7437
intro 7438
* 1169 1
= 7440 161
imp 7441 89
all 7442
imp 7443 89
spec 7442 1 2118
= 7351 1
* 127 70
* 142 163
= 7448 1075
refl 7447
law 7450
subst 7449 70 5 2118 7451
* 1 1315
= 1 7448
= 7448 1
* 127 3189
* 142 3163
= 7457 1
* 1 448
* 5 1169
= 7460 59
spec 3176 17 3177
refl 7459
law 7463
subst 7461 448 1315 7462 7464
* 3167 17
spec 3184 17 3186
* 353 17
* 1073 127
= 7469 3167
refl 7468
law 7471
subst 7470 353 3167 3191 7472
= 1 7469
* 142 59
= 7240 7475
spec 7386 1 7387
spec 7476 17 7477
subst 7474 7468 7456 7478 7472
subst 7458 7468 7466 7473 7479
subst 7458 7466 7459 7467 7480
subst 7458 7459 7453 7465 7481
subst 7449 70 3189 4842 7451
subst 7455 7456 7453 7482 7483
subst 7454 7447 7453 7484 7451
* 1315 1
= 7358 1
* 17 3167
= 7361 1
* 3189 127
* 3163 1
* 5 353
= 7491 7492
spec 85 17 3185
spec 7493 127 7494
* 70 127
= 7375 3175
refl 7496
law 7498
subst 7497 70 3189 4842 7499
= 1 7375
all 7476
spec 86 17 2118
spec 7502 1 7503
spec 7370 127 7504
subst 7501 7496 7488 7505 7499
subst 7489 7496 7490 7500 7506
subst 7489 7490 7453 7495 7507
* 17 353
= 7393 353
refl 7509
law 7511
subst 7510 353 3167 3191 7512
* 6055 1
* 127 1075
= 7514 7515
spec 7502 127 7503
spec 7516 1 7517
subst 7487 7509 7488 7513 7518
subst 7487 7488 7453 7508 7519
= 7351 64
refl 1269
law 7522
subst 7521 448 1315 7462 7523
subst 7446 7486 7453 7520 7524
subst 7446 7453 7447 7485 7525
subst 7446 7447 163 7452 7526
mp 1270 7445 7527
intro 7528
mp 7444 2118 7529
intro 7530
gen 7531
mp 1035 2118 7532
intro 7533
dne 7534
intro 7535
gen 7536
gen 7537
gen 7538
mp 1277 7439 7539
intro 7540
= 1042 127
imp 7542 89
all 7543
imp 7544 89
= 7475 17
spec 7543 59 2118
* 464 69
= 7548 1
* 2872 5
= 7550 1
= 7550 64
refl 7240
law 7553
subst 7552 1073 127 2118 7554
subst 7551 353 17 2118 7555
= 1 7550
* 464 70
= 7194 7558
* 7201 1
* 608 59
= 7560 7561
all 7562
spec 86 142 2118
spec 7563 5 7564
spec 7559 1 7565
subst 7557 7240 7475 7566 7554
subst 7549 7240 17 7556 7567
mp 7546 7547 7568
intro 7569
mp 7545 2118 7570
intro 7571
gen 7572
mp 356 2118 7573
intro 7574
dne 7575
mp 4055 2118 7576
intro 7577
gen 7578
mp 356 2118 7579
intro 7580
dne 7581
intro 7582
intro 7583
gen 7584
gen 7585
gen 7586
mp 1268 7541 7587
intro 7588
= 128 127
imp 7590 89
all 7591
imp 7592 89
imp 468 984
all 7594
imp 7595 89
imp 383 7596
imp 7597 89
imp 7598 89
imp 593 7599
imp 7600 89
imp 7601 89
all 7602
imp 7603 89
imp 7593 7604
imp 2327 1257
all 7606
spec 1260 5 2118
spec 7607 5 7608
spec 7605 1 7609
mp 2085 7610 2305
gen 7611
gen 7612
mp 1263 7589 7613
intro 7614
= 25 398
imp 7616 89
all 7617
imp 7618 89
imp 7619 1257
all 7620
all 7621
imp 1260 7622
all 7623
imp 5863 1257
all 7625
all 7626
ind 1260
imp 512 920
all 7629
imp 7630 89
imp 92 7631
imp 7632 89
imp 7633 89
imp 383 7634
imp 7635 89
spec 1255 1 2118
= 70 17
imp 7638 89
all 7639
imp 7640 89
imp 512 512
imp 383 7642
all 7643
imp 7644 89
imp 7641 7645
imp 7646 89
imp 7647 89
imp 1036 7648
imp 7649 89
spec 918 5 2118
mp 5863 7651 2118
subst 965 5 0 7652 4799
spec 928 1 2118
subst 7650 0 5 7653 7654
mp 7636 7637 7655
intro 7656
intro 7657
gen 7658
gen 7659
mp 7627 7628 7660
imp 944 1392
= 947 17
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
imp 519 7667
imp 7668 89
imp 589 7669
imp 7670 89
imp 7662 7671
imp 7672 89
imp 7673 89
all 7674
spec 982 1 2118
spec 981 5 7676
imp 1248 89
all 7678
imp 7679 89
imp 1126 89
all 7681
= 25 464
imp 7683 89
all 7684
imp 7685 89
imp 7686 1257
= 25 608
imp 7688 89
all 7689
imp 7690 89
imp 7691 1257
all 7692
spec 7693 1 2118
spec 7687 17 7694
= 7 657
imp 7696 89
all 7697
imp 7698 89
spec 367 1 2118
spec 366 127 7700
= 128 657
imp 7702 89
all 7703
imp 7704 89
imp 731 201
imp 1228 7706
spec 2156 17 2157
spec 7707 398 7708
mp 7670 2118 2118
intro 7710
intro 7711
mp 7672 2118 7712
intro 7713
dne 7714
= 0 17
imp 7716 89
= 2 127
imp 7718 89
all 7719
imp 7720 89
spec 2254 17 2255
spec 112 17 2118
mp 7721 7722 7723
subst 206 0 17 2118 2260
mp 944 2118 7725
intro 7726
mp 7717 7724 7727
mp 589 7715 7728
mp 519 2118 2118
intro 7730
intro 7731
mp 7668 7729 7732
intro 7733
dne 7734
mp 519 7709 7735
mp 7705 7736 2118
mp 7699 7701 7737
mp 463 7695 7738
imp 1295 1110
all 7740
imp 7741 89
imp 593 7742
imp 7743 89
imp 7744 89
imp 468 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
spec 7748 1 2118
= 17 127
imp 1550 7752
+ 1042 127
= 7754 142
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
imp 1168 7759
imp 7760 89
imp 4067 7761
imp 7762 89
imp 7753 7763
imp 7764 89
imp 1295 383
imp 593 7766
all 7767
imp 7768 89
imp 468 7769
imp 7770 89
imp 7771 89
imp 512 7772
imp 7773 89
imp 7774 7747
imp 7765 7775
= 5 142
imp 3466 7777
= 331 608
imp 7779 89
all 7780
imp 7781 89
+ 2496 17
= 7783 464
imp 7784 89
all 7785
imp 7786 89
imp 7787 89
imp 779 7788
imp 7789 89
imp 7782 7790
imp 7791 89
imp 7778 7792
imp 7793 89
imp 2389 383
imp 512 7795
all 7796
imp 7797 89
imp 1295 7798
imp 7799 89
imp 7800 89
imp 383 7801
imp 7802 89
imp 2389 7766
all 7804
imp 7805 89
imp 468 7806
imp 7807 89
imp 7808 89
imp 1295 7809
imp 7810 89
imp 7803 7811
imp 7794 7812
all 7813
imp 3569 1223
= 331 615
imp 7816 89
all 7817
imp 7818 89
+ 2568 17
= 7820 127
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
imp 1455 7825
imp 7826 89
imp 7819 7827
imp 7828 89
imp 7815 7829
imp 7830 89
imp 2514 383
imp 512 7832
all 7833
imp 7834 89
imp 2389 7835
imp 7836 89
imp 7837 89
imp 383 7838
imp 7839 89
imp 2514 993
all 7841
imp 7842 89
imp 512 7843
imp 7844 89
imp 7845 89
imp 2389 7846
imp 7847 89
imp 7840 7848
imp 7831 7849
all 7850
all 7851
spec 1253 127 2118
spec 7852 17 7853
spec 7814 5 7854
spec 7776 1 7855
mp 1240 7856 2118
mp 1126 7857 2118
mp 1248 7751 7858
intro 7859
mp 7750 2118 7860
intro 7861
gen 7862
mp 7682 7739 7863
intro 7864
dne 7865
mp 7680 2118 7866
intro 7867
gen 7868
mp 7675 7677 7869
intro 7870
dne 7871
mp 1257 2118 7872
intro 7873
subst 7650 0 5 6769 7654
mp 7636 7637 7875
intro 7876
mp 1257 2118 7877
intro 7878
mp 6750 7874 7879
intro 7880
dne 7881
intro 7882
gen 7883
gen 7884
intro 7885
gen 7886
mp 7624 7661 7887
mp 1261 7615 7888
intro 7889
imp 468 7766
all 7891
imp 7892 89
imp 468 7893
imp 7894 89
imp 7895 89
imp 593 7896
imp 7897 89
imp 7898 7747
imp 1295 984
all 7900
imp 7901 89
imp 383 7902
imp 7903 89
imp 7904 89
imp 468 7905
imp 7906 89
imp 512 7766
all 7908
imp 7909 89
imp 468 7910
imp 7911 89
imp 7912 89
imp 383 7913
imp 7914 89
imp 7907 7915
all 7916
spec 1004 17 2118
spec 7917 127 7918
spec 7899 1 7919
+ 142 1042
= 1051 7921
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
+ 142 7201
+ 464 2496
= 7929 7930
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
imp 7774 7898
imp 7937 7938
* 615 5
+ 464 7940
+ 127 2568
= 7941 7942
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
imp 468 7795
all 7950
imp 7951 89
imp 1295 7952
imp 7953 89
imp 7954 89
imp 593 7955
imp 7956 89
imp 7957 7803
imp 7949 7958
all 7959
* 786 5
+ 142 7961
+ 127 2661
= 7962 7963
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 593 7832
all 7971
imp 7972 89
imp 2389 7973
imp 7974 89
imp 7975 89
imp 512 7976
imp 7977 89
imp 7978 7840
imp 7970 7979
all 7980
all 7981
spec 1131 127 2118
spec 7982 5 7983
spec 7960 17 7984
spec 7939 1 7985
imp 1550 945
+ 1042 5
= 7988 142
imp 7989 89
all 7990
imp 7991 89
imp 7992 89
imp 1178 7993
imp 7994 89
imp 4067 7995
imp 7996 89
imp 7987 7997
imp 7998 89
+ 17 7201
= 8000 7930
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
all 8005
imp 8006 89
imp 7999 8007
imp 964 2102
= 967 464
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
imp 475 8014
imp 8015 89
imp 340 8016
imp 8017 89
imp 8009 8018
imp 8019 89
+ 608 353
= 1024 8021
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
all 8026
imp 8027 89
imp 8020 8028
all 8029
spec 1220 17 2118
spec 8030 127 8031
spec 8008 5 8032
mp 1240 8033 2118
mp 7928 7986 8034
mp 1126 8035 2118
mp 1118 7920 8036
intro 8037
intro 8038
gen 8039
gen 8040
gen 8041
gen 8042
mp 1254 7890 8043
intro 8044
imp 944 206
= 6823 142
imp 8047 89
imp 1137 8048
imp 8049 89
imp 8050 89
all 8051
imp 8052 89
imp 589 8053
imp 8054 89
imp 8046 8055
imp 8056 89
imp 8057 89
all 8058
= 930 464
imp 8060 89
imp 519 8061
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
imp 340 8066
imp 8067 89
imp 1155 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
spec 1163 17 2118
spec 8073 5 8074
+ 464 1075
= 1074 8076
imp 8077 89
all 8078
imp 8079 89
imp 8080 89
all 8081
imp 8082 89
spec 8081 1 2118
+ 5 70
+ 127 6871
= 8085 8086
spec 1212 0 2118
= 1024 1
+ 163 17
= 8090 1
* 127 0
+ 142 8092
= 1 8093
= 8093 1
+ 127 0
add0 127
law 8097
= 8093 143
refl 8086
law 8100
subst 8099 6871 0 6873 8101
subst 8095 8096 127 8098 8102
subst 8094 8086 127 8103 8101
= 5 127
imp 944 8105
+ 353 17
= 8107 142
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
imp 836 8112
imp 8113 89
imp 589 8114
imp 8115 89
imp 8106 8116
imp 8117 89
imp 1222 964
= 162 464
imp 8120 89
imp 1178 8121
imp 8122 89
imp 8123 89
all 8124
imp 8125 89
imp 459 8126
imp 8127 89
imp 8119 8128
imp 8129 89
imp 1222 2102
+ 1075 5
= 8132 464
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
imp 1137 8137
imp 8138 89
imp 459 8139
imp 8140 89
imp 8131 8141
imp 8142 89
imp 8143 8047
imp 8130 8144
imp 1550 964
+ 2872 1
= 8147 608
imp 8148 89
imp 2735 8149
imp 8150 89
imp 8151 89
all 8152
imp 8153 89
imp 4067 8154
imp 8155 89
imp 8146 8156
imp 8157 89
imp 1550 1874
= 7988 608
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
imp 1178 8164
imp 8165 89
imp 4067 8166
imp 8167 89
imp 8159 8168
imp 8169 89
imp 8170 1180
imp 8158 8171
all 8172
= 1138 615
imp 8174 89
imp 1137 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
imp 589 8180
imp 8181 89
imp 1133 8182
imp 8183 89
imp 944 2390
= 947 615
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
imp 519 8190
imp 8191 89
imp 589 8192
imp 8193 89
imp 8185 8194
imp 8195 89
= 930 608
imp 8196 8197
imp 8184 8198
all 8199
all 8200
spec 1208 127 2118
spec 8201 17 8202
spec 8173 1 8203
spec 8145 5 8204
mp 8057 8205 2118
mp 8118 8206 2118
subst 8091 127 8086 8104 8207
+ 3189 5
= 1 8090
= 8090 42
refl 967
law 8212
subst 8211 70 3189 4842 8213
subst 8210 967 8209 8214 8213
+ 5 3189
spec 4771 3189 4772
= 1024 25
refl 8085
law 8219
subst 8218 70 3189 4842 8220
subst 8089 8216 8209 8217 8221
subst 8089 8209 967 8215 8222
subst 8089 967 8086 8208 8223
mp 8087 8088 8224
intro 8225
mp 1214 8084 8226
intro 8227
mp 8083 2118 8228
intro 8229
gen 8230
mp 8059 8075 8231
intro 8232
dne 8233
intro 8234
gen 8235
gen 8236
gen 8237
mp 1221 8045 8238
intro 8239
imp 1222 944
+ 1169 1
= 8242 464
imp 8243 89
imp 1178 8244
imp 8245 89
imp 8246 89
all 8247
imp 8248 89
imp 459 8249
imp 8250 89
imp 8241 8251
imp 8252 89
imp 8143 1142
imp 8253 8254
imp 459 8255
imp 8170 1183
imp 8158 8257
imp 4067 8258
all 8259
imp 8197 89
imp 519 8261
imp 8262 89
imp 8196 8263
imp 8184 8264
imp 589 8265
all 8266
all 8267
spec 1202 127 2118
spec 8268 17 8269
spec 8260 5 8270
spec 8256 1 8271
mp 589 8272 7728
mp 1149 8273 2118
mp 958 8274 2118
mp 931 2118 2118
intro 8276
intro 8277
mp 933 8275 8278
intro 8279
dne 8280
mp 931 2118 8281
intro 8282
= 541 1
mp 946 2118 2118
intro 8285
intro 8286
mp 957 2118 8287
intro 8288
dne 8289
mp 944 8290 2118
spec 3 1 2118
= 541 13
= 448 1
spec 49 5 2118
= 448 3189
subst 8296 17 0 2118 6094
subst 8294 6807 0 8295 8297
refl 930
law 8299
subst 8293 69 0 8298 8300
subst 8284 2 1 8292 8301
subst 8284 1 127 8291 8302
mp 931 2118 8303
intro 8304
mp 1278 8283 8305
intro 8306
dne 8307
intro 8308
intro 8309
gen 8310
gen 8311
gen 8312
gen 8313
mp 1209 8240 8314
intro 8315
mp 1146 2118 2118
intro 8317
intro 8318
mp 1148 2118 8319
intro 8320
dne 8321
mp 589 8322 2118
= 541 142
imp 8324 89
imp 1228 8325
imp 8326 89
= 1229 464
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
imp 1228 8332
imp 8333 89
imp 1168 8329
imp 8335 89
+ 5152 1
= 8337 608
imp 8338 89
imp 2735 8339
imp 8340 89
imp 1223 89
imp 6612 8342
+ 1169 5
= 8344 464
imp 8345 89
imp 607 8346
imp 8347 89
= 761 608
imp 8349 89
all 8350
imp 8351 89
+ 5152 17
= 8353 608
imp 8354 89
imp 8352 8355
imp 8356 89
+ 1040 1
= 8358 608
imp 8359 89
imp 2735 8360
imp 8361 89
= 142 5
imp 8363 1186
imp 8364 89
imp 8362 8365
imp 8357 8366
= 658 615
imp 8368 89
all 8369
imp 8370 89
+ 5155 127
= 8372 615
imp 8373 89
imp 8371 8374
imp 8375 89
= 7 615
imp 8377 89
all 8378
imp 8379 89
+ 7201 1
= 8381 615
imp 8382 89
imp 8380 8383
imp 8384 89
imp 6612 89
imp 5422 8386
imp 8387 89
imp 8385 8388
imp 8376 8389
all 8390
* 615 608
+ 8392 17
= 8393 786
imp 8394 89
imp 2602 8395
imp 8396 89
= 7 786
imp 8398 89
all 8399
imp 8400 89
+ 7940 1
= 8402 786
imp 8403 89
imp 8401 8404
imp 8405 89
= 608 5
imp 8407 1186
imp 8408 89
imp 8406 8409
imp 8397 8410
all 8411
all 8412
* 786 127
+ 8414 17
= 8415 819
imp 8416 89
imp 2696 8417
imp 8418 89
= 7 819
imp 8420 89
all 8421
imp 8422 89
+ 7961 1
= 8424 819
imp 8425 89
imp 8423 8426
imp 8427 89
imp 8428 1188
imp 8419 8429
all 8430
all 8431
all 8432
= 1170 1558
imp 8434 89
imp 1168 8435
imp 8436 89
= 1179 1558
imp 8438 89
imp 1178 8439
imp 8440 89
imp 8441 1188
imp 8437 8442
all 8443
all 8444
all 8445
all 8446
spec 1195 464 2118
spec 8447 142 8448
spec 8433 127 8449
spec 8413 5 8450
spec 8391 1 8451
spec 8367 17 8452
mp 8348 8453 2118
mp 8336 8454 2118
mp 1223 2118 2118
intro 8456
intro 8457
mp 8343 8455 8458
intro 8459
dne 8460
subst 8341 5 17 8461 2118
intro 8462
mp 1168 2118 2118
mp 8328 8464 2118
intro 8465
mp 8336 8463 8466
mp 1174 2118 8467
intro 8468
gen 8469
mp 8330 2118 8470
intro 8471
dne 8472
intro 8473
mp 8331 2118 2118
intro 8475
intro 8476
mp 8333 2118 8477
intro 8478
dne 8479
mp 8331 8474 8480
intro 8481
mp 1228 2118 2118
intro 8483
intro 8484
mp 8333 2118 8485
intro 8486
dne 8487
mp 1228 8482 8488
intro 8489
imp 1222 7777
imp 459 8334
imp 8492 89
imp 8491 8493
mp 8492 2118 2118
intro 8495
intro 8496
mp 8494 2118 8497
intro 8498
dne 8499
mp 459 8500 2118
mp 8334 8490 8501
intro 8502
mp 1139 2118 2118
intro 8504
intro 8505
mp 1141 2118 8506
intro 8507
dne 8508
mp 1139 8503 8509
intro 8510
mp 1137 2118 2118
intro 8512
intro 8513
mp 1141 2118 8514
intro 8515
dne 8516
mp 1137 8511 8517
intro 8518
mp 1142 8519 2118
mp 8327 2118 8520
intro 8521
gen 8522
mp 1144 8323 8523
intro 8524
dne 8525
intro 8526
intro 8527
intro 8528
gen 8529
gen 8530
gen 8531
gen 8532
mp 1203 8316 8533
intro 8534
= 464 208
imp 8536 89
all 8537
spec 437 142 2118
= 331 398
imp 8540 89
all 8541
imp 8542 89
= 331 657
imp 8544 89
all 8545
imp 8546 89
imp 6325 344
imp 8547 8548
spec 3997 183 3998
spec 8549 142 8550
imp 112 335
spec 190 0 2118
spec 8552 17 8553
mp 7721 8554 7723
mp 8543 8551 8555
intro 8464
intro 8557
mp 1173 2118 8558
intro 8559
dne 8560
mp 1168 8556 8561
mp 4067 8539 8562
= 142 17
imp 1184 89
imp 8564 8565
imp 8566 89
= 658 6
imp 8568 89
all 8569
imp 8570 89
* 208 142
+ 8572 127
= 8573 608
imp 8574 89
imp 8571 8575
imp 8576 89
* 208 17
+ 8578 5
= 8579 608
imp 8580 89
imp 188 8581
imp 8582 89
= 128 464
imp 8584 89
all 8585
imp 8586 89
= 8 608
imp 8588 89
all 8589
imp 8590 89
imp 8591 5382
imp 2772 8592
spec 229 142 2118
spec 8593 17 8594
= 761 183
imp 8596 89
all 8597
imp 8598 89
* 6 127
+ 8600 17
= 8601 615
+ 58 142
= 8603 615
imp 8604 463
imp 8602 8605
imp 8599 8606
= 658 398
imp 8608 89
all 8609
imp 8610 89
+ 296 127
= 8612 786
+ 1486 464
= 8614 786
imp 8615 219
imp 8613 8616
imp 8611 8617
all 8618
= 1568 657
imp 8620 89
all 8621
imp 8622 89
+ 4316 142
= 8624 819
= 683 819
imp 8626 219
imp 8625 8627
imp 8623 8628
all 8629
all 8630
= 665 1558
= 668 1558
imp 8633 219
imp 8632 8634
imp 663 8635
all 8636
all 8637
all 8638
= 665 1701
= 668 1701
imp 8641 219
imp 8640 8642
imp 663 8643
all 8644
all 8645
all 8646
all 8647
spec 677 608 2118
spec 8648 1 8649
spec 8639 5 8650
spec 8631 127 8651
spec 8619 17 8652
spec 8607 142 8653
mp 188 8654 2118
mp 8580 8655 2118
mp 8574 8656 2118
mp 2381 8595 8657
= 1568 183
imp 8659 89
all 8660
imp 8661 89
* 6 464
+ 8663 142
= 8664 615
+ 58 17
= 8666 615
imp 8667 8591
imp 8665 8668
imp 8662 8669
= 2522 398
imp 8671 89
all 8672
imp 8673 89
+ 296 464
= 8675 786
+ 1486 127
= 8677 786
imp 8678 219
imp 8676 8679
imp 8674 8680
all 8681
= 1545 657
imp 8683 89
all 8684
imp 8685 89
+ 4316 608
= 8687 819
imp 8688 8627
imp 8686 8689
all 8690
all 8691
spec 8639 127 8650
spec 8692 5 8693
spec 8682 142 8694
spec 8670 17 8695
mp 8571 8696 2118
mp 8574 8697 2118
mp 8580 8698 2118
mp 8587 8658 8699
mp 8564 2118 8700
+ 8572 5
= 8573 8702
= 4706 42
imp 8704 8564
spec 5424 5 5425
spec 8705 8572 8706
= 8664 1
= 8601 8666
subst 1874 142 17 8700 5438
refl 8579
law 8711
subst 8709 17 142 8710 8712
= 1 8601
subst 8714 8579 608 2118 8712
subst 5230 8579 8702 8713 8715
subst 8708 608 8702 8716 2118
mp 8703 8707 8717
mp 1184 8701 8718
intro 8719
intro 8720
mp 8580 2118 2118
intro 8722
intro 8723
mp 8582 2118 8724
intro 8725
dne 8726
mp 8580 8721 8727
intro 8728
mp 188 2118 2118
intro 8730
intro 8731
mp 8582 2118 8732
intro 8733
dne 8734
mp 188 8729 8735
intro 8736
+ 3167 17
= 8738 615
imp 8739 89
imp 2153 8740
imp 8741 89
subst 8742 464 208 2118 2118
mp 8583 8737 8743
intro 8744
mp 8574 2118 2118
intro 8746
intro 8747
mp 8576 2118 8748
intro 8749
dne 8750
mp 8574 8745 8751
intro 8752
mp 8571 2118 2118
intro 8754
intro 8755
mp 8576 2118 8756
intro 8757
dne 8758
mp 8571 8753 8759
intro 8760
+ 4831 142
= 8762 615
imp 8763 89
imp 2762 8764
imp 8765 89
subst 8766 464 208 2118 2118
mp 8577 8761 8767
mp 8567 2118 8768
intro 8769
gen 8770
mp 8538 8563 8771
intro 8772
dne 8773
intro 8774
intro 8775
gen 8776
gen 8777
gen 8778
gen 8779
gen 8780
gen 8781
mp 1196 8535 8782
intro 8783
= 930 142
imp 8785 89
imp 519 8786
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 344 8794
spec 942 5 2118
spec 8795 1 8796
mp 344 8797 6861
imp 8059 89
imp 1222 206
imp 1183 89
all 8801
imp 8802 89
imp 459 8803
imp 8804 89
imp 8800 8805
imp 8806 89
imp 8807 89
all 8808
imp 8809 89
spec 8808 5 2118
imp 1142 8253
imp 1183 8158
all 8813
imp 8263 8184
all 8815
all 8816
spec 1153 127 2118
spec 8817 17 8818
spec 8814 5 8819
spec 8812 1 8820
mp 934 8821 2118
mp 1149 8811 8822
intro 8823
mp 8810 2118 8824
intro 8825
gen 8826
mp 936 2118 8827
intro 8828
dne 8829
mp 8799 2118 8830
intro 8831
gen 8832
mp 939 8798 8833
intro 8834
dne 8835
mp 1162 2118 8836
intro 8837
= 0 0
imp 206 8839
* 5 0
+ 8841 1
= 8842 17
imp 8843 89
imp 475 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
imp 344 8849
imp 8850 89
imp 8840 8851
imp 8852 89
spec 1160 0 2118
intro 2260
mp 8840 2118 8855
imp 344 2252
spec 204 0 2118
spec 8857 1 8858
mp 344 8859 2118
mp 2251 8860 6788
intro 8861
dne 8862
intro 8863
mp 8850 8856 8864
intro 8865
mp 8853 8854 8866
intro 8867
mp 1162 2118 8868
intro 8869
mp 207 8838 8870
intro 8871
dne 8872
gen 8873
gen 8874
mp 1164 8784 8875
intro 8876
spec 8857 17 8858
= 331 183
imp 8879 89
all 8880
imp 8881 89
imp 201 344
imp 8882 8883
spec 3997 208 3998
spec 8884 17 8885
spec 8552 1 8553
mp 112 8887 6856
mp 335 8886 8888
mp 933 2118 7732
intro 8890
dne 8891
mp 519 8889 8892
mp 589 8878 8893
subst 945 17 0 2118 5091
mp 7716 8894 8895
intro 8896
dne 8897
intro 8898
mp 1133 2118 8899
spec 1143 1 2118
mp 934 8901 2118
intro 8902
intro 8903
mp 1146 8900 8904
intro 8905
intro 8906
gen 8907
gen 8908
gen 8909
gen 8910
mp 1154 8877 8911
intro 8912
+ 127 69
+ 0 70
= 8914 8915
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
all 8920
imp 8921 89
spec 1038 1 2118
spec 1037 5 8923
+ 142 69
= 8925 8915
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
all 8930
imp 8931 89
+ 142 70
= 8914 8933
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
all 8938
imp 8939 89
+ 142 163
+ 464 353
= 8941 8942
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
all 8947
imp 8948 89
+ 464 163
+ 17 353
= 8950 8951
imp 8952 89
all 8953
imp 8954 89
imp 8955 89
all 8956
imp 8957 89
= 8941 8951
imp 8959 89
all 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
imp 8958 8965
imp 8949 8966
+ 464 1073
= 8968 1085
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
= 8968 1076
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
imp 1083 8982
imp 8975 8983
all 8984
spec 1071 1 2118
spec 1070 5 8986
spec 8985 17 8987
spec 8967 0 8988
+ 127 70
= 8925 8990
imp 8991 89
all 8992
imp 8993 89
imp 8994 89
all 8995
imp 8996 89
= 1024 8942
imp 8998 89
all 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
imp 8958 9004
spec 1095 1 2118
spec 1094 17 9006
spec 9005 5 9007
= 70 464
imp 9009 89
all 9010
imp 9011 89
+ 464 7201
+ 17 2496
= 9013 9014
imp 9015 89
all 9016
imp 9017 89
imp 9018 89
all 9019
imp 9020 89
imp 9021 8958
imp 9012 9022
= 353 608
imp 9024 89
all 9025
imp 9026 89
+ 127 7940
+ 17 2568
= 9028 9029
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
all 9034
imp 9035 89
imp 9036 1083
imp 9027 9037
all 9038
spec 1105 1 2118
spec 1104 127 9040
spec 9039 17 9041
spec 9023 5 9042
mp 1115 2118 2118
intro 9044
intro 9045
mp 1117 2118 9046
intro 9047
dne 9048
mp 593 2118 2118
intro 9050
intro 9051
mp 1114 9049 9052
intro 9053
dne 9054
mp 593 9043 9055
mp 1050 9056 2118
mp 8997 9008 9057
mp 8940 8989 9058
spec 1108 1 2118
spec 1107 17 9060
mp 512 2118 2118
intro 9062
intro 9063
mp 1117 2118 9064
intro 9065
dne 9066
mp 512 9061 9067
mp 8932 9059 9068
mp 8922 8924 9069
mp 383 2118 9070
mp 593 2118 9055
imp 1295 512
imp 468 9073
all 9074
imp 9075 89
imp 9012 9076
imp 9077 89
imp 9078 89
imp 6994 9079
mp 9078 2118 2118
intro 9081
intro 9082
mp 9080 2118 9083
intro 9084
dne 9085
mp 9075 2118 2118
intro 9087
intro 9088
mp 9077 9086 9089
intro 9090
dne 9091
spec 9074 1 9092
+ 464 69
= 9094 8915
imp 9095 89
all 9096
imp 9097 89
imp 9098 89
all 9099
imp 9100 89
spec 1037 127 8923
= 9094 8933
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
all 9107
imp 9108 89
+ 608 163
= 9110 8942
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
all 9115
imp 9116 89
= 9110 8951
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
all 9122
imp 9123 89
imp 8958 9124
imp 9117 9125
+ 615 1073
= 9127 1085
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
all 9132
imp 9133 89
= 9127 1076
imp 9135 89
all 9136
imp 9137 89
imp 9138 89
all 9139
imp 9140 89
imp 1083 9141
imp 9134 9142
all 9143
spec 1070 127 8986
spec 9144 17 9145
spec 9126 0 9146
+ 464 70
= 8925 9148
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
all 9153
imp 9154 89
spec 9005 127 9007
= 70 608
imp 9157 89
all 9158
imp 9159 89
= 7941 9029
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 9167 8958
imp 9160 9168
= 353 615
imp 9170 89
all 9171
imp 9172 89
+ 127 7961
+ 17 2661
= 9174 9175
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 9182 1083
imp 9173 9183
all 9184
spec 1104 142 9040
spec 9185 17 9186
spec 9169 127 9187
mp 468 9188 2118
+ 142 2496
= 9013 9190
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
+ 608 7940
= 9198 9029
imp 9199 89
all 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
+ 17 7940
+ 608 2568
= 9206 9207
imp 9208 89
all 9209
imp 9210 89
imp 9211 89
all 9212
imp 9213 89
imp 9205 9214
+ 17 7961
= 9216 7963
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
all 9221
imp 9222 89
imp 9182 9223
all 9224
spec 1095 142 2118
spec 9225 127 9226
spec 9215 17 9227
mp 9197 9228 2118
mp 7937 9189 9229
mp 9155 9156 9230
mp 9109 9147 9231
mp 512 9061 2118
mp 8932 9232 9233
mp 9101 9102 9234
mp 593 9093 9235
mp 468 9236 2118
intro 9237
intro 9238
gen 9239
mp 1120 9072 9240
intro 9241
mp 1123 9071 9242
intro 9243
intro 9244
intro 9245
gen 9246
gen 9247
gen 9248
gen 9249
mp 1132 8913 9250
intro 9251
+ 0 1075
= 1074 9253
imp 9254 89
all 9255
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
+ 17 8092
= 9261 1025
imp 9262 89
all 9263
imp 9264 89
spec 9258 0 2118
+ 5 6871
= 9267 8915
spec 9263 1 2118
= 9261 1
+ 0 163
= 1 9271
= 9271 1
+ 0 3189
spec 3 3189 2118
= 9271 2
refl 8915
law 9277
subst 9276 70 3189 4842 9278
subst 9273 9274 3189 9275 9279
subst 9272 8915 3189 9280 9278
subst 6864 3189 8915 9281 4842
subst 1185 70 8915 9282 6880
= 9261 25
refl 9267
law 9285
subst 9284 6871 0 6873 9286
subst 9270 2173 5 4780 9287
subst 9270 5 8915 9283 9288
mp 9268 9269 9289
intro 9290
mp 9265 9266 9291
intro 9292
mp 9260 2118 9293
intro 9294
gen 9295
mp 1035 2118 9296
intro 9297
dne 9298
intro 9299
gen 9300
gen 9301
mp 1109 9252 9302
intro 9303
+ 127 2496
= 7929 9305
imp 9306 89
all 9307
imp 9308 89
imp 9309 89
all 9310
imp 9311 89
+ 142 2568
= 7941 9313
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
all 9318
imp 9319 89
+ 608 7961
+ 464 2661
= 9321 9322
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
all 9327
imp 9328 89
* 615 448
+ 464 9330
= 9331 9313
imp 9332 89
all 9333
imp 9334 89
spec 9327 69 2118
* 608 69
+ 142 9337
* 608 70
+ 127 9339
= 9338 9340
spec 9333 70 2118
= 9331 1
* 2883 5
+ 142 9344
* 615 127
* 9346 17
+ 464 9347
= 9348 1
+ 464 2883
= 9350 1
= 7929 1
+ 127 7200
* 9346 5
+ 142 9354
= 9355 1
* 17 608
* 1 9357
+ 9358 127
* 615 163
+ 142 9360
= 1 9361
= 9361 1
+ 127 9358
spec 4707 9358 4708
= 9361 143
= 9360 1
* 608 3189
* 615 3163
= 9369 1
* 1 2883
* 5 9346
= 9372 59
* 1 615
= 2568 9374
spec 66 608 2118
spec 9375 17 9376
refl 9371
law 9378
subst 9373 2883 9357 9377 9379
* 1 608
* 9381 17
* 5 615
* 9383 1
* 5 2568
= 9384 9385
spec 85 608 3185
spec 9386 17 9387
* 2496 17
* 7940 127
= 9390 3167
spec 9375 1 9376
refl 9389
law 9393
subst 9391 2496 9381 9392 9394
= 1 9390
* 7940 1
* 615 59
= 9397 9398
* 7961 1
* 786 59
= 9400 9401
all 9402
spec 86 608 2118
spec 9403 1 9404
spec 9399 17 9405
subst 9396 9389 9368 9406 9394
subst 9370 9389 9382 9395 9407
subst 9370 9382 9371 9388 9408
subst 9370 9371 9358 9380 9409
= 9360 2568
refl 9339
law 9412
subst 9411 70 3189 4842 9413
subst 9367 9368 9358 9410 9414
refl 9340
law 9416
subst 9366 9339 9358 9415 9417
subst 9363 9364 9359 9365 9418
subst 9362 9340 9359 9419 9417
= 9355 143
= 9354 1
* 9357 1
* 127 615
* 9424 5
= 9425 1
* 17 9381
* 127 9383
= 9428 1
* 3189 608
spec 7493 608 7494
* 70 608
* 163 615
= 9433 9374
refl 9432
law 9435
subst 9434 70 3189 4842 9436
= 1 9433
spec 7370 608 7504
subst 9438 9432 9427 9439 9436
subst 9429 9432 9430 9437 9440
subst 9429 9430 9358 9431 9441
* 17 2496
* 127 7940
= 9444 353
refl 9443
law 9446
subst 9445 2496 9381 9392 9447
* 9424 1
* 127 2568
= 9449 9450
spec 7502 608 7503
spec 9451 1 9452
subst 9426 9443 9427 9448 9453
subst 9426 9427 9358 9442 9454
= 9354 64
refl 7200
law 9457
subst 9456 2883 9357 9377 9458
subst 9422 9423 9358 9455 9459
refl 9353
law 9461
subst 9421 7200 9358 9460 9462
subst 9356 9364 9359 9365 9463
subst 9356 9359 9340 9420 9464
+ 142 64
= 7929 9466
= 1 9346
refl 2883
law 9469
subst 9468 2883 464 2118 9470
refl 1043
law 9472
subst 9467 464 2883 9471 9473
subst 9352 9353 9340 9465 9474
subst 9351 1043 9340 9475 2118
+ 464 3189
= 9348 9477
refl 9345
law 9479
subst 9478 2883 464 2118 9480
subst 9349 1041 9340 9476 9481
* 5 9357
+ 9483 142
= 1 9348
+ 142 9483
spec 4899 9483 4900
= 9348 1885
= 9347 1
* 9357 5
* 9424 17
= 9491 1
* 5 608
* 17 9493
* 17 615
* 127 9495
= 9496 1
* 3198 608
= 7486 7509
spec 7371 17 7372
spec 9499 608 9500
* 69 608
* 448 615
= 9503 9374
refl 9502
law 9505
subst 9504 69 3198 6087 9506
= 1 9503
= 1269 7447
spec 7502 5 7503
spec 9509 608 9510
subst 9508 9502 9494 9511 9506
subst 9497 9502 9498 9507 9512
subst 9497 9498 9483 9501 9513
* 17 7201
* 615 17
* 127 9516
= 9517 353
spec 9375 5 9376
refl 9515
law 9520
subst 9518 7201 9493 9519 9521
spec 9451 5 9452
subst 9492 9515 9494 9522 9523
subst 9492 9494 9483 9514 9524
= 9347 3189
refl 9344
law 9527
subst 9526 2883 9357 9377 9528
subst 9489 9490 9483 9525 9529
subst 9488 9344 9483 9530 9480
subst 9349 9486 9484 9487 9531
subst 9485 9345 9484 9532 9480
= 9331 1885
= 9330 1
* 608 3198
* 615 1315
= 9537 1
* 5 2883
* 17 9346
= 9540 70
refl 9539
law 9542
subst 9541 2883 9357 9377 9543
* 9493 17
* 9495 1
* 17 2568
= 9546 9547
spec 7371 608 7372
spec 9548 17 9549
* 7201 17
* 9516 127
= 9552 3167
refl 9551
law 9554
subst 9553 7201 9493 9519 9555
= 1 9552
* 9516 1
* 615 70
= 9558 9559
spec 9403 5 9404
spec 9560 17 9561
subst 9557 9551 9536 9562 9555
subst 9538 9551 9545 9556 9563
subst 9538 9545 9539 9550 9564
subst 9538 9539 9483 9544 9565
= 9330 2568
refl 9337
law 9568
subst 9567 69 3198 6087 9569
subst 9535 9536 9483 9566 9570
refl 9338
law 9572
subst 9534 9337 9483 9571 9573
subst 9343 9486 9484 9487 9574
subst 9343 9484 9345 9533 9575
subst 9343 9345 9340 9482 9576
mp 9341 9342 9577
intro 9578
mp 9335 9336 9579
intro 9580
mp 9329 2118 9581
intro 9582
gen 9583
mp 1046 2118 9584
intro 9585
dne 9586
mp 9320 2118 9587
intro 9588
gen 9589
mp 1049 2118 9590
intro 9591
dne 9592
mp 9312 2118 9593
intro 9594
gen 9595
mp 1099 2118 9596
intro 9597
dne 9598
intro 9599
intro 9600
gen 9601
gen 9602
gen 9603
gen 9604
mp 1106 9304 9605
intro 9606
spec 7935 1 2118
= 1076 1074
spec 7923 5 2118
+ 142 2872
= 1 9611
refl 1074
law 9613
subst 9612 1074 1076 2118 9614
mp 9609 9610 9615
intro 9616
mp 7925 9608 9617
intro 9618
mp 7937 2118 9619
intro 9620
gen 9621
mp 1079 2118 9622
intro 9623
dne 9624
mp 7928 2118 9625
intro 9626
gen 9627
mp 1082 2118 9628
intro 9629
dne 9630
intro 9631
gen 9632
gen 9633
gen 9634
mp 1096 9607 9635
intro 9636
= 9013 9305
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
= 9198 9313
imp 9645 89
all 9646
imp 9647 89
imp 9648 89
all 9649
imp 9650 89
+ 615 7961
= 9652 9322
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
all 9657
imp 9658 89
* 819 5
+ 786 9660
+ 608 2702
= 9661 9662
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
all 9667
imp 9668 89
* 786 148
+ 615 9670
= 9671 9322
imp 9672 89
all 9673
imp 9674 89
spec 9667 150 2118
* 615 150
+ 608 9677
* 615 25
+ 142 9679
= 9678 9680
spec 9673 25 2118
= 9671 1
+ 608 9346
+ 9684 7940
* 786 142
+ 615 9686
* 786 17
+ 9687 9688
= 9689 1
+ 464 9516
+ 9691 7940
+ 608 8414
+ 9693 9688
= 9694 1
+ 7941 9516
+ 608 9688
+ 9697 8414
= 9698 1
+ 9313 9516
+ 464 7961
+ 9701 8414
= 9702 1
+ 9495 142
+ 9374 9704
* 786 150
+ 464 9706
= 1 9707
= 9707 1
+ 9374 9495
+ 142 9710
* 5 786
* 127 786
+ 9712 9713
+ 464 9714
= 9715 1
+ 142 9495
+ 9374 9717
+ 464 9713
+ 9712 9719
+ 9712 1
= 9720 9721
spec 4899 9495 4900
refl 9718
law 9724
subst 9722 9717 9704 9723 9725
+ 464 9721
+ 9712 1885
= 9727 9728
+ 608 8
+ 5 1552
= 9730 9731
all 9732
spec 34 142 2118
spec 9733 9374 9734
spec 9729 9495 9735
subst 9716 9718 9705 9726 9736
= 9707 1885
= 9706 1
* 615 42
* 786 4682
= 9741 1
+ 2568 9516
+ 7961 8414
= 9744 1
+ 9374 9516
+ 9712 8414
= 9747 9721
* 1 786
= 2661 9749
spec 66 615 2118
spec 9750 17 9751
refl 9746
law 9753
subst 9748 9516 9495 9752 9754
+ 1 8414
= 9744 9756
spec 9750 1 9751
refl 9743
law 9759
subst 9757 2568 9374 9758 9760
subst 9745 9746 9710 9755 9761
* 786 8
+ 7961 2661
= 9763 9764
* 819 8
+ 9660 2702
= 9766 9767
all 9768
spec 74 615 2118
spec 9769 1 9770
spec 9765 17 9771
subst 9742 9743 9710 9762 9772
= 9706 2661
+ 1 127
= 128 9775
spec 15 17 2118
spec 9776 1 9777
refl 9679
law 9779
subst 9774 25 42 9778 9780
subst 9739 9740 9710 9773 9781
refl 9680
law 9783
subst 9738 9679 9710 9782 9784
subst 9709 9711 9705 9737 9785
subst 9708 9680 9705 9786 9784
+ 9374 142
+ 9788 9495
+ 9712 464
+ 9790 9713
= 9791 1
+ 9790 1
= 9793 9728
* 17 819
+ 9795 5
+ 9796 1
+ 9795 8
= 9797 9798
all 9799
spec 23 9374 2118
spec 9800 142 9801
spec 9794 9495 9802
subst 9792 9718 9705 9726 9803
+ 9788 9516
+ 9790 8414
= 9806 9793
refl 9805
law 9808
subst 9807 9516 9495 9752 9809
= 9702 9756
= 9701 1
+ 142 9374
spec 4899 9374 4900
= 9701 1885
refl 9313
law 9816
subst 9815 2568 9374 9758 9817
subst 9812 9813 9788 9814 9818
refl 9700
law 9820
subst 9811 9313 9788 9819 9821
subst 9703 9805 9789 9810 9822
subst 9703 9789 9705 9804 9823
subst 9703 9705 9680 9787 9824
= 9698 9756
refl 9696
law 9827
subst 9826 7941 9313 2118 9828
subst 9699 9700 9680 9825 9829
+ 9495 464
+ 9383 9831
= 1 9698
+ 9383 464
+ 9834 9495
* 17 786
+ 9836 608
+ 9837 9713
= 9838 1
+ 464 9495
+ 9383 9840
+ 608 9713
+ 9836 9842
+ 9836 1
= 9843 9844
+ 1 608
= 1552 9846
spec 15 464 2118
spec 9847 9495 9848
refl 9841
law 9850
subst 9845 9840 9831 9849 9851
+ 9837 1
+ 9836 1552
= 9853 9854
* 127 819
+ 9856 5
+ 9857 1
+ 9856 8
= 9858 9859
all 9860
spec 23 9383 2118
spec 9861 464 9862
spec 9855 9495 9863
subst 9839 9841 9832 9852 9864
+ 9834 9516
+ 9837 8414
= 9867 9853
refl 9866
law 9869
subst 9868 9516 9495 9752 9870
= 9697 1
+ 464 9383
spec 9847 9383 9848
= 9697 1552
spec 9750 5 9751
refl 7941
law 9877
subst 9875 7940 9383 9876 9878
subst 9872 9873 9834 9874 9879
subst 9826 7941 9834 9880 9828
subst 9699 9866 9835 9871 9881
subst 9699 9835 9832 9865 9882
subst 9833 9696 9832 9883 9828
+ 9831 9383
+ 9713 608
+ 9886 9836
= 9887 1
+ 9495 9834
+ 9713 9844
+ 9713 1
+ 9836 9891
= 9890 9892
* 142 819
+ 9894 8
+ 9894 1
+ 5 9896
= 9895 9897
all 9898
spec 34 9495 2118
spec 9899 9383 9900
spec 9893 464 9901
+ 9495 9873
+ 608 9836
+ 9713 9904
= 9905 9891
refl 9903
law 9907
subst 9906 9873 9834 9874 9908
+ 9886 1
+ 9713 1552
= 9910 9911
+ 9894 5
+ 9913 1
= 9914 9895
all 9915
spec 23 9495 2118
spec 9916 464 9917
spec 9912 9383 9918
subst 9888 9903 9889 9909 9919
subst 9888 9889 9832 9902 9920
+ 9831 7940
+ 9886 9688
= 9923 9910
refl 9922
law 9925
subst 9924 7940 9383 9876 9926
+ 1 9688
= 9694 9928
= 9693 1
= 9693 1552
refl 9691
law 9932
subst 9931 9516 9495 9752 9933
subst 9930 9840 9831 9849 9934
refl 9692
law 9936
subst 9929 9691 9831 9935 9937
subst 9695 9922 9885 9927 9938
subst 9695 9885 9832 9921 9939
subst 9695 9832 9696 9884 9940
subst 9695 9696 9680 9830 9941
= 9689 9928
refl 9685
law 9944
subst 9943 9684 9691 2118 9945
subst 9690 9692 9680 9942 9946
+ 9424 608
+ 9383 9948
= 1 9689
+ 9948 9383
* 142 786
+ 9952 615
+ 9953 9836
= 9954 1
+ 9383 608
+ 9424 9956
+ 9952 9844
+ 9952 1
+ 9836 9959
= 9958 9960
* 464 819
+ 9962 8
+ 9962 1
+ 5 9964
= 9963 9965
all 9966
spec 34 9424 2118
spec 9967 9383 9968
spec 9961 608 9969
+ 608 9383
+ 9424 9971
+ 615 9836
+ 9952 9973
= 9974 9959
+ 1 615
= 2531 9976
spec 15 608 2118
spec 9977 9383 9978
refl 9972
law 9980
subst 9975 9971 9956 9979 9981
+ 9953 1
+ 9952 2531
= 9983 9984
+ 9962 5
+ 9986 1
= 9987 9963
all 9988
spec 23 9424 2118
spec 9989 608 9990
spec 9985 9383 9991
subst 9955 9972 9957 9982 9992
subst 9955 9957 9949 9970 9993
+ 9948 7940
+ 9953 9688
= 9996 9983
refl 9995
law 9998
subst 9997 7940 9383 9876 9999
= 9687 1
+ 608 9424
spec 9977 9424 9978
= 9687 2531
spec 9750 127 9751
refl 9684
law 10006
subst 10004 9346 9424 10005 10007
subst 10001 10002 9948 10003 10008
subst 9943 9684 9948 10009 9945
subst 9690 9995 9951 10000 10010
subst 9690 9951 9949 9994 10011
subst 9950 9685 9949 10012 9945
+ 9383 9424
+ 608 10014
+ 9836 9952
+ 615 10016
= 10017 1
+ 9383 10002
+ 615 9952
+ 9836 10020
= 10021 9844
refl 10019
law 10023
subst 10022 10002 9948 10003 10024
+ 615 9844
+ 9836 2531
= 10026 10027
+ 786 8
+ 5 2603
= 10029 10030
all 10031
spec 34 608 2118
spec 10032 9383 10033
spec 10028 9424 10034
subst 10018 10019 9949 10025 10035
= 9671 2531
= 9670 1
* 615 4682
* 786 4687
= 10040 1
+ 7940 9346
+ 9688 9686
= 10043 1
+ 9383 9346
+ 9836 9686
= 10046 9844
refl 10045
law 10048
subst 10047 9346 9424 10005 10049
+ 1 9686
= 10043 10051
refl 10042
law 10053
subst 10052 7940 9383 9876 10054
subst 10044 10045 10014 10050 10055
* 786 25
+ 9688 2661
= 10057 10058
spec 9769 5 9770
spec 10059 127 10060
subst 10041 10042 10014 10056 10061
= 9670 2661
refl 9677
law 10064
subst 10063 150 4682 4742 10065
subst 10038 10039 10014 10062 10066
refl 9678
law 10068
subst 10037 9677 10014 10067 10069
subst 9683 10015 9949 10036 10070
subst 9683 9949 9685 10013 10071
subst 9683 9685 9680 9947 10072
mp 9681 9682 10073
intro 10074
mp 9675 9676 10075
intro 10076
mp 9669 2118 10077
intro 10078
gen 10079
mp 9316 2118 10080
intro 10081
dne 10082
mp 9659 2118 10083
intro 10084
gen 10085
mp 9319 2118 10086
intro 10087
dne 10088
mp 9651 2118 10089
intro 10090
gen 10091
mp 1046 2118 10092
intro 10093
dne 10094
mp 9644 2118 10095
intro 10096
gen 10097
mp 1049 2118 10098
intro 10099
dne 10100
intro 10101
intro 10102
gen 10103
gen 10104
gen 10105
gen 10106
mp 1072 9637 10107
intro 10108
+ 127 161
= 1075 10110
imp 10111 89
all 10112
imp 10113 89
= 1075 161
imp 10115 89
all 10116
imp 10117 89
= 1042 2231
imp 10119 89
all 10120
imp 10121 89
= 1042 142
imp 10123 89
all 10124
imp 10125 89
imp 10122 10126
imp 1989 10127
= 2496 18
imp 10129 89
all 10130
imp 10131 89
imp 10132 2826
imp 2500 10133
all 10134
spec 1022 127 2118
spec 10135 17 10136
spec 10128 163 10137
= 163 163
spec 10116 5 2118
refl 163
law 10141
mp 10139 10140 10142
intro 10143
mp 10118 10138 10144
= 353 1024
spec 10112 1 2118
= 1 10110
refl 1024
law 10149
subst 10148 1024 1025 2118 10150
+ 0 1073
= 1 10152
= 10152 1
+ 0 3167
spec 3 3167 2118
= 10152 2
refl 1025
law 10158
subst 10157 353 3167 3191 10159
subst 10154 10155 3167 10156 10160
subst 10153 1025 3167 10161 10159
subst 5089 3167 1025 10162 3191
subst 5089 1025 1024 10151 10163
mp 10146 10147 10164
intro 10165
mp 10114 10145 10166
mp 1100 2118 10167
intro 10168
gen 10169
mp 1028 2118 10170
intro 10171
dne 10172
mp 357 2118 10173
intro 10174
gen 10175
mp 1031 2118 10176
intro 10177
dne 10178
intro 10179
gen 10180
gen 10181
mp 1039 10109 10182
intro 10183
+ 5 17
= 353 10185
imp 10186 89
all 10187
imp 10188 89
= 1075 18
imp 10190 89
all 10191
imp 10192 89
imp 10193 2072
imp 4055 10194
= 1042 18
imp 10196 89
all 10197
imp 10198 89
imp 10199 1989
imp 2341 10200
all 10201
spec 1017 17 2118
spec 10202 1 10203
spec 10195 5 10204
mp 1013 10205 2118
spec 4771 1 4772
subst 2072 8 13 10207 2118
mp 10189 10206 10208
intro 10209
intro 10210
gen 10211
gen 10212
gen 10213
mp 1023 10184 10214
intro 10215
= 1075 1890
imp 10217 89
all 10218
+ 142 127
+ 10220 1
= 10221 142
imp 10222 89
all 10223
imp 10224 89
spec 102 142 2118
subst 2500 0 17 8895 10226
intro 10227
= 128 0
imp 10229 89
all 10230
imp 10231 89
spec 918 17 2118
+ 127 142
+ 10234 1
+ 0 142
= 10235 10236
imp 10237 89
all 10238
imp 10239 89
+ 0 5
= 4908 10241
imp 10242 89
all 10243
imp 10244 89
= 143 0
imp 10246 89
all 10247
imp 10248 89
imp 10245 10249
+ 571 1
= 10251 18
imp 10252 89
all 10253
imp 10254 89
imp 10255 1889
all 10256
spec 181 17 2118
spec 10257 0 10258
spec 10250 127 10259
= 10221 10236
imp 10261 89
all 10262
imp 10263 89
= 10235 10220
imp 10265 89
all 10266
imp 10267 89
+ 142 464
+ 10269 1
+ 464 142
= 10270 10271
imp 10272 89
all 10273
imp 10274 89
+ 10271 1
= 10276 5
imp 10277 89
all 10278
imp 10279 89
= 10270 5
imp 10281 89
all 10282
imp 10283 89
imp 10280 10284
imp 10275 10285
+ 0 127
+ 464 608
+ 10288 1
= 10289 17
imp 10290 89
all 10291
imp 10292 89
= 10289 5
imp 10294 89
all 10295
imp 10296 89
imp 123 10297
imp 10293 10298
all 10299
+ 17 127
spec 140 10301 2118
spec 10300 1890 10302
spec 10286 10287 10303
= 10301 1890
= 10234 1
imp 10306 10284
spec 125 10301 2118
spec 10307 1890 10308
= 1 10220
spec 4707 17 4708
refl 1890
law 10312
subst 10310 1890 10301 10311 10313
mp 10305 10309 10314
mp 10268 10304 10315
= 143 10236
imp 10317 89
all 10318
imp 10319 89
= 10276 464
imp 10321 89
all 10322
imp 10323 89
imp 2766 10280
imp 10324 10325
+ 3248 1
= 10327 17
imp 10328 89
all 10329
imp 10330 89
= 10327 5
imp 10332 89
all 10333
imp 10334 89
imp 123 10335
imp 10331 10336
all 10337
spec 140 1890 2118
spec 10338 127 10339
spec 10326 10287 10340
mp 10225 10341 2118
= 127 10287
imp 5784 2766
spec 125 127 2118
spec 10344 10287 10345
= 1 10236
spec 3 127 2118
refl 10287
law 10349
subst 10347 10287 127 10348 10350
mp 10343 10346 10351
mp 10320 10342 10352
mp 10264 10316 10353
mp 10240 10260 10354
mp 10232 10233 10355
mp 944 10228 10356
intro 10357
= 8358 142
imp 10359 89
all 10360
imp 10361 89
= 10221 1040
imp 10363 89
all 10364
imp 10365 89
= 10276 2883
imp 10367 89
all 10368
imp 10369 89
+ 2883 1
= 10371 5
imp 10372 89
all 10373
imp 10374 89
imp 10375 10280
imp 10370 10376
spec 10338 1075 10339
spec 10377 127 10378
= 1890 1075
= 10220 1
imp 10381 10280
spec 125 1890 2118
spec 10382 1075 10383
= 1 1040
refl 1075
law 10386
subst 10385 1075 1890 2118 10387
mp 10380 10384 10388
mp 10366 10379 10389
= 8147 142
imp 10391 89
all 10392
imp 10393 89
= 8358 2872
imp 10395 89
all 10396
imp 10397 89
= 10371 3049
imp 10399 89
all 10400
imp 10401 89
+ 3049 1
= 10403 5
imp 10404 89
all 10405
imp 10406 89
imp 10407 10375
imp 10402 10408
+ 9346 1
= 10410 17
imp 10411 89
all 10412
imp 10413 89
= 10410 5
imp 10415 89
all 10416
imp 10417 89
imp 123 10418
imp 10414 10419
all 10420
spec 140 1075 2118
spec 10421 1073 10422
spec 10409 127 10423
= 1885 464
imp 10425 89
all 10426
imp 10427 89
= 1552 608
imp 10429 89
all 10430
imp 10431 89
= 10371 7201
imp 10433 89
all 10434
imp 10435 89
imp 123 10436
imp 10432 10437
= 2531 615
imp 10439 89
all 10440
imp 10441 89
+ 9516 1
= 10443 7940
imp 10444 89
all 10445
imp 10446 89
imp 123 10447
imp 10442 10448
all 10449
= 2603 127
imp 10451 89
all 10452
imp 10453 89
+ 9688 1
= 10455 163
imp 10456 89
all 10457
imp 10458 89
imp 123 10459
imp 10454 10460
all 10461
all 10462
spec 172 142 2118
spec 10463 142 10464
spec 10450 1 10465
spec 10438 5 10466
spec 107 142 2118
mp 10428 10467 10468
imp 387 379
spec 221 5 2118
spec 10470 1 10471
mp 215 10472 2118
mp 219 10469 10473
mp 10398 10424 10474
= 1073 127
= 2872 1
imp 10477 10407
spec 125 1073 2118
spec 10478 127 10479
mp 10476 10480 2118
mp 10394 10475 10481
mp 10362 10390 10482
mp 10225 10358 10483
mp 7545 2118 10484
intro 10485
= 2496 142
imp 10487 89
all 10488
imp 10489 89
spec 10488 1 2118
= 7921 10220
+ 1 7201
= 10493 4706
= 7201 142
imp 10494 10495
+ 1 9516
= 10497 13
= 9516 5
imp 10498 10499
all 10500
spec 46 1042 2118
spec 10501 127 10502
spec 10496 142 10503
= 9013 1
+ 2872 1042
+ 3049 7201
= 10507 1
* 464 25
* 608 150
= 10510 1
= 10510 2496
refl 10509
law 10513
subst 10512 25 5 2118 10514
subst 10511 1040 10220 2118 10515
= 1 10510
* 608 128
+ 3049 2496
= 10518 10519
* 615 8
+ 7940 2568
= 10521 10522
all 10523
spec 74 464 2118
spec 10524 17 10525
spec 10520 1 10526
subst 10517 10509 10506 10527 10514
subst 10508 10509 10220 10516 10528
= 9013 10493
= 1 3049
refl 2872
law 10532
subst 10531 2872 142 2118 10533
refl 7921
law 10535
subst 10530 142 2872 10534 10536
subst 10505 10506 10220 10529 10537
mp 10492 10504 10538
mp 7542 10491 10539
intro 10540
mp 10490 2118 10541
intro 10542
gen 10543
mp 122 2118 10544
intro 10545
dne 10546
mp 7545 2118 10547
intro 10548
mp 215 10486 10549
intro 10550
dne 10551
mp 7545 2118 10552
intro 10553
gen 10554
mp 10219 2118 10555
intro 10556
dne 10557
mp 4055 2118 10558
intro 10559
gen 10560
mp 356 2118 10561
intro 10562
dne 10563
intro 10564
intro 10565
gen 10566
gen 10567
gen 10568
mp 1018 10216 10569
intro 10570
mp 989 2118 2118
intro 10572
intro 10573
mp 991 2118 10574
intro 10575
dne 10576
mp 383 2118 2118
intro 10578
intro 10579
mp 988 10577 10580
intro 10581
dne 10582
mp 383 2118 10583
mp 991 2118 9064
intro 10585
dne 10586
mp 512 2118 10587
imp 593 512
imp 468 10589
all 10590
imp 10591 89
imp 6099 10592
imp 10593 89
imp 10594 89
imp 6994 10595
mp 10594 2118 2118
intro 10597
intro 10598
mp 10596 2118 10599
intro 10600
dne 10601
mp 10591 2118 2118
intro 10603
intro 10604
mp 10593 10602 10605
intro 10606
dne 10607
spec 10590 1 10608
mp 593 10609 2118
mp 512 10610 2118
intro 10611
intro 10612
gen 10613
mp 995 10588 10614
intro 10615
mp 998 10584 10616
intro 10617
intro 10618
gen 10619
gen 10620
gen 10621
mp 1005 10571 10622
intro 10623
imp 958 89
all 10625
imp 10626 89
imp 8143 89
all 10628
imp 10629 89
spec 10628 1 2118
imp 1142 8143
imp 1183 8170
all 10633
imp 8263 8196
all 10635
all 10636
spec 962 127 2118
spec 10637 17 10638
spec 10634 5 10639
spec 10632 1 10640
mp 934 10641 2118
mp 958 10631 10642
intro 10643
mp 10630 2118 10644
intro 10645
gen 10646
mp 936 2118 10647
intro 10648
dne 10649
mp 10627 2118 10650
intro 10651
gen 10652
mp 939 8798 10653
intro 10654
dne 10655
mp 981 2118 10656
intro 10657
= 5 5
imp 206 10659
+ 59 17
= 10661 17
imp 10662 89
all 10663
imp 10664 89
imp 10665 89
imp 201 10666
imp 10667 89
imp 344 10668
imp 10669 89
imp 10660 10670
imp 10671 89
spec 979 5 2118
intro 4799
mp 10660 2118 10674
mp 10669 10675 8864
intro 10676
mp 10672 10673 10677
intro 10678
mp 981 2118 10679
intro 10680
mp 207 10658 10681
intro 10682
dne 10683
gen 10684
gen 10685
mp 983 10624 10686
intro 10687
mp 946 2118 8899
mp 519 2118 8892
spec 949 5 2118
mp 933 2118 8278
intro 10692
dne 10693
mp 931 10691 10694
intro 10695
mp 951 10690 10696
intro 10697
intro 10698
mp 955 10689 10699
intro 10700
intro 10701
gen 10702
gen 10703
gen 10704
gen 10705
mp 963 10688 10706
intro 10707
spec 437 1 2118
mp 344 10709 2118
imp 8053 89
all 10711
imp 10712 89
imp 8066 89
all 10714
imp 10715 89
subst 965 5 208 2118 4799
= 7 183
imp 10718 89
all 10719
imp 10720 89
+ 1486 5
= 10722 142
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
imp 10721 10727
imp 10728 89
imp 10729 89
all 10730
spec 415 1 2118
spec 414 17 10732
+ 4316 1
= 10734 464
imp 10735 89
imp 7699 10736
imp 10737 89
imp 10738 89
all 10739
imp 10740 89
imp 10741 89
all 10742
imp 10743 89
= 7 659
imp 10745 89
all 10746
imp 10747 89
+ 664 1
= 10749 608
imp 10750 89
imp 10748 10751
imp 10752 89
imp 10753 89
all 10754
imp 10755 89
imp 10756 89
all 10757
imp 10758 89
spec 10757 1 2118
imp 682 10724
imp 10761 89
spec 10739 5 2118
mp 682 2118 2118
mp 10723 10764 2118
intro 10765
mp 10762 10763 10766
intro 10767
mp 10741 10760 10768
intro 10769
mp 10759 2118 10770
intro 10771
gen 10772
mp 10725 2118 10773
intro 10774
dne 10775
intro 10776
mp 10726 2118 2118
intro 10778
intro 10779
mp 10728 2118 10780
intro 10781
dne 10782
mp 10726 10777 10783
intro 10784
mp 10721 2118 2118
intro 10786
intro 10787
mp 10728 2118 10788
intro 10789
dne 10790
mp 10721 10785 10791
intro 10792
mp 10729 10793 2118
mp 10744 2118 10794
intro 10795
gen 10796
mp 10731 10733 10797
intro 10798
dne 10799
subst 10716 208 5 10717 10800
mp 10713 2118 10801
intro 10802
gen 10803
mp 211 10710 10804
intro 10805
dne 10806
intro 10807
gen 10808
gen 10809
mp 943 10708 10810
intro 10811
mp 102 2118 7307
spec 92 1 2118
mp 92 2118 10814
intro 2118
intro 10816
gen 10817
mp 922 10815 10818
intro 10819
mp 925 10813 10820
intro 10821
gen 10822
mp 929 10812 10823
intro 10824
spec 229 1 2118
spec 228 0 10826
mp 917 10827 2118
mp 112 10828 6856
intro 10829
gen 10830
mp 919 10825 10831
intro 10832
imp 1451 89
all 10834
imp 10835 89
imp 913 10836
all 10837
imp 1425 89
all 10839
imp 10840 89
ind 913
spec 10839 51 2118
mp 330 10843 2118
intro 10844
mp 10841 10842 10845
imp 5605 89
all 10847
imp 10848 89
spec 10847 58 2118
* 659 127
s 10851
+ 10852 1
= 10853 5556
imp 10854 89
all 10855
imp 10856 89
+ 5561 10851
= 17 10858
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
imp 10857 10863
imp 10864 89
imp 10865 89
imp 5553 10866
imp 10867 89
imp 10868 89
imp 276 10869
imp 10870 89
imp 10871 89
all 10872
imp 10873 89
imp 10874 89
all 10875
imp 10876 89
imp 1485 10877
spec 909 5 2118
spec 10878 1 10879
mp 868 10880 2118
mp 907 10850 10881
intro 10882
mp 10849 2118 10883
intro 10884
gen 10885
mp 912 2118 10886
intro 10887
dne 10888
intro 10889
gen 10890
mp 10838 10846 10891
mp 914 10833 10892
intro 10893
* 659 142
s 10895
+ 10896 1
= 10897 5556
imp 10898 89
all 10899
imp 10900 89
+ 5561 10895
= 17 10902
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
imp 10901 10907
imp 10908 89
imp 10909 89
imp 5553 10910
imp 10911 89
imp 10912 89
imp 276 10913
imp 10914 89
imp 10915 89
all 10916
imp 10917 89
imp 10918 89
all 10919
imp 10920 89
* 869 464
s 10922
+ 10923 1
= 10924 5669
imp 10925 89
all 10926
imp 10927 89
+ 5674 10922
= 17 10929
imp 10930 89
all 10931
imp 10932 89
imp 10933 89
imp 10928 10934
imp 10935 89
imp 10936 89
imp 5666 10937
imp 10938 89
imp 10939 89
imp 276 10940
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
all 10946
imp 10947 89
= 7 477
imp 10949 89
all 10950
imp 10951 89
* 1 477
+ 10953 5
= 608 10954
imp 10955 89
all 10956
imp 10957 89
imp 10958 89
imp 10952 10959
imp 10960 89
imp 10961 295
imp 5663 10962
all 10963
all 10964
imp 10965 89
imp 10936 10966
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
all 10972
imp 624 295
imp 5739 10974
all 10975
all 10976
imp 10977 89
imp 5758 10978
imp 10979 89
imp 10980 89
all 10981
imp 10982 89
imp 10983 89
all 10984
imp 10985 89
* 398 17
= 819 788
imp 10988 89
all 10989
imp 10990 89
imp 10991 89
imp 785 10992
imp 10993 89
imp 10994 295
imp 779 10995
all 10996
all 10997
imp 10998 89
imp 775 10999
imp 11000 89
imp 11001 89
all 11002
imp 11003 89
imp 11004 89
all 11005
imp 11006 89
all 11007
all 11008
spec 811 5 2118
spec 11009 1 11010
spec 809 398 11011
spec 10986 10987 11012
* 1544 608
s 11014
+ 11015 1
= 11016 5745
imp 11017 89
all 11018
imp 11019 89
+ 5750 11014
= 17 11021
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
imp 11020 11026
imp 11027 89
imp 11028 89
imp 5742 11029
imp 11030 89
imp 11031 89
imp 276 11032
imp 11033 89
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
= 184 1930
imp 11041 89
all 11042
imp 11043 89
imp 11044 315
all 11045
all 11046
* 1744 615
s 11048
+ 11049 1
s 1744
* 11051 5
s 11052
= 11050 11053
imp 11054 89
all 11055
imp 11056 89
* 1 11053
+ 11058 11048
= 17 11059
imp 11060 89
all 11061
imp 11062 89
imp 11063 89
imp 11057 11064
imp 11065 89
imp 11066 89
imp 11047 11067
imp 11068 89
imp 11069 89
imp 276 11070
imp 11071 89
imp 11072 89
all 11073
imp 11074 89
imp 11075 89
all 11076
imp 11077 89
= 127 269
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
imp 267 11083
imp 11084 89
= 464 307
imp 11086 89
all 11087
imp 11088 89
imp 11089 89
imp 305 11090
imp 11091 89
imp 6149 11092
imp 5739 11093
all 11094
all 11095
= 127 11021
imp 11097 89
all 11098
imp 11099 89
imp 11100 89
imp 11020 11101
imp 11102 89
imp 11103 89
imp 11096 11104
imp 11105 89
imp 11106 89
imp 11085 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
spec 11076 5 2118
spec 11110 1 2118
= 261 6616
imp 11115 89
all 11116
imp 11117 89
+ 6621 51
= 142 11119
imp 11120 89
all 11121
imp 11122 89
imp 11123 89
imp 11118 11124
imp 11125 89
= 331 869
imp 11127 89
all 11128
imp 11129 89
= 331 1544
imp 11131 89
all 11132
imp 11133 89
* 51 142
s 11135
= 7 11136
imp 11137 89
all 11138
imp 11139 89
* 1 11136
+ 11141 5
= 464 11142
imp 11143 89
all 11144
imp 11145 89
imp 11146 89
imp 11140 11147
imp 11148 89
imp 11149 6611
imp 11134 11150
spec 10964 0 2118
spec 11151 51 11152
spec 335 464 2118
mp 11130 11153 11154
mp 11126 11155 2118
mp 276 2118 11156
= 5 615
imp 11158 89
* 299 464
s 11160
= 298 11161
imp 11162 89
all 11163
imp 11164 89
* 1 11161
+ 11166 296
= 608 11167
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
imp 11165 11172
imp 11173 89
+ 299 1
= 11175 1744
imp 11176 89
all 11177
imp 11178 89
+ 5056 1
= 11180 1709
imp 11181 89
all 11182
imp 11183 89
* 5056 608
s 11185
= 7 11186
imp 11187 89
all 11188
imp 11189 89
* 1 11186
+ 11191 5
= 615 11192
imp 11193 89
all 11194
imp 11195 89
imp 11196 89
imp 11190 11197
imp 11198 89
* 5056 142
s 11200
= 7 11201
imp 11202 89
all 11203
imp 11204 89
* 1 11201
+ 11206 5
= 464 11207
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
imp 11205 11212
imp 11213 89
imp 11199 11214
imp 11184 11215
imp 795 10961
imp 11044 11217
all 11218
spec 11219 6 2118
spec 11216 58 11220
= 11180 6
imp 11222 89
all 11223
imp 11224 89
imp 2153 11225
spec 190 6 2118
spec 11226 615 11227
mp 1638 11228 2118
mp 11179 11221 11229
* 398 608
s 11231
= 7 11232
imp 11233 89
all 11234
imp 11235 89
* 1 11232
+ 11237 5
= 615 11238
imp 11239 89
all 11240
imp 11241 89
imp 11242 89
imp 11236 11243
imp 11244 89
= 6270 11186
imp 11246 89
all 11247
imp 11248 89
+ 11191 4316
= 615 11250
imp 11251 89
all 11252
imp 11253 89
imp 11254 89
imp 11249 11255
imp 11256 89
imp 11245 11257
imp 2696 11258
* 299 615
s 11260
= 298 11261
imp 11262 89
all 11263
imp 11264 89
* 1 11261
+ 11266 296
= 786 11267
imp 11268 89
all 11269
imp 11270 89
imp 11271 89
imp 11265 11272
imp 11273 89
imp 795 11274
imp 1740 11275
all 11276
spec 11277 5 2118
spec 11259 1 11278
mp 1638 11279 2118
all 11219
= 184 2444
imp 11282 89
all 11283
imp 11284 89
imp 11285 829
all 11286
all 11287
= 761 1709
imp 11289 89
all 11290
imp 11291 89
imp 720 11245
imp 11292 11293
imp 11288 11294
= 184 1607
imp 11296 89
all 11297
imp 11298 89
* 183 819
s 11300
= 7 11301
imp 11302 89
all 11303
imp 11304 89
* 1 11301
+ 11306 5
= 1558 11307
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
imp 11305 11312
imp 11313 89
imp 11314 795
imp 11299 11315
all 11316
all 11317
imp 10961 795
imp 11044 11319
imp 11318 11320
all 11321
* 183 1558
s 11323
= 7 11324
imp 11325 89
all 11326
imp 11327 89
* 1 11324
+ 11329 5
= 1701 11330
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
imp 11328 11335
imp 11336 89
imp 11337 828
imp 607 11338
all 11339
all 11340
imp 624 828
imp 836 11342
imp 11341 11343
all 11344
all 11345
* 183 1701
s 11347
= 7 11348
imp 11349 89
all 11350
imp 11351 89
* 1 11348
+ 11353 5
= 1606 11354
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
imp 11352 11359
imp 11360 89
= 1558 617
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
imp 614 11366
imp 11367 89
imp 11361 11368
imp 607 11369
all 11370
all 11371
= 786 739
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
imp 737 11377
imp 11378 89
imp 11379 11314
imp 836 11380
imp 11372 11381
all 11382
all 11383
all 11384
* 183 1606
s 11386
= 7 11387
imp 11388 89
all 11389
imp 11390 89
* 1 11387
+ 11392 5
= 1569 11393
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
imp 11391 11398
imp 11399 89
imp 11400 624
imp 607 11401
all 11402
all 11403
imp 843 11337
imp 836 11405
imp 11404 11406
all 11407
all 11408
all 11409
all 11410
= 1598 821
imp 11412 89
all 11413
imp 11414 89
imp 11415 89
imp 818 11416
imp 11417 89
imp 11418 624
imp 607 11419
all 11420
all 11421
= 1606 617
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
imp 614 11427
imp 11428 89
imp 843 11429
imp 836 11430
imp 11422 11431
all 11432
all 11433
all 11434
all 11435
all 11436
spec 852 464 2118
spec 11437 142 11438
spec 11411 127 11439
spec 11385 17 11440
spec 11346 1544 11441
spec 11322 5 11442
spec 11295 1 11443
mp 11281 11444 2118
mp 5663 11445 2118
mp 295 11446 2118
mp 10961 11280 11447
mp 11174 11230 11448
intro 11449
= 25 786
imp 11451 89
all 11452
imp 11453 89
imp 1186 2153
imp 136 11455
spec 225 5 2118
spec 11456 615 11457
= 761 6
imp 11459 89
all 11460
imp 11461 89
imp 11462 136
spec 367 5 2118
spec 11463 615 11464
mp 5663 11465 2118
mp 11454 11458 11466
mp 11159 11467 2118
mp 1638 11450 11468
mp 314 2118 11469
intro 11470
* 6 17
s 11472
+ 11473 1
s 6
* 11475 142
s 11476
= 11474 11477
imp 11478 89
all 11479
imp 11480 89
* 1 11477
+ 11482 11472
= 464 11483
imp 11484 89
all 11485
imp 11486 89
imp 11487 89
imp 11481 11488
imp 11489 89
subst 965 5 615 2118 4799
+ 1711 1
s 1709
* 11493 142
s 11494
= 11492 11495
imp 11496 89
all 11497
imp 11498 89
* 1 11495
+ 11500 1710
= 464 11501
imp 11502 89
all 11503
imp 11504 89
imp 11505 89
imp 11499 11506
imp 11507 89
* 1744 127
s 11509
= 7 11510
imp 11511 89
all 11512
imp 11513 89
* 1 11510
+ 11515 5
= 142 11516
imp 11517 89
all 11518
imp 11519 89
imp 11520 89
imp 11514 11521
imp 11522 89
= 1545 11510
imp 11524 89
all 11525
imp 11526 89
+ 11515 615
= 142 11528
imp 11529 89
all 11530
imp 11531 89
imp 11532 89
imp 11527 11533
imp 11534 89
* 1709 142
s 11536
= 2915 11537
imp 11538 89
all 11539
imp 11540 89
* 1 11537
+ 11542 786
= 464 11543
imp 11544 89
all 11545
imp 11546 89
imp 11547 89
imp 11541 11548
imp 11549 89
= 7 11537
imp 11551 89
all 11552
imp 11553 89
+ 11542 5
= 464 11555
imp 11556 89
all 11557
imp 11558 89
imp 11559 89
imp 11554 11560
imp 11561 89
imp 11562 5230
imp 11550 11563
* 1930 464
s 11565
= 184 11566
imp 11567 89
all 11568
imp 11569 89
* 1 11566
+ 11571 17
= 608 11572
imp 11573 89
all 11574
imp 11575 89
imp 11576 89
imp 11570 11577
imp 11578 89
= 7 11566
imp 11580 89
all 11581
imp 11582 89
+ 11571 5
= 608 11584
imp 11585 89
all 11586
imp 11587 89
imp 11588 89
imp 11583 11589
imp 11590 89
imp 11591 119
imp 11579 11592
all 11593
= 184 11232
imp 11595 89
all 11596
imp 11597 89
+ 11237 17
= 615 11599
imp 11600 89
all 11601
imp 11602 89
imp 11603 89
imp 11598 11604
imp 11605 89
imp 11245 119
imp 11606 11607
all 11608
all 11609
= 786 558
imp 11611 89
all 11612
imp 11613 89
imp 11614 89
imp 556 11615
imp 11616 89
= 786 713
imp 11618 89
all 11619
imp 11620 89
imp 11621 89
imp 712 11622
imp 11623 89
imp 11624 119
imp 11617 11625
all 11626
all 11627
all 11628
spec 726 127 2118
spec 11629 17 11630
spec 11610 615 11631
spec 11594 608 11632
spec 11564 1 11633
* 1744 464
s 11635
= 1545 11636
imp 11637 89
all 11638
imp 11639 89
* 1 11636
+ 11641 615
= 608 11642
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
imp 11640 11647
imp 11648 89
= 2915 1744
imp 11650 89
all 11651
imp 11652 89
= 2931 1709
imp 11654 89
all 11655
imp 11656 89
* 1709 608
s 11658
= 7 11659
imp 11660 89
all 11661
imp 11662 89
* 1 11659
+ 11664 5
= 615 11665
imp 11666 89
all 11667
imp 11668 89
imp 11669 89
imp 11663 11670
imp 11671 89
imp 11672 11562
imp 11657 11673
spec 11219 615 2118
spec 11674 608 11675
spec 107 1544 2118
mp 11653 11676 11677
mp 11649 11678 2118
mp 11535 11634 11679
= 184 521
imp 11681 89
all 11682
imp 11683 89
* 1 521
+ 11685 17
= 464 11686
imp 11687 89
all 11688
imp 11689 89
imp 11690 89
imp 11684 11691
imp 11692 89
subst 11693 5 615 2118 2118
mp 11523 11680 11694
subst 11508 608 1 11695 2118
subst 11490 615 5 11491 11696
mp 314 2118 11697
intro 11698
mp 11159 11471 11699
intro 11700
dne 11701
intro 11702
intro 11703
gen 11704
gen 11705
mp 5666 2118 11706
mp 10936 11707 2118
intro 11708
mp 10939 11157 11709
intro 11710
mp 10942 11114 11711
intro 11712
mp 11112 11113 11713
intro 11714
intro 11715
mp 10965 2118 2118
intro 11717
intro 11718
mp 10967 2118 11719
intro 11720
dne 11721
mp 10965 11716 11722
intro 11723
mp 10936 2118 2118
intro 11725
intro 11726
mp 10967 2118 11727
intro 11728
dne 11729
mp 10936 11724 11730
intro 11731
mp 10968 11732 2118
mp 11078 2118 11733
intro 11734
gen 11735
mp 10970 2118 11736
intro 11737
dne 11738
mp 11040 2118 11739
intro 11740
gen 11741
mp 10973 11013 11742
intro 11743
dne 11744
intro 11745
mp 775 2118 2118
intro 11747
intro 11748
mp 858 2118 11749
intro 11750
dne 11751
mp 775 11746 11752
intro 11753
mp 856 2118 2118
intro 11755
intro 11756
mp 858 2118 11757
intro 11758
dne 11759
mp 856 11754 11760
intro 11761
mp 859 2118 2118
intro 11763
intro 11764
mp 861 2118 11765
intro 11766
dne 11767
mp 859 11762 11768
intro 11769
mp 861 2118 6562
intro 11771
dne 11772
mp 276 11770 11773
intro 11774
mp 862 11775 2118
mp 10948 2118 11776
intro 11777
gen 11778
mp 864 2118 11779
intro 11780
dne 11781
mp 10921 2118 11782
intro 11783
gen 11784
mp 867 2118 11785
intro 11786
dne 11787
intro 11788
gen 11789
gen 11790
mp 910 10894 11791
intro 11792
* 398 615
s 11794
= 7 11795
imp 11796 89
all 11797
imp 11798 89
* 1 11795
+ 11800 5
= 786 11801
imp 11802 89
all 11803
imp 11804 89
imp 11805 89
imp 11799 11806
imp 11807 89
imp 11808 89
all 11809
imp 828 89
all 11811
imp 11812 89
= 1558 288
imp 11814 89
all 11815
imp 11816 89
imp 11817 89
imp 286 11818
imp 11819 89
imp 11820 89
all 11821
imp 11822 89
all 11823
spec 435 608 2118
spec 11824 464 11825
spec 11813 5 11826
= 184 11795
imp 11828 89
all 11829
imp 11830 89
+ 11800 17
= 786 11832
imp 11833 89
all 11834
imp 11835 89
imp 11836 89
imp 11831 11837
imp 11838 89
* 657 786
s 11840
= 7 11841
imp 11842 89
all 11843
imp 11844 89
* 1 11841
+ 11846 5
= 819 11847
imp 11848 89
all 11849
imp 11850 89
imp 11851 89
imp 11845 11852
imp 11853 89
* 657 608
s 11855
= 184 11856
imp 11857 89
all 11858
imp 11859 89
* 1 11856
+ 11861 17
= 615 11862
imp 11863 89
all 11864
imp 11865 89
imp 11866 89
imp 11860 11867
imp 11868 89
= 7 11856
imp 11870 89
all 11871
imp 11872 89
+ 11861 5
= 615 11874
imp 11875 89
all 11876
imp 11877 89
imp 11878 89
imp 11873 11879
imp 11880 89
imp 11881 119
imp 11869 11882
* 659 615
s 11884
= 184 11885
imp 11886 89
all 11887
imp 11888 89
* 1 11885
+ 11890 17
= 786 11891
imp 11892 89
all 11893
imp 11894 89
imp 11895 89
imp 11889 11896
imp 11897 89
= 7 11885
imp 11899 89
all 11900
imp 11901 89
+ 11890 5
= 786 11903
imp 11904 89
all 11905
imp 11906 89
imp 11907 89
imp 11902 11908
imp 11909 89
imp 11910 119
imp 11898 11911
all 11912
* 398 786
s 11914
= 184 11915
imp 11916 89
all 11917
imp 11918 89
* 1 11915
+ 11920 17
= 819 11921
imp 11922 89
all 11923
imp 11924 89
imp 11925 89
imp 11919 11926
imp 11927 89
= 7 11915
imp 11929 89
all 11930
imp 11931 89
+ 11920 5
= 819 11933
imp 11934 89
all 11935
imp 11936 89
imp 11937 89
imp 11932 11938
imp 11939 89
imp 11940 119
imp 11928 11941
all 11942
all 11943
= 1558 558
imp 11945 89
all 11946
imp 11947 89
imp 11948 89
imp 556 11949
imp 11950 89
= 1558 713
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
imp 712 11956
imp 11957 89
imp 11958 119
imp 11951 11959
all 11960
all 11961
all 11962
spec 726 464 2118
spec 11963 142 11964
spec 11944 17 11965
spec 11913 1 11966
spec 11883 5 11967
imp 11854 11881
imp 1884 11969
imp 779 11315
all 11971
spec 11972 17 2118
spec 11970 1 11973
mp 2345 11974 2118
mp 11808 11975 2118
mp 6269 11968 11976
mp 6449 11977 2118
subst 11854 1 5 11978 2118
mp 11839 2118 11979
intro 11980
gen 11981
mp 11810 11827 11982
intro 11983
dne 11984
intro 11985
intro 11986
intro 11987
gen 11988
gen 11989
gen 11990
gen 11991
gen 11992
gen 11993
gen 11994
mp 853 11793 11995
intro 11996
imp 463 383
imp 344 11998
all 11999
+ 2536 1
= 12001 5
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
imp 12000 12006
imp 12007 89
imp 12008 89
imp 344 12009
imp 12010 89
imp 12011 89
all 12012
+ 2019 1
= 12014 5
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
imp 386 12019
imp 12020 89
imp 12021 89
imp 344 12022
imp 12023 89
imp 12024 89
all 12025
imp 12026 89
spec 396 128 2118
spec 12027 5 12028
imp 828 295
imp 1455 12030
all 12031
all 12032
imp 12033 89
imp 1526 12034
imp 12035 89
imp 12036 89
all 12037
imp 12038 89
imp 12039 89
all 12040
imp 12041 89
imp 795 746
imp 779 12043
all 12044
all 12045
imp 12046 89
all 12047
= 8 464
imp 12049 89
all 12050
imp 12051 89
imp 12052 383
imp 344 12053
all 12054
imp 828 746
imp 1455 12056
all 12057
all 12058
imp 12059 89
all 12060
imp 12061 89
imp 2772 12062
imp 12055 12063
imp 344 12064
= 2531 5
imp 12066 89
all 12067
imp 12068 89
imp 11314 746
imp 607 12070
all 12071
all 12072
imp 12073 89
all 12074
imp 12075 89
imp 12069 12076
imp 386 12077
imp 344 12078
all 12079
= 1701 617
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
imp 614 12085
imp 12086 89
imp 12087 746
imp 607 12088
all 12089
all 12090
imp 12091 89
all 12092
imp 12093 89
imp 6315 12094
imp 386 12095
imp 344 12096
all 12097
all 12098
spec 759 142 2118
spec 12099 127 12100
spec 12080 17 12101
spec 12065 1 12102
mp 344 12103 2118
mp 12000 12104 2118
= 1885 2536
imp 12106 89
all 12107
imp 12108 89
= 1552 2019
imp 12110 89
all 12111
imp 12112 89
imp 12018 2772
imp 12113 12114
imp 123 12069
imp 2535 12116
all 12117
spec 140 142 2118
spec 12118 2231 12119
spec 12115 1 12120
= 2231 2231
spec 12107 5 2118
refl 2231
law 12124
mp 12122 12123 12125
intro 12126
mp 12109 12121 12127
mp 12005 12128 2118
mp 2766 12105 12129
imp 11314 295
imp 1638 12131
all 12132
all 12133
imp 12134 89
imp 4459 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
imp 12140 89
all 12141
imp 12142 89
= 658 10852
imp 12144 89
all 12145
imp 12146 89
* 1 10852
+ 12148 142
= 5 12149
imp 12150 89
all 12151
imp 12152 89
imp 12153 89
imp 12147 12154
imp 12155 89
= 142 10954
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
imp 10952 12161
imp 12162 89
= 127 10954
imp 12164 89
all 12165
imp 12166 89
imp 12167 89
imp 10952 12168
imp 12169 89
imp 12163 12170
imp 1455 12171
all 12172
all 12173
imp 12174 89
imp 12156 12175
imp 12176 89
imp 12177 89
all 12178
imp 12052 512
imp 344 12180
all 12181
imp 8591 593
imp 344 12183
all 12184
* 869 142
s 12186
= 184 12187
imp 12188 89
all 12189
imp 12190 89
* 1 12187
+ 12192 17
= 5 12193
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
imp 12191 12198
imp 12199 89
= 464 617
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
imp 614 12205
imp 12206 89
imp 12207 631
imp 1638 12208
all 12209
all 12210
imp 12211 89
imp 12200 12212
imp 12213 89
imp 12214 89
all 12215
imp 12216 89
imp 379 12217
imp 12185 12218
imp 589 12219
imp 379 468
imp 344 12221
all 12222
= 5 6442
imp 12224 89
all 12225
imp 12226 89
imp 12227 89
imp 6441 12228
imp 12229 89
= 608 788
imp 12231 89
all 12232
imp 12233 89
imp 12234 89
imp 785 12235
imp 12236 89
= 127 788
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
imp 785 12242
imp 12243 89
imp 12237 12244
imp 607 12245
all 12246
all 12247
imp 12248 89
imp 12230 12249
imp 12250 89
imp 12251 89
all 12252
imp 12253 89
imp 463 12254
imp 12223 12255
imp 459 12256
all 12257
spec 647 1 2118
spec 646 5 12259
spec 12258 127 12260
spec 12220 17 12261
mp 340 12262 2118
mp 12182 12263 2118
= 12014 17
imp 12265 89
all 12266
imp 12267 89
= 128 2019
imp 12269 89
all 12270
imp 12271 89
+ 615 142
= 143 12273
imp 12274 89
all 12275
imp 12276 89
+ 12273 1
= 12278 5
imp 12279 89
all 12280
imp 12281 89
imp 12282 731
imp 12277 12283
spec 6844 2536 6845
spec 12284 5 12285
+ 17 464
= 12287 2536
spec 12270 464 2118
spec 9776 464 9777
mp 12288 12289 12290
intro 12291
mp 12272 12286 12292
mp 12268 12293 2118
mp 132 12264 12294
= 2522 3222
imp 12296 89
all 12297
imp 12298 89
+ 3227 608
= 17 12300
imp 12301 89
all 12302
imp 12303 89
imp 12304 89
imp 12299 12305
imp 12306 89
imp 11337 295
imp 3217 12308
all 12309
all 12310
imp 12311 89
imp 12307 12312
imp 12313 89
imp 12314 89
all 12315
imp 12316 89
imp 12317 89
all 12318
imp 12319 89
spec 12318 1 2118
imp 828 12170
imp 1455 12322
all 12323
all 12324
imp 12325 89
imp 12156 12326
imp 12327 89
spec 12138 17 2118
mp 12156 2118 2118
= 464 11238
imp 12331 89
all 12332
imp 12333 89
imp 12334 89
imp 11236 12335
imp 12336 89
= 142 11238
imp 12338 89
all 12339
imp 12340 89
imp 12341 89
imp 11236 12342
imp 12343 89
imp 12337 12344
imp 2602 12345
= 464 788
imp 12347 89
all 12348
imp 12349 89
imp 12350 89
imp 785 12351
imp 12352 89
imp 12237 12353
imp 3217 12354
all 12355
spec 12356 5 2118
spec 12346 1 12357
mp 1455 12358 2118
* 398 819
s 12360
= 7 12361
imp 12362 89
all 12363
imp 12364 89
* 1 12361
+ 12366 5
= 1558 12367
imp 12368 89
all 12369
imp 12370 89
imp 12371 89
imp 12365 12372
imp 12373 89
imp 12374 12337
imp 2602 12375
imp 11337 12237
imp 3217 12377
all 12378
spec 12379 5 2118
spec 12376 1 12380
mp 1455 12381 2118
mp 828 12382 2118
mp 12163 12359 12383
intro 12384
intro 12385
gen 12386
gen 12387
mp 12325 12330 12388
intro 12389
mp 12328 12329 12390
intro 12391
mp 12140 12321 12392
intro 12393
intro 12394
mp 12174 2118 2118
intro 12396
intro 12397
mp 12176 2118 12398
intro 12399
dne 12400
mp 12174 12395 12401
intro 12402
intro 12330
intro 12404
mp 12176 2118 12405
intro 12406
dne 12407
mp 12156 12403 12408
intro 12409
mp 12177 12410 2118
mp 12320 2118 12411
intro 12412
gen 12413
mp 12179 12295 12414
intro 12415
dne 12416
mp 12143 2118 12417
intro 12418
gen 12419
mp 12048 12130 12420
intro 12421
dne 12422
intro 12423
mp 12005 2118 2118
intro 12425
intro 12426
mp 12007 2118 12427
intro 12428
dne 12429
mp 12005 12424 12430
intro 12431
mp 12000 2118 2118
intro 12433
intro 12434
mp 12007 2118 12435
intro 12436
dne 12437
mp 12000 12432 12438
intro 12439
mp 12008 2118 2118
intro 12441
intro 12442
mp 12010 2118 12443
intro 12444
dne 12445
mp 12008 12440 12446
intro 12447
mp 344 2118 2118
intro 12449
intro 12450
mp 12010 2118 12451
intro 12452
dne 12453
mp 344 12448 12454
intro 12455
mp 12011 12456 2118
mp 12042 2118 12457
intro 12458
gen 12459
mp 12013 12029 12460
intro 12461
dne 12462
gen 12463
gen 12464
gen 12465
gen 12466
mp 812 11997 12467
intro 12468
imp 795 12170
imp 1228 12470
all 12471
all 12472
imp 12473 89
all 12474
imp 12475 89
imp 379 12476
all 12477
spec 12477 5 2118
mp 2085 12479 2305
intro 12480
= 184 657
imp 12482 89
all 12483
imp 12484 89
imp 12485 12470
all 12486
all 12487
imp 12488 89
all 12489
imp 12490 89
imp 519 12491
imp 12477 12492
all 12493
imp 280 747
all 12495
all 12496
imp 12497 89
all 12498
imp 12499 89
imp 2250 12500
ind 12477
= 0 288
imp 12503 89
all 12504
imp 12505 89
imp 12506 89
imp 286 12507
imp 12508 89
imp 10961 12509
imp 280 12510
all 12511
all 12512
spec 12498 0 2118
= 184 17
imp 12515 89
all 12516
imp 12517 89
spec 196 5 2118
= 761 0
imp 12520 89
all 12521
imp 12522 89
imp 112 2153
imp 12523 12524
spec 6328 0 6329
spec 12525 5 12526
mp 280 12527 2118
mp 2250 12528 2257
mp 12518 12519 12529
intro 12530
dne 12531
intro 12532
intro 12533
gen 12534
gen 12535
mp 12513 12514 12536
intro 12537
intro 12538
mp 12501 12502 12539
mp 379 2118 2118
imp 828 631
imp 5052 12542
all 12543
all 12544
imp 12545 89
all 12546
imp 12547 89
imp 11245 89
all 12549
imp 795 89
all 12551
imp 12552 89
= 819 288
imp 12554 89
all 12555
imp 12556 89
imp 12557 89
imp 286 12558
imp 12559 89
imp 12560 89
all 12561
imp 12562 89
all 12563
spec 435 464 2118
spec 12564 142 12565
spec 12553 5 12566
imp 11314 12244
imp 873 12568
all 12569
all 12570
imp 12571 89
all 12572
imp 12573 89
* 657 464
s 12575
= 184 12576
imp 12577 89
all 12578
imp 12579 89
* 1 12576
+ 12581 17
= 5 12582
imp 12583 89
all 12584
imp 12585 89
imp 12586 89
imp 12580 12587
imp 12588 89
imp 12353 12244
imp 779 12590
all 12591
all 12592
imp 12593 89
imp 12589 12594
imp 12595 89
imp 12596 89
all 12597
imp 12052 1295
imp 344 12599
all 12600
* 659 608
s 12602
= 184 12603
imp 12604 89
all 12605
imp 12606 89
* 1 12603
+ 12608 17
= 5 12609
imp 12610 89
all 12611
imp 12612 89
imp 12613 89
imp 12607 12614
imp 12615 89
= 608 821
imp 12617 89
all 12618
imp 12619 89
imp 12620 89
imp 818 12621
imp 12622 89
= 127 821
imp 12624 89
all 12625
imp 12626 89
imp 12627 89
imp 818 12628
imp 12629 89
imp 12623 12630
imp 1455 12631
all 12632
all 12633
imp 12634 89
imp 12616 12635
imp 12636 89
imp 12637 89
all 12638
imp 12639 89
imp 12052 12640
imp 12601 12641
imp 4067 12642
imp 379 2389
imp 344 12644
all 12645
= 5 11832
imp 12647 89
all 12648
imp 12649 89
imp 12650 89
imp 11831 12651
imp 12652 89
= 615 11307
imp 12654 89
all 12655
imp 12656 89
imp 12657 89
imp 11305 12658
imp 12659 89
= 127 11307
imp 12661 89
all 12662
imp 12663 89
imp 12664 89
imp 11305 12665
imp 12666 89
imp 12660 12667
imp 607 12668
all 12669
all 12670
imp 12671 89
imp 12653 12672
imp 12673 89
imp 12674 89
all 12675
imp 12676 89
imp 8591 12677
imp 12646 12678
imp 7782 12679
all 12680
= 786 617
imp 12682 89
all 12683
imp 12684 89
imp 12685 89
imp 614 12686
imp 12687 89
imp 12688 631
imp 607 12689
all 12690
all 12691
imp 12692 89
imp 603 12693
imp 12694 89
imp 12695 89
all 12696
imp 12697 89
imp 379 12698
imp 596 12699
imp 589 12700
all 12701
all 12702
spec 647 5 2118
spec 12703 127 12704
spec 12681 17 12705
spec 12643 1 12706
mp 459 12707 2118
= 8 615
imp 12709 89
all 12710
imp 12711 89
imp 12712 1295
imp 344 12713
spec 12714 1 2118
mp 344 12715 2118
= 143 608
imp 12717 89
all 12718
imp 12719 89
imp 2766 123
imp 7686 12721
spec 140 1 2118
spec 139 127 12723
spec 12722 464 12724
mp 463 12725 2118
mp 12720 12726 2118
mp 8591 12716 12727
intro 12728
intro 12729
gen 12730
mp 471 12708 12731
= 2531 142
imp 12733 89
all 12734
imp 12735 89
imp 6315 123
imp 11454 12737
spec 139 608 12723
spec 12738 127 12739
* 657 615
s 12741
= 7 12742
imp 12743 89
all 12744
imp 12745 89
* 1 12742
+ 12747 5
= 786 12748
imp 12749 89
all 12750
imp 12751 89
imp 12752 89
imp 12746 12753
imp 12754 89
= 8 786
imp 12756 89
all 12757
imp 12758 89
imp 12755 12759
= 8 819
imp 12761 89
all 12762
imp 12763 89
imp 828 12764
all 12765
= 8 1558
imp 12767 89
all 12768
imp 12769 89
imp 11820 12770
all 12771
all 12772
spec 652 608 2118
spec 12773 464 12774
spec 12766 17 12775
spec 12760 1 12776
mp 11245 12777 2118
mp 12712 12740 12778
mp 12736 12779 2118
mp 463 12732 12780
imp 11337 12630
imp 5550 12782
all 12783
all 12784
imp 12785 89
all 12786
imp 12787 89
spec 12786 1 2118
= 5 464
imp 12790 89
= 608 11933
imp 12792 89
all 12793
imp 12794 89
imp 12795 89
imp 11932 12796
imp 12797 89
= 142 11933
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
imp 11932 12803
imp 12804 89
imp 12798 12805
imp 2530 12806
= 464 11307
imp 12808 89
all 12809
imp 12810 89
imp 12811 89
imp 11305 12812
imp 12813 89
imp 12660 12814
imp 1638 12815
all 12816
spec 12817 5 2118
spec 12807 1 12818
mp 779 12819 2118
* 398 1558
s 12821
= 7 12822
imp 12823 89
all 12824
imp 12825 89
* 1 12822
+ 12827 5
= 1701 12828
imp 12829 89
all 12830
imp 12831 89
imp 12832 89
imp 12826 12833
imp 12834 89
imp 12835 12798
imp 2530 12836
imp 11361 12660
imp 1638 12838
all 12839
spec 12840 5 2118
spec 12837 1 12841
mp 779 12842 2118
mp 11314 12843 2118
mp 12353 12820 12844
intro 12845
spec 11456 464 11457
spec 11463 464 11464
mp 873 12848 2118
mp 7691 12847 12849
mp 12791 12850 2118
mp 779 12846 12851
mp 12244 2118 12852
intro 12853
* 6 786
s 12855
= 184 12856
imp 12857 89
all 12858
imp 12859 89
* 1 12856
+ 12861 17
= 142 12862
imp 12863 89
all 12864
imp 12865 89
imp 12866 89
imp 12860 12867
imp 12868 89
subst 965 5 464 2118 4799
* 869 819
s 12871
= 7 12872
imp 12873 89
all 12874
imp 12875 89
* 1 12872
+ 12877 5
= 1558 12878
imp 12879 89
all 12880
imp 12881 89
imp 12882 89
imp 12876 12883
imp 12884 89
* 1544 786
s 12886
= 7 12887
imp 12888 89
all 12889
imp 12890 89
* 1 12887
+ 12892 5
= 142 12893
imp 12894 89
all 12895
imp 12896 89
imp 12897 89
imp 12891 12898
imp 12899 89
= 658 12872
imp 12901 89
all 12902
imp 12903 89
+ 12877 142
= 1558 12905
imp 12906 89
all 12907
imp 12908 89
imp 12909 89
imp 12904 12910
imp 12911 89
* 1544 1558
s 12913
= 1568 12914
imp 12915 89
all 12916
imp 12917 89
* 1 12914
+ 12919 464
= 1701 12920
imp 12921 89
all 12922
imp 12923 89
imp 12924 89
imp 12918 12925
imp 12926 89
= 7 12914
imp 12928 89
all 12929
imp 12930 89
+ 12919 5
= 1701 12932
imp 12933 89
all 12934
imp 12935 89
imp 12936 89
imp 12931 12937
imp 12938 89
imp 12939 5784
imp 12927 12940
* 1744 1701
s 12942
= 184 12943
imp 12944 89
all 12945
imp 12946 89
* 1 12943
+ 12948 17
= 1606 12949
imp 12950 89
all 12951
imp 12952 89
imp 12953 89
imp 12947 12954
imp 12955 89
= 7 12943
imp 12957 89
all 12958
imp 12959 89
+ 12948 5
= 1606 12961
imp 12962 89
all 12963
imp 12964 89
imp 12965 89
imp 12960 12966
imp 12967 89
imp 12968 119
imp 12956 12969
all 12970
* 398 1606
s 12972
= 184 12973
imp 12974 89
all 12975
imp 12976 89
* 1 12973
+ 12978 17
= 1569 12979
imp 12980 89
all 12981
imp 12982 89
imp 12983 89
imp 12977 12984
imp 12985 89
= 7 12973
imp 12987 89
all 12988
imp 12989 89
+ 12978 5
= 1569 12991
imp 12992 89
all 12993
imp 12994 89
imp 12995 89
imp 12990 12996
imp 12997 89
imp 12998 119
imp 12986 12999
all 13000
all 13001
= 1598 558
imp 13003 89
all 13004
imp 13005 89
imp 13006 89
imp 556 13007
imp 13008 89
= 1598 713
imp 13010 89
all 13011
imp 13012 89
imp 13013 89
imp 712 13014
imp 13015 89
imp 13016 119
imp 13009 13017
all 13018
all 13019
all 13020
spec 726 819 2118
spec 13021 786 13022
spec 13002 464 13023
spec 12971 127 13024
spec 12941 1 13025
mp 12912 13026 2118
mp 12885 13027 2118
subst 12900 127 1 13028 2118
intro 13029
* 6 1558
s 13031
= 184 13032
imp 13033 89
all 13034
imp 13035 89
* 1 13032
+ 13037 17
= 1701 13038
imp 13039 89
all 13040
imp 13041 89
imp 13042 89
imp 13036 13043
imp 13044 89
subst 2390 464 5 12870 5330
subst 13045 5 464 13046 2118
mp 12885 13030 13047
subst 12869 464 5 12870 13048
mp 12244 2118 13049
intro 13050
mp 12791 12854 13051
intro 13052
dne 13053
intro 13054
intro 13055
gen 13056
gen 13057
mp 12571 12789 13058
intro 13059
intro 13060
mp 12593 2118 2118
intro 13062
intro 13063
mp 12595 2118 13064
intro 13065
dne 13066
mp 12593 13061 13067
intro 13068
mp 12589 2118 2118
intro 13070
intro 13071
mp 12595 2118 13072
intro 13073
dne 13074
mp 12589 13069 13075
intro 13076
mp 12596 13077 2118
mp 12788 2118 13078
intro 13079
gen 13080
mp 12598 12781 13081
intro 13082
dne 13083
mp 12574 2118 13084
intro 13085
gen 13086
mp 12550 12567 13087
intro 13088
dne 13089
mp 12548 2118 13090
intro 13091
gen 13092
mp 12475 12541 13093
intro 13094
dne 13095
intro 13096
imp 201 123
imp 2282 13098
spec 139 208 12723
spec 13099 17 13100
spec 117 1 2118
mp 117 13101 13102
mp 519 13103 2118
mp 379 13097 13104
intro 13105
intro 13106
gen 13107
mp 12494 12540 13108
mp 12478 12481 13109
intro 13110
intro 13111
intro 13112
gen 13113
gen 13114
gen 13115
gen 13116
mp 760 12469 13117
intro 13118
+ 566 5
= 13120 464
imp 13121 89
all 13122
imp 13123 89
imp 13124 89
imp 712 13125
imp 13126 89
+ 566 17
= 13128 464
imp 13129 89
all 13130
imp 13131 89
imp 13132 89
imp 556 13133
imp 13134 89
= 761 12576
imp 13136 89
all 13137
imp 13138 89
* 12576 1
+ 13140 127
= 13141 608
imp 13142 89
all 13143
imp 13144 89
imp 13145 89
imp 13139 13146
imp 13147 89
= 7 12576
imp 13149 89
all 13150
imp 13151 89
+ 13140 5
= 13153 608
imp 13154 89
all 13155
imp 13156 89
imp 13157 89
imp 13152 13158
imp 13159 89
imp 13160 1185
imp 13148 13161
* 12603 1
+ 13163 17
= 13164 615
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
imp 12607 13169
imp 13170 89
= 7 12603
imp 13172 89
all 13173
imp 13174 89
+ 13163 5
= 13176 615
imp 13177 89
all 13178
imp 13179 89
imp 13180 89
imp 13175 13181
imp 13182 89
imp 13183 119
imp 13171 13184
all 13185
= 683 786
imp 13187 89
all 13188
imp 13189 89
imp 13190 89
imp 682 13191
imp 13192 89
= 404 786
imp 13194 89
all 13195
imp 13196 89
imp 13197 89
imp 402 13198
imp 13199 89
imp 13200 119
imp 13193 13201
all 13202
all 13203
spec 702 142 2118
spec 13204 281 13205
spec 13186 5 13206
spec 13162 1 13207
+ 12581 5
= 608 13209
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
imp 13152 13214
imp 13215 89
imp 13216 13160
* 610 1
+ 13218 5
= 13219 615
imp 13220 89
all 13221
imp 13222 89
imp 13223 89
imp 614 13224
imp 13225 89
imp 624 13226
all 13227
= 786 288
imp 13229 89
all 13230
imp 13231 89
imp 13232 89
imp 286 13233
imp 13234 89
= 418 786
imp 13236 89
all 13237
imp 13238 89
imp 13239 89
imp 286 13240
imp 13241 89
imp 13235 13242
all 13243
all 13244
spec 707 142 2118
spec 13245 127 13246
spec 13228 17 13247
spec 13217 5 13248
mp 565 13249 2118
mp 13135 13208 13250
spec 13217 1 13248
mp 720 13252 2118
mp 13127 13251 13253
intro 13254
intro 13255
gen 13256
gen 13257
gen 13258
gen 13259
gen 13260
mp 727 13119 13261
intro 13262
mp 286 2118 2118
intro 13264
intro 13265
mp 294 2118 13266
intro 13267
dne 13268
mp 286 2118 13269
mp 292 2118 2118
intro 13271
intro 13272
mp 294 2118 13273
intro 13274
dne 13275
spec 13130 1 2118
* 524 5
+ 13278 17
= 13279 1
subst 1874 142 288 2118 5438
= 13279 42
= 566 557
spec 66 282 2118
spec 13283 1 13284
refl 418
law 13286
subst 13282 417 287 13285 13287
subst 13280 288 142 13281 13288
mp 419 13277 13289
intro 13290
mp 13132 2118 13291
intro 13292
gen 13293
mp 291 13276 13294
intro 13295
dne 13296
mp 422 13270 13297
intro 13298
intro 13299
gen 13300
gen 13301
gen 13302
gen 13303
mp 708 13263 13304
intro 13305
imp 669 89
all 13307
+ 664 17
= 665 13309
= 4706 9775
= 142 127
imp 13311 13312
spec 5424 17 5425
spec 13313 664 13314
+ 5785 142
= 13316 1
+ 5771 127
+ 5785 127
= 13318 13319
= 761 659
imp 13321 89
all 13322
imp 13323 89
= 658 869
imp 13325 89
all 13326
imp 13327 89
+ 1459 127
= 13329 608
+ 5771 142
= 13331 608
imp 13332 219
imp 13330 13333
imp 13328 13334
= 1568 1544
imp 13336 89
all 13337
imp 13338 89
+ 1642 142
= 13340 615
* 869 1
+ 13342 464
= 13343 615
imp 13344 219
imp 13341 13345
imp 13339 13346
all 13347
= 2522 1744
imp 13349 89
all 13350
imp 13351 89
+ 3221 464
= 13353 786
* 1544 1
+ 13355 17
= 13356 786
imp 13357 219
imp 13354 13358
imp 13352 13359
all 13360
all 13361
= 658 1709
imp 13363 89
all 13364
imp 13365 89
+ 1745 127
= 13367 819
* 1744 1
+ 13369 17
= 13370 819
imp 13371 219
imp 13368 13372
imp 13366 13373
all 13374
all 13375
all 13376
all 8639
spec 677 464 2118
spec 13378 142 13379
spec 13377 17 13380
spec 13362 127 13381
spec 13348 1 13382
spec 13335 5 13383
mp 13324 13384 2118
mp 669 13385 2118
mp 666 13386 2118
mp 123 6754 13387
= 1568 869
imp 13389 89
all 13390
imp 13391 89
= 13316 608
= 13318 608
imp 13394 379
imp 13393 13395
imp 13392 13396
= 2522 1544
imp 13398 89
all 13399
imp 13400 89
+ 1642 464
= 13402 615
+ 13342 142
= 13404 615
imp 13405 219
imp 13403 13406
imp 13401 13407
all 13408
= 1545 1744
imp 13410 89
all 13411
imp 13412 89
+ 3221 608
= 13414 786
imp 13415 13358
imp 13413 13416
all 13417
all 13418
spec 13377 127 13380
spec 13419 17 13420
spec 13409 5 13421
spec 13397 1 13422
mp 663 13423 2118
mp 666 13424 2118
mp 669 13425 2118
mp 219 13388 13426
subst 965 5 1 13427 4799
subst 1392 1 5 13428 5644
refl 13309
law 13430
subst 13320 5 1 13429 13431
= 1 13329
refl 668
law 13434
subst 13433 668 464 2118 13435
subst 5318 668 13309 13432 13436
subst 13317 464 13309 13437 2118
mp 13310 13315 13438
mp 5783 2118 13439
intro 13440
gen 13441
mp 13308 2118 13442
intro 13443
dne 13444
mp 37 2118 13445
intro 13446
gen 13447
mp 686 2118 13448
intro 13449
dne 13450
intro 13451
mp 694 2118 2118
intro 13453
intro 13454
mp 696 2118 13455
intro 13456
dne 13457
mp 694 13452 13458
intro 13459
mp 402 2118 2118
intro 13461
intro 13462
mp 696 2118 13463
intro 13464
dne 13465
mp 402 13460 13466
intro 13467
mp 697 13468 2118
intro 13469
mp 687 2118 2118
intro 13471
intro 13472
mp 689 2118 13473
intro 13474
dne 13475
mp 687 13470 13476
intro 13477
intro 10764
intro 13479
mp 689 2118 13480
intro 13481
dne 13482
mp 682 13478 13483
intro 13484
mp 690 13485 2118
intro 13486
intro 13487
gen 13488
gen 13489
gen 13490
gen 13491
mp 703 13306 13492
intro 13493
s 13316
+ 13495 1
= 13496 13316
imp 13497 89
all 13498
imp 13499 89
spec 196 665 2118
+ 13329 1
= 13502 13316
imp 13503 89
all 13504
imp 13505 89
= 13496 13329
imp 13507 89
all 13508
imp 13509 89
+ 6487 464
s 13511
+ 13512 1
* 869 17
+ 13514 142
= 13513 13515
imp 13516 89
all 13517
imp 13518 89
+ 13515 1
= 13520 5
imp 13521 89
all 13522
imp 13523 89
= 13513 5
imp 13525 89
all 13526
imp 13527 89
imp 13524 13528
imp 13519 13529
* 1544 142
+ 13531 608
s 13532
+ 13533 1
= 13534 17
imp 13535 89
all 13536
imp 13537 89
= 13534 5
imp 13539 89
all 13540
imp 13541 89
imp 123 13542
imp 13538 13543
all 13544
s 665
spec 140 13546 2118
spec 13545 668 13547
spec 13530 665 13548
+ 5785 659
+ 13550 1
= 13551 13329
imp 13552 89
all 13553
imp 13554 89
= 13496 13550
imp 13556 89
all 13557
imp 13558 89
+ 6487 869
= 13513 13560
imp 13561 89
all 13562
imp 13563 89
+ 13560 1
= 13565 5
imp 13566 89
all 13567
imp 13568 89
imp 13569 13528
imp 13564 13570
+ 664 657
spec 13545 13572 13547
spec 13571 668 13573
+ 5785 657
+ 13575 1
= 13576 13550
imp 13577 89
all 13578
imp 13579 89
= 13496 13575
imp 13581 89
all 13582
imp 13583 89
+ 6487 659
= 13513 13585
imp 13586 89
all 13587
imp 13588 89
+ 13585 1
= 13590 5
imp 13591 89
all 13592
imp 13593 89
imp 13594 13528
imp 13589 13595
+ 664 398
spec 13545 13597 13547
spec 13596 13572 13598
= 13546 13597
= 13495 1
imp 13601 13528
spec 125 13546 2118
spec 13602 13597 13603
= 1 13575
addS 664 127
law 13606
refl 13597
law 13608
subst 13605 13597 13546 13607 13609
mp 13600 13604 13610
mp 13584 13599 13611
+ 5785 1
= 13613 5785
imp 13614 89
all 13615
imp 13616 89
+ 6487 1
= 13618 6487
imp 13619 89
all 13620
imp 13621 89
+ 6487 5
= 13590 13623
imp 13624 89
all 13625
imp 13626 89
imp 2762 13627
imp 13622 13628
+ 13531 1
= 13630 13531
imp 13631 89
all 13632
imp 13633 89
+ 13531 17
+ 13635 1
+ 13531 5
= 13636 13637
imp 13638 89
all 13639
imp 13640 89
imp 123 13641
imp 13634 13642
all 13643
+ 11635 1
= 13645 127
imp 13646 89
all 13647
imp 13648 89
+ 11635 17
+ 13650 1
= 13651 150
imp 13652 89
all 13653
imp 13654 89
imp 123 13655
imp 13649 13656
all 13657
all 13658
spec 159 664 2118
spec 13659 664 13660
spec 13644 398 13661
spec 13629 657 13662
spec 107 664 2118
mp 13617 13663 13664
mp 663 13665 2118
mp 13580 13612 13666
mp 13559 13574 13667
+ 1459 1
= 13669 13329
imp 13670 89
all 13671
imp 13672 89
= 13551 1459
imp 13674 89
all 13675
imp 13676 89
= 13565 13514
imp 13678 89
all 13679
imp 13680 89
+ 13514 1
= 13682 5
imp 13683 89
all 13684
imp 13685 89
imp 13686 13569
imp 13681 13687
+ 13531 1544
+ 13689 1
= 13690 17
imp 13691 89
all 13692
imp 13693 89
= 13690 5
imp 13695 89
all 13696
imp 13697 89
imp 123 13698
imp 13694 13699
all 13700
spec 140 13572 2118
spec 13701 667 13702
spec 13688 668 13703
* 659 183
+ 13705 1
= 13706 1459
imp 13707 89
all 13708
imp 13709 89
= 13551 13705
imp 13711 89
all 13712
imp 13713 89
* 869 398
= 13565 13715
imp 13716 89
all 13717
imp 13718 89
+ 13715 1
= 13720 5
imp 13721 89
all 13722
imp 13723 89
imp 13724 13569
imp 13719 13725
* 657 6
spec 13701 13727 13702
spec 13726 667 13728
= 13572 13727
= 13550 1
imp 13731 13569
spec 125 13572 2118
spec 13732 13727 13733
= 1 13705
mulS 657 5
law 13736
refl 13727
law 13738
subst 13735 13727 13572 13737 13739
mp 13730 13734 13740
mp 13714 13729 13741
= 13720 1642
imp 13743 89
all 13744
imp 13745 89
imp 2153 13746
imp 6486 13747
= 1545 1544
imp 13749 89
all 13750
imp 13751 89
* 1544 17
+ 13753 1
= 13754 3221
imp 13755 89
all 13756
imp 13757 89
imp 123 13758
imp 13752 13759
all 13760
= 2915 127
imp 13762 89
all 13763
imp 13764 89
* 1744 17
+ 13766 1
= 13767 163
imp 13768 89
all 13769
imp 13770 89
imp 123 13771
imp 13765 13772
all 13773
all 13774
spec 172 657 2118
spec 13775 657 13776
spec 13761 6 13777
spec 13748 1 13778
mp 6482 13779 6521
mp 201 13780 2118
mp 13710 13742 13781
mp 13677 13704 13782
= 668 668
spec 13671 17 2118
mp 13784 13785 13435
intro 13786
mp 13673 13783 13787
mp 13555 13668 13788
mp 13510 13549 13789
= 668 665
= 13329 1
imp 13792 13524
spec 125 668 2118
spec 13793 665 13794
= 1 13316
refl 665
law 13797
subst 13796 665 464 2118 13798
subst 13792 464 665 13799 2118
mp 13791 13795 13800
mp 13506 13790 13801
mp 13500 13501 13802
intro 13803
imp 219 89
spec 655 1 2118
spec 654 5 13806
mp 13805 13807 2118
mp 201 13804 13808
intro 13809
dne 13810
intro 13811
intro 13812
intro 13813
gen 13814
gen 13815
gen 13816
gen 13817
gen 13818
gen 13819
mp 678 13494 13820
intro 13821
imp 1392 89
spec 225 1 2118
spec 224 5 13824
mp 219 13825 10473
imp 1185 136
spec 125 5 2118
spec 13827 1 13828
subst 1392 1 5 2118 5644
mp 119 13829 13830
mp 123 2118 13831
intro 13832
mp 13823 13826 13833
intro 13834
gen 13835
gen 13836
mp 656 13822 13837
intro 13838
+ 5 287
= 13840 142
spec 7684 287 2118
* 5 524
+ 17 13843
= 13844 1
spec 4771 287 4772
subst 13845 288 142 13281 13846
mp 13841 13842 13847
intro 13848
mp 7686 2118 13849
intro 13850
gen 13851
mp 291 13276 13852
intro 13853
dne 13854
intro 13855
gen 13856
gen 13857
gen 13858
gen 13859
mp 653 13839 13860
intro 13861
s 8663
* 13863 1
* 12576 17
s 13865
= 13864 13866
imp 13867 89
all 13868
imp 13869 89
imp 1137 13870
all 13871
imp 13872 89
all 13873
imp 219 468
imp 344 13875
all 13876
* 6 608
s 13878
* 13879 1
* 11232 17
s 13881
= 13880 13882
imp 13883 89
all 13884
imp 13885 89
imp 519 13886
all 13887
imp 13888 89
all 13889
imp 13890 89
imp 13877 13891
imp 459 13892
spec 538 17 2118
spec 13893 5 13894
mp 589 13895 2118
mp 596 13896 2118
+ 12581 127
= 5 13898
imp 13899 89
all 13900
imp 13901 89
imp 13902 89
imp 13139 13903
imp 13904 89
imp 795 12244
imp 779 13906
all 13907
all 13908
imp 13909 89
imp 13905 13910
imp 13911 89
imp 13912 89
all 13913
imp 13914 89
s 13278
* 523 464
+ 13917 17
* 13916 13918
+ 464 13919
= 13920 558
imp 13921 89
all 13922
imp 13923 89
imp 13924 89
imp 556 13925
imp 13926 89
* 12603 127
s 13928
* 12602 615
+ 13930 142
* 13929 13931
+ 615 13932
= 13933 617
imp 13934 89
all 13935
imp 13936 89
imp 13937 89
imp 614 13938
imp 13939 89
imp 624 13940
imp 607 13941
all 13942
all 13943
imp 13944 89
imp 13927 13945
imp 13946 89
s 417
* 281 142
+ 13949 5
* 13948 13950
+ 142 13951
spec 13913 13952 2118
= 25 523
imp 13954 89
all 13955
imp 13956 89
imp 136 11462
spec 190 5 2118
spec 13958 281 13959
= 143 523
imp 13961 89
all 13962
imp 13963 89
imp 2766 136
imp 8587 13965
spec 2291 127 2292
spec 13966 281 13967
mp 2327 13968 2118
+ 11135 1
= 13970 523
imp 13971 89
all 13972
imp 13973 89
= 143 11135
imp 13975 89
all 13976
imp 13977 89
* 51 464
= 1885 13979
imp 13980 89
all 13981
imp 13982 89
+ 13979 1
= 13984 5
imp 13985 89
all 13986
imp 13987 89
imp 13988 2766
imp 13983 13989
spec 2775 6615 2776
spec 13990 281 13991
= 127 6615
spec 10344 6615 10345
= 1 11135
spec 56 127 2118
refl 6615
law 13997
subst 13995 6615 127 13996 13998
mp 13993 13994 13999
mp 13978 13992 14000
= 143 142
imp 14002 89
all 14003
imp 14004 89
= 13984 664
imp 14006 89
all 14007
imp 14008 89
imp 2766 14009
imp 8547 14010
= 331 659
imp 14012 89
all 14013
imp 14014 89
+ 6212 1
= 14016 1459
imp 14017 89
all 14018
imp 14019 89
imp 123 14020
imp 14015 14021
all 14022
= 14016 163
imp 14024 89
all 14025
imp 14026 89
imp 123 14027
imp 589 14028
all 14029
all 14030
spec 172 51 2118
spec 14031 183 14032
spec 14023 127 14033
spec 14011 127 14034
spec 335 17 2118
mp 8543 14035 14036
spec 107 127 2118
mp 14005 14037 14038
mp 13974 14001 14039
mp 13964 13969 14040
mp 13957 13960 14041
mp 556 2118 14042
* 1 13950
+ 14044 142
* 14045 282
+ 14046 5
= 13952 14047
spec 13922 14045 2118
s 566
* 14050 13918
+ 464 14051
* 1 13918
+ 14053 464
* 14054 524
+ 14055 17
= 14052 14056
s 13140
* 12575 608
+ 14059 5
* 14058 14060
+ 608 14061
* 1 14060
+ 14063 608
* 14064 12576
+ 14065 5
= 14062 14066
all 14067
s 13163
* 12602 17
+ 14070 5
* 14069 14071
+ 17 14072
* 1 14071
+ 14074 17
* 14075 12603
+ 14076 5
= 14073 14077
all 14078
all 14079
spec 551 281 2118
spec 14080 142 14081
spec 14068 5 14082
spec 14057 1 14083
mp 14048 14049 14084
intro 14085
mp 13924 14043 14086
intro 14087
mp 13927 2118 14088
= 13218 13932
imp 14090 89
all 14091
imp 14092 89
* 11795 1
= 14094 5
imp 14095 89
all 14096
imp 14097 89
+ 786 5
= 14099 11832
imp 14100 89
all 14101
imp 14102 89
imp 14103 89
imp 11831 14104
imp 14105 89
imp 14098 14106
imp 11839 14107
+ 14059 127
* 13866 14109
= 184 11841
imp 14111 89
all 14112
imp 14113 89
+ 11846 17
= 819 14115
imp 14116 89
all 14117
imp 14118 89
imp 14119 89
imp 14114 14120
imp 14121 89
* 11841 1
= 14123 5
imp 14124 89
all 14125
imp 14126 89
+ 819 5
= 14128 14115
imp 14129 89
all 14130
imp 14131 89
imp 14132 89
imp 14114 14133
imp 14134 89
imp 14127 14135
imp 14122 14136
all 14137
= 184 12361
imp 14139 89
all 14140
imp 14141 89
+ 12366 17
= 1558 14143
imp 14144 89
all 14145
imp 14146 89
imp 14147 89
imp 14142 14148
imp 14149 89
* 12361 1
= 14151 5
imp 14152 89
all 14153
imp 14154 89
+ 1558 5
= 14156 14143
imp 14157 89
all 14158
imp 14159 89
imp 14160 89
imp 14142 14161
imp 14162 89
imp 14155 14163
imp 14150 14164
all 14165
all 14166
= 1701 558
imp 14168 89
all 14169
imp 14170 89
imp 14171 89
imp 556 14172
imp 14173 89
+ 1701 5
= 14175 558
imp 14176 89
all 14177
imp 14178 89
imp 14179 89
imp 556 14180
imp 14181 89
imp 570 14182
imp 14174 14183
all 14184
all 14185
all 14186
spec 584 608 2118
spec 14187 464 14188
spec 14167 5 14189
spec 14138 1 14190
spec 14108 14110 14191
mp 624 14192 2118
= 13218 13929
imp 14194 89
all 14195
imp 14196 89
* 869 615
s 14198
* 14199 142
s 14200
= 14094 14201
imp 14202 89
all 14203
imp 14204 89
* 14201 5
= 14094 14206
imp 14207 89
all 14208
imp 14209 89
imp 14205 14210
= 14123 17
imp 14212 89
all 14213
imp 14214 89
= 14123 69
imp 14216 89
all 14217
imp 14218 89
imp 14215 14219
all 14220
spec 364 13863 2118
spec 14221 13866 14222
spec 14211 14109 14223
* 6 615
s 14225
* 14226 1
= 14227 14201
imp 14228 89
all 14229
imp 14230 89
imp 2735 14231
spec 14232 5 2118
mp 607 14233 2118
mp 14197 14224 14234
mp 14093 14193 14235
intro 14236
intro 14237
gen 14238
gen 14239
mp 13944 14089 14240
intro 14241
mp 13947 13953 14242
intro 14243
mp 13915 2118 14244
intro 14245
gen 14246
mp 13874 13897 14247
intro 14248
dne 14249
intro 14250
intro 14251
intro 14252
gen 14253
gen 14254
gen 14255
gen 14256
mp 648 13862 14257
intro 14258
mp 556 2118 2118
intro 14260
intro 14261
mp 564 2118 14262
intro 14263
dne 14264
mp 556 2118 14265
mp 562 2118 2118
intro 14267
intro 14268
mp 564 2118 14269
intro 14270
dne 14271
= 2608 13898
imp 14273 89
all 14274
imp 14275 89
= 13140 17
imp 14277 89
all 14278
+ 12608 142
= 1897 14280
imp 14281 89
all 14282
imp 14283 89
* 8 12576
+ 14285 127
= 2608 14286
spec 14282 8 2118
* 18 12603
+ 14289 142
= 9775 14290
* 5 12576
+ 14292 127
subst 2515 608 14293 2118 5266
* 17 12603
+ 14295 142
+ 14296 1
= 14297 14290
* 12603 5
= 1 14299
refl 13140
law 14301
subst 14300 13140 17 2118 14302
subst 945 17 13140 14303 5091
+ 14296 14299
= 14305 1
* 1 7129
* 5 7129
* 5 464
+ 14309 127
+ 14308 14310
+ 5 14311
+ 4831 14312
+ 14307 14313
+ 1 14314
= 1 14290
= 14290 1
+ 14308 14309
+ 5 14318
+ 4831 14319
+ 14307 14320
+ 1 14321
+ 14322 127
* 5 7189
* 17 7189
+ 14325 9357
+ 17 14326
+ 9493 14327
+ 14324 14328
+ 5 14329
+ 14330 142
= 14331 1
+ 14321 127
+ 1 14333
+ 14329 142
+ 5 14335
= 14336 8
= 14335 1
+ 14320 127
+ 14307 14339
+ 14328 142
+ 14324 14341
+ 14324 1
= 14342 14343
= 14341 1
+ 14319 127
+ 4831 14346
+ 14327 142
+ 9493 14348
+ 9493 1
= 14349 14350
= 14348 1
+ 14318 127
+ 5 14353
+ 14326 142
+ 17 14355
= 14356 25
+ 14326 1
+ 9357 1
+ 14325 14359
= 14358 14360
* 608 615
* 127 14362
+ 14363 5
+ 14364 1
+ 14363 8
= 14365 14366
all 14367
spec 23 14308 2118
spec 14368 14309 14369
spec 14361 127 14370
refl 14354
law 14372
subst 14357 14353 14311 14371 14373
+ 14327 1
+ 17 14358
= 14375 14376
spec 4717 14318 4718
spec 14377 127 14378
subst 14352 14354 14312 14374 14379
refl 14347
law 14381
subst 14351 14346 14312 14380 14382
+ 14328 1
+ 9493 14375
= 14384 14385
+ 9495 5
+ 14387 1
+ 9495 8
= 14388 14389
all 14390
spec 23 4831 2118
spec 14391 14319 14392
spec 14386 127 14393
subst 14345 14347 14313 14383 14394
refl 14340
law 14396
subst 14344 14339 14313 14395 14397
+ 14329 1
+ 14324 14384
= 14399 14400
* 17 14362
+ 14402 5
+ 14403 1
+ 14402 8
= 14404 14405
all 14406
spec 23 14307 2118
spec 14407 14320 14408
spec 14401 127 14409
subst 14338 14340 14314 14398 14410
refl 14334
law 14412
subst 14337 14333 14314 14411 14413
+ 14330 1
+ 5 14399
= 14415 14416
spec 23 1 2118
spec 22 14321 14418
spec 14417 127 14419
subst 14332 14334 14315 14414 14420
= 14290 4706
= 14289 1
+ 7129 464
+ 51 14424
* 13 14425
+ 7189 608
+ 51 14427
* 10185 14428
= 14429 1
+ 14307 4831
+ 1 14431
+ 14432 14319
+ 14324 9493
+ 5 14434
+ 14435 14327
= 14436 1
+ 14431 14319
+ 1 14438
+ 14434 14327
+ 5 14440
= 14441 8
+ 14434 1
+ 14324 14350
= 14443 14444
spec 14407 4831 14408
spec 14445 14319 14446
refl 14439
law 14448
subst 14442 14438 14321 14447 14449
+ 14435 1
+ 5 14443
= 14451 14452
spec 22 14431 14418
spec 14453 14319 14454
subst 14437 14439 14322 14450 14455
* 1 14425
* 5 14425
+ 14457 14458
* 5 14428
* 17 14428
+ 14460 14461
= 14462 1
+ 14432 14458
+ 14435 14461
= 14465 14451
= 14461 1
* 5 14424
+ 4949 14468
* 17 14427
+ 6897 14470
= 14471 1
+ 5 14468
+ 17 14470
= 14474 25
+ 7189 1
* 17 14476
+ 14325 70
= 14477 14478
* 127 8
+ 163 353
= 14480 14481
all 14482
spec 74 5 2118
spec 14483 7129 14484
spec 14479 464 14485
refl 14473
law 14487
subst 14475 14468 14318 14486 14488
+ 1 14470
= 14471 14490
spec 53 5 2118
refl 14469
law 14493
subst 14491 4949 5 14492 14494
subst 14472 14473 14319 14489 14495
* 17 331
+ 6897 70
= 14497 14498
spec 14483 51 14484
spec 14499 14424 14500
subst 14467 14469 14319 14496 14501
refl 14464
law 14503
subst 14466 14458 14319 14502 14504
+ 1 14461
= 14462 14506
= 14460 1
* 1 14424
+ 52 14509
* 5 14427
+ 4949 14511
= 14512 1
+ 1 14509
+ 5 14511
= 14515 8
* 5 14476
+ 14324 59
= 14517 14518
spec 73 7129 4959
spec 14519 464 14520
refl 14514
law 14522
subst 14516 14509 14431 14521 14523
+ 1 14511
= 14512 14525
refl 14510
law 14527
subst 14526 52 1 4967 14528
subst 14513 14514 14432 14524 14529
spec 4974 14424 4975
subst 14508 14510 14432 14530 14531
refl 14459
law 14533
subst 14507 14457 14432 14532 14534
subst 14463 14464 14433 14505 14535
* 10185 1
+ 59 70
= 14537 14538
spec 80 1 2118
spec 79 5 14540
spec 14539 14425 14541
subst 14430 14459 14433 14536 14542
subst 14430 14433 14322 14456 14543
* 13 12576
* 10185 12603
= 14546 14537
= 12603 1
+ 14424 51
+ 14427 51
= 14550 1
+ 51 464
+ 7129 14552
+ 7189 331
+ 51 14476
= 14554 14555
+ 14362 8
+ 14362 1
+ 5 14558
= 14557 14559
all 14560
spec 34 7129 2118
spec 14561 51 14562
spec 14556 464 14563
+ 7129 4895
+ 608 51
+ 7189 14566
= 14567 14476
spec 9847 51 9848
refl 14565
law 14570
subst 14568 4895 14552 14569 14571
+ 14427 1
+ 7189 1552
= 14573 14574
+ 14362 5
+ 14576 1
= 14577 14557
all 14578
spec 23 7129 2118
spec 14579 464 14580
spec 14575 51 14581
subst 14551 14565 14553 14572 14582
subst 14551 14553 14425 14564 14583
s 14424
= 1 14550
+ 14424 0
s 14587
+ 14427 0
s 14589
= 14590 208
add0 14424
law 14592
refl 14588
law 14594
subst 14591 14587 14424 14593 14595
addS 14424 0
law 14597
subst 14551 14588 14585 14596 14598
refl 14549
law 14600
subst 14586 14549 14585 14599 14601
= 12603 208
= 12602 1
* 4883 464
* 14552 608
= 14606 1
+ 464 7129
spec 9847 7129 9848
+ 13979 7129
* 51 608
+ 14611 7189
+ 1 7189
= 14612 14613
spec 56 464 2118
refl 14610
law 14616
subst 14614 13979 464 14615 14617
* 14552 1
+ 55 1042
= 14619 14620
spec 4874 142 4875
spec 14621 464 14622
subst 14607 14610 14608 14618 14623
subst 14607 14608 14424 14609 14624
= 12602 9381
= 659 1
= 1 4895
= 4895 1
+ 142 0
s 14630
= 4414 208
add0 142
law 14633
refl 14631
law 14635
subst 14632 14630 142 14634 14636
addS 142 0
law 14638
subst 14629 14631 657 14637 14639
refl 4703
law 14641
subst 14628 4703 657 14640 14642
subst 14627 4703 4883 4901 14643
refl 12575
law 14645
subst 14626 657 4883 14644 14646
subst 14604 14605 14424 14625 14647
refl 12576
law 14649
subst 14603 12575 14424 14648 14650
subst 14548 14585 14549 14602 14651
subst 14548 14549 14425 14584 14652
refl 14545
law 14654
subst 14547 12576 14425 14653 14655
= 14289 12608
refl 14285
law 14658
subst 14657 8 13 10207 14659
subst 14423 14545 14426 14656 14660
subst 14423 14426 14322 14544 14661
refl 14286
law 14663
subst 14422 14285 14322 14662 14664
subst 14317 14323 14315 14421 14665
subst 14316 14286 14315 14666 14664
+ 14312 14432
+ 9357 142
+ 14325 14669
+ 17 14670
+ 14671 14435
= 14672 1
+ 4831 14311
+ 14307 14674
+ 1 14675
+ 5 14676
+ 9493 14670
+ 14324 14678
+ 5 14679
+ 17 14680
= 14681 1
+ 5 14675
+ 1 14683
+ 17 14679
+ 5 14685
= 14686 8
= 14685 1
+ 5 14674
+ 14307 14689
+ 17 14678
+ 14324 14691
= 14692 14343
+ 17 14350
+ 9493 25
= 14694 14695
spec 4697 4831 4698
spec 14696 14311 14697
refl 14690
law 14699
subst 14693 14689 14313 14698 14700
+ 17 14343
+ 14324 25
= 14702 14703
spec 4697 14307 4698
spec 14704 14674 14705
subst 14688 14690 14314 14701 14706
refl 14684
law 14708
subst 14687 14683 14314 14707 14709
spec 4697 1 4698
spec 32 14675 14711
subst 14682 14684 14315 14710 14712
+ 14311 14432
+ 5 14714
+ 14670 14435
+ 17 14716
= 14717 25
= 14716 1
+ 4831 14310
+ 14307 14720
+ 1 14721
+ 14308 14722
+ 9493 14669
+ 14324 14724
+ 5 14725
+ 14325 14726
= 14727 1
+ 14308 14721
+ 1 14729
+ 14325 14725
+ 5 14731
= 14732 8
= 14731 1
+ 14308 14720
+ 14307 14735
+ 14325 14724
+ 14324 14737
= 14738 14343
+ 14325 14350
+ 14325 1
+ 9493 14741
= 14740 14742
+ 14363 1
+ 5 14744
= 14366 14745
all 14746
spec 34 14308 2118
spec 14747 4831 14748
spec 14743 14310 14749
refl 14736
law 14751
subst 14739 14735 14674 14750 14752
+ 14325 14343
+ 14324 14741
= 14754 14755
spec 14747 14307 14748
spec 14756 14720 14757
subst 14734 14736 14675 14753 14758
refl 14730
law 14760
subst 14733 14729 14675 14759 14761
+ 14325 8
+ 5 14741
= 14763 14764
spec 14747 1 14748
spec 14765 14721 14766
subst 14728 14730 14676 14762 14767
+ 14310 14432
+ 14308 14769
+ 14669 14435
+ 14325 14771
= 14772 14741
= 14771 1
+ 4831 127
+ 14307 14775
+ 1 14776
+ 14309 14777
+ 9493 142
+ 14324 14779
+ 5 14780
+ 9357 14781
= 14782 1
+ 14309 14776
+ 1 14784
+ 9357 14780
+ 5 14786
= 14787 8
= 14786 1
+ 14309 14775
+ 14307 14790
+ 9357 14779
+ 14324 14792
= 14793 14343
+ 9357 14350
+ 9493 14359
= 14795 14796
+ 9424 8
+ 9424 1
+ 5 14799
= 14798 14800
all 14801
spec 34 14309 2118
spec 14802 4831 14803
spec 14797 127 14804
refl 14791
law 14806
subst 14794 14790 14720 14805 14807
+ 9357 14343
+ 14324 14359
= 14809 14810
spec 14802 14307 14803
spec 14811 14775 14812
subst 14789 14791 14721 14808 14813
refl 14785
law 14815
subst 14788 14784 14721 14814 14816
+ 9357 8
+ 5 14359
= 14818 14819
spec 14802 1 14803
spec 14820 14776 14821
subst 14783 14785 14722 14817 14822
+ 127 14432
+ 14309 14824
+ 142 14435
+ 9357 14826
= 14827 14359
= 14826 1
+ 127 14431
+ 1 14830
+ 142 14434
+ 5 14832
= 14833 8
= 14832 1
+ 127 4831
+ 14307 14836
+ 142 9493
+ 14324 14838
= 14839 14343
spec 4707 4831 4708
refl 14837
law 14842
subst 14840 14836 14775 14841 14843
+ 142 14343
+ 14324 143
= 14845 14846
spec 4764 14307 4765
spec 14847 4831 14848
subst 14835 14837 14776 14844 14849
refl 14831
law 14851
subst 14834 14830 14776 14850 14852
spec 4764 1 4765
spec 4890 14431 14854
subst 14829 14831 14777 14853 14855
refl 14825
law 14857
subst 14828 14824 14777 14856 14858
+ 14669 1
+ 9357 143
= 14860 14861
+ 9424 5
+ 14863 1
= 14864 14798
all 14865
spec 23 14309 2118
spec 14866 127 14867
spec 14862 14432 14868
subst 14774 14825 14778 14859 14869
subst 14774 14778 14722 14823 14870
refl 14770
law 14872
subst 14773 14769 14722 14871 14873
+ 14670 1
+ 14325 14860
= 14875 14876
spec 14368 14310 14369
spec 14877 14432 14878
subst 14719 14770 14723 14874 14879
subst 14719 14723 14676 14768 14880
refl 14715
law 14882
subst 14718 14714 14676 14881 14883
+ 14671 1
+ 17 14875
= 14885 14886
spec 4717 14311 4718
spec 14887 14432 14888
subst 14673 14715 14677 14884 14889
subst 14673 14677 14315 14713 14890
+ 14312 13140
+ 14671 14299
= 14893 14885
= 14299 1
* 14425 1
* 14428 5
= 14897 1
* 14424 1
+ 55 14899
* 14427 5
+ 262 14901
= 14902 1
+ 1 14899
+ 5 14901
= 14905 8
= 14901 1
+ 7400 1042
* 7189 5
+ 14909 7201
= 14910 1
+ 14307 1042
+ 14324 7201
= 14913 14343
= 2496 9381
spec 66 464 2118
spec 14915 1 14916
refl 14912
law 14918
subst 14914 1042 4831 14917 14919
= 14910 10493
= 14909 1
* 142 4831
* 464 9493
= 14924 1
* 3175 464
* 14309 1
* 5 1042
= 14927 14928
spec 85 142 3185
spec 14929 464 14930
* 1075 464
* 1040 608
= 14933 9381
refl 14932
law 14935
subst 14934 1075 3175 4834 14936
= 1 14933
spec 7563 1 7564
spec 7385 464 14939
subst 14938 14932 14923 14940 14936
subst 14925 14932 14926 14937 14941
subst 14925 14926 14307 14931 14942
* 464 7201
= 14944 1042
refl 7401
law 14946
subst 14945 1042 4831 14917 14947
* 7189 1
* 464 2496
= 14949 14950
spec 7563 464 7564
spec 14951 1 14952
subst 14922 7401 14923 14948 14953
subst 14922 14923 14307 14943 14954
refl 14908
law 14956
subst 14921 7400 14307 14955 14957
subst 14911 14912 14431 14920 14958
* 14427 1
+ 14949 2496
= 14960 14961
* 14576 1
* 14362 1
+ 14964 59
= 14963 14965
all 14966
spec 80 7129 2118
spec 14967 464 14968
spec 14962 1 14969
subst 14907 14908 14431 14959 14970
refl 14904
law 14972
subst 14906 14899 14431 14971 14973
+ 1 14901
= 14902 14975
refl 14900
law 14977
subst 14976 55 1 4863 14978
subst 14903 14904 14432 14974 14979
* 14428 1
+ 55 14960
= 14981 14982
spec 4874 14424 4875
spec 14983 1 14984
subst 14898 14900 14432 14980 14985
= 14299 64
subst 14987 12576 14425 14653 14302
subst 14895 14896 14432 14986 14988
refl 14892
law 14990
subst 14894 13140 14432 14989 14991
+ 1 14299
= 14305 14993
= 14296 1
= 14296 4706
= 14295 1
= 14295 70
refl 14292
law 14999
subst 14998 12576 14425 14653 15000
subst 14997 14458 14319 14502 15001
refl 14293
law 15003
subst 14996 14292 14319 15002 15004
subst 14995 14346 14312 14380 15005
+ 14293 13140
refl 15007
law 15008
subst 14994 14293 14312 15006 15009
subst 14306 14892 14668 14992 15010
subst 14306 14668 14315 14891 15011
subst 14306 14315 14286 14667 15012
subst 14298 13140 17 14304 15013
subst 14291 14293 608 14294 15014
mp 14287 14288 15015
intro 15016
mp 14284 2118 15017
intro 15018
gen 15019
mp 14279 2118 15020
intro 15021
dne 15022
mp 14276 2118 15023
intro 15024
gen 15025
mp 561 14272 15026
intro 15027
dne 15028
mp 575 14266 15029
intro 15030
intro 15031
intro 15032
gen 15033
gen 15034
gen 15035
gen 15036
gen 15037
mp 585 14259 15038
intro 15039
* 762 1170
+ 127 15041
= 15042 1
* 127 127
* 17 15044
* 1 15045
+ 17 1315
+ 5 15047
+ 15046 15048
+ 7453 15049
+ 3164 15050
+ 64 15051
* 5 1170
+ 15053 127
* 15054 657
+ 15055 17
= 1 15056
= 15056 1
+ 15046 15047
+ 7453 15059
+ 3164 15060
+ 64 15061
+ 15062 5
* 5 1310
* 142 142
* 127 15065
* 5 15066
+ 127 6055
+ 15067 15068
+ 7356 15069
+ 15064 15070
+ 3198 15071
+ 15072 17
= 15073 1
+ 15061 5
+ 64 15075
+ 15071 17
+ 3198 15077
+ 3198 1
= 15078 15079
= 15077 1
+ 15060 5
+ 3164 15082
+ 15070 17
+ 15064 15084
+ 15064 1
= 15085 15086
= 15084 1
+ 15059 5
+ 7453 15089
+ 15069 17
+ 7356 15091
+ 7356 1
= 15092 15093
= 15091 1
+ 15047 5
+ 15046 15096
+ 15068 17
+ 15067 15098
+ 15067 1
= 15099 15100
= 15098 1
+ 5 1315
+ 17 15103
+ 127 25
+ 17 128
= 15105 15106
spec 4891 5 4892
spec 15107 1315 15108
+ 1315 5
+ 17 15110
+ 6055 17
+ 127 15112
= 15113 128
+ 6055 1
+ 1 6055
= 15115 15116
spec 15 1315 2118
spec 15117 5 15118
refl 15111
law 15120
subst 15114 15110 15103 15119 15121
+ 15068 1
+ 127 15115
= 15123 15124
spec 4910 1315 4911
spec 15125 5 15126
subst 15102 15111 15104 15122 15127
subst 15102 15104 15048 15109 15128
refl 15097
law 15130
subst 15101 15096 15048 15129 15131
+ 15069 1
+ 15067 15123
= 15133 15134
* 464 464
* 142 15136
* 17 15137
+ 15138 5
+ 15139 1
+ 15138 8
= 15140 15141
all 15142
spec 23 15046 2118
spec 15143 15047 15144
spec 15135 5 15145
subst 15095 15097 15049 15132 15146
refl 15090
law 15148
subst 15094 15089 15049 15147 15149
+ 15070 1
+ 7356 15133
= 15151 15152
* 17 7129
+ 15154 5
+ 15155 1
+ 15154 8
= 15156 15157
all 15158
spec 23 7453 2118
spec 15159 15059 15160
spec 15153 5 15161
subst 15088 15090 15050 15150 15162
refl 15083
law 15164
subst 15087 15082 15050 15163 15165
+ 15071 1
+ 15064 15151
= 15167 15168
* 17 7046
+ 15170 5
+ 15171 1
+ 15170 8
= 15172 15173
all 15174
spec 23 3164 2118
spec 15175 15060 15176
spec 15169 5 15177
subst 15081 15083 15051 15166 15178
refl 15076
law 15180
subst 15080 15075 15051 15179 15181
+ 15072 1
+ 3198 15167
= 15183 15184
+ 15110 1
+ 1315 8
= 15186 15187
all 15188
spec 23 64 2118
spec 15189 15061 15190
spec 15185 5 15191
subst 15074 15076 15052 15182 15192
= 15056 42
= 15055 1
+ 7453 17
+ 64 15196
* 15197 2209
+ 7356 127
+ 3198 15199
* 15200 4883
= 15201 1
+ 64 3164
+ 15203 15060
+ 3198 15064
+ 15205 1
+ 3198 15086
= 15206 15207
spec 15189 3164 15190
spec 15208 15060 15209
* 64 2209
* 15196 2209
+ 15211 15212
* 3198 4883
* 15199 4883
+ 15214 15215
= 15216 1
+ 15203 15212
+ 15205 15215
= 15219 15206
= 15215 1
+ 7453 15046
+ 15222 15047
+ 7356 15067
+ 15224 1
+ 7356 15100
= 15225 15226
spec 15159 15046 15160
spec 15227 15047 15228
* 7453 2209
* 17 2209
+ 15230 15231
* 7356 4883
* 127 4883
+ 15233 15234
= 15235 1
+ 15222 15231
+ 15224 15234
= 15238 15225
= 15234 1
+ 6897 1315
* 127 51
+ 15242 6055
= 15243 15116
refl 15241
law 15245
subst 15244 6897 17 6898 15246
* 127 331
+ 15242 353
= 15248 15249
* 142 8
+ 1073 1075
= 15251 15252
all 15253
spec 74 17 2118
spec 15254 51 15255
spec 15250 127 15256
subst 15240 15241 15047 15247 15257
refl 15237
law 15259
subst 15239 15231 15047 15258 15260
+ 1 15234
= 15235 15262
= 15233 1
* 7453 51
* 7453 127
+ 15265 15266
* 7356 51
* 7356 142
+ 15268 15269
= 15270 1
+ 7453 15266
+ 7356 15269
= 15273 15093
= 15269 1
* 1315 127
* 1 15276
* 6055 142
* 5 15278
= 15279 59
spec 7516 127 7517
refl 15277
law 15282
subst 15280 15276 15045 15281 15283
* 7356 1
* 5 7514
= 15285 15286
spec 85 1315 3185
spec 15287 127 15288
subst 15275 15277 15046 15284 15289
refl 15272
law 15291
subst 15274 15266 15046 15290 15292
+ 1 15269
= 15270 15294
spec 53 7453 2118
refl 15267
law 15297
subst 15295 15265 7453 15296 15298
subst 15271 15272 15222 15293 15299
* 7356 331
+ 15268 15285
= 15301 15302
* 15154 8
* 15154 5
* 15154 1
+ 15305 15306
= 15304 15307
all 15308
spec 74 7453 2118
spec 15309 51 15310
spec 15303 127 15311
subst 15264 15267 15222 15300 15312
refl 15232
law 15314
subst 15263 15230 15222 15313 15315
subst 15236 15237 15223 15261 15316
* 15199 1
+ 15285 353
= 15318 15319
* 15155 1
+ 15306 59
= 15321 15322
all 15323
spec 80 7453 2118
spec 15324 17 15325
spec 15320 2209 15326
subst 15221 15232 15223 15317 15327
subst 15221 15223 15060 15229 15328
refl 15218
law 15330
subst 15220 15212 15060 15329 15331
+ 1 15215
= 15216 15333
= 15214 1
* 64 51
+ 15336 3197
* 3198 51
* 3198 142
+ 15338 15339
= 15340 1
+ 64 3197
+ 3198 15339
= 15343 15079
refl 15342
law 15345
subst 15344 3197 3164 3203 15346
+ 1 15339
= 15340 15348
spec 53 64 2118
refl 15337
law 15351
subst 15349 15336 64 15350 15352
subst 15341 15342 15203 15347 15353
* 3198 331
+ 15338 3199
= 15355 15356
* 1315 8
* 1315 5
+ 15359 7486
= 15358 15360
all 15361
spec 74 64 2118
spec 15362 51 15363
spec 15357 127 15364
subst 15335 15337 15203 15354 15365
refl 15213
law 15367
subst 15334 15211 15203 15366 15368
subst 15217 15218 15204 15332 15369
* 15200 1
+ 3199 15318
= 15371 15372
* 15110 1
+ 7486 59
= 15374 15375
all 15376
spec 80 64 2118
spec 15377 15196 15378
spec 15373 2209 15379
subst 15202 15213 15204 15370 15380
subst 15202 15204 15062 15210 15381
* 15197 398
* 15200 657
= 15384 15371
= 657 1
= 1 4703
= 4703 1
s 8096
= 14631 208
refl 15389
law 15391
subst 15390 8096 127 8098 15392
addS 127 0
law 15394
subst 15388 15389 398 15393 15395
refl 4701
law 15397
subst 15387 4701 398 15396 15398
subst 15386 4701 2209 4709 15399
refl 15383
law 15401
subst 15385 398 2209 15400 15402
* 1 657
= 15055 15404
= 15054 1
+ 64 7453
+ 15407 17
+ 3198 7356
+ 15409 1
+ 3198 15093
= 15410 15411
spec 15189 7453 15190
spec 15412 17 15413
= 15054 9775
= 15053 1
* 1 15103
* 5 25
+ 3198 59
= 15418 15419
spec 73 5 4959
spec 15420 1315 15421
= 15053 59
= 1170 1
= 1170 42
refl 541
law 15426
subst 15425 448 1315 7462 15427
subst 15424 15110 15103 15119 15428
refl 544
law 15430
subst 15423 541 15103 15429 15431
subst 15416 15417 15407 15422 15432
refl 545
law 15434
subst 15415 544 15407 15433 15435
subst 15406 15408 15197 15414 15436
refl 546
law 15438
subst 15405 545 15197 15437 15439
subst 15195 15383 15198 15403 15440
subst 15195 15198 15062 15382 15441
refl 547
law 15443
subst 15194 546 15062 15442 15444
subst 15058 15063 15052 15193 15445
subst 15057 547 15052 15446 15444
+ 15046 15103
+ 7453 15448
+ 3164 15449
+ 64 15450
+ 17 15451
+ 17 6055
+ 15067 15453
+ 7356 15454
+ 15064 15455
+ 3198 15456
+ 127 15457
= 15458 1
+ 17 15450
+ 64 15460
+ 127 15456
+ 3198 15462
= 15463 15079
= 15462 1
+ 17 15449
+ 3164 15466
+ 127 15455
+ 15064 15468
= 15469 15086
= 15468 1
+ 17 15448
+ 7453 15472
+ 127 15454
+ 7356 15474
= 15475 15093
= 15474 1
+ 15046 15104
+ 127 15453
+ 15067 15479
= 15480 15100
refl 15478
law 15482
subst 15481 15104 15048 15109 15483
+ 127 15100
+ 15067 128
= 15485 15486
spec 4891 15046 4892
spec 15487 15103 15488
subst 15477 15478 15049 15484 15489
refl 15473
law 15491
subst 15476 15472 15049 15490 15492
+ 127 15093
+ 7356 128
= 15494 15495
spec 4891 7453 4892
spec 15496 15448 15497
subst 15471 15473 15050 15493 15498
refl 15467
law 15500
subst 15470 15466 15050 15499 15501
+ 127 15086
+ 15064 128
= 15503 15504
spec 4891 3164 4892
spec 15505 15449 15506
subst 15465 15467 15051 15502 15507
refl 15461
law 15509
subst 15464 15460 15051 15508 15510
+ 127 15079
+ 3198 128
= 15512 15513
spec 4891 64 4892
spec 15514 15450 15515
subst 15459 15461 15052 15511 15516
= 15042 128
= 15041 1
+ 1 3167
+ 51 15520
* 15521 15103
+ 5 3169
+ 51 15523
* 15524 15453
= 15525 1
+ 3164 15222
+ 64 15527
+ 15103 15528
+ 15064 15224
+ 3198 15530
+ 15453 15531
= 15532 1
+ 15046 1315
+ 7453 15534
+ 3164 15535
+ 64 15536
+ 5 15537
+ 15067 6055
+ 7356 15539
+ 15064 15540
+ 3198 15541
+ 17 15542
= 15543 1
+ 5 15536
+ 64 15545
+ 17 15541
+ 3198 15547
= 15548 15079
= 15547 1
+ 5 15535
+ 3164 15551
+ 17 15540
+ 15064 15553
= 15554 15086
= 15553 1
+ 5 15534
+ 7453 15557
+ 17 15539
+ 7356 15559
= 15560 15093
+ 17 15100
+ 15067 25
= 15562 15563
spec 4697 15046 4698
spec 15564 1315 15565
refl 15558
law 15567
subst 15561 15557 15448 15566 15568
+ 17 15093
+ 7356 25
= 15570 15571
spec 4697 7453 4698
spec 15572 15534 15573
subst 15556 15558 15449 15569 15574
refl 15552
law 15576
subst 15555 15551 15449 15575 15577
+ 17 15086
+ 15064 25
= 15579 15580
spec 4697 3164 4698
spec 15581 15535 15582
subst 15550 15552 15450 15578 15583
refl 15546
law 15585
subst 15549 15545 15450 15584 15586
+ 17 15079
+ 3198 25
= 15588 15589
spec 4697 64 4698
spec 15590 15536 15591
subst 15544 15546 15451 15587 15592
+ 1315 15528
+ 5 15594
+ 6055 15531
+ 17 15596
= 15597 25
= 15596 1
+ 1315 15527
+ 64 15600
+ 6055 15530
+ 3198 15602
= 15603 15079
= 15602 1
+ 1315 15222
+ 3164 15606
+ 6055 15224
+ 15064 15608
= 15609 15086
= 15608 1
+ 1315 15046
+ 7453 15612
+ 6055 15067
+ 7356 15614
= 15615 15093
spec 15117 15046 15118
refl 15613
law 15618
subst 15616 15612 15534 15617 15619
+ 6055 15093
+ 7356 15115
= 15621 15622
+ 7129 8
+ 7129 1
+ 5 15625
= 15624 15626
all 15627
spec 34 1315 2118
spec 15628 7453 15629
spec 15623 15046 15630
subst 15611 15613 15535 15620 15631
refl 15607
law 15633
subst 15610 15606 15535 15632 15634
+ 6055 15086
+ 15064 15115
= 15636 15637
spec 15628 3164 15629
spec 15638 15222 15639
subst 15605 15607 15536 15635 15640
refl 15601
law 15642
subst 15604 15600 15536 15641 15643
+ 6055 15079
+ 3198 15115
= 15645 15646
spec 15628 64 15629
spec 15647 15527 15648
subst 15599 15601 15537 15644 15649
refl 15595
law 15651
subst 15598 15594 15537 15650 15652
+ 15453 1
+ 17 15115
= 15654 15655
spec 4717 1315 4718
spec 15656 15528 15657
subst 15533 15595 15538 15653 15658
subst 15533 15538 15451 15593 15659
* 51 15103
* 15520 15103
+ 15661 15662
* 51 15453
* 15523 15453
+ 15664 15665
= 15666 1
+ 15103 15662
+ 15453 15665
= 15669 15654
= 15665 1
+ 3164 15046
+ 15407 15672
+ 15064 15067
+ 15409 15674
= 15675 1
+ 7453 15672
+ 64 15677
+ 7356 15674
+ 3198 15679
= 15680 15079
+ 7356 15086
+ 15064 15093
= 15682 15683
+ 15154 1
+ 5 15685
= 15157 15686
all 15687
spec 34 7453 2118
spec 15688 3164 15689
spec 15684 15046 15690
refl 15678
law 15692
subst 15681 15677 15527 15691 15693
spec 15412 15672 15413
subst 15676 15678 15528 15694 15695
* 3167 15103
+ 15417 15697
* 5 15453
* 3169 15453
+ 15699 15700
= 15701 1
+ 15407 15697
+ 15409 15700
= 15704 15410
= 15700 1
* 3167 1315
+ 3168 15707
* 3169 6055
+ 3170 15709
= 15710 1
+ 3164 15707
+ 15064 15709
= 15713 15086
= 15709 1
* 127 1315
* 1 15716
* 142 6055
* 5 15718
= 15719 59
= 15718 1
* 448 127
* 1169 142
= 15723 3175
refl 15722
law 15725
subst 15724 448 1315 7462 15726
= 1 15723
* 142 353
= 7440 15729
spec 7386 17 7387
spec 15730 127 15731
subst 15728 15722 15716 15732 15726
subst 15721 15722 15276 15727 15733
subst 15721 15276 15045 15281 15734
refl 15717
law 15736
subst 15720 15716 15045 15735 15737
spec 3184 1315 3186
subst 15715 15717 15046 15738 15739
refl 15712
law 15741
subst 15714 15707 15046 15740 15742
+ 1 15709
= 15710 15744
refl 15708
law 15746
subst 15745 3168 3164 3188 15747
subst 15711 15712 15672 15743 15748
* 3169 25
+ 3170 3182
= 15750 15751
* 1305 8
* 1305 5
* 1305 1
+ 15754 15755
= 15753 15756
all 15757
spec 74 3167 2118
spec 15758 5 15759
spec 15752 1315 15760
subst 15706 15708 15672 15749 15761
refl 15703
law 15763
subst 15705 15697 15672 15762 15764
+ 1 15700
= 15701 15766
refl 15698
law 15768
subst 15767 15417 15407 15422 15769
subst 15702 15703 15673 15765 15770
* 15523 1
+ 59 3182
= 15772 15773
spec 79 3167 14540
spec 15774 15103 15775
subst 15671 15698 15673 15771 15776
subst 15671 15673 15528 15696 15777
refl 15668
law 15779
subst 15670 15662 15528 15778 15780
+ 1 15665
= 15666 15782
= 15664 1
* 51 1315
+ 262 15785
* 51 6055
+ 6212 15787
= 15788 1
+ 5 15785
+ 17 15787
= 15791 25
spec 56 1315 2118
refl 15790
law 15794
subst 15792 15785 1315 15793 15795
+ 1 15787
= 15788 15797
spec 56 5 2118
refl 15786
law 15800
subst 15798 262 5 15799 15801
subst 15789 15790 15103 15796 15802
* 51 25
+ 6212 55
= 15804 15805
* 51 8
+ 262 55
= 15807 15808
all 15809
spec 74 51 2118
spec 15810 5 15811
spec 15806 1315 15812
subst 15784 15786 15103 15803 15813
refl 15663
law 15815
subst 15783 15661 15103 15814 15816
subst 15667 15668 15529 15781 15817
* 15524 1
+ 55 15772
= 15819 15820
spec 4874 15520 4875
spec 15821 15103 15822
subst 15526 15663 15529 15818 15823
subst 15526 15529 15451 15660 15824
* 15521 541
* 15524 1170
= 15827 15819
refl 15826
law 15829
subst 15828 541 15103 15429 15830
* 1 1170
= 15041 15832
= 762 1
+ 15520 51
+ 15523 51
= 15836 1
+ 51 3167
+ 1 15838
+ 5 331
+ 51 8
= 15840 15841
spec 34 1 2118
spec 33 51 15843
spec 15842 3167 15844
+ 3167 51
+ 1 15846
+ 3169 51
+ 5 15848
= 15849 8
+ 3169 1
+ 1 3169
= 15851 15852
spec 15 3167 2118
spec 15853 51 15854
refl 15847
law 15856
subst 15850 15846 15838 15855 15857
+ 15523 1
+ 5 15851
= 15859 15860
spec 22 3167 14418
spec 15861 51 15862
subst 15837 15847 15839 15858 15863
subst 15837 15839 15521 15845 15864
s 15520
= 1 15836
+ 15520 0
s 15868
+ 15523 0
s 15870
= 15871 208
add0 15520
law 15873
refl 15869
law 15875
subst 15872 15868 15520 15874 15876
addS 15520 0
law 15878
subst 15837 15869 15866 15877 15879
refl 15835
law 15881
subst 15867 15835 15866 15880 15882
= 762 208
= 664 1
* 2209 1
* 4883 5
= 15887 1
+ 55 353
+ 262 1073
= 15890 1
+ 1 353
+ 5 1073
= 15893 8
refl 15892
law 15895
subst 15894 353 3167 3191 15896
+ 1 1073
= 15890 15898
refl 15889
law 15900
subst 15899 55 1 4863 15901
subst 15891 15892 15520 15897 15902
* 4883 1
+ 55 1075
= 15904 15905
spec 4874 127 4875
spec 15906 1 15907
subst 15888 15889 15520 15903 15908
= 664 64
refl 403
law 15911
subst 15910 398 2209 15400 15912
subst 15885 15886 15520 15909 15913
refl 540
law 15915
subst 15884 403 15520 15914 15916
subst 15834 15866 15835 15883 15917
subst 15834 15835 15521 15865 15918
refl 542
law 15920
subst 15833 540 15521 15919 15921
subst 15519 15826 15522 15831 15922
subst 15519 15522 15451 15825 15923
refl 543
law 15925
subst 15518 542 15451 15924 15926
subst 15043 15452 15052 15517 15927
subst 15043 15052 547 15447 15928
gen 15929
gen 15930
gen 15931
gen 15932
mp 552 15040 15933
intro 15934
imp 519 13870
all 15936
imp 15937 89
all 15938
imp 15939 89
imp 219 15940
all 15941
spec 15941 1 2118
mp 107 15943 2266
intro 15944
imp 402 13870
all 15946
imp 15947 89
all 15948
imp 15949 89
imp 475 15950
imp 15941 15951
all 15952
= 7 0
imp 15954 89
all 15955
imp 15956 89
imp 15957 530
all 15958
imp 15959 89
all 15960
imp 15961 89
imp 112 15962
ind 15941
s 8600
* 15965 1
* 282 0
s 15967
= 15966 15968
imp 15969 89
all 15970
imp 15971 89
imp 15957 15972
all 15973
spec 15960 0 2118
spec 196 1 2118
imp 112 201
imp 280 15977
spec 2156 0 2157
spec 15978 1 15979
mp 15957 15980 2118
mp 112 15981 6856
mp 195 15976 15982
intro 15983
dne 15984
intro 15985
gen 15986
mp 15974 15975 15987
intro 15988
intro 15989
mp 15963 15964 15990
spec 13099 5 13100
mp 117 15992 13102
mp 475 15993 2118
mp 219 2118 15994
* 12603 17
s 15996
= 13880 15997
imp 15998 89
all 15999
imp 16000 89
imp 7699 16001
all 16002
imp 16003 89
all 16004
imp 16005 89
* 480 5
= 16007 14058
imp 16008 89
all 16009
imp 16010 89
imp 16011 89
all 16012
* 610 5
= 16014 14069
imp 16015 89
all 16016
imp 16017 89
imp 16018 89
all 16019
imp 16020 89
imp 1137 16021
imp 14005 16022
imp 12601 16023
imp 4067 16024
imp 8591 2389
imp 344 16026
all 16027
* 781 5
s 14094
= 16029 16030
imp 16031 89
all 16032
imp 16033 89
imp 16034 89
all 16035
imp 16036 89
imp 475 16037
imp 7686 16038
imp 16028 16039
imp 7782 16040
all 16041
imp 463 2514
imp 344 16043
all 16044
* 814 5
* 11915 1
s 16047
= 16046 16048
imp 16049 89
all 16050
imp 16051 89
imp 16052 89
all 16053
imp 16054 89
imp 475 16055
imp 249 16056
imp 16045 16057
imp 7819 16058
all 16059
all 16060
spec 496 127 2118
spec 16061 17 16062
spec 16042 17 16063
spec 16025 5 16064
mp 459 16065 2118
mp 471 16066 2118
spec 107 17 2118
mp 7593 16067 16068
mp 836 16069 2118
* 14199 17
s 16071
= 14227 16072
imp 16073 89
all 16074
imp 16075 89
imp 10748 16076
all 16077
imp 16078 89
all 16079
imp 16080 89
= 7 869
imp 16082 89
all 16083
imp 16084 89
* 12856 1
* 12887 17
s 16087
= 16086 16088
imp 16089 89
all 16090
imp 16091 89
imp 16085 16092
all 16093
imp 16094 89
all 16095
imp 16096 89
* 142 16072
+ 16098 17
* 14199 16099
s 16100
= 14227 16101
imp 16102 89
all 16103
imp 16104 89
imp 10748 16105
all 16106
* 17 14058
+ 16108 1
spec 16095 16109 2118
* 814 1
= 16111 5
imp 16112 89
all 16113
imp 16114 89
s 14299
* 13929 16116
* 127 16116
+ 16118 5
* 12603 16119
s 16120
= 1 16101
* 14199 1
s 16123
* 142 16124
+ 16125 1
* 14199 16126
s 16127
* 14201 16124
= 16128 16129
* 12887 1
s 16131
* 5 16132
+ 16133 1
* 12887 16134
s 16135
* 12887 5
s 16137
* 16138 16132
= 16136 16139
all 16140
spec 507 12603 2118
spec 16141 127 16142
spec 16130 5 16143
refl 16121
law 16145
subst 16122 16121 16117 16144 16146
imp 2102 89
* 14201 16072
= 14227 16149
imp 16150 89
all 16151
imp 16152 89
* 12887 464
s 16154
= 16111 16155
imp 16156 89
all 16157
imp 16158 89
* 16155 5
= 16111 16160
imp 16161 89
all 16162
imp 16163 89
imp 16159 16164
= 14151 17
imp 16166 89
all 16167
imp 16168 89
= 14151 69
imp 16170 89
all 16171
imp 16172 89
imp 16169 16173
all 16174
* 208 608
s 16176
spec 364 16177 2118
spec 16175 13929 16178
spec 16165 16116 16179
= 16086 16155
imp 16181 89
all 16182
imp 16183 89
imp 2735 16184
spec 16185 1 2118
spec 224 142 13824
spec 366 142 7700
mp 10748 16188 2118
mp 12052 16187 16189
mp 16148 16190 2118
mp 1178 16186 16191
mp 14231 16180 16192
mp 16153 2118 16193
intro 16194
* 12887 127
s 16196
* 16155 16197
= 16086 16198
imp 16199 89
all 16200
imp 16201 89
subst 1392 1 142 2118 5644
* 869 786
s 16204
* 16205 1
= 16206 5
imp 16207 89
all 16208
imp 16209 89
* 16116 13929
= 1 16149
* 14201 1
* 1 14201
= 16213 16214
spec 66 13929 2118
spec 16215 16116 16216
refl 16117
law 16218
subst 16212 16117 16211 16217 16219
* 11885 1
= 16221 16072
imp 16222 89
all 16223
imp 16224 89
= 16206 16197
imp 16226 89
all 16227
imp 16228 89
* 16197 5
= 16206 16230
imp 16231 89
all 16232
imp 16233 89
imp 16229 16234
* 1544 819
s 16236
* 16237 1
= 16238 17
imp 16239 89
all 16240
imp 16241 89
= 16238 69
imp 16243 89
all 16244
imp 16245 89
imp 16242 16246
all 16247
spec 364 11856 2118
spec 16248 16116 16249
spec 16235 13929 16250
* 11856 17
= 16252 16116
spec 16223 17 2118
mp 16253 16254 2118
intro 16255
mp 16225 16251 16256
subst 16210 16211 16117 16220 16257
subst 16202 142 1 16203 16258
mp 16153 2118 16259
intro 16260
mp 16148 16195 16261
intro 16262
dne 16263
subst 16115 16117 16121 16147 16264
intro 16265
gen 16266
mp 16107 16110 16267
intro 16268
mp 16097 2118 16269
intro 16270
gen 16271
mp 16010 2118 16272
intro 16273
dne 16274
mp 16081 2118 16275
intro 16276
gen 16277
mp 16013 16070 16278
intro 16279
dne 16280
mp 16006 2118 16281
intro 16282
gen 16283
mp 15939 15995 16284
intro 16285
dne 16286
intro 16287
intro 16288
gen 16289
mp 15953 15991 16290
mp 15942 15945 16291
intro 16292
intro 16293
gen 16294
gen 16295
mp 539 15935 16296
intro 16297
s 163
* 17 16299
+ 16300 5
* 127 16301
s 16302
= 16303 1
* 17 17
* 5 16305
* 1 16306
+ 3189 3198
+ 16307 16308
+ 51 16309
s 448
* 16311 16299
= 1 16312
= 16312 1
+ 51 3198
+ 51 3189
* 16315 16316
+ 51 1315
+ 51 3163
* 16318 16319
= 16320 1
+ 16307 3198
+ 16316 16322
* 5 15045
+ 16324 1315
+ 16319 16325
= 16326 1
+ 3189 16322
+ 51 16328
+ 3163 16325
+ 51 16330
= 16331 331
+ 16324 1
+ 3163 16333
+ 16324 4829
= 16334 16335
+ 1310 8
+ 1310 1
+ 5 16338
= 16337 16339
all 16340
spec 34 3189 2118
spec 16341 16307 16342
spec 16336 3198 16343
refl 16329
law 16345
subst 16332 16328 16309 16344 16346
+ 16319 1
+ 51 4829
= 16348 16349
= 2125 15841
all 16351
spec 23 51 2118
spec 16352 3189 16353
spec 16350 16322 16354
subst 16327 16329 16310 16347 16355
* 51 16316
* 3198 16316
+ 16357 16358
* 51 16319
* 1315 16319
+ 16360 16361
= 16362 1
+ 16316 16358
+ 16319 16361
= 16365 16348
= 16361 1
+ 3198 16307
+ 1315 1
+ 1 1315
= 16369 16370
spec 15 3198 2118
spec 16371 16307 16372
* 3198 3189
+ 15338 16374
* 1315 51
* 1315 3163
+ 16376 16377
= 16378 1
+ 3198 16374
+ 1315 16377
= 16381 16369
= 16377 1
* 1 16305
* 5 16384
* 5 15044
* 17 16386
= 16387 1
* 64 16305
spec 3201 16305 3202
* 59 16305
* 69 15044
* 1 15044
= 16392 16393
refl 16391
law 16395
subst 16394 59 64 3207 16396
= 1 16392
spec 7371 1 7372
spec 84 16305 16399
subst 16398 16391 16385 16400 16396
subst 16388 16391 16389 16397 16401
subst 16388 16389 16307 16390 16402
* 17 3189
* 5 16404
* 127 3163
* 17 16406
= 16407 70
= 16406 1
* 3189 17
spec 7493 17 7494
* 70 17
* 163 127
= 16413 3167
refl 16412
law 16415
subst 16414 70 3189 4842 16416
= 1 16413
spec 7370 17 7504
subst 16418 16412 16404 16419 16416
subst 16409 16412 16410 16417 16420
subst 16409 16410 16384 16411 16421
refl 16405
law 16423
subst 16408 16404 16384 16422 16424
spec 9499 3189 9500
subst 16383 16405 16385 16425 16426
subst 16383 16385 16307 16403 16427
refl 16380
law 16429
subst 16382 16374 16307 16428 16430
+ 1 16377
= 16378 16432
spec 53 3198 2118
refl 16375
law 16435
subst 16433 15338 3198 16434 16436
subst 16379 16380 16368 16431 16437
* 1315 331
+ 16376 7486
= 16439 16440
* 6055 8
+ 7358 7514
= 16442 16443
all 16444
spec 74 3198 2118
spec 16445 51 16446
spec 16441 3189 16447
subst 16367 16375 16368 16438 16448
subst 16367 16368 16322 16373 16449
refl 16364
law 16451
subst 16366 16358 16322 16450 16452
+ 1 16361
= 16362 16454
= 16360 1
* 51 51
* 51 3189
+ 16457 16458
* 51 3163
+ 16457 16460
= 16461 1
+ 51 16458
+ 51 16460
= 16464 331
spec 56 3189 2118
refl 16463
law 16467
subst 16465 16458 3189 16466 16468
+ 1 16460
= 16461 16470
spec 56 51 2118
refl 16459
law 16473
subst 16471 16457 51 16472 16474
subst 16462 16463 16316 16469 16475
* 51 331
+ 16457 55
= 16477 16478
spec 15810 51 15811
spec 16479 3189 16480
subst 16456 16459 16316 16476 16481
refl 16359
law 16483
subst 16455 16357 16316 16482 16484
subst 16363 16364 16323 16453 16485
* 16318 1
+ 55 7486
= 16487 16488
spec 4874 3198 4875
spec 16489 16316 16490
subst 16321 16359 16323 16486 16491
subst 16321 16323 16310 16356 16492
* 16315 498
* 16318 16299
= 16495 16487
= 16299 1
+ 3189 51
+ 1 3163
= 4829 16499
spec 15 3189 2118
spec 16500 51 16501
s 3189
+ 3163 51
= 1 16504
= 16504 1
+ 3189 0
s 16507
+ 3163 0
s 16509
= 16510 208
add0 3189
law 16512
refl 16508
law 16514
subst 16511 16507 3189 16513 16515
addS 3189 0
law 16517
subst 16506 16508 16503 16516 16518
refl 16498
law 16520
subst 16505 16498 16503 16519 16521
= 16299 208
refl 498
law 16524
subst 16523 70 3189 4842 16525
subst 16497 16503 16498 16522 16526
subst 16497 16498 16316 16502 16527
refl 16494
law 16529
subst 16496 498 16316 16528 16530
* 1 16299
= 16312 16532
= 16311 1
+ 3198 51
spec 16371 51 16372
s 3198
+ 1315 51
= 1 16538
= 16538 1
+ 3198 0
s 16541
+ 1315 0
s 16543
= 16544 208
add0 3198
law 16546
refl 16542
law 16548
subst 16545 16541 3198 16547 16549
addS 3198 0
law 16551
subst 16540 16542 16537 16550 16552
refl 16535
law 16554
subst 16539 16535 16537 16553 16555
= 16311 208
refl 503
law 16558
subst 16557 69 3198 6087 16559
subst 16534 16537 16535 16556 16560
subst 16534 16535 16315 16536 16561
refl 504
law 16563
subst 16533 503 16315 16562 16564
subst 16314 16494 16317 16531 16565
subst 16314 16317 16310 16493 16566
subst 16313 504 16310 16567 16564
+ 16309 51
+ 3163 1315
+ 16324 16570
+ 16571 51
= 16572 1
+ 51 16308
+ 16307 16574
+ 16324 331
+ 51 16333
= 16576 16577
* 17 15066
+ 16579 8
+ 16579 1
+ 5 16581
= 16580 16582
all 16583
spec 34 16307 2118
spec 16584 51 16585
spec 16578 16308 16586
+ 16308 51
+ 16307 16588
+ 16570 51
+ 16324 16590
= 16591 16333
= 16590 1
+ 3189 16315
+ 3163 331
= 16595 16349
spec 16341 51 16342
spec 16596 3198 16597
+ 3189 16535
+ 3163 16538
= 16600 4829
refl 16599
law 16602
subst 16601 16535 16315 16536 16603
+ 16570 1
+ 3163 16369
= 16605 16606
+ 1310 5
+ 16608 1
= 16609 16337
all 16610
spec 23 3189 2118
spec 16611 3198 16612
spec 16607 51 16613
subst 16593 16599 16594 16604 16614
subst 16593 16594 16574 16598 16615
refl 16589
law 16617
subst 16592 16588 16574 16616 16618
+ 16571 1
+ 16324 16605
= 16620 16621
+ 16579 5
+ 16623 1
= 16624 16580
all 16625
spec 23 16307 2118
spec 16626 16308 16627
spec 16622 51 16628
subst 16573 16589 16575 16619 16629
subst 16573 16575 16310 16587 16630
s 16309
= 1 16572
+ 16309 0
s 16634
+ 16571 0
s 16636
= 16637 208
add0 16309
law 16639
refl 16635
law 16641
subst 16638 16634 16309 16640 16642
addS 16309 0
law 16644
subst 16573 16635 16632 16643 16645
refl 16569
law 16647
subst 16633 16569 16632 16646 16648
= 16303 208
= 16302 1
* 1 3198
+ 16652 5
+ 1 16653
* 17 16654
* 5 1315
+ 16656 17
+ 5 16657
* 127 16658
= 16659 1
* 17 16653
+ 70 16661
* 127 16657
+ 163 16663
= 16664 1
+ 3189 16661
+ 3163 16663
= 16667 4829
= 16663 1
* 17 16652
+ 16670 69
* 127 16656
+ 16672 448
= 16673 1
+ 16307 69
+ 16324 448
= 16676 16333
refl 16675
law 16678
subst 16677 69 3198 6087 16679
+ 1 448
= 16673 16681
= 16672 1
* 17 3198
* 1 16684
* 5 15716
= 16686 59
= 15716 1
* 3198 17
spec 9499 17 9500
* 69 17
= 15722 3167
refl 16691
law 16693
subst 16692 69 3198 6087 16694
= 1 15722
spec 9509 17 9510
subst 16696 16691 16684 16697 16694
subst 16688 16691 16689 16695 16698
subst 16688 16689 16306 16690 16699
refl 16685
law 16701
subst 16687 16684 16306 16700 16702
* 3189 3198
spec 7493 3198 7494
* 70 3198
* 163 1315
= 16707 7453
refl 16706
law 16709
subst 16708 70 3189 4842 16710
= 1 16707
spec 7370 3198 7504
subst 16712 16706 16670 16713 16710
subst 16683 16706 16704 16711 16714
subst 16683 16704 16685 16705 16715
subst 16683 16685 16307 16703 16716
refl 16671
law 16718
subst 16682 16670 16307 16717 16719
subst 16674 16675 16322 16680 16720
+ 16656 1
* 127 16722
+ 16672 353
= 16723 16724
spec 15254 16652 15255
spec 16725 5 16726
subst 16669 16671 16322 16721 16727
refl 16666
law 16729
subst 16668 16661 16322 16728 16730
+ 1 16663
= 16664 16732
refl 16662
law 16734
subst 16733 70 3189 4842 16735
subst 16665 16666 16328 16731 16736
spec 15254 1 15255
spec 14482 16653 16738
subst 16660 16662 16328 16737 16739
subst 16660 16328 16309 16344 16740
= 16302 353
= 16301 1
+ 16653 1
+ 16657 5
= 16745 1
+ 16652 13
+ 16656 8
+ 5 16722
= 16748 16749
* 17 6055
+ 16751 8
+ 16751 1
+ 5 16753
= 16752 16754
all 16755
spec 34 16652 2118
spec 16756 1 16757
spec 16750 5 16758
+ 16652 8
+ 16656 18
= 16761 16722
refl 16760
law 16763
subst 16762 8 13 10207 16764
+ 16657 1
+ 16656 25
= 16766 16767
+ 16751 5
+ 16769 1
= 16770 16752
all 16771
spec 23 16652 2118
spec 16772 5 16773
spec 16768 1 16774
subst 16746 16760 16747 16765 16775
subst 16746 16747 16654 16759 16776
= 16301 13
= 16300 1
* 5 16316
* 17 16319
= 16781 1
+ 5 16652
spec 4771 16652 4772
* 5 3189
+ 4949 16785
* 17 3163
+ 6897 16787
= 16788 1
+ 5 16785
+ 17 16787
= 16791 25
= 16787 1
* 64 17
spec 3201 17 3202
* 59 17
* 69 127
= 16797 3167
refl 16796
law 16799
subst 16798 59 64 3207 16800
= 1 16797
spec 84 17 16399
subst 16802 16796 16785 16803 16800
subst 16793 16796 16794 16801 16804
subst 16793 16794 16652 16795 16805
refl 16790
law 16807
subst 16792 16785 16652 16806 16808
+ 1 16787
= 16788 16810
refl 16786
law 16812
subst 16811 4949 5 14492 16813
subst 16789 16790 16783 16809 16814
spec 14499 3189 14500
subst 16782 16786 16783 16815 16816
subst 16782 16783 16653 16784 16817
= 16300 70
refl 499
law 16820
subst 16819 498 16316 16528 16821
subst 16779 16780 16653 16818 16822
refl 500
law 16824
subst 16778 499 16653 16823 16825
subst 16743 16744 16654 16777 16826
refl 501
law 16828
subst 16742 500 16654 16827 16829
subst 16651 16655 16309 16741 16830
refl 502
law 16832
subst 16650 501 16309 16831 16833
subst 16304 16632 16569 16649 16834
subst 16304 16569 16310 16631 16835
subst 16304 16310 504 16568 16836
gen 16837
gen 16838
gen 16839
mp 508 16298 16840
intro 16841
* 11232 5
* 11856 1
s 16844
= 16843 16845
imp 16846 89
all 16847
imp 16848 89
imp 16849 89
all 16850
imp 16851 89
= 58 464
imp 16853 89
all 16854
spec 12600 208 2118
spec 335 1 2118
mp 335 16856 16857
spec 7707 127 7708
+ 208 5
= 16860 17
spec 517 5 2118
+ 6 17
= 16863 1
+ 51 13
+ 183 5
= 1 16866
= 16866 1
+ 2134 5
= 16869 1
+ 51 18
= 16871 331
refl 15841
law 16873
subst 16872 8 13 10207 16874
= 2139 4692
spec 16352 5 16353
spec 16876 1 16877
subst 16870 15841 16865 16875 16878
= 16866 13
refl 7
law 16881
subst 16880 6 2124 4790 16882
subst 16868 2125 16865 16879 16883
subst 16867 7 16865 16884 16882
+ 331 5
spec 16352 1 16353
spec 16351 5 16887
= 16863 42
refl 16860
law 16890
subst 16889 208 331 2187 16891
subst 16864 16886 16865 16888 16892
subst 16864 16865 7 16885 16893
subst 16864 7 17 2118 16894
mp 16861 16862 16895
intro 16896
mp 519 16859 16897
mp 2317 16898 2118
mp 1137 16858 16899
* 12742 5
s 16221
= 16901 16902
imp 16903 89
all 16904
imp 16905 89
imp 16906 89
all 16907
imp 16908 89
* 11232 1
* 11231 11231
* 11231 16911
s 16912
= 16910 16913
imp 16914 89
all 16915
= 331 11231
imp 16917 89
all 16918
imp 16919 89
spec 446 476 2118
= 331 664
imp 16922 89
all 16923
imp 16924 89
imp 344 16925
imp 8547 16926
spec 351 183 2118
spec 16927 464 16928
mp 8543 16929 14036
mp 7782 16930 2118
mp 16920 16921 16931
* 659 786
s 16933
* 16934 5
s 16206
= 16935 16936
imp 16937 89
all 16938
imp 16939 89
imp 16940 89
all 16941
imp 16942 89
* 657 12741
* 5932 16944
+ 16945 5
* 12742 16946
= 16947 16902
imp 16948 89
all 16949
imp 16950 89
* 398 11231
* 4316 16952
+ 16953 1
spec 16941 16954 2118
* 11232 16954
* 11856 16953
s 16957
= 16956 16958
spec 16949 16953 2118
= 16947 1
* 11232 16953
+ 16962 16910
* 12742 16945
+ 16964 16901
= 16965 1
+ 16962 16913
* 12741 12741
* 12741 16968
s 16969
+ 16964 16970
= 16971 1
* 609 16953
s 16973
+ 16962 16974
* 11794 16945
s 16976
+ 16964 16977
= 16978 1
+ 11232 609
* 16980 16953
s 16981
+ 12742 11794
* 16983 16945
s 16984
* 1 16945
s 16986
= 16985 16987
= 1 11885
= 11885 1
+ 398 183
* 16991 608
s 16992
+ 657 398
* 16994 615
s 16995
= 16996 1
+ 11231 609
s 16998
= 1 16983
+ 12742 1
+ 12741 1
s 17002
= 17001 17003
spec 11 11231 2118
spec 17004 609 17005
refl 16980
law 17007
subst 17000 16980 16999 17006 17008
= 16996 208
* 16994 1
+ 667 403
= 17011 17012
+ 659 5
* 17014 1
+ 5771 59
= 17015 17016
all 17017
spec 80 398 2118
spec 17018 183 17019
spec 17013 608 17020
refl 16993
law 17022
subst 17010 16992 16998 17021 17023
subst 16997 16999 16980 17009 17024
s 9374
= 11885 17026
+ 398 17
s 17028
= 1 16994
addS 398 17
law 17031
refl 16991
law 17033
subst 17030 16991 17029 17032 17034
= 659 208
+ 657 127
= 1 17037
refl 17028
law 17039
subst 17038 17028 142 2118 17040
refl 657
law 17042
subst 17036 142 17028 17041 17043
subst 14627 17029 16991 17035 17044
refl 11856
law 17046
subst 17027 657 16991 17045 17047
subst 16990 16993 16980 17025 17048
subst 16989 11856 16980 17049 17047
refl 16982
law 17051
subst 16988 16980 11856 17050 17052
+ 16962 16973
s 17054
+ 16964 16976
s 17056
= 17057 208
= 1 16984
* 16983 1
* 12742 1
* 11794 1
+ 17061 17062
= 17060 17063
+ 16934 5
* 17065 1
* 16934 1
+ 17067 59
= 17066 17068
all 17069
spec 80 11232 2118
spec 17070 609 17071
spec 17064 16953 17072
refl 16981
law 17074
subst 17059 16981 17054 17073 17075
refl 17055
law 17077
subst 17058 17054 16981 17076 17078
addS 16962 16973
law 17080
subst 16979 17055 16982 17079 17081
subst 16979 16982 16958 17053 17082
+ 16964 208
= 16971 17084
= 1 16976
= 16976 1
* 183 4316
* 608 16952
* 17088 17089
* 615 16944
* 1 17091
= 17092 16969
* 398 5932
= 1 17094
= 17094 1
* 398 296
* 657 10987
= 17098 667
refl 17097
law 17100
subst 17099 296 608 2118 17101
+ 16656 3163
+ 3198 17103
+ 5 17104
= 1 17098
= 17098 1
+ 5 3198
* 2209 17108
* 4883 15047
= 17110 1
+ 17108 17103
+ 15047 1
+ 17 16369
= 17113 17114
spec 4717 3198 4718
spec 17115 17103 17116
* 51 17108
* 127 17108
+ 17118 17119
* 51 15047
* 142 15047
+ 17121 17122
= 17123 1
+ 17108 17119
+ 15047 17122
= 17126 17113
= 17122 1
+ 3163 16656
+ 1 1310
= 16338 17130
spec 15 3163 2118
spec 17131 16656 17132
* 127 3198
+ 163 17134
* 142 1315
+ 161 17136
= 17137 1
+ 3163 17134
+ 1310 17136
= 17140 16338
= 17136 1
* 5 448
* 17 1169
= 17144 70
refl 17143
law 17146
subst 17145 448 1315 7462 17147
* 3163 17
spec 7367 17 7373
* 163 17
* 161 127
= 17152 3167
refl 17151
law 17154
subst 17153 163 3163 3178 17155
= 1 17152
spec 7382 17 7388
subst 17157 17151 17134 17158 17155
subst 17142 17151 17149 17156 17159
subst 17142 17149 17143 17150 17160
subst 17142 17143 16656 17148 17161
refl 17139
law 17163
subst 17141 17134 16656 17162 17164
+ 1 17136
= 17137 17166
refl 17135
law 17168
subst 17167 163 3163 3178 17169
subst 17138 17139 17129 17165 17170
* 142 25
+ 161 1075
= 17172 17173
* 464 8
+ 1040 1042
= 17175 17176
all 17177
spec 74 127 2118
spec 17178 5 17179
spec 17174 3198 17180
subst 17128 17135 17129 17171 17181
subst 17128 17129 17103 17133 17182
refl 17125
law 17184
subst 17127 17119 17103 17183 17185
+ 1 17122
= 17123 17187
= 17121 1
* 51 3198
+ 262 17190
+ 6212 15785
= 17192 1
+ 5 17190
+ 17 15785
= 17195 25
spec 56 3198 2118
refl 17194
law 17198
subst 17196 17190 3198 17197 17199
+ 1 15785
= 17192 17201
refl 17191
law 17203
subst 17202 262 5 15799 17204
subst 17193 17194 17108 17200 17205
spec 15806 3198 15812
subst 17189 17191 17108 17206 17207
refl 17120
law 17209
subst 17188 17118 17108 17208 17210
subst 17124 17125 17112 17186 17211
spec 15906 17108 15907
subst 17111 17120 17112 17212 17213
subst 17111 17112 17105 17117 17214
* 2209 296
* 4883 10987
= 17217 15904
= 10987 1
* 2134 5
* 2209 17
= 17221 1
+ 262 69
+ 6212 448
= 17224 1
+ 5 69
+ 17 448
= 17227 25
refl 17226
law 17229
subst 17228 69 3198 6087 17230
= 17224 16681
refl 17223
law 17233
subst 17232 262 5 15799 17234
subst 17225 17226 17108 17231 17235
= 15886 15889
spec 4874 17 4875
spec 17237 5 17238
subst 17222 17223 17108 17236 17239
= 10987 3189
= 398 1
spec 9776 51 9777
= 1 4701
= 4701 1
= 15389 208
refl 4777
law 17247
subst 17246 4505 17 4507 17248
addS 17 0
law 17250
subst 17245 4777 183 17249 17251
refl 4774
law 17253
subst 17244 4774 183 17252 17254
subst 17242 4774 2134 17243 17255
refl 296
law 17257
subst 17241 183 2134 17256 17258
subst 17219 17220 17108 17240 17259
refl 17216
law 17261
subst 17218 296 17108 17260 17262
* 1 10987
= 17098 17264
subst 17265 398 2209 15400 17101
subst 17107 17216 17109 17263 17266
subst 17107 17109 17105 17215 17267
subst 17106 17097 17105 17268 17101
+ 5 3163
* 2134 17270
+ 17 1310
* 2209 17272
= 17273 1
+ 3198 16656
+ 17270 17275
+ 1315 16751
+ 17272 17277
= 17278 1
+ 3163 17275
+ 5 17280
+ 1310 17277
+ 17 17282
= 17283 25
= 17282 1
+ 3198 17129
+ 1310 16751
+ 1315 17287
= 17288 16369
refl 17286
law 17290
subst 17289 17129 17103 17133 17291
+ 1310 16369
+ 1315 16338
= 17293 17294
+ 7046 8
+ 7046 1
+ 5 17297
= 17296 17298
all 17299
spec 34 3163 2118
spec 17300 3198 17301
spec 17295 16656 17302
subst 17285 17286 17104 17292 17303
refl 17281
law 17305
subst 17284 17280 17104 17304 17306
+ 17272 1
+ 17 16338
= 17308 17309
spec 4717 3163 4718
spec 17310 17275 17311
subst 17279 17281 17105 17307 17312
* 51 17270
* 17 17270
+ 17314 17315
* 51 17272
* 127 17272
+ 17317 17318
= 17319 1
+ 17270 17315
+ 17272 17318
= 17322 17308
= 17318 1
+ 69 16787
* 127 1310
+ 448 17326
= 17327 1
+ 3198 16787
+ 1315 17326
= 17330 16369
= 17326 1
* 3198 127
spec 9499 127 9500
* 448 142
= 17335 3175
refl 16797
law 17337
subst 17336 69 3198 6087 17338
= 1 17335
spec 9509 127 9510
subst 17340 16797 16787 17341 17338
subst 17332 16797 17333 17339 17342
subst 17332 17333 16656 17334 17343
refl 17329
law 17345
subst 17331 16787 16656 17344 17346
+ 1 17326
= 17327 17348
refl 17325
law 17350
subst 17349 69 3198 6087 17351
subst 17328 17329 17275 17347 17352
* 127 25
+ 448 353
= 17354 17355
spec 15254 5 15255
spec 17356 3163 17357
subst 17324 17325 17275 17353 17358
refl 17321
law 17360
subst 17323 17315 17275 17359 17361
+ 1 17318
= 17319 17363
= 17317 1
+ 262 16460
* 51 1310
+ 6212 17367
= 17368 1
+ 5 16460
+ 17 17367
= 17371 25
spec 56 3163 2118
refl 17370
law 17374
subst 17372 16460 3163 17373 17375
+ 1 17367
= 17368 17377
refl 17366
law 17379
subst 17378 262 5 15799 17380
subst 17369 17370 17270 17376 17381
spec 15806 3163 15812
subst 17365 17366 17270 17382 17383
refl 17316
law 17385
subst 17364 17314 17270 17384 17386
subst 17320 17321 17276 17362 17387
spec 17237 17270 17238
subst 17274 17316 17276 17388 17389
subst 17274 17276 17105 17313 17390
* 2134 4316
* 2209 5932
= 17393 15886
= 5932 1
* 2209 5
* 4883 17
= 17397 1
+ 262 163
+ 6212 161
= 17400 1
+ 5 163
+ 17 161
= 17403 25
refl 17402
law 17405
subst 17404 163 3163 3178 17406
+ 1 161
= 17400 17408
refl 17399
law 17410
subst 17409 262 5 15799 17411
subst 17401 17402 17270 17407 17412
spec 15906 5 15907
subst 17398 17399 17270 17413 17414
= 5932 3189
refl 4316
law 17417
subst 17416 398 2209 15400 17418
subst 17395 17396 17270 17415 17419
refl 17392
law 17421
subst 17394 4316 17270 17420 17422
* 1 5932
= 17094 17424
refl 17088
law 17426
subst 17425 183 2134 17256 17427
subst 17096 17392 17271 17423 17428
subst 17096 17271 17105 17391 17429
subst 17096 17105 17097 17269 17430
subst 17096 17097 11231 17102 17431
subst 17095 17088 11231 17432 17427
* 12741 1
= 17434 16969
= 1 17091
= 17091 1
* 608 398
* 17438 11231
* 615 657
* 17440 12741
* 1 12741
= 17441 17442
spec 9375 398 9376
refl 17439
law 17445
subst 17443 17438 11231 17444 17446
= 1 17441
* 17440 1
* 615 667
= 17449 17450
spec 9403 398 9404
spec 17451 11231 17452
subst 17448 17439 17089 17453 17446
subst 17437 17439 16911 17447 17454
refl 17089
law 17456
subst 17436 17089 16911 17455 17457
refl 16912
law 17459
subst 17435 16911 17089 17458 17460
subst 17093 11231 17088 17433 17461
* 5932 1
* 11794 17463
* 17094 2568
= 17464 17465
* 11840 59
* 664 2661
= 17467 17468
all 17469
* 5785 59
* 1459 70
= 17471 17472
all 17473
all 17474
spec 454 183 2118
spec 17475 608 17476
spec 17470 4316 17477
spec 17466 16952 17478
subst 17087 17090 16912 17462 17479
refl 16973
law 17481
subst 17086 16973 16912 17480 17482
refl 16967
law 17484
subst 17085 16912 16973 17483 17485
subst 16972 16975 16958 17083 17486
+ 16964 1
= 16965 17488
refl 16963
law 17490
subst 17489 16910 16913 2118 17491
subst 16966 16967 16958 17487 17492
+ 16945 1
* 12742 17494
+ 16964 17061
= 17495 17496
* 16934 8
+ 16935 17067
= 17498 17499
all 17500
spec 74 11232 2118
spec 17501 16953 17502
spec 17497 1 17503
subst 16961 16963 16958 17493 17504
mp 16959 16960 17505
intro 17506
mp 16951 16955 17507
intro 17508
mp 16943 2118 17509
intro 17510
gen 17511
mp 16916 16932 17512
intro 17513
dne 17514
mp 16909 2118 17515
intro 17516
gen 17517
mp 16855 16900 17518
intro 17519
dne 17520
mp 16852 2118 17521
intro 17522
gen 17523
mp 474 2118 17524
intro 17525
dne 17526
intro 17527
intro 17528
intro 17529
intro 17530
gen 17531
gen 17532
gen 17533
gen 17534
mp 497 16842 17535
intro 17536
* 1169 69
= 17538 1
* 127 83
* 127 69
* 142 17541
= 17542 1
* 127 3200
* 161 163
= 1 17545
spec 7382 70 7388
refl 450
law 17548
subst 17546 450 17544 17547 17549
= 17542 1075
= 17541 1
* 17 163
= 1 17553
= 17553 1
= 17553 70
refl 3200
law 17557
subst 17556 70 3189 4842 17558
subst 17555 16785 16652 16806 17559
subst 17554 3200 16652 17560 17558
* 17 64
= 17134 1
* 1 69
= 17143 59
refl 17564
law 17566
subst 17565 69 3198 6087 17567
* 3189 5
spec 7493 5 7494
* 70 5
= 17151 3189
refl 17571
law 17573
subst 17572 70 3189 4842 17574
= 1 17151
spec 7370 5 7504
subst 17576 17571 17562 17577 17574
subst 17563 17571 17569 17575 17578
subst 17563 17569 17564 17570 17579
subst 17563 17564 16652 17568 17580
= 17541 353
refl 83
law 17583
subst 17582 59 64 3207 17584
subst 17552 17562 16652 17581 17585
subst 17552 16652 3200 17561 17586
refl 17540
law 17588
subst 17551 83 3200 17587 17589
subst 17543 17544 450 17550 17590
spec 15730 59 15731
subst 17539 17540 450 17591 17592
gen 17593
gen 17594
gen 17595
gen 17596
mp 455 17537 17597
intro 17598
* 17 16305
s 17600
= 1486 17601
imp 17602 89
all 17603
imp 17604 89
s 59
* 6 17606
= 17607 441
spec 17603 17606 2118
s 64
* 208 17610
* 1 1
* 1 17612
s 17613
= 17611 17614
* 6 5
s 17616
* 11475 17617
= 17618 1
+ 17612 17613
+ 17612 17620
+ 17612 17621
+ 1 17622
+ 1 17623
+ 1 17624
+ 51 17625
+ 51 17626
* 208 208
* 208 17628
s 17629
* 6 6
* 6 17631
s 17632
= 1 17633
= 17633 1
+ 17626 51
+ 439 440
+ 439 17637
+ 439 17638
+ 5 17639
+ 5 17640
+ 5 17641
+ 51 17642
+ 17643 51
= 17644 1
+ 17625 51
+ 51 17646
+ 17642 51
+ 51 17648
= 17649 331
= 17648 1
+ 51 17624
+ 1 17652
spec 15842 17624 15844
+ 17624 51
+ 1 17655
+ 17641 51
+ 5 17657
= 17658 8
= 17657 1
+ 51 17623
+ 1 17661
spec 15842 17623 15844
+ 17623 51
+ 1 17664
+ 17640 51
+ 5 17666
= 17667 8
= 17666 1
+ 51 17622
+ 1 17670
spec 15842 17622 15844
+ 17622 51
+ 1 17673
+ 17639 51
+ 5 17675
= 17676 8
= 17675 1
+ 51 17621
+ 17612 17679
+ 439 331
+ 439 1
+ 51 17682
= 17681 17683
+ 16305 8
+ 16305 1
+ 5 17686
= 17685 17687
all 17688
spec 34 17612 2118
spec 17689 51 17690
spec 17684 17621 17691
+ 17621 51
+ 17612 17693
+ 17638 51
+ 439 17695
= 17696 17682
= 17695 1
+ 51 17620
+ 17612 17699
spec 17684 17620 17691
+ 17620 51
+ 17612 17702
+ 17637 51
+ 439 17704
= 17705 17682
= 17704 1
+ 51 17613
+ 17612 17708
spec 17684 17613 17691
+ 17613 51
+ 17612 17711
+ 440 51
+ 439 17713
= 17714 17682
+ 440 1
+ 1 440
= 17716 17717
spec 15 17613 2118
spec 17718 51 17719
refl 17712
law 17721
subst 17715 17711 17708 17720 17722
+ 17637 1
+ 439 17716
= 17724 17725
+ 16305 5
+ 17727 1
= 17728 17685
all 17729
spec 23 17612 2118
spec 17730 17613 17731
spec 17726 51 17732
subst 17707 17712 17709 17723 17733
subst 17707 17709 17699 17710 17734
refl 17703
law 17736
subst 17706 17702 17699 17735 17737
+ 17638 1
+ 439 17724
= 17739 17740
spec 17730 17620 17731
spec 17741 51 17742
subst 17698 17703 17700 17738 17743
subst 17698 17700 17679 17701 17744
refl 17694
law 17746
subst 17697 17693 17679 17745 17747
+ 17639 1
+ 439 17739
= 17749 17750
spec 17730 17621 17731
spec 17751 51 17752
subst 17678 17694 17680 17748 17753
subst 17678 17680 17670 17692 17754
refl 17674
law 17756
subst 17677 17673 17670 17755 17757
+ 17640 1
+ 5 17749
= 17759 17760
spec 22 17622 14418
spec 17761 51 17762
subst 17669 17674 17671 17758 17763
subst 17669 17671 17661 17672 17764
refl 17665
law 17766
subst 17668 17664 17661 17765 17767
+ 17641 1
+ 5 17759
= 17769 17770
spec 22 17623 14418
spec 17771 51 17772
subst 17660 17665 17662 17768 17773
subst 17660 17662 17652 17663 17774
refl 17656
law 17776
subst 17659 17655 17652 17775 17777
+ 17642 1
+ 5 17769
= 17779 17780
spec 22 17624 14418
spec 17781 51 17782
subst 17651 17656 17653 17778 17783
subst 17651 17653 17626 17654 17784
refl 17647
law 17786
subst 17650 17646 17626 17785 17787
+ 17643 1
+ 51 17779
= 17789 17790
spec 16352 17625 16353
spec 17791 51 17792
subst 17645 17647 17627 17788 17793
s 17626
= 1 17644
+ 17626 0
s 17797
+ 17643 0
s 17799
= 17800 208
add0 17626
law 17802
refl 17798
law 17804
subst 17801 17797 17626 17803 17805
addS 17626 0
law 17807
subst 17645 17798 17795 17806 17808
refl 17636
law 17810
subst 17796 17636 17795 17809 17811
= 17633 208
= 17632 1
+ 1 17612
+ 1 17815
+ 51 17816
* 331 17817
+ 5 439
+ 5 17819
+ 51 17820
* 2124 17821
= 17822 1
+ 1 17621
+ 17817 17824
+ 5 17638
+ 17821 17826
= 17827 1
+ 17816 17824
+ 51 17829
+ 17820 17826
+ 51 17831
= 17832 331
= 17831 1
+ 17815 17824
+ 1 17835
+ 17819 17826
+ 5 17837
= 17838 8
= 17837 1
+ 17612 17824
+ 1 17841
+ 439 17826
+ 5 17843
= 17844 8
+ 439 8
+ 5 17682
= 17846 17847
spec 17689 1 17690
spec 17848 17621 17849
refl 17842
law 17851
subst 17845 17841 17623 17850 17852
+ 17819 1
= 17854 17847
spec 22 17612 14418
spec 17855 17824 17856
subst 17840 17842 17624 17853 17857
refl 17836
law 17859
subst 17839 17835 17624 17858 17860
+ 17820 1
+ 5 17854
= 17862 17863
spec 22 17815 14418
spec 17864 17824 17865
subst 17834 17836 17625 17861 17866
refl 17830
law 17868
subst 17833 17829 17625 17867 17869
+ 17821 1
+ 51 17862
= 17871 17872
spec 16352 17816 16353
spec 17873 17824 17874
subst 17828 17830 17626 17870 17875
* 51 17817
* 1 17817
+ 17877 17878
* 51 17821
* 5 17821
+ 17880 17881
= 17882 1
+ 17817 17878
+ 17821 17881
= 17885 17871
= 17881 1
* 1 17816
+ 52 17888
* 5 17820
+ 4949 17890
= 17891 1
+ 1 17888
+ 5 17890
= 17894 8
= 17890 1
* 1 17815
+ 17612 17897
* 5 17819
+ 439 17899
= 17900 17682
* 5 8
+ 439 59
= 17902 17903
spec 73 1 4959
spec 17904 17612 17905
refl 17898
law 17907
subst 17901 17897 17620 17906 17908
spec 17904 17815 17905
subst 17896 17898 17621 17909 17910
refl 17893
law 17912
subst 17895 17888 17621 17911 17913
+ 1 17890
= 17891 17915
refl 17889
law 17917
subst 17916 52 1 4967 17918
subst 17892 17893 17824 17914 17919
spec 4974 17816 4975
subst 17887 17889 17824 17920 17921
refl 17884
law 17923
subst 17886 17878 17824 17922 17924
+ 1 17881
= 17882 17926
= 17880 1
* 51 17816
+ 16457 17929
* 51 17820
+ 16457 17931
= 17932 1
+ 51 17929
+ 51 17931
= 17935 331
= 17931 1
* 51 17815
+ 55 17938
* 51 17819
+ 262 17940
= 17941 1
+ 1 17938
+ 5 17940
= 17944 8
= 17940 1
* 51 17612
+ 55 17947
* 51 439
+ 262 17949
= 17950 1
+ 1 17947
+ 5 17949
= 17953 8
spec 56 17612 2118
refl 17952
law 17956
subst 17954 17947 17612 17955 17957
+ 1 17949
= 17950 17959
refl 17948
law 17961
subst 17960 55 1 4863 17962
subst 17951 17952 17815 17958 17963
spec 15810 1 15811
spec 15809 17612 17965
subst 17946 17948 17815 17964 17966
refl 17943
law 17968
subst 17945 17938 17815 17967 17969
+ 1 17940
= 17941 17971
refl 17939
law 17973
subst 17972 55 1 4863 17974
subst 17942 17943 17816 17970 17975
spec 15809 17815 17965
subst 17937 17939 17816 17976 17977
refl 17934
law 17979
subst 17936 17929 17816 17978 17980
+ 1 17931
= 17932 17982
refl 17930
law 17984
subst 17983 16457 51 16472 17985
subst 17933 17934 17817 17981 17986
spec 16479 17816 16480
subst 17928 17930 17817 17987 17988
refl 17879
law 17990
subst 17927 17877 17817 17989 17991
subst 17883 17884 17825 17925 17992
spec 4874 1 4875
spec 4873 17817 17994
subst 17823 17879 17825 17993 17995
subst 17823 17825 17626 17876 17996
* 331 17628
* 2124 17631
= 17999 4871
= 17631 1
* 331 331
* 2124 2124
= 18003 1
+ 331 17815
spec 16351 17815 16887
* 1 331
+ 16477 18007
* 51 2124
* 5 2124
+ 18009 18010
= 18011 1
+ 331 18007
+ 2124 18010
= 18014 2125
= 18010 1
+ 52 17612
+ 4949 439
+ 1 439
= 18018 18019
refl 18017
law 18021
subst 18020 52 1 4967 18022
spec 4974 1 4975
subst 18016 18017 17815 18023 18024
refl 18013
law 18026
subst 18015 18007 17815 18025 18027
+ 1 18010
= 18011 18029
= 18009 1
+ 16457 262
= 18032 1
+ 51 55
+ 51 262
= 18035 331
refl 18034
law 18037
subst 18036 55 1 4863 18038
+ 1 262
= 18032 18040
refl 16478
law 18042
subst 18041 16457 51 16472 18043
subst 18033 18034 331 18039 18044
spec 16479 1 16480
subst 18031 16478 331 18045 18046
refl 18008
law 18048
subst 18030 16477 331 18047 18049
subst 18012 18013 18005 18028 18050
spec 4873 331 17994
subst 18004 18008 18005 18051 18052
subst 18004 18005 17817 18006 18053
* 331 208
* 2124 6
= 18056 4871
refl 18055
law 18058
subst 18057 208 331 2187 18059
* 1 6
= 17631 18061
refl 17628
law 18063
subst 18062 208 331 2187 18064
subst 18001 18055 18002 18060 18065
subst 18001 18002 17817 18054 18066
refl 17998
law 18068
subst 18000 17628 17817 18067 18069
* 1 17631
= 17632 18071
refl 17629
law 18073
subst 18072 208 331 2187 18074
subst 17814 17998 17818 18070 18075
subst 17814 17818 17626 17997 18076
refl 17630
law 18078
subst 17813 17629 17626 18077 18079
subst 17635 17795 17636 17812 18080
subst 17635 17636 17627 17794 18081
subst 17634 17630 17627 18082 18079
+ 51 331
+ 51 17815
* 18084 18085
+ 51 2124
+ 51 17819
* 18087 18088
= 18089 1
+ 1 17824
+ 51 18091
+ 18085 18092
+ 5 17826
+ 51 18094
+ 18088 18095
= 18096 1
+ 17815 18092
+ 51 18098
+ 17819 18095
+ 51 18100
= 18101 331
= 18100 1
+ 17612 18092
+ 1 18104
+ 439 18095
+ 5 18106
= 18107 8
= 18106 1
+ 17612 18091
+ 51 18110
+ 439 18094
+ 51 18112
= 18113 331
= 18112 1
spec 17848 17824 17849
subst 18115 17842 17624 17853 18116
refl 18111
law 18118
subst 18114 18110 17624 18117 18119
spec 17684 18091 17691
subst 18109 18111 17652 18120 18121
refl 18105
law 18123
subst 18108 18104 17652 18122 18124
spec 17855 18092 17856
subst 18103 18105 17653 18125 18126
subst 18103 17653 17626 17654 18127
refl 18099
law 18129
subst 18102 18098 17626 18128 18130
+ 18088 1
+ 51 17854
= 18132 18133
spec 16352 17815 16353
spec 18134 18092 18135
subst 18097 18099 17627 18131 18136
* 51 18085
* 331 18085
+ 18138 18139
* 51 18088
* 2124 18088
+ 18141 18142
= 18143 1
+ 18085 18139
+ 18088 18142
= 18146 18132
= 18142 1
+ 1 17620
+ 18085 18149
+ 5 17637
+ 18088 18151
= 18152 1
+ 17815 18149
+ 51 18154
+ 17819 18151
+ 51 18156
= 18157 331
= 18156 1
+ 17612 18149
+ 1 18160
+ 439 18151
+ 5 18162
= 18163 8
spec 17848 17620 17849
refl 18161
law 18166
subst 18164 18160 17824 18165 18167
spec 17855 18149 17856
subst 18159 18161 18091 18168 18169
refl 18155
law 18171
subst 18158 18154 18091 18170 18172
spec 18134 18149 18135
subst 18153 18155 18092 18173 18174
* 1 18085
+ 18138 18176
* 5 18088
+ 18141 18178
= 18179 1
+ 18085 18176
+ 18088 18178
= 18182 18132
= 18178 1
+ 52 17897
+ 4949 17899
= 18186 1
+ 1 17897
+ 5 17899
= 18189 8
refl 18188
law 18191
subst 18190 17897 17620 17906 18192
+ 1 17899
= 18186 18194
refl 18185
law 18196
subst 18195 52 1 4967 18197
subst 18187 18188 18149 18193 18198
spec 4974 17815 4975
subst 18184 18185 18149 18199 18200
refl 18181
law 18202
subst 18183 18176 18149 18201 18203
+ 1 18178
= 18179 18205
= 18141 1
+ 16457 17938
+ 16457 17940
= 18209 1
+ 51 17938
+ 51 17940
= 18212 331
refl 18211
law 18214
subst 18213 17938 17815 17967 18215
= 18209 17971
refl 18208
law 18218
subst 18217 16457 51 16472 18219
subst 18210 18211 18085 18216 18220
spec 16479 17815 16480
subst 18207 18208 18085 18221 18222
refl 18177
law 18224
subst 18206 18138 18085 18223 18225
subst 18180 18181 18150 18204 18226
spec 4873 18085 17994
subst 18148 18177 18150 18227 18228
subst 18148 18150 18092 18175 18229
refl 18145
law 18231
subst 18147 18139 18092 18230 18232
+ 1 18142
= 18143 18234
refl 18140
law 18236
subst 18235 18138 18085 18223 18237
subst 18144 18145 18093 18233 18238
* 18087 1
+ 55 4871
= 18240 18241
spec 4874 331 4875
spec 18242 18085 18243
subst 18090 18140 18093 18239 18244
subst 18090 18093 17627 18137 18245
* 208 1
s 18247
* 18084 18248
* 18087 17617
= 18250 18240
= 17617 1
+ 17815 51
+ 17819 51
= 18254 1
+ 51 17612
+ 1 18256
spec 15842 17612 15844
+ 17612 51
+ 1 18259
+ 439 51
+ 5 18261
= 18262 8
= 17682 18019
spec 15 17612 2118
spec 18264 51 18265
refl 18260
law 18267
subst 18263 18259 18256 18266 18268
spec 17855 51 17856
subst 18255 18260 18257 18269 18270
subst 18255 18257 18085 18258 18271
s 17815
= 1 18254
+ 17815 0
s 18275
+ 17819 0
s 18277
= 18278 208
add0 17815
law 18280
refl 18276
law 18282
subst 18279 18275 17815 18281 18283
addS 17815 0
law 18285
subst 18255 18276 18273 18284 18286
refl 18253
law 18288
subst 18274 18253 18273 18287 18289
= 17617 208
= 17616 1
* 331 1
* 2124 5
= 18294 1
+ 55 17612
+ 262 439
= 18297 18019
refl 18296
law 18299
subst 18298 55 1 4863 18300
spec 4873 1 17994
subst 18295 18296 17815 18301 18302
= 17616 64
refl 18247
law 18305
subst 18304 208 331 2187 18306
subst 18292 18293 17815 18303 18307
refl 18248
law 18309
subst 18291 18247 17815 18308 18310
subst 18252 18273 18253 18290 18311
subst 18252 18253 18085 18272 18312
refl 18249
law 18314
subst 18251 18248 18085 18313 18315
* 1 17617
= 17618 18317
s 208
= 11475 1
+ 331 51
+ 2124 51
= 18322 1
+ 51 2165
+ 51 2168
= 18325 331
refl 18324
law 18327
subst 18326 2165 331 2167 18328
spec 16351 51 16887
subst 18323 18324 18084 18329 18330
s 331
= 1 18322
+ 331 0
s 18334
+ 2124 0
s 18336
= 18337 208
add0 331
law 18339
refl 18335
law 18341
subst 18338 18334 331 18340 18342
addS 331 0
law 18344
subst 18323 18335 18332 18343 18345
refl 18321
law 18347
subst 18333 18321 18332 18346 18348
= 11475 208
refl 18319
law 18351
subst 18350 208 331 2187 18352
subst 18320 18332 18321 18349 18353
subst 18320 18321 18084 18331 18354
* 18319 18248
refl 18356
law 18357
subst 18318 18319 18084 18355 18358
subst 17619 18249 18086 18316 18359
subst 17619 18086 17627 18246 18360
subst 17619 17627 17630 18083 18361
subst 17615 208 5 10717 18362
mp 17608 17609 18363
intro 18364
mp 17605 2118 18365
intro 18366
gen 18367
mp 211 10710 18368
intro 18369
dne 18370
intro 18371
gen 18372
mp 447 17599 18373
intro 18374
spec 213 1 2118
mp 207 18376 8862
intro 18377
gen 18378
mp 438 18375 18379
intro 18380
imp 425 89
all 18382
= 13120 17
imp 18384 89
all 18385
imp 18386 89
imp 18387 89
imp 712 18388
imp 18389 89
imp 18390 89
all 18391
imp 18392 89
* 208 5
spec 415 18394 2118
spec 18393 17 18395
imp 720 89
all 18397
imp 18398 89
spec 18397 1 2118
imp 13127 720
* 477 1
+ 18402 5
= 18403 608
imp 18404 89
all 18405
imp 18406 89
imp 18407 89
imp 10952 18408
imp 18409 89
imp 18410 10961
all 18411
= 418 615
imp 18413 89
all 18414
imp 18415 89
imp 18416 89
imp 286 18417
imp 18418 89
= 615 288
imp 18420 89
all 18421
imp 18422 89
imp 18423 89
imp 286 18424
imp 18425 89
imp 18419 18426
all 18427
all 18428
spec 429 127 2118
spec 18429 17 18430
spec 18412 5 18431
spec 18401 1 18432
mp 425 18433 2118
mp 295 18400 18434
intro 18435
mp 18399 2118 18436
intro 18437
gen 18438
mp 18383 18396 18439
intro 18440
dne 18441
gen 18442
gen 18443
gen 18444
mp 436 18381 18445
intro 18446
mp 424 2118 13266
intro 18448
dne 18449
mp 286 2118 18450
mp 422 2118 2118
intro 18452
intro 18453
mp 424 2118 18454
intro 18455
dne 18456
spec 560 1 2118
= 1 13279
subst 18459 418 142 2118 13287
subst 5382 418 288 13288 18460
mp 289 18458 18461
intro 18462
mp 562 2118 18463
intro 18464
gen 18465
mp 421 18457 18466
intro 18467
dne 18468
mp 292 18451 18469
intro 18470
intro 18471
gen 18472
gen 18473
gen 18474
gen 18475
mp 430 18447 18476
intro 18477
= 404 183
imp 18479 89
all 18480
imp 18481 89
imp 18482 89
imp 402 18483
imp 18484 89
imp 18485 89
all 18486
imp 18487 89
imp 414 18488
all 18489
= 10722 0
imp 18491 89
all 18492
imp 18493 89
imp 18494 89
imp 10721 18495
imp 18496 89
imp 18497 89
all 18498
imp 18499 89
ind 414
+ 58 0
= 18502 0
imp 18503 89
all 18504
imp 18505 89
imp 18506 89
imp 335 18507
imp 18508 89
spec 18498 0 2118
mp 335 2118 16857
* 208 0
+ 18512 0
= 18513 0
spec 18504 0 2118
* 6 0
+ 18516 0
= 18517 1
mul0 208
law 18519
add0 18512
law 18521
subst 18518 18512 0 18520 18522
mp 18514 18515 18523
intro 18524
mp 18506 18511 18525
intro 18526
mp 18509 18510 18527
intro 18528
mp 18500 18501 18529
+ 667 5
= 18531 398
imp 18532 89
all 18533
imp 18534 89
imp 18535 89
imp 7699 18536
imp 18537 89
imp 18538 89
all 18539
imp 18540 89
mp 408 2118 2118
intro 18542
intro 18543
mp 410 2118 18544
intro 18545
dne 18546
+ 5771 5
= 18548 657
imp 18549 89
all 18550
imp 18551 89
imp 18552 89
imp 10748 18553
imp 18554 89
imp 18555 89
all 18556
imp 18557 89
= 6 398
imp 18559 89
= 11175 657
imp 18561 89
all 18562
imp 18563 89
+ 667 183
= 18565 398
imp 18566 89
all 18567
imp 18568 89
imp 18569 89
imp 18564 18570
imp 18571 89
spec 18556 6 2118
imp 4770 89
= 11180 5
imp 18575 89
all 18576
imp 18577 89
imp 18574 18578
imp 2153 18579
spec 225 6 2118
spec 18580 398 18581
mp 12485 18582 2118
mp 18560 18583 2118
mp 18564 2118 18584
+ 403 6
= 18586 183
spec 18567 1 2118
+ 664 183
= 18589 1
s 404
s 13309
= 18592 208
refl 18591
law 18594
subst 18593 404 17 2118 18595
addS 403 5
law 18597
subst 18590 18591 183 18596 18598
mp 18587 18588 18599
intro 18600
mp 18569 18585 18601
intro 18602
mp 18572 18573 18603
intro 18604
mp 18558 2118 18605
intro 18606
+ 667 0
= 18608 398
imp 18609 89
all 18610
imp 18611 89
imp 18612 89
imp 8547 18613
imp 18614 89
spec 18556 0 2118
spec 335 127 2118
mp 8547 2118 18617
* 398 208
+ 18619 0
= 18620 183
spec 18610 208 2118
+ 13727 0
= 18623 1
+ 403 398
= 13572 1
+ 64 1
+ 64 183
= 18627 18628
= 1 657
= 1 183
refl 6
law 18632
subst 18631 6 398 2118 18633
refl 398
law 18635
subst 18630 398 6 18634 18636
+ 58 6
refl 18638
law 18639
subst 18629 6 398 18637 18640
subst 18626 18586 183 18599 18641
mulS 398 1
law 18643
add0 18619
law 18645
subst 18624 18619 18625 18644 18646
subst 18624 18625 183 18642 18647
mp 18621 18622 18648
intro 18649
mp 18612 18618 18650
intro 18651
mp 18615 18616 18652
intro 18653
mp 18558 2118 18654
intro 18655
mp 18560 18607 18656
intro 18657
dne 18658
mp 18558 2118 18659
intro 18660
gen 18661
mp 407 18547 18662
intro 18663
dne 18664
intro 18665
mp 410 2118 13463
intro 18667
dne 18668
mp 402 18666 18669
mp 18541 2118 18670
intro 18671
gen 18672
mp 413 2118 18673
intro 18674
dne 18675
intro 18676
gen 18677
mp 18490 18530 18678
gen 18679
mp 416 18478 18680
intro 18681
= 8 398
imp 18683 89
all 18684
imp 18685 89
imp 18686 383
imp 344 18687
all 18688
imp 18689 387
imp 18690 89
imp 18691 89
imp 344 18692
imp 18693 89
imp 18694 89
all 18695
imp 18696 89
imp 395 18697
all 18698
imp 917 383
imp 344 18700
all 18701
imp 18702 215
imp 18703 89
imp 18704 89
imp 344 18705
imp 18706 89
imp 18707 89
all 18708
imp 18709 89
ind 395
= 59 183
imp 18712 89
all 18713
imp 18714 89
imp 917 18715
imp 344 18716
all 18717
imp 117 89
imp 18718 18719
imp 18720 89
imp 18721 89
imp 335 18722
imp 18723 89
spec 18708 208 2118
= 331 0
imp 18726 89
all 18727
imp 18728 89
spec 196 0 2118
spec 3997 1 3998
spec 3996 0 18731
mp 344 18732 2118
mp 917 18733 2118
mp 18729 18730 18734
intro 18735
dne 18736
intro 18737
intro 18738
gen 18739
mp 18718 2118 18740
mp 117 18741 13102
intro 18742
mp 18721 18511 18743
intro 18744
mp 18724 18725 18745
intro 18746
mp 18710 18711 18747
= 8 657
imp 18749 89
all 18750
imp 18751 89
imp 18752 383
imp 344 18753
all 18754
imp 731 89
imp 18755 18756
imp 18757 89
imp 18758 89
imp 344 18759
imp 18760 89
imp 18761 89
all 18762
imp 18763 89
* 5 183
= 331 18765
imp 18766 89
all 18767
imp 18768 89
* 17 398
= 59 18770
imp 18771 89
all 18772
imp 18773 89
imp 18686 18774
imp 344 18775
all 18776
= 128 18765
imp 18778 89
all 18779
imp 18780 89
imp 18781 89
imp 18777 18782
imp 18783 89
imp 18784 89
imp 18769 18785
imp 18786 89
spec 18762 18061 2118
spec 351 1 2118
spec 350 6 18789
mp 344 18790 2118
spec 335 5 2118
mp 8882 18791 18792
mp 18769 2118 18793
imp 18631 89
spec 6104 183 6106
imp 463 512
imp 344 18797
spec 18798 1 2118
mp 344 18799 2118
spec 366 17 7700
spec 224 183 13824
mp 18686 18802 2118
mp 18795 18803 2118
mp 402 18801 18804
mp 379 18800 18805
mp 383 18796 18806
mp 18774 2118 18807
intro 18808
= 64 18765
spec 18772 5 2118
= 3189 18770
subst 1392 1 183 2118 5644
* 1 398
= 403 18814
spec 66 183 2118
spec 18815 5 18816
subst 18812 183 1 18813 18817
mp 18810 18811 18818
intro 18819
mp 18774 2118 18820
intro 18821
mp 18795 18809 18822
intro 18823
dne 18824
intro 18825
intro 18826
gen 18827
mp 18777 2118 18828
= 8 18765
imp 18830 89
all 18831
imp 18832 89
spec 6844 1 6845
spec 2290 18061 18834
mp 136 18835 2118
spec 374 1 2118
spec 373 6 18837
mp 8882 18838 18792
mp 18833 18836 18839
mp 18781 18829 18840
intro 18841
mp 18784 18794 18842
intro 18843
mp 18787 18788 18844
intro 18845
intro 18846
mp 136 2118 2118
intro 18848
intro 18849
mp 388 2118 18850
intro 18851
dne 18852
mp 136 18847 18853
intro 18854
mp 386 2118 2118
intro 18856
intro 18857
mp 388 2118 18858
intro 18859
dne 18860
mp 386 18855 18861
intro 18862
mp 389 2118 2118
intro 18864
intro 18865
mp 391 2118 18866
intro 18867
dne 18868
mp 389 18863 18869
intro 18870
mp 391 2118 12451
intro 18872
dne 18873
mp 344 18871 18874
intro 18875
mp 392 18876 2118
mp 18764 2118 18877
intro 18878
gen 18879
mp 394 2118 18880
intro 18881
dne 18882
intro 18883
gen 18884
mp 18699 18748 18885
gen 18886
mp 397 18682 18887
intro 18888
+ 6897 1
= 18890 69
imp 18891 89
all 18892
imp 18893 89
= 25 6897
imp 18895 89
all 18896
imp 18897 89
= 128 15242
imp 18899 89
all 18900
imp 18901 89
+ 15242 1
= 18903 5
imp 18904 89
all 18905
imp 18906 89
imp 18907 136
imp 18902 18908
spec 2291 4949 2292
spec 18909 59 18910
= 5 4949
spec 13827 4949 13828
= 1 6897
refl 4949
law 18915
subst 18914 4949 5 14492 18916
mp 18912 18913 18917
mp 18898 18911 18918
= 18903 163
imp 18920 89
all 18921
imp 18922 89
imp 344 18923
imp 7593 18924
= 162 1073
imp 18926 89
all 18927
imp 18928 89
imp 123 18929
imp 14005 18930
all 18931
= 8147 163
imp 18933 89
all 18934
imp 18935 89
imp 123 18936
imp 2381 18937
all 18938
all 18939
spec 172 5 2118
spec 18940 5 18941
spec 18932 51 18942
spec 18925 1 18943
mp 2085 18944 2305
mp 344 18945 2118
mp 18894 18919 18946
intro 18947
gen 18948
gen 18949
mp 375 18889 18950
intro 18951
+ 4774 1
= 18953 2168
imp 18954 89
all 18955
imp 18956 89
= 4908 18
imp 18958 89
all 18959
imp 18960 89
imp 18961 1896
all 18962
spec 181 5 2118
spec 18963 1 18964
spec 179 51 18965
= 184 2168
imp 18967 89
all 18968
imp 18969 89
= 18953 183
imp 18971 89
all 18972
imp 18973 89
+ 4701 1
= 18975 398
imp 18976 89
all 18977
imp 18978 89
= 18975 5
imp 18980 89
all 18981
imp 18982 89
imp 2153 18983
imp 18979 18984
+ 4703 1
= 18986 17
imp 18987 89
all 18988
imp 18989 89
= 18986 5
imp 18991 89
all 18992
imp 18993 89
imp 123 18994
imp 18990 18995
all 18996
spec 140 2168 2118
spec 18997 6 18998
spec 18985 2165 18999
= 2168 6
imp 4776 18983
spec 125 2168 2118
spec 19002 6 19003
subst 18631 6 2124 4790 18633
subst 4776 2124 6 19005 4773
mp 19001 19004 19006
mp 18974 19000 19007
= 7 2168
imp 19009 89
all 19010
imp 19011 89
imp 201 2153
imp 8599 19013
spec 6328 208 6329
spec 19014 2165 19015
mp 188 19016 2118
= 208 2165
spec 2162 2165 2163
subst 2169 2165 331 2167 2185
subst 2161 331 2165 19020 2187
mp 19018 19019 19021
mp 19012 19017 19022
mp 18970 19008 19023
mp 18957 18966 19024
intro 19025
gen 19026
gen 19027
mp 368 18952 19028
intro 19029
= 1075 448
imp 19031 89
all 19032
imp 19033 89
* 127 64
= 19035 69
spec 19032 64 2118
* 142 3198
= 19038 1
subst 3190 353 17 2118 3193
spec 7476 5 7477
subst 3165 3160 19035 19041 3193
subst 19039 3160 69 19040 19042
mp 19036 19037 19043
intro 19044
mp 19034 2118 19045
intro 19046
gen 19047
mp 356 2118 19048
intro 19049
dne 19050
intro 19051
gen 19052
gen 19053
gen 19054
mp 365 19030 19055
intro 19056
+ 16457 1
= 19058 69
imp 19059 89
all 19060
imp 19061 89
= 331 16457
imp 19063 89
all 19064
imp 19065 89
= 19058 5
imp 19067 89
all 19068
imp 19069 89
imp 19070 344
imp 19066 19071
spec 3997 16457 3998
spec 19072 59 19073
= 51 16457
imp 6718 344
spec 125 51 2118
spec 19076 16457 19077
= 1 16457
refl 16457
law 19080
subst 19079 16457 51 16472 19081
mp 19075 19078 19082
mp 19066 19074 19083
= 19058 163
imp 19085 89
all 19086
imp 19087 89
imp 344 19088
imp 589 19089
= 14016 1073
imp 19091 89
all 19092
imp 19093 89
imp 123 19094
imp 459 19095
all 19096
spec 14031 5 14032
spec 19097 51 19098
spec 19090 1 19099
mp 340 19100 2118
mp 344 19101 2118
mp 19062 19084 19102
intro 19103
intro 19104
gen 19105
gen 19106
mp 352 19057 19107
intro 19108
gen 8888
mp 336 19109 19110
intro 19111
= 51 269
imp 19113 89
all 19114
imp 19115 89
imp 19116 89
imp 267 19117
imp 19118 89
= 51 288
imp 19120 89
all 19121
imp 19122 89
imp 19123 89
imp 286 19124
imp 19125 89
= 51 307
imp 19127 89
all 19128
imp 19129 89
imp 19130 89
imp 305 19131
imp 19132 89
imp 19126 19133
imp 280 19134
all 19135
all 19136
imp 19119 89
imp 19137 19138
imp 19139 89
imp 19140 89
imp 19119 19141
imp 19142 89
imp 19143 89
all 19144
imp 19145 89
spec 328 51 2118
s 16457
= 261 19148
imp 19149 89
all 19150
imp 19151 89
* 1 19148
+ 19153 51
= 51 19154
imp 19155 89
all 19156
imp 19157 89
imp 19158 89
imp 19152 19159
imp 19160 89
* 183 51
s 19162
= 7 19163
imp 19164 89
all 19165
imp 19166 89
* 1 19163
+ 19168 5
= 51 19169
imp 19170 89
all 19171
imp 19172 89
imp 19173 89
imp 19167 19174
imp 19175 89
* 299 51
s 19177
= 298 19178
imp 19179 89
all 19180
imp 19181 89
* 1 19178
+ 19183 296
= 51 19184
imp 19185 89
all 19186
imp 19187 89
imp 19188 89
imp 19182 19189
imp 19190 89
imp 19176 19191
imp 280 19192
all 19193
all 19194
imp 19161 89
imp 19195 19196
imp 19197 89
imp 19198 89
imp 19161 19199
imp 19200 89
spec 19144 51 2118
+ 260 0
= 19203 19148
spec 19150 0 2118
= 19203 1
+ 51 51
= 1 19148
= 19148 1
= 1 19207
= 19207 1
+ 51 0
s 19212
= 19213 208
add0 51
law 19215
refl 19213
law 19217
subst 19214 19212 51 19216 19218
addS 51 0
law 19220
subst 19211 19213 260 19219 19221
refl 19207
law 19223
subst 19210 19207 260 19222 19224
= 19148 208
refl 19148
law 19227
subst 19226 16457 51 16472 19228
subst 19209 260 19207 19225 19229
subst 19208 19148 19207 19230 19228
+ 19207 0
add0 19207
law 19233
= 19203 2171
refl 19203
law 19236
subst 19235 260 19207 19225 19237
subst 19206 19232 19207 19234 19238
subst 19206 19207 19148 19231 19239
mp 19204 19205 19240
intro 19241
mp 19152 2118 19242
* 0 19148
+ 19244 51
= 51 19245
spec 19156 0 2118
= 1 19245
= 19245 1
+ 0 51
spec 3 51 2118
= 19245 2165
= 19244 1
* 0 19207
spec 49 19207 2118
= 19244 48
refl 19244
law 19257
subst 19256 19148 19207 19230 19258
subst 19253 19254 0 19255 19259
refl 19245
law 19261
subst 19252 19244 0 19260 19262
subst 19249 19250 51 19251 19263
subst 19248 19245 51 19264 19262
mp 19246 19247 19265
intro 19266
mp 19158 19243 19267
intro 19268
mp 19161 2118 19269
mp 19195 2118 12536
mp 19161 19271 19269
intro 19272
mp 19198 19270 19273
intro 19274
mp 19201 19202 19275
intro 19276
mp 19146 19147 19277
intro 19278
mp 330 19112 19279
intro 19280
imp 2317 246
imp 147 206
imp 19283 89
imp 19282 19284
imp 19285 89
imp 19286 89
all 19287
imp 19288 89
spec 19287 1 2118
mp 250 2118 10816
mp 132 2118 2118
intro 19292
dne 19293
intro 19294
mp 251 19291 19295
intro 19296
mp 254 19290 19297
intro 19298
mp 19289 2118 19299
intro 19300
gen 19301
mp 218 10473 19302
intro 19303
dne 19304
mp 257 2118 19305
intro 19306
= 2171 5
imp 219 19308
imp 123 8839
imp 19310 89
imp 19309 19311
imp 19312 89
spec 255 0 2118
= 2173 1
spec 228 5 10826
mp 219 19316 2118
mp 123 19317 2118
subst 19315 1 5 19318 2177
intro 19319
mp 19309 2118 19320
mp 19310 19321 8855
intro 19322
mp 19313 19314 19323
intro 19324
mp 257 2118 19325
intro 19326
mp 215 19307 19327
intro 19328
dne 19329
gen 19330
gen 19331
mp 259 19281 19332
intro 19333
imp 132 89
= 236 235
= 235 7334
imp 19337 7752
imp 2317 19338
= 7334 236
imp 19340 1184
imp 1896 19341
all 19342
spec 241 5 2118
spec 19343 17 19344
spec 19339 1 19345
imp 18756 463
spec 221 17 2118
spec 19347 5 19348
mp 19335 19349 2118
mp 249 19346 19350
* 127 6
= 1 19352
refl 235
law 19354
subst 19353 235 236 2118 19355
mp 19336 19351 19356
subst 965 5 17 19357 4799
mp 37 2118 19358
intro 19359
= 7334 235
imp 19361 5783
imp 147 19362
* 142 208
= 19364 236
imp 19365 8363
imp 1889 19366
all 19367
spec 241 17 2118
spec 19368 5 19369
spec 19363 1 19370
mp 132 19371 2118
mp 237 19372 2118
mp 37 2118 19373
intro 19374
mp 19335 19360 19375
intro 19376
dne 19377
intro 19378
gen 19379
gen 19380
gen 19381
mp 245 19334 19382
intro 19383
= 18061 0
= 142 143
= 1 14630
refl 8096
law 19388
subst 19387 8096 127 8098 19389
subst 19386 0 1 6788 19390
subst 5784 128 17 2118 19391
intro 19392
= 18627 0
= 15079 0
imp 19395 206
spec 233 64 2118
spec 19396 1 19397
+ 3198 5
= 19399 1
= 1 18765
mulS 1 5
law 19402
refl 18061
law 19404
subst 19401 18061 18627 19403 19405
subst 19400 18061 0 2118 19406
mp 19394 19398 19407
mp 206 19393 19408
intro 19409
+ 19352 18061
+ 19352 0
= 19411 19412
+ 1 18765
= 19414 2171
= 18765 0
imp 19415 19416
+ 1 18770
= 19418 13
= 18770 5
imp 19419 19420
all 19421
spec 46 18061 2118
spec 19422 0 19423
spec 19417 19352 19424
* 142 183
+ 19426 18765
= 19427 1
* 128 6
* 2231 183
= 19430 1
* 17 6
* 127 183
= 19433 1
+ 19426 0
= 1 19435
add0 19352
law 19437
refl 19412
law 19439
subst 19436 19412 19352 19438 19440
= 1 19426
refl 19352
law 19443
subst 19442 19352 19432 2118 19444
subst 19434 19352 19412 19441 19445
* 1 183
= 19430 19447
refl 19429
law 19449
subst 19448 128 17 2118 19450
subst 19431 19432 19412 19446 19451
+ 3163 127
+ 64 19453
+ 1 19454
= 1 19430
* 9775 2124
+ 5 142
* 19458 2134
= 19459 1
+ 1 64
+ 19461 19453
+ 17108 1
+ 5 15079
= 19463 19464
spec 22 64 14418
spec 19465 19453 19466
* 1 2124
* 127 2124
+ 19468 19469
* 5 2134
* 142 2134
+ 19471 19472
= 19473 1
+ 19461 19469
+ 17108 19472
= 19476 19463
= 19472 1
+ 127 3163
spec 4707 3163 4708
+ 15242 163
+ 6929 161
= 19482 1
+ 127 163
+ 142 161
= 19485 143
refl 19484
law 19487
subst 19486 163 3163 3178 19488
= 19482 17408
spec 53 127 2118
refl 19481
law 19492
subst 19490 15242 127 19491 19493
subst 19483 19484 19479 19489 19494
* 142 331
+ 6929 1075
= 19496 19497
spec 17178 51 17179
spec 19498 5 19499
subst 19478 19481 19479 19495 19500
subst 19478 19479 19453 19480 19501
refl 19475
law 19503
subst 19477 19469 19453 19502 19504
+ 1 19472
= 19473 19506
= 19471 1
+ 52 64
+ 4949 3198
+ 1 3198
= 19510 19511
refl 19509
law 19513
subst 19512 52 1 4967 19514
spec 4974 5 4975
subst 19508 19509 19461 19515 19516
refl 19470
law 19518
subst 19507 19468 19461 19517 19519
subst 19474 19475 19462 19505 19520
* 19458 1
+ 59 1075
= 19522 19523
spec 79 127 14540
spec 19524 2124 19525
subst 19460 19470 19462 19521 19526
subst 19460 19462 19455 19467 19527
* 9775 6
* 19458 183
= 19530 19522
refl 19529
law 19532
subst 19531 6 2124 4790 19533
spec 4707 1 4708
subst 19448 128 9775 19535 19450
subst 19431 19529 19457 19534 19536
subst 19431 19457 19455 19528 19537
subst 19456 19429 19455 19538 19450
+ 19453 19461
+ 1310 142
+ 19541 17108
= 19542 1
+ 64 127
+ 1 19544
+ 3163 19545
+ 3198 142
+ 5 19547
+ 1310 19548
= 19549 1
+ 3163 19544
+ 1 19551
+ 1310 19547
+ 5 19553
= 19554 8
+ 1310 15079
+ 3198 16338
= 19556 19557
spec 17300 64 17301
spec 19558 127 19559
refl 19552
law 19561
subst 19555 19551 19454 19560 19562
spec 17300 1 17301
spec 16340 19544 19564
subst 19550 19552 19455 19563 19565
+ 127 19461
+ 3163 19567
+ 142 17108
+ 1310 19569
= 19570 16338
= 19569 1
+ 127 64
+ 1 19573
+ 142 3198
+ 5 19575
= 19576 8
spec 4707 64 4708
refl 19574
law 19579
subst 19577 19573 19544 19578 19580
spec 4890 64 14854
subst 19572 19574 19545 19581 19582
refl 19568
law 19584
subst 19571 19567 19545 19583 19585
+ 19541 1
+ 1310 143
= 19587 19588
+ 7046 5
+ 19590 1
= 19591 17296
all 19592
spec 23 3163 2118
spec 19593 127 19594
spec 19589 19461 19595
subst 19543 19568 19546 19586 19596
subst 19543 19546 19455 19566 19597
+ 19453 18061
+ 19541 18765
= 19600 19587
= 18765 1
= 18765 59
subst 19603 6 2124 4790 19405
subst 19602 19468 19461 19517 19604
refl 19599
law 19606
subst 19601 18061 19461 19605 19607
= 19427 19414
= 19426 1
= 19426 1075
subst 19611 6 2124 4790 19444
subst 19610 19469 19453 19502 19612
refl 19411
law 19614
subst 19609 19352 19453 19613 19615
subst 19428 19599 19540 19608 19616
subst 19428 19540 19455 19598 19617
subst 19428 19455 19429 19539 19618
subst 19428 19429 19412 19452 19619
mp 19413 19425 19620
mp 19385 19410 19621
mp 5783 2118 19622
intro 19623
gen 19624
mp 131 2118 19625
intro 19626
dne 19627
intro 19628
intro 19629
gen 19630
gen 19631
gen 19632
mp 242 19384 19633
intro 19634
+ 5 208
= 19636 0
= 208 0
imp 19637 19638
imp 232 19639
all 19640
= 2171 0
imp 19642 8839
ind 232
mp 19643 19644 8855
= 9 0
nz 8
law 19647
s 18
= 19649 1
+ 17 6
= 1 19651
addS 5 1
law 19653
refl 19636
law 19655
subst 19652 19636 9 19654 19656
subst 19650 19636 0 2118 19657
mp 19646 19648 19658
intro 19659
dne 19660
intro 19661
intro 19662
gen 19663
mp 19641 19645 19664
gen 19665
mp 234 19635 19666
intro 19667
spec 6328 1 6329
spec 2155 5 19669
spec 11456 1 11457
mp 123 19671 2118
mp 202 19672 2118
mp 201 19670 19673
mp 219 19674 2118
mp 12518 12519 19675
intro 19676
dne 19677
intro 19678
intro 19679
gen 19680
gen 19681
mp 230 19668 19682
intro 19683
mp 207 18376 2118
spec 2748 1 2118
+ 657 5
= 19687 1
= 1 148
refl 150
law 19690
subst 19689 150 17 2118 19691
subst 945 17 150 19692 5091
= 19687 143
+ 51 9775
+ 127 208
+ 142 6
= 1 19697
= 19697 1
+ 142 2124
= 19700 1
+ 51 2231
= 19702 331
refl 4886
law 19704
subst 19703 128 9775 19535 19705
spec 4760 1 4766
subst 19701 4886 19695 19706 19707
= 19697 143
refl 19696
law 19710
subst 19709 208 331 2187 19711
subst 19699 4885 19695 19708 19712
subst 19698 19696 19695 19713 19711
+ 4883 5
= 19715 1
+ 4883 1
= 19717 4759
spec 16352 127 16353
spec 19718 1 19719
subst 19716 4886 19695 19706 19720
= 19687 13
refl 761
law 19723
subst 19722 398 2209 15400 19724
subst 19688 2210 19695 19721 19725
subst 19688 19695 19696 19714 19726
subst 19694 208 5 10717 19727
subst 19688 150 17 19693 19728
mp 2146 19686 19729
intro 19730
mp 2750 2118 19731
intro 19732
gen 19733
mp 211 19685 19734
intro 19735
dne 19736
mp 2149 2118 19737
intro 19738
= 127 128
= 1 8096
refl 4505
law 19742
subst 19741 4505 17 4507 19743
subst 19740 0 1 6788 19744
subst 6612 25 5 2118 19745
mp 37 2118 19746
intro 19747
dne 19748
mp 2149 2118 19749
intro 19750
mp 207 19739 19751
intro 19752
dne 19753
mp 2149 2118 19754
intro 19755
gen 19756
mp 122 2118 19757
intro 19758
dne 19759
intro 19760
intro 19761
gen 19762
gen 19763
mp 226 19684 19764
intro 19765
imp 201 89
= 8 183
imp 19768 89
all 19769
imp 19770 89
imp 19767 19771
all 19772
imp 221 19773
all 19774
imp 112 89
imp 19776 917
all 19777
ind 221
mp 112 2118 6856
intro 19780
dne 19781
intro 19782
gen 19783
mp 19778 19779 19784
spec 190 1 2118
spec 189 17 19786
spec 19347 1 2118
imp 731 8571
spec 190 17 2118
spec 19789 1 19790
mp 136 19791 2118
subst 6325 208 5 10717 19792
mp 2149 2118 19793
intro 19794
mp 387 19788 19795
mp 379 19787 19796
subst 18752 208 5 10717 19797
mp 7619 2118 19798
intro 19799
gen 19800
mp 211 19685 19801
intro 19802
dne 19803
mp 19771 2118 19804
intro 19805
spec 112 6 2118
subst 18686 0 1 6788 19807
mp 19771 2118 19808
intro 19809
mp 207 19806 19810
intro 19811
dne 19812
intro 19813
gen 19814
intro 19815
gen 19816
mp 19775 19785 19817
mp 222 19766 19818
intro 19819
imp 19638 89
= 6 208
imp 19822 89
all 19823
imp 19824 89
imp 19821 19825
imp 213 19826
all 19827
imp 8839 89
= 0 208
imp 19830 89
all 19831
imp 19832 89
imp 19829 19833
ind 213
mp 8839 2118 2260
intro 19836
dne 19837
intro 19838
mp 19834 19835 19839
= 208 208
spec 19823 1 2118
refl 208
law 19843
mp 19841 19842 19844
intro 19845
intro 19846
intro 19847
gen 19848
mp 19828 19840 19849
mp 214 19820 19850
intro 19851
mp 201 19670 2118
spec 125 1 2118
spec 124 5 19854
subst 965 5 1 2118 4799
mp 1392 19855 19856
mp 219 19853 19857
mp 12518 12519 19858
intro 19859
intro 19860
gen 19861
gen 19862
mp 205 19852 19863
intro 19864
nz 1
law 19866
= 19636 2173
+ 1 6
= 19869 2171
= 6 0
imp 19870 19871
+ 1 183
= 19873 13
= 183 5
imp 19874 19875
all 19876
spec 46 208 2118
spec 19877 0 19878
spec 19872 5 19879
= 19651 1
= 1 4505
refl 2173
law 19883
subst 19882 2173 5 4780 19884
subst 16868 5 2173 19885 2118
+ 17 2124
= 19887 1
spec 4693 1 4699
subst 19888 15841 16865 16875 19889
= 19651 25
subst 19891 208 331 2187 19656
subst 19881 15840 16865 19890 19892
subst 19881 16865 7 16885 19893
subst 19881 7 2173 19886 19894
mp 19868 19880 19895
mp 19638 19867 19896
mp 89 2118 19897
intro 19898
gen 19899
mp 194 2118 19900
intro 19901
dne 19902
intro 19903
gen 19904
mp 197 19865 19905
intro 19906
spec 8597 1 2118
+ 398 5
= 19909 208
= 1 150
refl 25
law 19912
subst 19911 25 5 2118 19913
subst 965 5 25 19914 4799
= 19909 1
+ 51 42
s 25
= 1 4679
= 4679 1
+ 42 51
= 4686 1
+ 1 2134
spec 15842 17 15844
+ 1 4774
= 4702 8
refl 19925
law 19927
subst 19926 4774 2134 17243 19928
+ 4682 1
= 19930 4695
spec 22 17 14418
spec 19931 51 19932
subst 19922 19925 19923 19929 19933
subst 19922 19923 19917 19924 19934
s 42
= 1 4686
+ 42 0
s 19938
= 4726 208
add0 42
law 19941
refl 19939
law 19943
subst 19940 19938 42 19942 19944
addS 42 0
law 19946
subst 19922 19939 19936 19945 19947
refl 19921
law 19949
subst 19937 19921 19936 19948 19950
= 4679 208
refl 19918
law 19953
subst 19952 25 42 9778 19954
subst 19920 19936 19921 19951 19955
subst 19920 19921 19917 19935 19956
subst 19919 19918 19917 19957 19954
+ 2209 5
= 19959 1
= 4752 331
refl 4692
law 19962
subst 19961 25 42 9778 19963
= 2210 4886
spec 16352 17 16353
spec 19965 1 19966
subst 19960 4692 19917 19964 19967
= 19909 13
refl 184
law 19970
subst 19969 183 2134 17256 19971
subst 19916 2139 19917 19968 19972
subst 19916 19917 19918 19958 19973
subst 19910 25 5 19915 19974
mp 185 19908 19975
intro 19976
mp 8599 2118 19977
intro 19978
gen 19979
mp 122 2118 19980
intro 19981
dne 19982
intro 19983
gen 19984
gen 19985
mp 191 19907 19986
intro 19987
spec 145 1 2118
+ 128 5
= 19990 18
= 4908 128
imp 19992 2405
= 12001 8
imp 19994 2537
all 19995
spec 40 128 2118
spec 19996 17 19997
spec 19993 5 19998
+ 2231 17
= 20000 1
+ 1 4682
+ 148 5
= 1 20003
= 20003 1
+ 4687 5
= 20006 1
+ 5 9775
spec 32 127 14711
+ 17 2231
= 20010 25
refl 4695
law 20012
subst 20011 128 9775 19535 20013
spec 4715 1 4719
subst 20007 4695 20008 20014 20015
subst 20007 20008 20002 20009 20016
= 20003 13
refl 174
law 20019
subst 20018 150 4682 4742 20020
subst 20005 19930 20002 20017 20021
subst 20004 174 20002 20022 20020
+ 9775 5
+ 19458 17
= 20025 1
+ 1 150
+ 5 148
= 20028 8
refl 20027
law 20030
subst 20029 150 4682 4742 20031
+ 19458 1
= 20033 4889
spec 22 127 14418
spec 20034 5 20035
subst 20026 20027 20002 20032 20036
= 20000 42
refl 19990
law 20039
subst 20038 128 9775 19535 20040
subst 20001 20024 20002 20037 20041
subst 20001 20002 174 20023 20042
subst 20001 174 18 2118 20043
mp 19991 19999 20044
mp 129 19989 20045
intro 20046
mp 147 2118 20047
intro 20048
gen 20049
mp 177 2118 20050
intro 20051
dne 20052
intro 20053
gen 20054
gen 20055
gen 20056
mp 182 19988 20057
intro 20058
+ 7338 1
= 20060 161
imp 20061 89
all 20062
imp 20063 89
* 608 142
+ 20065 1
= 20066 7338
imp 20067 89
all 20068
imp 20069 89
+ 3163 1075
+ 7338 20071
= 20072 161
spec 20068 20071 2118
+ 1310 64
+ 20065 20075
= 20076 3167
= 1 2608
refl 571
law 20079
subst 20078 571 142 2118 20080
subst 1874 142 571 20081 5438
* 2608 5
+ 1310 20083
+ 20065 20084
* 2608 1
= 20085 20086
= 1 2231
refl 128
law 20089
subst 20088 128 17 2118 20090
subst 945 17 128 20091 5091
= 20085 1
+ 3163 7046
+ 4831 20094
+ 64 20095
* 571 128
* 2608 2231
= 1 20098
= 20098 1
+ 5 464
* 20101 9775
+ 17 608
* 20103 19458
= 20104 1
+ 64 3163
+ 4831 7046
+ 20106 20107
+ 3198 1310
+ 9493 7056
+ 20109 20110
= 20111 1
+ 3163 20107
+ 64 20113
+ 1310 20110
+ 3198 20115
= 20116 15079
+ 1310 14350
+ 9493 16338
= 20118 20119
spec 17300 4831 17301
spec 20120 7046 20121
refl 20114
law 20123
subst 20117 20113 20095 20122 20124
+ 20109 1
= 20126 19557
spec 15189 3163 15190
spec 20127 20107 20128
subst 20112 20114 20096 20125 20129
* 5 9775
* 464 9775
+ 20131 20132
* 17 19458
* 608 19458
+ 20134 20135
= 20136 1
+ 20106 20132
+ 20109 20135
= 20139 20126
= 20135 1
+ 1042 7338
+ 7201 20065
= 20143 1
+ 4831 7338
+ 9493 20065
= 20146 14350
spec 14915 127 14916
refl 20145
law 20149
subst 20147 7338 7046 20148 20150
+ 1 20065
= 20143 20152
refl 20142
law 20154
subst 20153 1042 4831 14917 20155
subst 20144 20145 20107 20151 20156
* 608 8
+ 7201 2496
= 20158 20159
spec 10524 1 10525
spec 20160 127 20161
subst 20141 20142 20107 20157 20162
refl 20138
law 20164
subst 20140 20132 20107 20163 20165
+ 1 20135
= 20136 20167
= 20134 1
+ 59 3163
+ 69 1310
= 20171 17130
refl 20170
law 20173
subst 20172 59 64 3207 20174
spec 14483 1 14484
spec 72 127 20176
subst 20169 20170 20106 20175 20177
refl 20133
law 20179
subst 20168 20131 20106 20178 20180
subst 20137 20138 20108 20166 20181
* 20103 1
+ 70 2496
= 20183 20184
* 150 1
+ 353 59
= 20186 20187
all 20188
spec 80 5 2118
spec 20189 464 20190
spec 20185 9775 20191
subst 20105 20133 20108 20182 20192
subst 20105 20108 20096 20130 20193
* 20101 128
* 20103 2231
= 20196 20183
refl 20195
law 20198
subst 20197 128 9775 19535 20199
* 1 2231
= 20098 20201
spec 9847 5 9848
refl 20097
law 20204
subst 20202 571 20101 20203 20205
subst 20100 20195 20102 20200 20206
subst 20100 20102 20096 20194 20207
subst 20099 20097 20096 20208 20205
+ 4831 3163
+ 64 20210
+ 7046 20211
+ 9493 1310
+ 3198 20213
+ 7056 20214
= 20215 1
+ 7046 20210
+ 64 20217
+ 7056 20213
+ 3198 20219
= 20220 15079
= 20219 1
+ 7046 3163
+ 4831 20223
+ 7056 1310
+ 9493 20225
= 20226 14350
+ 7056 1
+ 1 7056
= 20228 20229
spec 15 7046 2118
spec 20230 3163 20231
refl 20224
law 20233
subst 20227 20223 20094 20232 20234
+ 7056 14350
+ 9493 20228
= 20236 20237
+ 7152 8
+ 7152 1
+ 5 20240
= 20239 20241
all 20242
spec 34 7046 2118
spec 20243 4831 20244
spec 20238 3163 20245
subst 20222 20224 20095 20235 20246
refl 20218
law 20248
subst 20221 20217 20095 20247 20249
+ 7056 15079
+ 3198 20228
= 20251 20252
spec 20243 64 20244
spec 20253 20210 20254
subst 20216 20218 20096 20250 20255
* 571 1
+ 3163 20257
+ 7046 20258
+ 7056 20084
= 20260 20228
= 20084 1
+ 64 4831
+ 3163 20263
+ 3198 9493
+ 1310 20265
= 20266 1
+ 3163 4831
+ 64 20268
+ 1310 9493
+ 3198 20270
= 20271 15079
spec 17131 4831 17132
refl 20269
law 20274
subst 20272 20268 20210 20273 20275
spec 19558 4831 19559
subst 20267 20269 20211 20276 20277
= 20084 16338
= 20083 1
* 20101 1
* 20103 5
= 20282 1
+ 59 1042
+ 69 7201
= 20285 1
+ 64 1042
+ 3198 7201
= 20288 15079
refl 20287
law 20290
subst 20289 1042 4831 14917 20291
= 20285 10493
refl 20284
law 20294
subst 20293 59 64 3207 20295
subst 20286 20287 20263 20292 20296
spec 20185 1 20191
subst 20283 20284 20263 20297 20298
= 20083 64
refl 20257
law 20301
subst 20300 571 20101 20203 20302
subst 20280 20281 20263 20299 20303
refl 20258
law 20305
subst 20279 20257 20263 20304 20306
subst 20262 20264 20211 20278 20307
refl 20259
law 20309
subst 20261 20258 20211 20308 20310
+ 1 20084
= 20085 20312
+ 7338 20258
refl 20314
law 20315
subst 20313 7338 7046 20148 20316
subst 20093 20259 20212 20311 20317
subst 20093 20212 20096 20256 20318
subst 20093 20096 20097 20209 20319
subst 20087 128 17 20092 20320
subst 20077 571 142 20082 20321
mp 20073 20074 20322
intro 20323
mp 20070 2118 20324
intro 20325
gen 20326
mp 131 2118 20327
intro 20328
dne 20329
mp 20064 2118 20330
intro 20331
gen 20332
mp 146 2118 20333
intro 20334
dne 20335
intro 20336
intro 20337
gen 20338
gen 20339
gen 20340
gen 20341
mp 173 20059 20342
intro 20343
+ 1699 1
= 20345 148
imp 20346 89
all 20347
imp 20348 89
+ 1798 1
= 20350 1699
imp 20351 89
all 20352
imp 20353 89
+ 1699 8
= 20355 148
spec 20352 8 2118
+ 1798 18
= 20358 9775
+ 2608 1
= 20358 20360
= 20358 1
+ 5 4811
+ 1 20363
+ 571 128
+ 2608 2231
= 1 20366
= 20366 1
+ 20101 9775
+ 20103 19458
= 20370 1
+ 1 4811
+ 5 20372
spec 32 4811 14711
+ 464 9775
+ 5 20375
+ 608 19458
+ 17 20377
= 20378 25
= 20377 1
+ 1 1699
+ 5 1798
= 20382 8
spec 9847 127 9848
refl 20381
law 20385
subst 20383 1699 4811 20384 20386
+ 615 8
+ 5 2531
= 20388 20389
all 20390
spec 34 464 2118
spec 20391 1 20392
spec 9732 127 20393
subst 20380 20381 20372 20387 20394
refl 20376
law 20396
subst 20379 20375 20372 20395 20397
+ 20103 1
+ 17 1552
= 20399 20400
spec 4717 464 4718
spec 20401 9775 20402
subst 20371 20376 20373 20398 20403
subst 20371 20373 20364 20374 20404
+ 20101 128
+ 20103 2231
= 20407 20399
refl 20406
law 20409
subst 20408 128 9775 19535 20410
+ 1 2231
= 20366 20412
refl 20365
law 20414
subst 20413 571 20101 20203 20415
subst 20368 20406 20369 20411 20416
subst 20368 20369 20364 20405 20417
subst 20367 20365 20364 20418 20415
+ 4811 13
+ 142 608
+ 20421 10185
= 20422 1
+ 1 20101
+ 127 20424
+ 5 20103
+ 142 20426
= 20427 1
+ 127 20101
+ 1 20429
+ 142 20103
+ 5 20431
= 20432 8
+ 142 25
= 20434 4714
spec 4764 5 4765
spec 20435 464 20436
refl 20430
law 20438
subst 20433 20429 20363 20437 20439
spec 4890 20101 14854
subst 20428 20430 20364 20440 20441
+ 464 13
+ 127 20443
+ 608 10185
+ 142 20445
= 20446 143
= 20445 1
+ 1 571
+ 5 2608
= 20450 8
refl 20449
law 20452
subst 20451 571 20101 20203 20453
spec 9732 5 20393
subst 20448 20449 20424 20454 20455
refl 20444
law 20457
subst 20447 20443 20424 20456 20458
+ 20421 1
+ 142 1552
= 20460 20461
= 10251 4761
all 20463
spec 23 127 2118
spec 20464 464 20465
spec 20462 13 20466
subst 20423 20444 20425 20459 20467
subst 20423 20425 20364 20442 20468
+ 4811 8
+ 20421 18
= 20471 20460
refl 20470
law 20473
subst 20472 8 13 10207 20474
+ 1 18
= 20358 20476
refl 20355
law 20478
subst 20477 1699 4811 20384 20479
subst 20362 20470 20420 20475 20480
subst 20362 20420 20364 20469 20481
subst 20362 20364 20365 20419 20482
subst 20361 128 17 20092 20483
subst 20359 571 142 20082 20484
mp 20356 20357 20485
intro 20486
mp 20354 2118 20487
intro 20488
gen 20489
mp 131 2118 20490
intro 20491
dne 20492
mp 20349 2118 20493
intro 20494
gen 20495
mp 146 2118 20496
intro 20497
dne 20498
intro 20499
intro 20500
gen 20501
gen 20502
gen 20503
gen 20504
mp 160 20344 20505
intro 20506
= 4888 17
spec 2379 8 2118
+ 464 18
= 20510 1
= 20510 13
= 1 2536
subst 20513 2231 127 2118 12125
refl 127
law 20515
subst 2102 127 2231 20514 20516
+ 1 19458
+ 2536 5
= 1 20519
= 20519 1
+ 12287 5
= 20522 1
+ 5 4706
spec 32 142 14711
+ 17 571
= 20526 25
spec 4899 1 4900
refl 4889
law 20529
subst 20527 143 4706 20528 20530
+ 12287 1
+ 17 1885
= 20532 20533
spec 4717 142 4718
spec 20534 1 20535
subst 20523 4889 20524 20531 20536
subst 20523 20524 20518 20525 20537
= 20519 13
spec 4899 5 4900
refl 4908
law 20541
subst 20539 2231 19458 20540 20542
subst 20521 20033 20518 20538 20543
subst 20520 4908 20518 20544 20542
+ 142 13
+ 464 10185
= 20547 1
+ 5 2536
= 20549 8
refl 20412
law 20551
subst 20550 2231 19458 20540 20552
spec 9733 1 9734
spec 4763 5 20554
subst 20548 20412 20518 20553 20555
= 20510 1885
refl 4888
law 20558
subst 20557 8 13 10207 20559
subst 20511 20546 20518 20556 20560
subst 20511 20518 4908 20545 20561
subst 20512 2231 127 20517 20562
subst 20511 128 17 20092 20563
mp 20508 20509 20564
intro 20565
mp 2381 2118 20566
intro 20567
gen 20568
mp 131 2118 20569
intro 20570
dne 20571
mp 1896 2118 20572
intro 20573
gen 20574
mp 131 2118 20575
intro 20576
dne 20577
intro 20578
intro 20579
gen 20580
gen 20581
gen 20582
mp 141 20507 20583
intro 20584
spec 121 0 2118
= 4505 1
subst 20587 5 1 2118 4780
mp 19315 20586 20588
intro 20589
intro 20590
gen 20591
gen 20592
mp 126 20585 20593
intro 20594
= 2165 208
spec 115 51 2118
= 1 6
subst 20598 208 331 2187 19844
subst 2170 331 208 20599 2167
mp 20596 20597 20600
intro 20601
gen 20602
mp 118 20595 20603
intro 20604
spec 110 1 2118
mp 3 20606 8292
intro 20607
gen 20608
mp 113 20605 20609
intro 20610
= 2171 1
spec 105 0 2118
mp 20612 20613 2177
intro 20614
gen 20615
mp 108 20611 20616
intro 20617
* 1 0
= 20619 0
spec 100 0 2118
mul0 1
law 20622
mp 20620 20621 20623
intro 20624
gen 20625
mp 103 20618 20626
intro 20627
spec 95 1 2118
mp 56 20629 4863
intro 20630
gen 20631
mp 98 20628 20632
intro 20633
spec 90 51 2118
mp 53 20635 4967
intro 20636
gen 20637
mp 93 20634 20638
intro 20639
* 69 208
* 17 236
= 20641 20642
imp 84 20643
all 20644
* 59 0
* 5 20619
= 20646 20647
ind 84
* 69 0
= 20650 1
= 6871 70
= 1 8841
refl 20619
law 20654
subst 20653 20619 0 20623 20655
refl 8841
law 20657
subst 20652 0 20619 20656 20658
= 1 6871
mul0 5
law 20661
subst 20660 8841 0 20662 20658
subst 2251 8841 20647 20659 20663
mul0 59
law 20665
subst 20651 0 20647 20664 20666
mp 20648 20649 20667
* 448 6
= 20669 1
+ 82 69
* 448 5
+ 20672 448
= 20673 1
+ 83 69
+ 17541 448
= 20676 1
+ 59 5
* 17 20678
+ 69 17
* 127 20680
= 20681 353
= 1 19432
mulS 5 1
law 20684
refl 236
law 20686
subst 20683 236 20678 20685 20687
refl 20679
law 20689
subst 20682 20678 236 20688 20690
= 1 20681
* 127 930
+ 17541 353
= 20693 20694
spec 15254 59 15255
spec 20695 5 20696
subst 20692 20679 20675 20697 20690
subst 20677 20679 20642 20691 20698
= 20673 16681
refl 20671
law 20701
subst 20700 82 83 2118 20702
subst 20674 20675 20642 20699 20703
mulS 69 1
law 20705
subst 20670 20671 20642 20704 20706
intro 20707
gen 20708
mp 20645 20668 20709
gen 20710
gen 20711
mp 87 20640 20712
intro 20713
* 1890 5
= 20715 1
* 1 18
* 5 1890
= 20718 1
+ 3189 64
+ 3163 3198
= 20721 1
+ 70 64
+ 163 3198
= 20724 6823
spec 66 1 2118
spec 65 5 20726
refl 20723
law 20728
subst 20725 64 59 20727 20729
= 20721 19511
spec 65 17 20726
refl 20720
law 20733
subst 20731 3189 70 20732 20734
subst 20722 20723 77 20730 20735
spec 4958 5 4960
subst 20719 20720 77 20736 20737
* 1890 1
* 1 1890
= 20739 20740
spec 66 18 2118
spec 20741 1 20742
subst 20716 20717 77 20738 20743
gen 20744
gen 20745
gen 20746
mp 81 20714 20747
intro 20748
* 17 19636
+ 69 235
= 20750 20751
imp 72 20752
all 20753
* 5 2171
+ 59 8841
= 20755 20756
ind 72
* 17 2173
= 20759 1
= 69 1
+ 59 0
+ 69 0
= 20763 930
refl 20762
law 20765
subst 20764 0 8841 20663 20766
= 1 20763
add0 59
law 20769
subst 20768 20762 59 20770 20766
subst 20761 20762 20756 20767 20771
= 20759 70
refl 20755
law 20774
subst 20773 2171 1 2177 20775
subst 20760 59 20756 20772 20776
mp 20757 20758 20777
* 127 19651
= 20779 1
* 17 9
* 127 19649
= 20782 1
+ 68 17
* 127 18
+ 20785 127
= 20786 1
+ 71 17
+ 448 163
+ 20789 127
= 20790 1
+ 70 17
+ 69 20792
+ 163 127
+ 448 20794
= 20795 1138
mulS 17 1
law 20797
subst 19353 235 20792 20798 19355
refl 20793
law 20800
subst 20796 20792 235 20799 20801
+ 20789 1
+ 448 6823
= 20803 20804
+ 8344 1
+ 1169 8
= 20806 20807
all 20808
spec 23 69 2118
spec 20809 70 20810
spec 20805 17 20811
subst 20791 20793 20751 20802 20812
= 20786 9775
refl 20784
law 20815
subst 20814 68 71 2118 20816
subst 20787 20788 20751 20813 20817
mulS 17 8
law 20819
subst 20783 20784 20751 20818 20820
= 20779 353
refl 20750
law 20823
subst 20822 19636 9 19654 20824
subst 20780 20781 20751 20821 20825
intro 20826
gen 20827
mp 20754 20778 20828
gen 20829
gen 20830
mp 75 20749 20831
intro 20832
= 236 18394
imp 65 20834
all 20835
= 20619 48
ind 65
= 8841 1
subst 6808 48 0 6806 6810
subst 20839 0 48 20840 20623
mp 20837 20838 20841
= 19432 1
= 20680 1
+ 64 5
= 1 11472
spec 62 1 2118
spec 61 5 20847
refl 18394
law 20849
subst 20846 18394 20845 20848 20850
= 20680 42
refl 20678
law 20853
subst 20852 59 64 2118 20854
subst 20844 20845 18394 20851 20855
subst 20843 20678 18394 20856 20685
intro 20857
gen 20858
mp 20836 20842 20859
gen 20860
mp 67 20833 20861
intro 20862
* 6 208
+ 236 208
= 20864 20865
imp 61 20866
all 20867
+ 20619 0
= 18512 20869
ind 61
= 18516 1
+ 8841 0
= 1 20873
add0 20619
law 20875
refl 20869
law 20877
subst 20874 20869 20619 20876 20878
subst 2251 20619 20869 20879 20656
subst 20872 0 20869 20880 18520
mp 20870 20871 20881
* 183 6
= 20883 1
+ 296 183
= 20885 1
+ 60 6
+ 69 5
+ 20888 183
= 20889 1
+ 60 5
s 20891
+ 20888 17
s 20893
= 20894 1
+ 20678 1
s 20896
+ 20680 5
s 20898
= 20899 1
+ 20678 208
+ 20680 6
= 20902 19869
refl 20901
law 20904
subst 20903 20678 236 20688 20905
= 1 20902
addS 20678 1
law 20908
subst 20907 20901 20897 20909 20905
subst 20900 20901 20865 20906 20910
= 20894 208
+ 20888 1
+ 930 5
= 20913 20914
+ 541 1
+ 1138 5
= 20916 20917
all 20918
spec 29 59 2118
spec 20919 1 20920
spec 20915 5 20921
refl 20892
law 20923
subst 20912 20891 20896 20922 20924
subst 20895 20897 20865 20911 20925
addS 60 5
law 20927
subst 20890 20892 20865 20926 20928
= 20885 19873
subst 20930 58 60 2118 18640
subst 20886 20887 20865 20929 20931
mulS 6 1
law 20933
subst 20884 18638 20865 20932 20934
intro 20935
gen 20936
mp 20868 20882 20937
gen 20938
mp 63 20863 20939
intro 20940
* 51 208
= 20942 208
imp 56 20943
all 20944
* 51 0
= 20946 0
ind 56
mul0 51
law 20949
mp 20947 20948 20950
* 51 6
= 20952 1
+ 55 51
+ 262 51
= 20955 1
+ 55 0
s 20957
+ 262 0
s 20959
= 20960 1
s 55
= 263 208
refl 20962
law 20964
subst 20963 55 1 2118 20965
= 20960 208
add0 55
law 20968
refl 20958
law 20970
subst 20967 20957 55 20969 20971
subst 20961 20962 208 20966 20972
addS 55 0
law 20974
subst 20956 20958 208 20973 20975
mulS 51 1
law 20977
subst 20953 20954 208 20976 20978
intro 20979
gen 20980
mp 20945 20951 20981
mp 57 20941 20982
intro 20983
= 4949 1
+ 20619 1
+ 8841 5
= 20987 1
= 20987 13
refl 20986
law 20990
subst 20989 20619 0 20623 20991
subst 20988 2 1 8292 20992
mulS 1 0
law 20994
subst 20985 20986 1 20993 20995
gen 20996
mp 54 20984 20997
intro 20998
* 0 208
= 21000 0
imp 49 21001
all 21002
* 0 0
= 21004 0
ind 49
mul0 0
law 21007
mp 21005 21006 21008
* 0 6
= 21010 1
+ 48 0
+ 6807 0
= 21013 1
add0 48
law 21015
subst 21014 48 0 2118 21016
mulS 0 1
law 21018
subst 21011 21012 0 21017 21019
intro 21020
gen 21021
mp 21003 21009 21022
mp 50 20999 21023
intro 21024
= 128 25
imp 21026 5783
= 143 8
imp 21028 8363
all 21029
spec 40 17 2118
spec 21030 5 21031
spec 21027 1 21032
= 150 1
= 4682 1
spec 14 5 2166
subst 21035 13 8 21036 2118
subst 21034 42 8 21037 9778
mp 36 21033 21038
intro 21039
gen 21040
gen 21041
gen 21042
mp 47 21025 21043
intro 21044
+ 17 208
= 21046 19636
imp 21047 37
imp 38 21048
all 21049
= 2173 2171
imp 21051 119
ind 38
subst 20587 2171 1 2177 2118
subst 1185 2173 1 21054 19885
intro 21055
mp 21052 21053 21056
= 19918 9
inj 25 8
law 21059
= 4678 1
subst 21061 19636 9 19654 2118
= 1 4678
addS 17 1
law 21064
refl 21046
law 21066
subst 21063 21046 19918 21065 21067
subst 19920 21046 9 21062 21068
mp 21058 21060 21069
mp 36 2118 21070
intro 21071
intro 21072
gen 21073
mp 21050 21057 21074
gen 21075
gen 21076
mp 41 21045 21077
intro 21078
+ 127 18
= 21080 1
+ 1890 5
= 21082 1
+ 10185 1
+ 10301 1
= 21085 15106
spec 4717 17 4718
spec 21086 1 21087
= 21082 13
spec 9776 5 9777
refl 19
law 21091
subst 21089 18 10185 21090 21092
subst 21083 21084 31 21088 21093
= 1 21082
= 2202 15105
spec 4910 5 4911
spec 21096 1 21097
subst 21095 19 20 21098 21092
subst 21081 19 31 21094 21099
gen 21100
gen 21101
gen 21102
mp 35 21079 21103
intro 21104
+ 17 13
+ 150 17
= 1 21107
spec 4910 1 4911
spec 4716 5 21109
refl 26
law 21111
subst 21108 26 21106 21110 21112
= 21080 128
refl 20
law 21115
subst 21114 8 13 10207 21116
subst 21081 21106 26 21113 21117
subst 21083 20 26 21118 21098
gen 21119
gen 21120
gen 21121
mp 30 21105 21122
intro 21123
+ 18 208
+ 17 19636
= 21125 21126
imp 21 21127
all 21128
+ 8 0
+ 5 2171
= 21130 21131
ind 21
+ 18 0
= 21134 1
= 18 25
= 1 2173
refl 2171
law 21138
subst 21137 2171 1 2177 21139
refl 8
law 21141
subst 21136 1 2171 21140 21142
add0 8
law 21144
subst 21135 8 21131 21143 21145
mp 21132 21133 21146
+ 1890 6
= 21148 1
s 19
s 21082
= 21151 1
s 20
s 21080
= 21154 1
+ 17 9
+ 127 19649
= 21157 128
refl 21156
law 21159
subst 21158 9 19636 19657 21160
= 1 21157
addS 17 8
law 21163
subst 21162 21156 21153 21164 21160
subst 21155 21156 21126 21161 21165
= 21151 208
refl 21150
law 21168
subst 21167 19 20 2118 21169
subst 21152 21153 21126 21166 21170
addS 18 1
law 21172
subst 21149 21150 21126 21171 21173
intro 21174
gen 21175
mp 21129 21147 21176
gen 21177
gen 21178
mp 24 21124 21179
intro 21180
= 19636 16860
imp 14 21182
all 21183
= 2171 2
ind 14
= 1 10241
refl 2
law 21188
subst 21187 2 1 8292 21189
subst 19315 1 2 21190 2177
mp 21185 21186 21191
s 13
= 1 16863
spec 11 1 2118
spec 10 5 21195
subst 21194 16860 21193 21196 16891
= 19649 208
refl 9
law 21199
subst 21198 8 13 2118 21200
subst 19650 21193 16860 21197 21201
subst 19881 9 16860 21202 19654
intro 21203
gen 21204
mp 21184 21192 21205
gen 21206
mp 16 21181 21207
intro 21208
+ 6 208
s 19636
= 21210 21211
imp 10 21212
all 21213
+ 208 0
= 21215 2172
ind 10
+ 6 0
= 21218 1
subst 19822 1 2171 21140 19844
add0 208
law 21221
subst 21219 208 2172 21220 21222
mp 21216 21217 21223
+ 183 6
= 21225 1
s 7
s 16866
= 21228 1
s 9
s 19649
= 21231 208
refl 21230
law 21233
subst 21232 9 19636 19657 21234
= 21228 208
refl 21227
law 21237
subst 21236 7 9 2118 21238
subst 21229 21230 21211 21235 21239
addS 6 1
law 21241
subst 21226 21227 21211 21240 21242
intro 21243
gen 21244
mp 21214 21224 21245
gen 21246
mp 12 21209 21247
intro 21248
+ 0 208
= 21250 208
imp 3 21251
all 21252
+ 0 0
= 21254 0
ind 3
add0 0
law 21257
mp 21255 21256 21258
+ 0 6
= 21260 1
s 2
s 10241
= 21263 208
refl 21262
law 21265
subst 21264 2 1 2118 21266
addS 0 1
law 21268
subst 21261 21262 208 21267 21269
intro 21270
gen 21271
mp 21253 21259 21272
mp 4 21249 21273"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 11
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 10
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 13
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 2
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 11 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 10 result11
    (link Peanis.Theory.pa target part11.rest 13 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 2 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((n1 = 0) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n1 + n3) = n0) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n2) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((n1 = 0) → False) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n1 + n3) = n0) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n2) = n4))))))))))) → (∃ n3 : Nat, ((n0 * n3) = n2))))))))) :=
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
