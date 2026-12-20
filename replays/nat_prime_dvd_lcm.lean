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
* 5 3
= 27 11
imp 28 7
all 29
imp 30 7
v n2
* 32 3
= 33 11
imp 34 7
all 35
imp 36 7
* 13 3
= 38 11
imp 39 7
all 40
imp 41 7
imp 31 37
imp 42 43
all 44
imp 45 7
imp 37 46
imp 47 7
imp 48 7
imp 31 49
imp 50 7
imp 51 42
all 52
= 27 32
imp 54 7
all 55
imp 56 7
imp 57 7
imp 58 31
imp 53 59
imp 59 53
imp 61 7
imp 60 62
imp 63 7
imp 26 64
all 65
all 66
all 67"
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
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 8 0
imp 226 201
all 227
all 228
* 17 203
* 5 203
= 230 231
imp 232 37
imp 127 233
all 234
all 235
all 236
all 233
all 238
all 239
imp 226 89
all 241
imp 242 89
imp 243 201
all 244
= 59 17
imp 246 89
all 247
imp 248 89
imp 249 249
imp 102 250
all 251
imp 252 89
imp 92 253
imp 254 89
imp 255 89
imp 102 256
imp 257 89
all 258
+ 51 1
= 260 5
imp 261 89
all 262
imp 263 89
imp 264 207
all 265
= 260 6
imp 267 89
all 268
imp 269 89
all 270
s 122
= 7 272
imp 273 89
all 274
imp 275 89
* 272 1
+ 277 5
= 278 17
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 285 89
all 286
imp 287 89
all 288
all 289
= 7 122
imp 291 89
all 292
imp 293 89
+ 69 1
= 295 122
imp 296 89
imp 294 297
imp 298 89
imp 299 89
all 300
imp 301 89
imp 302 89
all 303
imp 304 89
imp 264 305
all 306
all 307
= 17 0
= 1 122
imp 309 310
= 260 122
imp 312 89
all 313
imp 314 89
* 122 1
+ 316 5
= 317 137
imp 318 89
all 319
imp 320 89
imp 321 89
imp 294 322
imp 323 89
imp 315 324
imp 325 89
imp 311 326
imp 327 89
imp 299 328
all 329
all 330
all 331
all 332
= 5 0
= 1 17
imp 334 335
= 260 17
imp 337 89
all 338
imp 339 89
= 7 17
imp 341 89
all 342
imp 343 89
+ 70 5
= 345 122
imp 346 89
all 347
imp 348 89
imp 349 89
imp 344 350
imp 351 89
imp 340 352
imp 353 89
imp 336 354
imp 355 89
imp 356 89
all 357
imp 358 89
all 359
all 360
imp 183 118
all 362
all 363
= 59 122
imp 365 89
all 366
imp 367 89
= 59 137
imp 369 89
all 370
imp 371 89
imp 368 249
imp 372 373
all 374
imp 375 89
imp 249 376
imp 377 89
imp 378 89
imp 368 379
imp 380 89
imp 372 249
imp 368 382
all 383
imp 384 89
imp 368 385
imp 386 89
imp 387 89
imp 249 388
imp 389 89
imp 381 390
all 391
all 392
all 393
= 316 17
imp 395 89
all 396
imp 397 89
= 316 18
imp 399 89
all 400
imp 401 89
= 316 5
imp 403 89
all 404
imp 405 89
imp 402 406
imp 398 407
all 408
all 409
all 410
imp 402 398
imp 406 412
all 413
all 414
all 415
+ 17 158
+ 0 316
= 417 418
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
= 70 5
imp 426 89
all 427
imp 428 89
imp 425 429
all 430
all 431
v n5
* 433 5
+ 137 434
* 433 1
+ 122 436
= 435 437
imp 438 89
all 439
imp 440 89
imp 441 89
all 442
imp 443 89
+ 122 434
+ 17 436
= 445 446
imp 447 89
all 448
imp 449 89
imp 450 89
all 451
imp 452 89
= 435 446
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
imp 459 89
imp 453 460
imp 444 461
all 462
all 463
all 464
all 465
* 137 5
+ 122 467
* 137 1
+ 17 469
= 468 470
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
+ 17 467
+ 122 469
= 478 479
imp 480 89
all 481
imp 482 89
imp 483 89
all 484
imp 485 89
imp 477 486
all 487
all 488
all 489
= 469 122
imp 491 89
all 492
imp 493 89
imp 477 453
imp 494 495
all 496
all 497
all 498
all 499
imp 429 425
all 501
all 502
= 59 433
imp 504 89
all 505
imp 506 89
imp 507 249
imp 372 508
all 509
imp 510 89
imp 372 511
imp 512 89
imp 513 89
imp 368 514
imp 515 89
imp 368 508
all 517
imp 518 89
imp 372 519
imp 520 89
imp 521 89
imp 249 522
imp 523 89
imp 516 524
imp 444 525
all 526
all 527
all 528
all 529
imp 309 334
= 7 137
imp 532 89
all 533
imp 534 89
* 122 17
+ 536 1
= 537 137
imp 538 89
imp 535 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 315 544
imp 545 89
imp 531 546
imp 547 89
imp 299 548
all 549
all 550
all 551
all 552
imp 334 201
imp 340 302
imp 555 89
imp 554 556
imp 557 89
imp 558 89
all 559
imp 560 89
all 561
all 562
imp 210 344
all 564
all 565
s 137
+ 567 1
s 433
= 568 569
imp 570 89
all 571
imp 572 89
* 567 5
+ 574 122
= 575 433
* 567 1
+ 577 17
= 578 433
imp 579 214
imp 576 580
imp 573 581
all 582
all 583
all 584
all 585
all 586
all 587
+ 272 1
= 589 433
imp 590 89
all 591
imp 592 89
* 137 122
+ 594 17
= 595 433
imp 596 89
imp 593 597
imp 598 89
= 7 433
imp 600 89
all 601
imp 602 89
+ 467 1
= 604 433
imp 605 89
imp 603 606
imp 607 89
= 122 5
= 17 1
imp 610 89
imp 609 611
imp 612 89
imp 608 613
imp 599 614
all 615
all 616
all 617
all 618
all 619
all 620
imp 328 299
imp 548 622
imp 315 623
all 624
all 625
all 626
all 627
imp 328 296
imp 548 629
all 630
all 631
all 632
all 633
+ 137 316
= 417 635
imp 636 89
all 637
imp 638 89
imp 639 89
all 640
imp 641 89
imp 356 642
all 643
all 644
all 645
= 122 0
= 5 17
imp 647 648
= 260 137
imp 650 89
all 651
imp 652 89
= 179 137
imp 654 89
all 655
imp 656 89
+ 469 17
= 658 122
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
imp 653 665
imp 666 89
imp 649 667
imp 668 89
imp 507 382
all 670
imp 671 89
imp 368 672
imp 673 89
imp 674 89
imp 372 675
imp 676 89
imp 524 677
imp 669 678
all 679
all 680
all 681
all 682
= 25 122
imp 684 89
all 685
imp 686 89
imp 381 89
all 688
imp 689 89
imp 687 690
all 691
all 692
all 693
all 690
all 695
imp 429 406
imp 398 697
all 698
all 699
all 700
* 536 1
= 702 158
imp 703 89
all 704
imp 705 89
imp 429 706
all 707
all 708
all 709
imp 309 89
imp 706 429
imp 711 712
all 713
all 714
all 715
= 316 433
imp 717 89
all 718
imp 719 89
= 316 137
imp 721 89
all 722
imp 723 89
v n6
= 59 725
imp 726 89
all 727
imp 728 89
imp 507 372
imp 729 730
all 731
imp 732 89
imp 724 733
imp 734 89
imp 735 89
imp 720 736
imp 737 89
* 17 433
= 59 739
imp 740 89
all 741
imp 742 89
* 17 137
= 59 744
imp 745 89
all 746
imp 747 89
* 17 122
= 59 749
imp 750 89
all 751
imp 752 89
imp 748 753
imp 743 754
imp 738 755
all 756
all 757
all 758
all 759
all 760
imp 114 429
all 762
all 763
= 1 51
imp 249 765
imp 368 766
all 767
= 55 17
imp 769 89
all 770
imp 771 89
= 59 51
imp 773 89
all 774
imp 775 89
imp 249 776
imp 368 777
all 778
imp 779 89
imp 97 780
imp 781 89
imp 782 89
imp 772 783
imp 784 89
imp 768 785
all 786
all 787
= 316 69
imp 789 89
all 790
imp 791 89
imp 398 792
all 793
all 794
all 795
imp 368 765
imp 249 797
all 798
= 59 536
imp 800 89
all 801
imp 802 89
imp 803 368
imp 368 803
imp 805 89
imp 804 806
imp 807 89
imp 799 808
all 809
all 810
all 811
imp 372 765
imp 249 813
all 814
imp 803 249
imp 249 803
imp 817 89
imp 816 818
imp 819 89
imp 815 820
all 821
all 822
all 823
imp 309 201
+ 158 1
= 826 137
imp 827 89
imp 535 828
imp 829 89
imp 830 89
all 831
imp 832 89
imp 315 833
imp 834 89
imp 825 835
imp 836 89
imp 837 114
imp 548 838
all 839
all 840
all 841
all 842
= 826 17
imp 844 89
imp 535 845
imp 846 89
imp 847 89
all 848
imp 849 89
imp 315 850
imp 851 89
imp 825 852
imp 853 89
imp 854 426
imp 398 855
all 856
all 857
all 858
= 0 0
imp 860 201
= 260 0
imp 862 89
all 863
imp 864 89
= 7 0
imp 866 89
all 867
imp 868 89
* 0 5
+ 870 1
= 871 17
imp 872 89
imp 869 873
imp 874 89
imp 875 89
all 876
imp 877 89
imp 865 878
imp 879 89
imp 861 880
imp 881 89
imp 882 201
all 883
all 884
= 70 137
imp 886 89
all 887
imp 888 89
= 70 122
imp 890 89
all 891
imp 892 89
imp 372 368
imp 507 894
all 895
imp 896 89
imp 893 897
imp 898 89
imp 899 89
imp 889 900
imp 901 89
= 295 594
imp 903 89
imp 294 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 340 909
imp 910 89
imp 554 911
imp 912 89
= 469 5
imp 914 89
all 915
imp 916 89
= 436 5
imp 918 89
all 919
imp 920 89
imp 917 429
imp 921 922
all 923
imp 924 89
imp 406 925
imp 926 89
imp 927 89
imp 917 928
imp 929 89
imp 913 930
imp 902 931
all 932
all 933
all 934
all 935
imp 406 429
imp 917 937
all 938
imp 939 89
imp 429 940
imp 941 89
imp 942 89
imp 406 943
imp 944 89
imp 945 89
all 946
imp 947 89
all 948
all 949
s 51
+ 951 1
= 952 122
imp 953 89
all 954
imp 955 89
imp 765 89
imp 957 310
imp 372 958
all 959
imp 960 89
imp 956 961
imp 962 89
imp 945 917
all 964
imp 398 89
imp 966 406
imp 965 967
imp 963 968
all 969
all 970
all 971
imp 967 965
hyp
= 952 137
imp 975 89
all 976
imp 977 89
= 1 137
imp 957 979
imp 507 980
all 981
imp 982 89
imp 978 983
imp 984 89
imp 921 937
all 986
imp 987 89
imp 429 988
imp 989 89
imp 990 89
imp 917 991
imp 992 89
imp 993 921
all 994
imp 494 89
imp 996 917
imp 995 997
imp 985 998
= 952 433
imp 1000 89
all 1001
imp 1002 89
= 1 433
imp 957 1004
imp 729 1005
all 1006
imp 1007 89
imp 1003 1008
imp 1009 89
* 725 1
= 1011 5
imp 1012 89
all 1013
imp 1014 89
imp 945 1015
all 1016
= 436 17
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
imp 1022 921
imp 1017 1023
imp 1010 1024
all 1025
spec 971 17 974
spec 1026 5 1027
spec 999 1 1028
mp 963 1029 974
mp 965 1030 974
intro 1031
mp 968 974 1032
= 469 17
imp 1034 89
all 1035
imp 1036 89
= 436 122
imp 1038 89
all 1039
imp 1040 89
imp 406 921
imp 1041 1042
= 1011 17
imp 1044 89
all 1045
imp 1046 89
imp 429 1015
imp 1047 1048
all 1049
spec 700 122 974
spec 1050 5 1051
spec 1043 1 1052
mp 996 974 974
mp 1037 1053 1054
mp 942 974 974
intro 1056
intro 1057
mp 944 974 1058
intro 1059
dne 1060
mp 429 974 974
intro 1062
intro 1063
mp 941 1061 1064
intro 1065
dne 1066
mp 429 1055 1067
mp 917 974 1068
intro 1069
= 436 137
imp 1071 89
all 1072
imp 1073 89
imp 917 921
imp 1074 1075
spec 1050 17 1051
spec 1076 1 1077
mp 494 1078 974
mp 406 974 974
intro 1080
intro 1081
mp 944 974 1082
intro 1083
dne 1084
mp 406 1079 1085
mp 917 974 1086
intro 1087
mp 996 1070 1088
intro 1089
dne 1090
intro 1091
gen 1092
intro 1093
mp 973 1033 1094
intro 1095
intro 1096
gen 1097
gen 1098
gen 1099
intro 1100
imp 792 406
imp 406 792
imp 1103 89
imp 1102 1104
imp 372 797
all 1106
imp 507 765
imp 249 1108
all 1109
= 59 156
imp 1111 89
all 1112
imp 1113 89
imp 1114 249
imp 249 1114
imp 1116 89
imp 1115 1117
imp 1118 89
imp 1110 1119
all 1120
spec 823 5 974
spec 1121 1 1122
spec 821 17 1123
mp 982 974 974
intro 1125
intro 1126
mp 984 974 1127
intro 1128
dne 1129
spec 981 1 1130
mp 372 1131 974
mp 957 1132 974
subst 372 1 122 1133 974
mp 494 974 1134
intro 1135
dne 1136
intro 1137
intro 1138
gen 1139
mp 1107 1124 1140
mp 1102 974 974
intro 1142
intro 1143
mp 1105 1141 1144
intro 1145
dne 1146
imp 993 89
all 1148
imp 1149 89
spec 949 5 974
spec 1150 1 1151
= 469 536
imp 1153 89
all 1154
imp 1155 89
imp 429 921
imp 1021 1157
spec 1050 1 1051
spec 1158 69 1159
imp 930 921
spec 1161 1 974
mp 945 1162 974
mp 917 1160 1163
= 70 536
imp 1165 89
all 1166
imp 1167 89
= 316 536
imp 1169 89
all 1170
imp 1171 89
mp 939 974 974
intro 1173
intro 1174
mp 941 1061 1175
intro 1176
dne 1177
spec 938 69 1178
= 69 69
spec 1170 5 974
refl 69
law 1182
mp 1180 1181 1183
intro 1184
mp 1172 1179 1185
* 5 17
= 1187 69
spec 1166 17 974
= 1 536
* 1 122
= 316 1191
spec 66 17 974
spec 1192 5 1193
subst 1190 69 1187 1194 1183
mp 1188 1189 1195
intro 1196
mp 1168 1186 1197
mp 803 1164 1198
mp 1156 974 1199
intro 1200
gen 1201
mp 947 1152 1202
intro 1203
dne 1204
mp 792 1147 1205
intro 1206
intro 1207
intro 1208
gen 1209
gen 1210
gen 1211
mp 972 1101 1212
intro 1213
imp 507 373
all 1215
imp 1216 89
imp 249 1217
imp 1218 89
imp 1219 89
imp 372 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
spec 695 5 974
spec 1225 1 1226
imp 930 89
all 1228
imp 1229 89
imp 913 89
all 1231
* 433 137
= 295 1233
imp 1234 89
imp 294 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 340 1240
imp 1241 89
imp 554 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
spec 562 69 974
spec 1247 1 1248
imp 921 429
imp 1015 1250
all 1251
imp 1252 89
imp 917 1253
imp 1254 89
imp 1255 89
imp 921 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
spec 1259 1 974
= 826 1233
imp 1263 89
imp 535 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 315 1269
imp 1270 89
imp 825 1271
imp 1272 89
imp 1273 1258
imp 738 1274
= 70 725
imp 1276 89
all 1277
imp 1278 89
= 70 433
imp 1280 89
all 1281
imp 1282 89
v n7
= 59 1284
imp 1285 89
all 1286
imp 1287 89
imp 729 368
imp 1288 1289
all 1290
imp 1291 89
imp 1283 1292
imp 1293 89
imp 1294 89
imp 1279 1295
imp 1296 89
* 725 433
= 295 1298
imp 1299 89
imp 294 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 340 1305
imp 1306 89
imp 554 1307
imp 1308 89
* 1284 1
= 1310 5
imp 1311 89
all 1312
imp 1313 89
imp 1015 429
imp 1314 1315
all 1316
imp 1317 89
imp 921 1318
imp 1319 89
imp 1320 89
imp 1015 1321
imp 1322 89
imp 1309 1323
imp 1297 1324
all 1325
= 70 1284
imp 1327 89
all 1328
imp 1329 89
v n8
= 59 1331
imp 1332 89
all 1333
imp 1334 89
imp 1335 894
all 1336
imp 1337 89
imp 893 1338
imp 1339 89
imp 1340 89
imp 1330 1341
imp 1342 89
* 1284 122
= 295 1344
imp 1345 89
imp 294 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
imp 340 1351
imp 1352 89
imp 554 1353
imp 1354 89
* 1331 1
= 1356 5
imp 1357 89
all 1358
imp 1359 89
imp 1360 922
all 1361
imp 1362 89
imp 406 1363
imp 1364 89
imp 1365 89
imp 1314 1366
imp 1367 89
imp 1355 1368
imp 1343 1369
all 1370
all 1371
spec 935 122 974
spec 1372 17 1373
spec 1326 5 1374
spec 1275 1 1375
mp 902 1376 974
mp 913 1377 974
mp 930 1262 1378
intro 1379
mp 1261 974 1380
intro 1381
gen 1382
mp 1232 1249 1383
intro 1384
dne 1385
mp 1230 974 1386
intro 1387
gen 1388
mp 689 1227 1389
intro 1390
dne 1391
gen 1392
gen 1393
mp 950 1214 1394
intro 1395
imp 334 89
mp 899 974 974
intro 1398
intro 1399
mp 901 974 1400
intro 1401
dne 1402
mp 893 974 974
intro 1404
intro 1405
mp 898 1403 1406
intro 1407
dne 1408
spec 1019 1 974
= 122 203
imp 1411 89
all 1412
spec 208 17 974
mp 711 1414 974
= 434 17
* 434 203
= 1417 230
* 725 17
* 1419 203
* 122 203
= 1420 1421
= 1419 122
imp 1422 1423
* 1344 203
= 1425 231
= 1344 5
imp 1426 1427
all 1428
spec 239 434 974
spec 1429 17 1430
spec 1424 1 1431
* 1419 1
= 1433 316
* 1419 137
= 1435 1
* 433 158
* 725 156
= 1438 1
= 1298 1
* 1 137
= 469 1441
spec 66 122 974
spec 1442 17 1443
= 1 594
imp 647 309
+ 594 1
= 1447 1298
imp 1448 89
imp 603 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 653 1454
imp 1455 89
imp 1446 1456
imp 1457 89
= 469 1298
imp 1459 89
all 1460
imp 1461 89
* 1284 725
= 436 1463
imp 1464 89
all 1465
imp 1466 89
= 137 0
imp 1468 201
= 260 433
imp 1470 89
all 1471
imp 1472 89
= 7 725
imp 1474 89
all 1475
imp 1476 89
+ 434 1
= 1478 1463
imp 1479 89
imp 1477 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 1473 1485
imp 1486 89
imp 1469 1487
imp 1488 89
imp 1489 1459
imp 1467 1490
= 433 0
imp 1492 201
= 260 725
imp 1494 89
all 1495
imp 1496 89
= 7 1284
imp 1498 89
all 1499
imp 1500 89
* 725 5
+ 1502 1
= 1503 17
imp 1504 89
imp 1501 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1497 1510
imp 1511 89
imp 1493 1512
imp 1513 89
imp 1514 918
imp 1047 1515
all 1516
spec 858 122 974
spec 1517 1233 1518
spec 1491 17 1519
= 469 725
imp 1521 89
all 1522
imp 1523 89
= 436 1284
imp 1525 89
all 1526
imp 1527 89
* 1284 5
= 436 1529
imp 1530 89
all 1531
imp 1532 89
imp 1528 1533
= 1011 69
imp 1535 89
all 1536
imp 1537 89
imp 1047 1538
all 1539
spec 795 122 974
spec 1540 433 1541
spec 1534 137 1542
= 469 433
imp 1544 89
all 1545
imp 1546 89
imp 729 507
imp 1288 1548
all 1549
imp 1550 89
imp 1547 1551
imp 1552 89
imp 1553 89
imp 1524 1554
mp 1524 974 974
intro 1556
intro 1557
mp 1555 974 1558
intro 1559
dne 1560
mp 1524 1543 1561
mp 1462 1520 1562
mp 1458 1563 974
refl 536
law 1565
subst 1445 536 1233 1564 1566
subst 1440 536 749 1444 1567
= 1438 1011
refl 1437
law 1570
subst 1569 158 137 974 1571
subst 1439 1233 749 1568 1572
* 122 433
* 5 1574
= 1 1438
* 5 122
* 433 1577
* 725 744
= 1579 1
* 433 122
* 5 1581
* 725 137
* 17 1583
= 1584 70
* 1 725
= 1011 1586
spec 66 433 974
spec 1587 122 1588
refl 1582
law 1590
subst 1585 1581 1574 1589 1591
* 5 433
* 1593 122
* 17 725
* 1595 1
* 17 1011
= 1596 1597
* 158 1
* 122 59
= 1599 1600
all 1601
spec 86 5 974
spec 1602 433 1603
spec 1598 122 1604
* 434 122
= 1435 1441
spec 1587 5 1588
refl 1606
law 1609
subst 1607 434 1593 1608 1610
= 1 1435
* 725 70
= 1433 1613
* 1529 1
* 1284 59
= 1615 1616
all 1617
spec 86 433 974
spec 1618 5 1619
spec 1614 122 1620
subst 1612 1606 1578 1621 1610
subst 1580 1606 1594 1611 1622
subst 1580 1594 1582 1605 1623
subst 1580 1582 1575 1592 1624
spec 1442 5 1443
subst 1569 158 1577 1626 1571
subst 1439 1578 1575 1625 1627
subst 1576 1437 1575 1628 1571
* 1595 137
= 1630 1
subst 1631 1582 1575 1592 1605
subst 1436 1594 1575 1632 1611
subst 1436 1575 1437 1629 1633
subst 1436 1437 749 1573 1634
subst 1434 122 203 974 1635
mp 1418 1432 1636
mp 1416 974 1637
intro 1638
gen 1639
mp 1413 1415 1640
intro 1641
dne 1642
mp 914 1410 1643
intro 1644
mp 1021 974 1645
intro 1646
gen 1647
mp 892 1409 1648
intro 1649
dne 1650
mp 917 974 1651
mp 889 974 974
intro 1653
intro 1654
mp 901 974 1655
intro 1656
dne 1657
spec 1035 1 974
= 467 17
* 467 203
= 1661 230
* 433 17
* 1663 203
= 1664 1421
= 1663 122
imp 1665 1666
* 725 122
* 1668 203
= 1669 231
= 1668 5
imp 1670 1671
all 1672
spec 239 467 974
spec 1673 17 1674
spec 1667 1 1675
* 1663 1
= 1677 316
* 1663 137
= 1679 1
* 158 137
* 156 433
= 1682 1
* 1 433
= 1682 1684
refl 1681
law 1686
subst 1685 158 433 974 1687
subst 1683 1233 749 1568 1688
* 122 137
* 5 1690
= 1 1682
* 1577 137
* 744 1
* 17 469
= 1694 1695
spec 1602 122 1603
spec 1696 137 1697
subst 1685 158 1577 1626 1687
subst 1683 1693 1691 1698 1699
subst 1692 1681 1691 1700 1687
* 5 137
* 1702 122
* 739 137
= 1704 1
* 5 594
* 17 1233
= 1707 70
= 436 1684
spec 66 137 974
spec 1709 122 1710
refl 1706
law 1712
subst 1708 594 1690 1711 1713
* 739 1
* 17 436
= 1715 1716
spec 1602 137 1603
spec 1717 122 1718
subst 1705 1706 1691 1714 1719
= 1679 1441
spec 1709 5 1710
* 467 122
refl 1723
law 1724
subst 1721 467 1702 1722 1725
subst 1680 1703 1691 1720 1726
subst 1680 1691 1681 1701 1727
subst 1680 1681 749 1689 1728
subst 1678 122 203 974 1729
mp 1662 1676 1730
mp 1660 974 1731
intro 1732
gen 1733
mp 1413 1415 1734
intro 1735
dne 1736
mp 403 1659 1737
intro 1738
mp 1037 974 1739
intro 1740
gen 1741
mp 888 1658 1742
intro 1743
dne 1744
mp 406 974 1745
= 436 1702
imp 1747 89
all 1748
= 436 1593
imp 1750 89
all 1751
imp 1752 89
* 5 725
= 436 1754
imp 1755 89
all 1756
imp 1757 89
imp 1555 89
= 436 725
imp 1760 89
all 1761
imp 1762 89
imp 1288 729
imp 1335 1764
all 1765
imp 1766 89
imp 1763 1767
imp 1768 89
imp 1769 89
imp 1528 1770
imp 1771 89
* 17 1284
= 59 1773
imp 1774 89
all 1775
imp 1776 89
= 59 1595
imp 1778 89
all 1779
imp 1780 89
imp 1781 743
imp 1777 1782
imp 1772 1783
= 1011 1331
imp 1785 89
all 1786
imp 1787 89
= 1011 1284
imp 1789 89
all 1790
imp 1791 89
v n9
= 59 1793
imp 1794 89
all 1795
imp 1796 89
imp 1335 1288
imp 1797 1798
all 1799
imp 1800 89
imp 1792 1801
imp 1802 89
imp 1803 89
imp 1788 1804
imp 1805 89
* 17 1331
= 59 1807
imp 1808 89
all 1809
imp 1810 89
imp 1777 1781
imp 1811 1812
imp 1806 1813
all 1814
= 316 1793
imp 1816 89
all 1817
imp 1818 89
= 316 1331
imp 1820 89
all 1821
imp 1822 89
v n10
= 59 1824
imp 1825 89
all 1826
imp 1827 89
imp 1797 372
imp 1828 1829
all 1830
imp 1831 89
imp 1823 1832
imp 1833 89
imp 1834 89
imp 1819 1835
imp 1836 89
* 17 1793
= 59 1838
imp 1839 89
all 1840
imp 1841 89
imp 1811 753
imp 1842 1843
imp 1837 1844
all 1845
all 1846
= 316 1824
imp 1848 89
all 1849
imp 1850 89
v n11
= 59 1852
imp 1853 89
all 1854
imp 1855 89
imp 1856 730
all 1857
imp 1858 89
imp 724 1859
imp 1860 89
imp 1861 89
imp 1851 1862
imp 1863 89
* 17 1824
= 59 1865
imp 1866 89
all 1867
imp 1868 89
imp 1869 754
imp 1864 1870
all 1871
all 1872
all 1873
spec 760 433 974
spec 1874 137 1875
spec 1847 122 1876
spec 1815 1 1877
spec 1784 137 1878
mp 1759 1879 974
spec 1587 1 1588
= 1 1502
refl 436
law 1883
subst 1882 436 5 974 1884
subst 610 436 1684 1881 1885
subst 1015 5 1684 1886 974
mp 1758 1880 1887
spec 1751 1 974
spec 1709 1 1710
mp 1442 1889 1890
intro 1891
mp 1753 1888 1892
spec 492 1 974
= 433 203
imp 1895 89
all 1896
imp 1468 89
spec 208 137 974
mp 1898 1899 974
= 467 122
= 1661 1421
* 137 203
= 1664 1903
= 1663 137
imp 1904 1905
spec 1673 122 1674
spec 1906 1 1907
= 1677 469
* 1663 725
= 1910 1
* 1233 5
* 1298 17
= 1913 1
* 1463 5
* 1331 1284
* 1916 17
= 1917 1
* 1284 1502
* 1284 17
* 1331 1920
= 1921 1
* 1284 739
* 122 725
* 1331 1924
= 1925 1
* 1920 433
* 1331 122
* 1928 725
= 1929 1586
refl 1927
law 1931
subst 1930 1920 122 974 1932
* 433 1284
* 17 1934
= 1 1929
= 1929 1
* 1773 433
* 122 1331
* 1939 725
= 1940 1
* 1284 433
* 17 1942
* 1331 725
* 122 1944
= 1945 316
* 1 1331
= 1356 1947
spec 66 1284 974
spec 1948 433 1949
refl 1943
law 1951
subst 1946 1942 1934 1950 1952
* 1939 1
* 122 1356
= 1954 1955
* 467 1
* 137 59
= 1957 1958
all 1959
spec 86 17 974
spec 1960 1284 1961
spec 1956 433 1962
subst 1941 1943 1935 1953 1963
spec 1948 17 1949
subst 1930 1920 1773 1965 1932
subst 1937 1938 1935 1964 1966
subst 1936 1927 1935 1967 1932
* 1928 1
* 1331 316
= 1969 1970
* 1793 5
* 1972 1
* 1793 59
= 1973 1974
all 1975
spec 86 1284 974
spec 1976 17 1977
spec 1971 433 1978
subst 1936 1927 1923 1979 1932
subst 1926 1927 1938 1966 1980
subst 1926 1938 1943 1963 1981
subst 1926 1943 1935 1953 1982
subst 1926 1935 1927 1968 1983
subst 1926 1927 1574 1933 1984
= 1921 1356
refl 1919
law 1987
subst 1986 1502 739 974 1988
subst 1922 1923 1574 1985 1989
* 725 1284
* 5 1991
= 1 1921
* 1284 1754
* 1331 1773
= 1995 1
* 5 1463
* 17 1916
= 1998 70
spec 1948 725 1949
refl 1997
law 2001
subst 1999 1463 1991 2000 2002
* 5 1284
* 2004 725
* 1807 1
* 17 1356
= 2006 2007
spec 1602 1284 1603
spec 2008 725 2009
* 1529 725
* 1331 17
* 2012 1284
* 1 1284
= 2013 2014
spec 1948 5 1949
refl 2011
law 2017
subst 2015 1529 2004 2016 2018
= 1 2013
* 2012 1
* 1331 70
= 2021 2022
spec 1976 5 1977
spec 2023 725 2024
subst 2020 2011 1994 2025 2018
subst 1996 2011 2005 2019 2026
subst 1996 2005 1997 2010 2027
subst 1996 1997 1992 2003 2028
= 1310 2014
spec 66 725 974
spec 2030 5 2031
subst 1986 1502 1754 2032 1988
subst 1922 1994 1992 2029 2033
subst 1993 1919 1992 2034 1988
* 1991 5
* 1284 1331
* 2037 17
= 2038 1
* 725 2004
* 1284 1807
= 2041 1
* 1754 1284
* 1773 1
* 17 1310
= 2044 2045
spec 1602 725 1603
spec 2046 1284 2047
* 1502 1284
* 1920 1331
= 2050 1947
refl 2049
law 2052
subst 2051 1502 1754 2032 2053
= 1 2050
* 1920 1
* 1284 70
= 2056 2057
* 1331 5
* 2059 1
* 1331 59
= 2060 2061
all 2062
spec 86 725 974
spec 2063 5 2064
spec 2058 1284 2065
subst 2055 2049 2040 2066 2053
subst 2042 2049 2043 2054 2067
subst 2042 2043 1992 2048 2068
* 725 1529
* 1284 2012
= 2071 1310
refl 2070
law 2073
subst 2072 1529 2004 2016 2074
* 2037 1
* 1284 1356
= 2076 2077
spec 2063 1284 2064
spec 2078 5 2079
subst 2039 2070 2040 2075 2080
subst 2039 2040 1992 2069 2081
* 1 17
= 1917 2083
refl 1915
law 2085
subst 2084 1463 1991 2000 2086
subst 1918 2036 1992 2082 2087
subst 1918 1992 1919 2035 2088
subst 1918 1919 1574 1990 2089
= 1913 2083
imp 1492 1468
+ 1298 1
= 2093 1916
imp 2094 89
imp 1501 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 1497 2100
imp 2101 89
imp 2092 2102
imp 2103 89
= 1011 1916
imp 2105 89
all 2106
imp 2107 89
* 1793 1331
= 1310 2109
imp 2110 89
all 2111
imp 2112 89
= 725 0
imp 2114 201
= 260 1284
imp 2116 89
all 2117
imp 2118 89
= 7 1331
imp 2120 89
all 2121
imp 2122 89
+ 1529 1
= 2124 2109
imp 2125 89
imp 2123 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2119 2131
imp 2132 89
imp 2115 2133
imp 2134 89
imp 2135 2105
imp 2113 2136
= 1356 17
imp 2138 89
all 2139
imp 2140 89
= 1284 0
imp 2142 201
= 260 1331
imp 2144 89
all 2145
imp 2146 89
= 7 1793
imp 2148 89
all 2149
imp 2150 89
+ 2059 1
= 2152 17
imp 2153 89
imp 2151 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2147 2159
imp 2160 89
imp 2143 2161
imp 2162 89
imp 2163 1311
imp 2141 2164
all 2165
spec 858 433 974
spec 2166 1463 2167
spec 2137 137 2168
= 1310 1793
imp 2170 89
all 2171
imp 2172 89
= 1310 1972
imp 2174 89
all 2175
imp 2176 89
imp 2173 2177
= 1356 69
imp 2179 89
all 2180
imp 2181 89
imp 2141 2182
all 2183
spec 795 433 974
spec 2184 1284 2185
spec 2178 725 2186
mp 1788 974 974
intro 2188
intro 2189
mp 1805 974 2190
intro 2191
dne 2192
mp 1788 2187 2193
mp 2108 2169 2194
mp 2104 2195 974
refl 1912
law 2197
subst 2091 1233 1463 2196 2198
subst 1914 1915 1574 2090 2199
* 137 433
* 5 2201
= 1 1913
* 2201 5
* 433 725
* 2205 17
= 2206 1
* 137 1593
* 433 1595
= 2209 1
* 1702 433
spec 1717 433 1718
* 467 433
= 1910 1586
refl 2213
law 2215
subst 2214 467 1702 1722 2216
= 1 1910
* 433 70
= 1677 2219
* 1502 1
* 725 59
= 2221 2222
all 2223
spec 86 137 974
spec 2224 5 2225
spec 2220 433 2226
subst 2218 2213 2208 2227 2216
subst 2210 2213 2211 2217 2228
subst 2210 2211 2202 2212 2229
* 137 434
* 433 1419
= 2232 436
refl 2231
law 2234
subst 2233 434 1593 1608 2235
* 2205 1
* 433 1011
= 2237 2238
spec 2224 433 2225
spec 2239 5 2240
subst 2207 2231 2208 2236 2241
subst 2207 2208 2202 2230 2242
spec 1587 137 1588
subst 2091 1233 2201 2244 2198
subst 1914 2204 2202 2243 2245
subst 2203 1912 2202 2246 2198
subst 1911 2211 2202 2212 2217
subst 1911 2202 1912 2247 2248
subst 1911 1912 1574 2200 2249
subst 1909 433 203 974 2250
mp 1902 1908 2251
mp 1901 974 2252
intro 2253
gen 2254
mp 1897 1900 2255
intro 2256
dne 2257
mp 395 1894 2258
intro 2259
mp 494 974 2260
intro 2261
gen 2262
mp 1749 1893 2263
intro 2264
dne 2265
mp 398 974 2266
intro 2267
gen 2268
mp 920 974 2269
intro 2270
dne 2271
intro 2272
intro 2273
gen 2274
mp 924 1746 2275
intro 2276
mp 927 1652 2277
intro 2278
mp 930 974 2279
intro 2280
= 1 5
= 871 594
imp 2283 89
imp 869 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 865 2289
imp 2290 89
imp 861 2291
imp 2292 89
= 871 1233
imp 2294 89
imp 869 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 865 2300
imp 2301 89
imp 861 2302
imp 2303 89
imp 2304 201
spec 884 536 974
spec 2305 1 2306
imp 201 334
+ 1187 1
= 2309 1233
imp 2310 89
imp 344 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 264 2316
imp 2317 89
imp 2308 2318
imp 2319 89
subst 2320 5 0 974 974
mp 2293 2307 2321
refl 1
law 2323
subst 2282 1 0 2322 2324
= 316 0
imp 2326 89
all 2327
imp 2328 89
= 48 5
imp 2330 89
all 2331
imp 2332 89
imp 917 2333
imp 921 2334
all 2335
imp 2336 89
imp 2329 2337
imp 2338 89
= 469 0
imp 2340 89
all 2341
imp 2342 89
spec 102 122 974
mp 2343 974 2344
spec 102 17 974
mp 2329 974 2346
imp 1015 917
imp 1524 2348
all 1158
spec 700 17 974
spec 2350 137 2351
spec 2349 1 2352
mp 720 974 974
intro 2354
intro 2355
mp 737 974 2356
intro 2357
dne 2358
mp 720 2353 2359
mp 921 2360 974
subst 249 17 0 974 2361
intro 2362
intro 2363
gen 2364
mp 2336 2347 2365
intro 2366
mp 2339 2345 2367
intro 2368
subst 1258 0 1 2325 2369
mp 930 974 2370
intro 2371
mp 1397 2281 2372
intro 2373
dne 2374
intro 2375
intro 2376
gen 2377
gen 2378
gen 2379
gen 2380
mp 936 1396 2381
intro 2382
mp 861 974 974
intro 2384
intro 2385
mp 881 974 2386
intro 2387
dne 2388
refl 0
law 2390
mp 860 2389 2391
intro 2392
gen 2393
gen 2394
mp 885 2383 2395
intro 2396
= 158 17
imp 647 89
= 156 1
= 156 469
imp 647 201
= 604 122
imp 2403 89
imp 603 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 653 2409
imp 2410 89
imp 2402 2411
imp 2412 89
imp 647 334
= 157 122
imp 2415 89
imp 603 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 653 2421
imp 2422 89
imp 2414 2423
imp 2424 89
imp 1468 309
+ 1581 1
= 2427 137
imp 2428 89
imp 1477 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 1473 2434
imp 2435 89
imp 2426 2436
imp 2437 89
= 1478 137
imp 2439 89
imp 1477 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 1473 2445
imp 2446 89
imp 1469 2447
imp 2448 89
imp 2449 610
imp 2438 2450
imp 1492 334
+ 1419 1
= 2453 433
imp 2454 89
imp 1501 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 1497 2460
imp 2461 89
imp 2452 2462
imp 2463 89
= 1503 433
imp 2465 89
imp 1501 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 1497 2471
imp 2472 89
imp 1493 2473
imp 2474 89
imp 2475 114
imp 2464 2476
all 2477
= 537 725
imp 2479 89
imp 535 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 315 2485
imp 2486 89
imp 531 2487
imp 2488 89
= 826 725
imp 2490 89
imp 535 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 315 2496
imp 2497 89
imp 825 2498
imp 2499 89
imp 2500 114
imp 2489 2501
all 2502
all 2503
spec 842 17 974
spec 2504 122 2505
spec 2478 5 2506
spec 2451 1 2507
mp 2425 2508 974
+ 316 0
= 2510 17
imp 2511 89
imp 653 2512
imp 2513 89
imp 1468 334
+ 1663 1
= 2516 137
imp 2517 89
imp 1477 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 1473 2523
imp 2524 89
imp 2515 2525
imp 2526 89
imp 2406 2527
imp 2442 2464
all 2529
= 295 433
imp 2531 89
imp 294 2532
imp 2533 89
imp 2534 2489
all 2535
all 2536
spec 552 17 974
spec 2537 122 2538
spec 2530 1 2539
spec 2528 0 2540
= 0 122
imp 2542 89
= 2 137
imp 2544 89
all 2545
imp 2546 89
= 0 1
imp 2548 89
imp 2549 264
imp 112 2550
spec 220 0 974
spec 2551 122 2552
spec 112 122 974
mp 2547 2553 2554
subst 201 0 122 974 2391
mp 647 974 2556
intro 2557
mp 2543 2555 2558
mp 653 974 2559
+ 467 0
= 2561 1
= 1 467
spec 1442 1 1443
refl 316
law 2565
subst 2563 316 1191 2564 2566
+ 1191 0
add0 1191
law 2569
+ 1 0
= 2561 2571
refl 2510
law 2573
subst 2572 316 1191 2564 2574
subst 2562 2568 1191 2570 2575
subst 2562 1191 316 2567 2576
subst 2562 316 17 974 2577
mp 2511 2560 2578
intro 2579
mp 2514 2541 2580
mp 2413 2509 2581
refl 158
law 2583
subst 2401 5 1 2582 2584
subst 2400 316 17 974 2585
mp 2398 974 2586
intro 2587
* 0 17
= 2589 1
= 870 1
= 870 64
refl 122
law 2593
subst 979 122 0 974 2594
refl 48
law 2596
subst 2592 0 122 2595 2597
subst 2591 316 17 974 2598
= 1 870
spec 49 1 974
subst 2600 48 0 2601 2597
spec 49 5 974
subst 2590 0 48 2602 2603
subst 2590 48 17 2599 2604
= 156 2083
subst 2606 122 0 974 2584
subst 2400 870 17 2605 2607
mp 2398 974 2608
intro 2609
mp 2399 2588 2610
intro 2611
dne 2612
mp 2398 974 2613
intro 2614
gen 2615
mp 397 974 2616
intro 2617
dne 2618
intro 2619
intro 2620
gen 2621
gen 2622
gen 2623
mp 859 2397 2624
intro 2625
mp 545 974 974
intro 2627
intro 2628
mp 547 974 2629
intro 2630
dne 2631
= 0 17
imp 2633 89
= 2 122
imp 2635 89
all 2636
imp 2637 89
spec 2551 17 2552
spec 112 17 974
mp 2638 2639 2640
subst 201 0 17 974 2391
mp 309 974 2642
intro 2643
mp 2634 2641 2644
mp 315 2632 2645
= 157 433
imp 2647 89
imp 603 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 653 2653
imp 2654 89
imp 2414 2655
mp 2654 974 974
intro 2657
intro 2658
mp 2656 974 2659
intro 2660
dne 2661
mp 653 2662 2559
= 122 17
imp 2664 197
= 179 433
imp 2666 89
all 2667
imp 2668 89
+ 594 5
= 2670 433
imp 2671 89
imp 2669 2672
imp 2673 89
= 589 725
imp 2675 89
all 2676
imp 2677 89
+ 1233 17
= 2679 725
imp 2680 89
imp 2678 2681
imp 2682 89
= 2427 725
imp 2684 89
imp 1477 2685
imp 2686 89
= 137 122
imp 2688 611
imp 2689 89
imp 2687 2690
imp 2683 2691
= 568 1284
imp 2693 89
all 2694
imp 2695 89
+ 1298 122
= 2697 1284
imp 2698 89
imp 2696 2699
imp 2700 89
= 1503 1284
imp 2702 89
imp 1501 2703
imp 2704 89
= 433 5
= 122 1
imp 2707 89
imp 2706 2708
imp 2709 89
imp 2705 2710
imp 2701 2711
all 2712
= 589 1331
imp 2714 89
all 2715
imp 2716 89
+ 1463 17
= 2718 1331
imp 2719 89
imp 2717 2720
imp 2721 89
= 2124 1331
imp 2723 89
imp 2123 2724
imp 2725 89
= 725 5
imp 2727 611
imp 2728 89
imp 2726 2729
imp 2722 2730
all 2731
all 2732
= 589 1793
imp 2734 89
all 2735
imp 2736 89
+ 1928 17
= 2738 1793
imp 2739 89
imp 2737 2740
imp 2741 89
= 2152 1793
imp 2743 89
imp 2151 2744
imp 2745 89
imp 2746 613
imp 2742 2747
all 2748
all 2749
all 2750
= 595 1824
imp 2752 89
imp 593 2753
imp 2754 89
= 604 1824
imp 2756 89
imp 603 2757
imp 2758 89
imp 2759 613
imp 2755 2760
all 2761
all 2762
all 2763
all 2764
spec 620 433 974
spec 2765 137 2766
spec 2751 122 2767
spec 2733 5 2768
spec 2713 17 2769
spec 2692 1 2770
mp 2674 2771 974
mp 2650 2772 974
mp 2664 974 974
intro 2774
intro 2775
mp 2665 2773 2776
intro 2777
dne 2778
intro 2779
mp 2647 974 974
intro 2781
intro 2782
mp 2649 974 2783
intro 2784
dne 2785
mp 2647 2780 2786
intro 2787
mp 603 974 974
intro 2789
intro 2790
mp 2649 974 2791
intro 2792
dne 2793
mp 603 2788 2794
intro 2795
mp 2650 2796 974
mp 2664 974 2797
intro 2798
gen 2799
mp 2652 2663 2800
intro 2801
dne 2802
intro 2803
mp 538 974 974
intro 2805
intro 2806
mp 540 974 2807
intro 2808
dne 2809
mp 538 2804 2810
intro 2811
mp 535 974 974
intro 2813
intro 2814
mp 540 974 2815
intro 2816
dne 2817
mp 535 2812 2818
intro 2819
mp 541 2820 974
mp 37 974 2821
intro 2822
gen 2823
mp 543 2646 2824
intro 2825
dne 2826
mp 114 974 2827
intro 2828
mp 825 974 974
intro 2830
intro 2831
mp 836 974 2832
intro 2833
dne 2834
mp 309 2835 974
subst 2282 1 0 2836 2324
mp 531 974 974
intro 2838
intro 2839
mp 547 974 2840
intro 2841
dne 2842
mp 309 2843 974
subst 610 0 1 2837 2844
mp 114 974 2845
intro 2846
mp 711 2829 2847
intro 2848
dne 2849
intro 2850
intro 2851
gen 2852
gen 2853
gen 2854
gen 2855
mp 843 2626 2856
intro 2857
imp 753 249
imp 249 753
imp 2860 89
imp 2859 2861
= 59 1690
imp 2863 89
all 2864
imp 2865 89
imp 2866 368
imp 368 2866
imp 2868 89
imp 2867 2869
imp 2870 89
imp 1110 2871
imp 1114 372
imp 372 1114
imp 2874 89
imp 2873 2875
imp 2876 89
imp 799 2877
all 2878
spec 811 5 974
spec 2879 17 2880
spec 2872 1 2881
mp 815 2882 974
mp 2859 974 974
intro 2884
intro 2885
mp 2862 2883 2886
intro 2887
dne 2888
subst 429 69 1187 1194 974
mp 753 2889 2890
intro 2891
mp 816 974 2892
= 70 158
imp 2894 89
all 2895
imp 2896 89
imp 893 2897
spec 795 1 974
spec 794 5 2899
spec 2898 17 2900
mp 249 2901 974
subst 429 1187 69 1195 2902
intro 2903
mp 817 2893 2904
intro 2905
intro 2906
gen 2907
gen 2908
gen 2909
mp 824 2858 2910
intro 2911
* 17 51
spec 53 17 974
= 59 158
imp 2915 89
all 2916
imp 2917 89
imp 368 776
imp 249 2919
all 2920
imp 2921 89
imp 772 2922
imp 2923 89
imp 2924 89
imp 97 2925
imp 2926 89
= 55 122
imp 2928 89
all 2929
imp 2930 89
imp 372 776
imp 368 2932
all 2933
imp 2934 89
imp 2931 2935
imp 2936 89
imp 2937 89
imp 772 2938
imp 2939 89
= 59 594
imp 2941 89
all 2942
imp 2943 89
* 137 51
= 59 2945
imp 2946 89
all 2947
imp 2948 89
imp 2944 2949
imp 1114 2950
imp 2940 2951
= 55 137
imp 2953 89
all 2954
imp 2955 89
imp 507 776
imp 372 2957
all 2958
imp 2959 89
imp 2956 2960
imp 2961 89
imp 2962 89
imp 2931 2963
imp 2964 89
= 59 2913
imp 2966 89
all 2967
imp 2968 89
imp 748 2969
imp 753 2970
imp 2965 2971
all 2972
imp 729 372
imp 507 2974
all 2975
imp 2976 89
imp 720 2977
imp 2978 89
imp 2979 89
imp 724 2980
imp 2981 89
imp 743 753
imp 748 2983
imp 2982 2984
all 2985
all 2986
spec 760 1 974
spec 759 5 2988
spec 2987 51 2989
spec 2973 17 2990
spec 2952 1 2991
spec 787 1 974
spec 786 5 2993
mp 799 2994 974
mp 2927 2992 2995
= 2083 70
spec 2916 17 974
= 1 158
spec 1192 1 1193
refl 70
law 3001
subst 2999 70 2083 3000 3002
mp 2997 2998 3003
intro 3004
mp 2918 2996 3005
mp 803 3006 974
subst 429 2913 17 2914 3007
intro 3008
mp 804 974 3009
= 70 467
imp 3011 89
all 3012
imp 3013 89
imp 889 3014
spec 794 17 2899
spec 3015 5 3016
mp 368 3017 974
intro 3018
mp 805 3010 3019
intro 3020
intro 3021
gen 3022
gen 3023
gen 3024
mp 812 2912 3025
intro 3026
* 122 64
= 3028 69
spec 1154 64 974
* 137 1187
= 3031 1
* 316 5
* 467 17
= 3034 2083
refl 3033
law 3036
subst 3035 316 17 974 3037
= 1 3034
* 434 1
* 433 59
= 3040 3041
all 3042
spec 86 122 974
spec 3043 1 3044
spec 1959 5 3045
subst 3039 3033 3028 3046 3037
subst 3032 3033 69 3038 3047
mp 3029 3030 3048
intro 3049
mp 1156 974 3050
intro 3051
gen 3052
mp 397 974 3053
intro 3054
dne 3055
intro 3056
gen 3057
gen 3058
gen 3059
mp 796 3027 3060
intro 3061
spec 97 5 974
mp 772 974 3063
spec 97 1 974
mp 97 974 3065
spec 763 1 974
spec 762 51 3067
spec 1106 1 974
mp 368 3069 974
mp 249 3070 974
mp 765 3068 3071
intro 3072
intro 3073
gen 3074
mp 779 3066 3075
intro 3076
mp 782 3064 3077
intro 3078
intro 3079
gen 3080
gen 3081
mp 788 3062 3082
intro 3083
spec 92 5 974
subst 406 5 1 974 3085
intro 3086
gen 3087
gen 3088
mp 764 3084 3089
intro 3090
= 59 1924
imp 3092 89
all 3093
imp 3094 89
= 59 1574
imp 3096 89
all 3097
imp 3098 89
* 137 1284
= 59 3100
imp 3101 89
all 3102
imp 3103 89
* 137 725
= 59 3105
imp 3106 89
all 3107
imp 3108 89
imp 3109 249
imp 3104 3110
all 3111
imp 3112 89
imp 3099 3113
imp 3114 89
imp 3115 89
imp 3095 3116
imp 3117 89
imp 3118 89
all 3119
* 433 1331
= 59 3121
imp 3122 89
all 3123
imp 3124 89
imp 3125 373
all 3126
imp 3127 89
imp 249 3128
imp 3129 89
imp 3130 89
imp 3104 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
spec 695 1702 974
spec 3136 1577 3137
= 70 1690
imp 3139 89
all 3140
imp 3141 89
= 316 1574
imp 3143 89
all 3144
imp 3145 89
= 316 1924
imp 3147 89
all 3148
imp 3149 89
mp 3115 974 974
intro 3151
intro 3152
mp 3117 974 3153
intro 3154
dne 3155
mp 3112 974 974
intro 3157
intro 3158
mp 3114 3156 3159
intro 3160
dne 3161
spec 3111 17 3162
= 739 739
spec 3148 433 974
refl 739
law 3166
mp 3164 3165 3167
intro 3168
mp 3150 3163 3169
= 744 744
spec 3144 137 974
refl 744
law 3173
mp 3171 3172 3174
intro 3175
mp 3146 3170 3176
= 316 2201
imp 3178 89
all 3179
imp 3180 89
= 70 2201
imp 3182 89
all 3183
imp 3184 89
imp 406 917
imp 494 3186
spec 2350 5 2351
spec 3187 1690 3188
= 316 3105
imp 3190 89
all 3191
imp 3192 89
= 316 3100
imp 3194 89
all 3195
imp 3196 89
= 59 1934
imp 3198 89
all 3199
imp 3200 89
imp 3201 368
imp 3125 3202
= 70 3105
imp 3204 89
all 3205
imp 3206 89
all 3203
imp 3208 89
imp 3207 3209
= 70 3100
imp 3211 89
all 3212
imp 3213 89
imp 3210 89
imp 3215 89
imp 3214 3216
mp 3215 974 974
intro 3218
intro 3219
mp 3217 974 3220
intro 3221
dne 3222
mp 3208 974 974
intro 3224
intro 3225
mp 3210 3223 3226
intro 3227
dne 3228
spec 3203 17 3229
mp 3197 3230 974
mp 3193 3231 974
mp 398 3189 3232
= 59 2205
imp 3234 89
all 3235
imp 3236 89
= 1677 434
imp 3238 89
all 3239
imp 3240 89
imp 429 3241
= 1433 1502
imp 3243 89
all 3244
imp 3245 89
imp 429 3246
all 3247
spec 709 122 974
spec 3248 1 3249
spec 3242 137 3250
mp 1769 974 974
intro 3252
intro 3253
mp 1771 974 3254
intro 3255
dne 3256
mp 1766 974 974
intro 3258
intro 3259
mp 1768 3257 3260
intro 3261
dne 3262
spec 1765 1 3263
= 1957 3100
imp 3265 89
all 3266
imp 3267 89
imp 3241 429
imp 1898 3269
imp 1492 89
imp 3246 429
imp 3271 3272
all 3273
spec 715 122 974
spec 3274 1 3275
spec 3270 725 3276
mp 2399 3277 974
subst 2563 316 5 974 2566
mp 3214 974 974
intro 3280
intro 3281
mp 3217 974 3282
intro 3283
dne 3284
subst 3125 5 316 3279 3285
mp 3268 3278 3286
mp 1288 3264 3287
= 1957 3105
imp 3289 89
all 3290
imp 3291 89
spec 3270 433 3276
mp 2399 3293 974
mp 3207 974 974
intro 3295
intro 3296
mp 3210 3223 3297
intro 3298
dne 3299
subst 3201 5 316 3279 3300
mp 3292 3294 3301
mp 729 3288 3302
mp 507 3251 3303
subst 3237 316 5 974 3304
mp 3185 3233 3305
mp 3181 974 3306
intro 3307
gen 3308
mp 405 3177 3309
intro 3310
dne 3311
mp 3142 974 3312
intro 3313
gen 3314
mp 3120 3138 3315
intro 3316
dne 3317
mp 753 974 3318
intro 3319
= 1 749
= 1191 0
refl 5
law 3323
subst 335 5 0 974 3324
spec 49 17 974
subst 3322 0 5 3325 3326
refl 1187
law 3328
subst 3321 1187 0 3327 3329
spec 102 1 974
subst 429 0 1187 3330 3331
mp 753 974 3332
intro 3333
mp 1397 3320 3334
intro 3335
dne 3336
intro 3337
intro 3338
intro 3339
gen 3340
gen 3341
gen 3342
gen 3343
gen 3344
mp 761 3091 3345
intro 3346
spec 396 1 974
= 137 203
imp 3349 89
all 3350
spec 208 122 974
mp 2399 3352 974
* 158 203
= 3354 230
* 156 203
= 3356 1421
= 156 122
imp 3357 3358
* 1581 203
= 3360 231
= 1581 5
imp 3361 3362
all 3363
spec 239 158 974
spec 3364 17 3365
spec 3359 1 3366
* 156 1
= 3368 316
* 594 5
* 1233 17
= 3371 1
spec 1709 17 1710
subst 3372 156 744 3373 974
= 1 3371
* 1690 5
* 2201 17
= 3377 1
* 122 1702
* 137 739
= 3380 1
* 137 70
= 3368 3382
spec 3043 5 3044
spec 3383 137 3384
subst 1692 1681 3379 3385 1687
subst 3381 1681 1693 1699 3386
subst 3381 1693 1691 1698 3387
* 122 467
* 137 1663
= 3390 469
refl 3389
law 3392
subst 3391 467 1702 1722 3393
* 2201 1
* 137 436
= 3395 3396
spec 3043 137 3044
spec 3397 5 3398
subst 3378 3389 3379 3394 3399
subst 3378 3379 1691 3388 3400
= 3371 2083
refl 3370
law 3403
subst 3402 594 1690 1711 3404
subst 3372 3376 1691 3401 3405
subst 3375 3370 1691 3406 3404
subst 1683 1691 3370 3407 1700
subst 1683 3370 744 3374 3408
subst 3369 137 203 974 3409
mp 3355 3367 3410
mp 2398 974 3411
intro 3412
gen 3413
mp 3351 3353 3414
intro 3415
dne 3416
mp 426 3348 3417
intro 3418
mp 398 974 3419
intro 3420
gen 3421
mp 705 974 3422
intro 3423
dne 3424
intro 3425
intro 3426
gen 3427
gen 3428
gen 3429
mp 716 3347 3430
intro 3431
* 594 1
= 3433 156
imp 3434 89
all 3435
imp 3436 89
spec 3435 1 974
= 3370 1
* 122 70
* 137 158
= 3441 469
refl 3440
law 3443
subst 3442 70 5 974 3444
* 1 749
= 1 3441
= 3441 1
* 122 2083
* 137 1577
= 3450 1
* 1 536
= 1706 59
refl 3452
law 3454
subst 3453 536 749 1444 3455
* 1191 17
* 1702 1
* 5 469
= 3458 3459
spec 86 1 974
spec 85 122 3461
spec 3460 17 3462
* 316 17
= 1723 1191
refl 3464
law 3466
subst 3465 316 1191 2564 3467
= 1 1723
spec 1959 17 3045
subst 3469 3464 3449 3470 3467
subst 3451 3464 3457 3468 3471
subst 3451 3457 3452 3463 3472
subst 3451 3452 3446 3456 3473
subst 3442 70 2083 3000 3444
subst 3448 3449 3446 3474 3475
subst 3447 3440 3446 3476 3444
* 749 1
= 3376 1
* 17 1191
= 3379 1
* 2083 122
* 1577 1
* 5 316
= 3483 3484
spec 85 17 3461
spec 3485 122 3486
* 70 122
= 1681 1441
refl 3488
law 3490
subst 3489 70 2083 3000 3491
= 1 1681
spec 1960 1 1961
spec 1601 122 3494
subst 3493 3488 3480 3495 3491
subst 3481 3488 3482 3492 3496
subst 3481 3482 3446 3487 3497
* 17 316
= 3389 316
refl 3499
law 3501
subst 3500 316 1191 2564 3502
* 1690 1
* 122 469
= 3504 3505
spec 1960 122 1961
spec 3506 1 3507
subst 3479 3499 3480 3503 3508
subst 3479 3480 3446 3498 3509
= 3370 64
refl 702
law 3512
subst 3511 536 749 1444 3513
subst 3439 3478 3446 3510 3514
subst 3439 3446 3440 3477 3515
subst 3439 3440 158 3445 3516
mp 703 3438 3517
intro 3518
mp 3437 974 3519
intro 3520
gen 3521
mp 428 974 3522
intro 3523
dne 3524
intro 3525
gen 3526
gen 3527
gen 3528
mp 710 3432 3529
intro 3530
= 1958 17
spec 1039 59 974
* 433 69
= 3534 1
* 1663 5
= 3536 1
= 3536 64
refl 1957
law 3539
subst 3538 467 122 974 3540
subst 3537 316 17 974 3541
= 1 3536
spec 2220 1 2226
subst 3543 1957 1958 3544 3540
subst 3535 1957 17 3542 3545
mp 3532 3533 3546
intro 3547
mp 1041 974 3548
intro 3549
gen 3550
mp 397 974 3551
intro 3552
dne 3553
mp 1037 974 3554
intro 3555
gen 3556
mp 397 974 3557
intro 3558
dne 3559
intro 3560
intro 3561
gen 3562
gen 3563
gen 3564
mp 701 3531 3565
intro 3566
= 25 17
imp 3568 89
all 3569
imp 3570 89
= 123 122
imp 3572 89
all 3573
imp 3574 89
imp 3575 1225
= 25 137
imp 3577 89
all 3578
imp 3579 89
imp 3580 690
all 3581
spec 693 5 974
spec 3582 5 3583
spec 3576 1 3584
spec 107 5 974
mp 3571 3585 3586
gen 3587
gen 3588
mp 696 3567 3589
intro 3590
= 25 272
imp 3592 89
all 3593
imp 3594 89
imp 3595 690
all 3596
all 3597
imp 693 3598
all 3599
= 25 0
imp 3601 89
all 3602
imp 3603 89
imp 3604 690
all 3605
all 3606
ind 693
imp 368 250
all 3609
imp 3610 89
imp 92 3611
imp 3612 89
imp 3613 89
imp 249 3614
imp 3615 89
spec 688 1 974
= 70 17
imp 3618 89
all 3619
imp 3620 89
imp 368 368
imp 249 3622
all 3623
imp 3624 89
imp 3621 3625
imp 3626 89
imp 3627 89
imp 429 3628
imp 3629 89
spec 244 5 974
mp 3604 3631 974
subst 335 5 0 3632 3324
spec 258 1 974
subst 3630 0 5 3633 3634
mp 3616 3617 3635
intro 3636
intro 3637
gen 3638
gen 3639
mp 3607 3608 3640
imp 309 2282
= 317 17
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
imp 294 3647
imp 3648 89
imp 315 3649
imp 3650 89
imp 3642 3651
imp 3652 89
imp 3653 89
all 3654
spec 360 1 974
spec 359 5 3656
imp 677 89
all 3658
imp 3659 89
imp 524 89
all 3661
= 8 137
imp 3663 89
all 3664
imp 3665 89
= 25 433
imp 3667 89
all 3668
imp 3669 89
imp 3670 690
= 25 725
imp 3672 89
all 3673
imp 3674 89
imp 3675 690
all 3676
spec 3677 1 974
spec 3671 17 3678
= 7 567
imp 3680 89
all 3681
imp 3682 89
spec 363 1 974
spec 362 122 3684
= 123 567
imp 3686 89
all 3687
imp 3688 89
= 138 5
imp 3690 89
all 3691
imp 3692 89
imp 3693 196
imp 657 3694
= 589 17
imp 3696 89
all 3697
imp 3698 89
= 589 5
imp 3700 89
all 3701
imp 3702 89
imp 118 3703
imp 3699 3704
all 3705
spec 135 203 974
spec 3706 17 3707
spec 3695 272 3708
mp 3650 974 974
intro 3710
intro 3711
mp 3652 974 3712
intro 3713
dne 3714
mp 315 3715 2645
mp 294 974 974
intro 3717
intro 3718
mp 3648 3716 3719
intro 3720
dne 3721
mp 294 3709 3722
mp 3689 3723 974
mp 3683 3685 3724
mp 3666 3679 3725
imp 729 508
all 3727
imp 3728 89
imp 372 3729
imp 3730 89
imp 3731 89
imp 507 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
spec 3735 1 974
= 17 122
imp 1468 3739
+ 436 122
= 3741 137
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
imp 593 3746
imp 3747 89
imp 1473 3748
imp 3749 89
imp 3740 3750
imp 3751 89
imp 729 249
imp 372 3753
all 3754
imp 3755 89
imp 507 3756
imp 3757 89
imp 3758 89
imp 368 3759
imp 3760 89
imp 3761 3734
imp 3752 3762
= 5 137
imp 1492 3764
= 179 725
imp 3766 89
all 3767
imp 3768 89
+ 1011 17
= 3770 433
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
imp 3769 3775
imp 3776 89
imp 1497 3777
imp 3778 89
imp 3765 3779
imp 3780 89
imp 1288 249
imp 368 3782
all 3783
imp 3784 89
imp 729 3785
imp 3786 89
imp 3787 89
imp 249 3788
imp 3789 89
imp 1288 3753
all 3791
imp 3792 89
imp 507 3793
imp 3794 89
imp 3795 89
imp 729 3796
imp 3797 89
imp 3790 3798
imp 3781 3799
all 3800
imp 2114 648
= 179 1284
imp 3803 89
all 3804
imp 3805 89
+ 1310 17
= 3807 122
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
imp 3806 3812
imp 3813 89
imp 2119 3814
imp 3815 89
imp 3802 3816
imp 3817 89
imp 1335 249
imp 368 3819
all 3820
imp 3821 89
imp 1288 3822
imp 3823 89
imp 3824 89
imp 249 3825
imp 3826 89
imp 1335 382
all 3828
imp 3829 89
imp 368 3830
imp 3831 89
imp 3832 89
imp 1288 3833
imp 3834 89
imp 3827 3835
imp 3818 3836
all 3837
all 3838
spec 682 122 974
spec 3839 17 3840
spec 3801 5 3841
spec 3763 1 3842
mp 669 3843 974
mp 524 3844 974
mp 677 3738 3845
intro 3846
mp 3737 974 3847
intro 3848
gen 3849
mp 3662 3726 3850
intro 3851
dne 3852
mp 3660 974 3853
intro 3854
gen 3855
mp 3655 3657 3856
intro 3857
dne 3858
mp 690 974 3859
intro 3860
subst 3630 0 5 3325 3634
mp 3616 3617 3862
intro 3863
mp 690 974 3864
intro 3865
mp 1397 3861 3866
intro 3867
dne 3868
intro 3869
gen 3870
gen 3871
intro 3872
gen 3873
mp 3600 3641 3874
mp 694 3591 3875
intro 3876
imp 507 3753
all 3878
imp 3879 89
imp 507 3880
imp 3881 89
imp 3882 89
imp 372 3883
imp 3884 89
imp 3885 3734
imp 729 373
all 3887
imp 3888 89
imp 249 3889
imp 3890 89
imp 3891 89
imp 507 3892
imp 3893 89
imp 368 3753
all 3895
imp 3896 89
imp 507 3897
imp 3898 89
imp 3899 89
imp 249 3900
imp 3901 89
imp 3894 3902
all 3903
spec 393 17 974
spec 3904 122 3905
spec 3886 1 3906
+ 137 436
= 445 3908
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
+ 137 1502
+ 433 1011
= 3916 3917
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3761 3885
imp 3924 3925
+ 433 1529
+ 122 1310
= 3927 3928
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 507 3782
all 3936
imp 3937 89
imp 729 3938
imp 3939 89
imp 3940 89
imp 372 3941
imp 3942 89
imp 3943 3790
imp 3935 3944
all 3945
+ 137 2059
+ 122 1356
= 3947 3948
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 372 3819
all 3956
imp 3957 89
imp 1288 3958
imp 3959 89
imp 3960 89
imp 368 3961
imp 3962 89
imp 3963 3827
imp 3955 3964
all 3965
all 3966
spec 529 122 974
spec 3967 5 3968
spec 3946 17 3969
spec 3926 1 3970
imp 1468 310
+ 436 5
= 3973 137
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 603 3978
imp 3979 89
imp 1473 3980
imp 3981 89
imp 3972 3982
imp 3983 89
+ 17 1502
= 3985 3917
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3984 3992
imp 334 979
= 345 433
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
imp 344 3999
imp 4000 89
imp 340 4001
imp 4002 89
imp 3994 4003
imp 4004 89
+ 725 316
= 417 4006
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4005 4013
all 4014
spec 645 17 974
spec 4015 122 4016
spec 3993 5 4017
mp 669 4018 974
mp 3915 3971 4019
mp 524 4020 974
mp 516 3907 4021
intro 4022
intro 4023
gen 4024
gen 4025
gen 4026
gen 4027
mp 683 3877 4028
intro 4029
imp 837 89
all 4031
imp 2534 89
all 4033
imp 4034 89
imp 340 4035
imp 4036 89
imp 554 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
spec 562 17 974
spec 4042 5 4043
+ 433 469
= 468 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
spec 4050 1 974
+ 5 70
* 17 0
+ 122 4055
= 4054 4056
spec 637 0 974
= 417 1
+ 158 17
= 4060 1
* 122 0
+ 137 4062
= 1 4063
= 4063 1
+ 122 0
add0 122
law 4067
= 4063 138
mul0 17
law 4070
refl 4056
law 4072
subst 4069 4055 0 4071 4073
subst 4065 4066 122 4068 4074
subst 4064 4056 122 4075 4073
= 5 122
imp 309 4077
= 179 122
imp 4079 89
all 4080
imp 4081 89
+ 316 17
= 4083 137
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
imp 4082 4088
imp 4089 89
imp 315 4090
imp 4091 89
imp 4078 4092
imp 4093 89
imp 2656 89
imp 647 979
+ 469 5
= 4097 433
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
imp 535 4102
imp 4103 89
imp 653 4104
imp 4105 89
imp 4096 4106
imp 4107 89
imp 4108 827
imp 4095 4109
= 2516 725
imp 4111 89
imp 1477 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 1473 4117
imp 4118 89
imp 2515 4119
imp 4120 89
imp 1468 1004
= 3973 725
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
imp 603 4127
imp 4128 89
imp 1473 4129
imp 4130 89
imp 4122 4131
imp 4132 89
imp 4133 605
imp 4121 4134
all 4135
= 537 1284
imp 4137 89
imp 535 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 315 4143
imp 4144 89
imp 531 4145
imp 4146 89
= 1 725
imp 309 4148
= 317 1284
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
imp 294 4154
imp 4155 89
imp 315 4156
imp 4157 89
imp 4149 4158
imp 4159 89
= 295 725
imp 4160 4161
imp 4147 4162
all 4163
all 4164
spec 633 122 974
spec 4165 17 4166
spec 4136 1 4167
spec 4110 5 4168
mp 837 4169 974
mp 4094 4170 974
subst 4061 122 4056 4076 4171
+ 2083 5
= 1 4060
= 4060 42
refl 345
law 4176
subst 4175 70 2083 3000 4177
subst 4174 345 4173 4178 4177
+ 5 2083
= 25 42
spec 15 5 974
spec 4181 2083 4182
= 417 25
refl 4054
law 4185
subst 4184 70 2083 3000 4186
subst 4059 4180 4173 4183 4187
subst 4059 4173 345 4179 4188
subst 4059 345 4056 4172 4189
mp 4057 4058 4190
intro 4191
mp 639 4053 4192
intro 4193
mp 4052 974 4194
intro 4195
gen 4196
mp 4032 4044 4197
intro 4198
dne 4199
intro 4200
gen 4201
gen 4202
gen 4203
mp 646 4030 4204
intro 4205
= 1447 433
imp 4207 89
imp 603 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 653 4213
imp 4214 89
imp 1446 4215
imp 4216 89
imp 4108 541
imp 4217 4218
imp 653 4219
imp 4133 608
imp 4121 4221
imp 1473 4222
all 4223
imp 4161 89
imp 294 4225
imp 4226 89
imp 4160 4227
imp 4147 4228
imp 315 4229
all 4230
all 4231
spec 627 122 974
spec 4232 17 4233
spec 4224 5 4234
spec 4220 1 4235
mp 315 4236 2645
mp 548 4237 974
mp 328 4238 974
mp 296 974 974
intro 4240
intro 4241
mp 298 4239 4242
intro 4243
dne 4244
mp 296 974 4245
intro 4246
+ 536 5
= 4248 1
mp 311 974 974
intro 4250
intro 4251
mp 327 974 4252
intro 4253
dne 4254
mp 309 4255 974
spec 3 1 974
= 4248 13
= 536 1
= 536 2083
subst 4260 17 0 974 1183
subst 4259 870 0 2603 4261
refl 295
law 4263
subst 4258 69 0 4262 4264
subst 4249 2 1 4257 4265
subst 4249 1 122 4256 4266
mp 296 974 4267
intro 4268
mp 711 4247 4269
intro 4270
dne 4271
intro 4272
intro 4273
gen 4274
gen 4275
gen 4276
gen 4277
mp 634 4206 4278
intro 4279
mp 315 2632 974
= 4248 137
imp 4282 89
imp 657 4283
imp 4284 89
= 658 433
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
imp 657 4290
imp 4291 89
imp 593 4287
imp 4293 89
+ 1233 1
= 4295 725
imp 4296 89
imp 1477 4297
imp 4298 89
imp 648 89
imp 2707 4300
= 1478 725
imp 4302 89
imp 1477 4303
imp 4304 89
= 137 5
imp 4306 611
imp 4307 89
imp 4305 4308
imp 2683 4309
spec 2713 1 2769
spec 4310 17 4311
mp 2674 4312 974
mp 4294 4313 974
mp 648 974 974
intro 4315
intro 4316
mp 4301 4314 4317
intro 4318
dne 4319
subst 4299 5 17 4320 974
intro 4321
mp 593 974 974
mp 4286 4323 974
intro 4324
mp 4294 4322 4325
mp 599 974 4326
intro 4327
gen 4328
mp 4288 974 4329
intro 4330
dne 4331
intro 4332
mp 4289 974 974
intro 4334
intro 4335
mp 4291 974 4336
intro 4337
dne 4338
mp 4289 4333 4339
intro 4340
mp 657 974 974
intro 4342
intro 4343
mp 4291 974 4344
intro 4345
dne 4346
mp 657 4341 4347
intro 4348
imp 647 3764
imp 653 4292
imp 4351 89
imp 4350 4352
mp 4351 974 974
intro 4354
intro 4355
mp 4353 974 4356
intro 4357
dne 4358
mp 653 4359 974
mp 4292 4349 4360
intro 4361
mp 538 4362 2810
intro 4363
mp 535 4364 2818
intro 4365
mp 541 4366 974
mp 4285 974 4367
intro 4368
gen 4369
mp 543 4281 4370
intro 4371
dne 4372
intro 4373
intro 4374
intro 4375
gen 4376
gen 4377
gen 4378
gen 4379
mp 628 4280 4380
intro 4381
spec 265 137 974
= 260 272
imp 4384 89
all 4385
imp 4386 89
= 260 567
imp 4388 89
all 4389
imp 4390 89
= 568 5
imp 4392 89
all 4393
imp 4394 89
imp 4395 264
imp 4391 4396
imp 118 264
imp 340 4398
all 4399
spec 135 51 974
spec 4400 178 4401
spec 4397 137 4402
imp 112 270
spec 185 0 974
spec 4404 17 4405
mp 2638 4406 2640
mp 4387 4403 4407
intro 4323
intro 4409
mp 598 974 4410
intro 4411
dne 4412
mp 593 4408 4413
mp 1473 4383 4414
= 137 17
imp 609 89
imp 4416 4417
imp 4418 89
= 568 6
imp 4420 89
all 4421
imp 4422 89
* 203 137
+ 4424 122
= 4425 725
imp 4426 89
imp 4423 4427
imp 4428 89
* 203 17
+ 4430 5
= 4431 725
imp 4432 89
imp 183 4433
imp 4434 89
= 123 433
imp 4436 89
all 4437
imp 4438 89
+ 433 1
= 4440 122
imp 4441 89
all 4442
imp 4443 89
+ 725 1
= 4445 5
imp 4446 89
all 4447
imp 4448 89
= 8 725
imp 4450 89
all 4451
imp 4452 89
= 433 1
imp 4453 4454
imp 4449 4455
spec 224 137 974
spec 4456 17 4457
= 589 178
imp 4459 89
all 4460
imp 4461 89
* 6 122
+ 4463 17
= 4464 1284
+ 58 137
= 4466 1284
imp 4467 3666
imp 4465 4468
imp 4462 4469
= 568 272
imp 4471 89
all 4472
imp 4473 89
* 178 5
+ 4475 122
= 4476 1331
* 178 1
+ 4478 433
= 4479 1331
imp 4480 214
imp 4477 4481
imp 4474 4482
all 4483
+ 569 1
= 4485 567
imp 4486 89
all 4487
imp 4488 89
* 272 5
+ 4490 137
= 4491 1793
+ 277 17
= 4493 1793
imp 4494 214
imp 4492 4495
imp 4489 4496
all 4497
all 4498
= 575 1824
= 578 1824
imp 4501 214
imp 4500 4502
imp 573 4503
all 4504
all 4505
all 4506
= 575 1852
= 578 1852
imp 4509 214
imp 4508 4510
imp 573 4511
all 4512
all 4513
all 4514
all 4515
spec 587 725 974
spec 4516 1 4517
spec 4507 5 4518
spec 4499 122 4519
spec 4484 17 4520
spec 4470 137 4521
mp 183 4522 974
mp 4432 4523 974
mp 4426 4524 974
mp 4444 4458 4525
= 4485 178
imp 4527 89
all 4528
imp 4529 89
* 6 433
+ 4531 137
= 4532 1284
+ 58 17
= 4534 1284
imp 4535 4453
imp 4533 4536
imp 4530 4537
s 725
+ 4539 1
= 4540 272
imp 4541 89
all 4542
imp 4543 89
+ 4475 433
= 4545 1331
+ 4478 122
= 4547 1331
imp 4548 214
imp 4546 4549
imp 4544 4550
all 4551
s 1284
+ 4553 1
= 4554 567
imp 4555 89
all 4556
imp 4557 89
+ 4490 725
= 4559 1793
imp 4560 4495
imp 4558 4561
all 4562
all 4563
spec 4507 122 4518
spec 4564 5 4565
spec 4552 137 4566
spec 4538 17 4567
mp 4423 4568 974
mp 4426 4569 974
mp 4432 4570 974
mp 4439 4526 4571
mp 4416 974 4572
+ 4424 5
= 4425 4574
+ 1 137
= 4576 42
imp 4577 4416
+ 1 433
= 4579 13
imp 4580 2706
all 4581
spec 46 122 974
spec 4582 5 4583
spec 4578 4424 4584
= 4532 1
= 1284 1
= 4464 4534
refl 137
law 4589
subst 1004 137 17 4572 4590
refl 4431
law 4592
subst 4588 17 137 4591 4593
= 1 4464
subst 4595 4431 725 974 4593
subst 4587 4431 4574 4594 4596
subst 4586 725 4574 4597 974
mp 4575 4585 4598
mp 609 4573 4599
intro 4600
intro 4601
mp 4432 974 974
intro 4603
intro 4604
mp 4434 974 4605
intro 4606
dne 4607
mp 4432 4602 4608
intro 4609
mp 183 974 974
intro 4611
intro 4612
mp 4434 974 4613
intro 4614
dne 4615
mp 183 4610 4616
intro 4617
+ 1191 17
= 4619 1284
imp 4620 89
imp 3703 4621
imp 4622 89
subst 4623 433 203 974 974
mp 4435 4618 4624
intro 4625
mp 4426 974 974
intro 4627
intro 4628
mp 4428 974 4629
intro 4630
dne 4631
mp 4426 4626 4632
intro 4633
mp 4423 974 974
intro 4635
intro 4636
mp 4428 974 4637
intro 4638
dne 4639
mp 4423 4634 4640
intro 4641
= 4485 5
imp 4643 89
all 4644
imp 4645 89
+ 1684 137
= 4647 1284
imp 4648 89
imp 4646 4649
imp 4650 89
subst 4651 433 203 974 974
mp 4429 4642 4652
mp 4419 974 4653
intro 4654
gen 4655
mp 1897 4415 4656
intro 4657
dne 4658
intro 4659
intro 4660
gen 4661
gen 4662
gen 4663
gen 4664
gen 4665
gen 4666
mp 621 4382 4667
intro 4668
* 569 17
+ 4670 137
s 4671
+ 4672 1
= 4673 4671
imp 4674 89
all 4675
imp 4676 89
spec 191 575 974
* 569 5
+ 4679 122
+ 4680 1
= 4681 4671
imp 4682 89
all 4683
imp 4684 89
= 4673 4680
imp 4686 89
all 4687
imp 4688 89
* 4539 122
+ 4690 433
s 4691
+ 4692 1
* 4539 17
+ 4694 137
= 4693 4695
imp 4696 89
all 4697
imp 4698 89
+ 4695 1
= 4700 5
imp 4701 89
all 4702
imp 4703 89
= 4693 5
imp 4705 89
all 4706
imp 4707 89
imp 4704 4708
imp 4699 4709
* 4553 137
+ 4711 725
s 4712
+ 4713 1
= 4714 17
imp 4715 89
all 4716
imp 4717 89
= 4714 5
imp 4719 89
all 4720
imp 4721 89
imp 118 4722
imp 4718 4723
all 4724
s 575
spec 135 4726 974
spec 4725 578 4727
spec 4710 575 4728
+ 4670 569
+ 4730 1
= 4731 4680
imp 4732 89
all 4733
imp 4734 89
= 4673 4730
imp 4736 89
all 4737
imp 4738 89
+ 4690 4539
= 4693 4740
imp 4741 89
all 4742
imp 4743 89
+ 4740 1
= 4745 5
imp 4746 89
all 4747
imp 4748 89
imp 4749 4708
imp 4744 4750
+ 574 567
spec 4725 4752 4727
spec 4751 578 4753
+ 4670 567
+ 4755 1
= 4756 4730
imp 4757 89
all 4758
imp 4759 89
= 4673 4755
imp 4761 89
all 4762
imp 4763 89
+ 4690 569
= 4693 4765
imp 4766 89
all 4767
imp 4768 89
+ 4765 1
= 4770 5
imp 4771 89
all 4772
imp 4773 89
imp 4774 4708
imp 4769 4775
+ 574 272
spec 4725 4777 4727
spec 4776 4752 4778
= 4726 4777
= 4672 1
imp 4781 4708
spec 120 4726 974
spec 4782 4777 4783
= 1 4755
addS 574 122
law 4786
refl 4777
law 4788
subst 4785 4777 4726 4787 4789
mp 4780 4784 4790
mp 4764 4779 4791
+ 4670 1
= 4793 4670
imp 4794 89
all 4795
imp 4796 89
+ 4690 1
= 4798 4690
imp 4799 89
all 4800
imp 4801 89
+ 4690 5
= 4770 4803
imp 4804 89
all 4805
imp 4806 89
imp 4646 4807
imp 4802 4808
+ 4711 1
= 4810 4711
imp 4811 89
all 4812
imp 4813 89
+ 4711 17
+ 4815 1
+ 4711 5
= 4816 4817
imp 4818 89
all 4819
imp 4820 89
imp 118 4821
imp 4814 4822
all 4823
s 1331
* 4825 433
+ 4826 1
= 4827 122
imp 4828 89
all 4829
imp 4830 89
+ 4826 17
+ 4832 1
= 4833 145
imp 4834 89
all 4835
imp 4836 89
imp 118 4837
imp 4831 4838
all 4839
all 4840
spec 154 574 974
spec 4841 574 4842
spec 4824 272 4843
spec 4809 567 4844
spec 107 574 974
mp 4797 4845 4846
mp 573 4847 974
mp 4760 4792 4848
mp 4739 4754 4849
+ 4679 1
= 4851 4680
imp 4852 89
all 4853
imp 4854 89
= 4731 4679
imp 4856 89
all 4857
imp 4858 89
= 4745 4694
imp 4860 89
all 4861
imp 4862 89
+ 4694 1
= 4864 5
imp 4865 89
all 4866
imp 4867 89
imp 4868 4749
imp 4863 4869
+ 4711 4553
+ 4871 1
= 4872 17
imp 4873 89
all 4874
imp 4875 89
= 4872 5
imp 4877 89
all 4878
imp 4879 89
imp 118 4880
imp 4876 4881
all 4882
spec 135 4752 974
spec 4883 577 4884
spec 4870 578 4885
* 569 178
+ 4887 1
= 4888 4679
imp 4889 89
all 4890
imp 4891 89
= 4731 4887
imp 4893 89
all 4894
imp 4895 89
* 4539 272
= 4745 4897
imp 4898 89
all 4899
imp 4900 89
+ 4897 1
= 4902 5
imp 4903 89
all 4904
imp 4905 89
imp 4906 4749
imp 4901 4907
* 567 6
spec 4883 4909 4884
spec 4908 577 4910
= 4752 4909
= 4730 1
imp 4913 4749
spec 120 4752 974
spec 4914 4909 4915
= 1 4887
mulS 567 5
law 4918
refl 4909
law 4920
subst 4917 4909 4752 4919 4921
mp 4912 4916 4922
mp 4896 4911 4923
= 4485 569
imp 4925 89
all 4926
imp 4927 89
= 4540 4539
imp 4929 89
all 4930
imp 4931 89
* 4539 5
= 4902 4933
imp 4934 89
all 4935
imp 4936 89
imp 3703 4937
imp 4932 4938
= 4554 4553
imp 4940 89
all 4941
imp 4942 89
* 4553 17
+ 4944 1
* 4553 5
= 4945 4946
imp 4947 89
all 4948
imp 4949 89
imp 118 4950
imp 4943 4951
all 4952
+ 4825 1
= 4954 122
imp 4955 89
all 4956
imp 4957 89
* 4825 17
+ 4959 1
= 4960 158
imp 4961 89
all 4962
imp 4963 89
imp 118 4964
imp 4958 4965
all 4966
all 4967
spec 167 567 974
spec 4968 567 4969
spec 4953 6 4970
spec 4939 1 4971
spec 107 567 974
mp 4928 4972 4973
mp 196 4974 974
mp 4892 4924 4975
mp 4859 4886 4976
= 578 578
spec 4853 17 974
refl 578
law 4980
mp 4978 4979 4981
intro 4982
mp 4855 4977 4983
mp 4735 4850 4984
mp 4689 4729 4985
= 578 575
= 4680 1
imp 4988 4704
spec 120 578 974
spec 4989 575 4990
= 1 4671
refl 575
law 4993
subst 4992 575 433 974 4994
subst 4988 433 575 4995 974
mp 4987 4991 4996
mp 4685 4986 4997
mp 4677 4678 4998
intro 4999
imp 214 89
spec 565 1 974
spec 564 5 5002
mp 5001 5003 974
mp 196 5000 5004
intro 5005
dne 5006
intro 5007
intro 5008
intro 5009
gen 5010
gen 5011
gen 5012
gen 5013
gen 5014
gen 5015
mp 588 4669 5016
intro 5017
imp 2282 89
spec 220 1 974
spec 219 5 5020
imp 131 89
= 8 122
imp 5023 89
all 5024
imp 5025 89
imp 5022 5026
spec 216 5 974
spec 5027 1 5028
mp 210 5029 974
mp 214 5021 5030
imp 610 131
spec 120 5 974
spec 5032 1 5033
subst 2282 1 5 974 2324
mp 114 5034 5035
mp 118 974 5036
intro 5037
mp 5019 5031 5038
intro 5039
gen 5040
gen 5041
mp 566 5018 5042
intro 5043
= 295 137
imp 5045 89
imp 294 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 264 5054
spec 307 5 974
spec 5055 1 5056
spec 2551 1 2552
spec 112 1 974
mp 112 5058 5059
subst 201 0 1 974 2391
mp 201 974 5061
intro 5062
mp 2549 5060 5063
mp 264 5057 5064
imp 4032 89
imp 608 89
all 5067
imp 5068 89
imp 653 5069
imp 5070 89
imp 2402 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
spec 5074 5 974
imp 541 4217
imp 608 4121
all 5079
imp 4227 4147
all 5081
all 5082
spec 552 122 974
spec 5083 17 5084
spec 5080 5 5085
spec 5078 1 5086
mp 299 5087 974
mp 548 5077 5088
intro 5089
mp 5076 974 5090
intro 5091
gen 5092
mp 301 974 5093
intro 5094
dne 5095
mp 5066 974 5096
intro 5097
gen 5098
mp 304 5065 5099
intro 5100
dne 5101
mp 561 974 5102
intro 5103
imp 201 860
* 5 0
+ 5106 1
= 5107 17
imp 5108 89
imp 344 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 264 5114
imp 5115 89
imp 5105 5116
imp 5117 89
spec 559 0 974
intro 2391
mp 5105 974 5120
imp 264 2549
spec 199 0 974
spec 5122 1 5123
mp 264 5124 974
subst 2282 1 0 974 2324
mp 2548 5125 5126
intro 5127
dne 5128
intro 5129
mp 5115 5121 5130
intro 5131
mp 5118 5119 5132
intro 5133
mp 561 974 5134
intro 5135
mp 202 5104 5136
intro 5137
dne 5138
gen 5139
gen 5140
mp 563 5044 5141
intro 5142
spec 5122 17 5123
= 260 178
imp 5145 89
all 5146
imp 5147 89
imp 196 264
imp 5148 5149
spec 4400 203 4401
spec 5150 17 5151
spec 4404 1 4405
mp 112 5153 5059
mp 270 5152 5154
mp 298 974 3719
intro 5156
dne 5157
mp 294 5155 5158
mp 315 5144 5159
refl 17
law 5161
subst 310 17 0 974 5162
mp 2633 5160 5163
intro 5164
dne 5165
intro 5166
mp 531 974 5167
spec 542 1 974
mp 299 5169 974
intro 5170
intro 5171
mp 545 5168 5172
intro 5173
intro 5174
gen 5175
gen 5176
gen 5177
gen 5178
mp 553 5143 5179
intro 5180
+ 122 69
+ 0 70
= 5182 5183
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
spec 431 1 974
spec 430 5 5191
+ 137 69
= 5193 5183
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
+ 137 70
= 5182 5201
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
+ 137 158
+ 433 316
= 5209 5210
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
+ 433 158
+ 17 316
= 5218 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
= 5209 5219
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5226 5233
imp 5217 5234
+ 433 467
= 5236 479
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
= 5236 470
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 477 5250
imp 5243 5251
all 5252
spec 465 1 974
spec 464 5 5254
spec 5253 17 5255
spec 5235 0 5256
+ 122 70
= 5193 5258
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
= 417 5210
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5226 5272
spec 489 1 974
spec 488 17 5274
spec 5273 5 5275
+ 433 1502
+ 17 1011
= 5277 5278
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 5285 5226
imp 1283 5286
= 316 725
imp 5288 89
all 5289
imp 5290 89
+ 122 1529
+ 17 1310
= 5292 5293
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 477
imp 5291 5301
all 5302
spec 499 1 974
spec 498 122 5304
spec 5303 17 5305
spec 5287 5 5306
mp 513 974 974
intro 5308
intro 5309
mp 515 974 5310
intro 5311
dne 5312
mp 372 974 974
intro 5314
intro 5315
mp 512 5313 5316
intro 5317
dne 5318
mp 372 5307 5319
mp 444 5320 974
mp 5265 5276 5321
mp 5208 5257 5322
spec 502 1 974
spec 501 17 5324
mp 368 974 974
intro 5326
intro 5327
mp 515 974 5328
intro 5329
dne 5330
mp 368 5325 5331
mp 5200 5323 5332
mp 5190 5192 5333
mp 249 974 5334
mp 372 974 5319
imp 507 1289
all 5337
imp 5338 89
imp 1283 5339
imp 5340 89
imp 5341 89
imp 889 5342
mp 5341 974 974
intro 5344
intro 5345
mp 5343 974 5346
intro 5347
dne 5348
mp 5338 974 974
intro 5350
intro 5351
mp 5340 5349 5352
intro 5353
dne 5354
spec 5337 1 5355
+ 433 69
= 5357 5183
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
spec 430 122 5191
= 5357 5201
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
+ 725 158
= 5373 5210
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
= 5373 5219
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5226 5387
imp 5380 5388
+ 1284 467
= 5390 479
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
= 5390 470
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 477 5404
imp 5397 5405
all 5406
spec 464 122 5254
spec 5407 17 5408
spec 5389 0 5409
+ 433 70
= 5193 5411
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
spec 5273 122 5275
= 3927 5293
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
imp 5426 5226
imp 1279 5427
= 316 1284
imp 5429 89
all 5430
imp 5431 89
+ 122 2059
+ 17 1356
= 5433 5434
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5441 477
imp 5432 5442
all 5443
spec 498 137 5304
spec 5444 17 5445
spec 5428 122 5446
mp 507 5447 974
+ 137 1011
= 5277 5449
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
+ 725 1529
= 5457 5293
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
+ 17 1529
+ 725 1310
= 5465 5466
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5464 5473
+ 17 2059
= 5475 3948
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
imp 5441 5482
all 5483
spec 489 137 974
spec 5484 122 5485
spec 5474 17 5486
mp 5456 5487 974
mp 3924 5448 5488
mp 5418 5419 5489
mp 5372 5410 5490
mp 368 5325 974
mp 5200 5491 5492
mp 5364 5365 5493
mp 372 5356 5494
mp 507 5495 974
intro 5496
intro 5497
gen 5498
mp 518 5336 5499
intro 5500
mp 521 5335 5501
intro 5502
intro 5503
intro 5504
gen 5505
gen 5506
gen 5507
gen 5508
mp 530 5181 5509
intro 5510
+ 0 469
= 468 5512
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
+ 17 4062
= 5520 418
imp 5521 89
all 5522
imp 5523 89
spec 5517 0 974
+ 5 4055
= 5526 5183
spec 5522 1 974
= 5520 1
= 158 1
+ 0 158
= 1 5531
= 5531 1
+ 0 2083
spec 3 2083 974
= 5531 2
refl 5183
law 5537
subst 5536 70 2083 3000 5538
subst 5533 5534 2083 5535 5539
subst 5532 5183 2083 5540 5538
subst 5530 2083 5183 5541 3000
subst 2999 70 5 974 3002
subst 610 70 5183 5542 5543
+ 5 0
add0 5
law 5546
= 5520 25
refl 5526
law 5549
subst 5548 4055 0 4071 5550
subst 5529 5545 5 5547 5551
subst 5529 5 5183 5544 5552
mp 5527 5528 5553
intro 5554
mp 5524 5525 5555
intro 5556
mp 5519 974 5557
intro 5558
gen 5559
mp 428 974 5560
intro 5561
dne 5562
intro 5563
gen 5564
gen 5565
mp 503 5511 5566
intro 5567
+ 122 1011
= 3916 5569
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
+ 137 1310
= 3927 5577
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
+ 725 2059
+ 433 1356
= 5585 5586
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
* 1284 536
+ 433 5594
= 5595 5577
imp 5596 89
all 5597
imp 5598 89
spec 5591 69 974
* 725 69
+ 137 5601
+ 122 1613
= 5602 5603
spec 5597 70 974
= 5595 1
* 1419 5
+ 137 5607
* 1344 17
+ 433 5609
= 5610 1
+ 433 1419
= 5612 1
= 3916 1
+ 122 1433
* 1344 5
+ 137 5616
= 5617 1
* 1 1595
+ 5619 122
* 1284 158
+ 137 5621
= 1 5622
= 5622 1
+ 122 5619
= 138 4576
spec 15 122 974
spec 5626 5619 5627
= 5622 138
= 5621 1
* 725 2083
* 1284 1577
= 5632 1
* 1 1419
* 5 1344
= 5635 59
spec 2030 17 2031
refl 5634
law 5638
subst 5636 1419 1595 5637 5639
* 1586 17
* 2004 1
* 5 1310
= 5642 5643
spec 85 725 3461
spec 5644 17 5645
* 1011 17
* 1529 122
= 5648 1191
spec 2030 1 2031
refl 5647
law 5651
subst 5649 1011 1586 5650 5652
= 1 5648
spec 2063 1 2064
spec 1617 17 5655
subst 5654 5647 5631 5656 5652
subst 5633 5647 5641 5653 5657
subst 5633 5641 5634 5646 5658
subst 5633 5634 5619 5640 5659
= 5621 1310
refl 1613
law 5662
subst 5661 70 2083 3000 5663
subst 5630 5631 5619 5660 5664
refl 5603
law 5666
subst 5629 1613 5619 5665 5667
subst 5624 5625 5620 5628 5668
subst 5623 5603 5620 5669 5667
= 5617 138
= 5616 1
* 122 1284
* 5673 5
= 5674 1
* 17 1586
* 122 2004
= 5677 1
* 2083 725
spec 3485 725 3486
* 70 725
* 158 1284
= 5682 2014
refl 5681
law 5684
subst 5683 70 2083 3000 5685
= 1 5682
spec 1601 725 3494
subst 5687 5681 5676 5688 5685
subst 5678 5681 5679 5686 5689
subst 5678 5679 5619 5680 5690
* 122 1529
= 5692 316
refl 1597
law 5694
subst 5693 1011 1586 5650 5695
* 5673 1
* 122 1310
= 5697 5698
spec 1960 725 1961
spec 5699 1 5700
subst 5675 1597 5676 5696 5701
subst 5675 5676 5619 5691 5702
= 5616 64
refl 1433
law 5705
subst 5704 1419 1595 5637 5706
subst 5672 1596 5619 5703 5707
refl 5615
law 5709
subst 5671 1433 5619 5708 5710
subst 5618 5625 5620 5628 5711
subst 5618 5620 5603 5670 5712
+ 137 64
= 3916 5714
= 1 1344
refl 1419
law 5717
subst 5716 1419 433 974 5718
refl 437
law 5720
subst 5715 433 1419 5719 5721
subst 5614 5615 5603 5713 5722
subst 5613 437 5603 5723 974
+ 433 2083
= 5610 5725
refl 5608
law 5727
subst 5726 1419 433 974 5728
subst 5611 435 5603 5724 5729
* 5 1595
+ 5731 137
= 1 5610
+ 137 5731
= 4440 4579
spec 15 137 974
spec 5735 5731 5736
= 5610 4440
= 5609 1
* 1595 5
* 5673 17
= 5741 1
* 17 1754
* 122 1773
= 5744 1
* 1187 725
= 3478 3499
spec 1602 17 1603
spec 5747 725 5748
* 69 725
* 536 1284
= 5751 2014
refl 5750
law 5753
subst 5752 69 1187 1194 5754
= 1 5751
= 702 3440
spec 1960 5 1961
spec 5757 725 5758
subst 5756 5750 5743 5759 5754
subst 5745 5750 5746 5755 5760
subst 5745 5746 5731 5749 5761
* 17 1502
* 122 1920
= 5764 316
refl 5763
law 5766
subst 5765 1502 1754 2032 5767
spec 5699 5 5700
subst 5742 5763 5743 5768 5769
subst 5742 5743 5731 5762 5770
= 5609 2083
refl 5607
law 5773
subst 5772 1419 1595 5637 5774
subst 5739 5740 5731 5771 5775
subst 5738 5607 5731 5776 5728
subst 5611 5734 5732 5737 5777
subst 5733 5608 5732 5778 5728
= 5595 4440
= 5594 1
* 725 1187
* 1284 749
= 5783 1
* 5 1419
* 17 1344
= 5786 70
refl 5785
law 5788
subst 5787 1419 1595 5637 5789
* 1754 17
spec 2046 17 2047
* 1502 17
* 1920 122
= 5794 1191
refl 5793
law 5796
subst 5795 1502 1754 2032 5797
= 1 5794
spec 2058 17 2065
subst 5799 5793 5782 5800 5797
subst 5784 5793 5791 5798 5801
subst 5784 5791 5785 5792 5802
subst 5784 5785 5731 5790 5803
= 5594 1310
refl 5601
law 5806
subst 5805 69 1187 1194 5807
subst 5781 5782 5731 5804 5808
refl 5602
law 5810
subst 5780 5601 5731 5809 5811
subst 5606 5734 5732 5737 5812
subst 5606 5732 5608 5779 5813
subst 5606 5608 5603 5730 5814
mp 5604 5605 5815
intro 5816
mp 5599 5600 5817
intro 5818
mp 5593 974 5819
intro 5820
gen 5821
mp 440 974 5822
intro 5823
dne 5824
mp 5584 974 5825
intro 5826
gen 5827
mp 443 974 5828
intro 5829
dne 5830
mp 5576 974 5831
intro 5832
gen 5833
mp 493 974 5834
intro 5835
dne 5836
intro 5837
intro 5838
gen 5839
gen 5840
gen 5841
gen 5842
mp 500 5568 5843
intro 5844
spec 3922 1 974
= 470 468
spec 3910 5 974
+ 137 1663
= 1 5849
refl 468
law 5851
subst 5850 468 470 974 5852
mp 5847 5848 5853
intro 5854
mp 3912 5846 5855
intro 5856
mp 3924 974 5857
intro 5858
gen 5859
mp 473 974 5860
intro 5861
dne 5862
mp 3915 974 5863
intro 5864
gen 5865
mp 476 974 5866
intro 5867
dne 5868
intro 5869
gen 5870
gen 5871
gen 5872
mp 490 5845 5873
intro 5874
= 5277 5569
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
= 5457 5577
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
+ 1284 2059
= 5890 5586
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
+ 1331 1972
* 1793 1
+ 725 5899
= 5898 5900
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
* 1331 143
+ 1284 5908
= 5909 5586
imp 5910 89
all 5911
imp 5912 89
spec 5905 145 974
* 1284 145
+ 725 5915
* 1284 25
+ 137 5917
= 5916 5918
spec 5911 25 974
= 5909 1
+ 725 1344
+ 5922 1529
* 1331 137
+ 1284 5924
+ 5925 2012
= 5926 1
+ 433 1920
+ 5928 1529
+ 725 1928
+ 5930 2012
= 5931 1
+ 3927 1920
+ 725 2012
+ 5934 1928
= 5935 1
+ 5577 1920
+ 433 2059
+ 5938 1928
= 5939 1
+ 1773 137
+ 2014 5941
* 1331 145
+ 433 5943
= 1 5944
= 5944 1
+ 2014 1773
+ 137 5947
* 5 1331
+ 5949 1939
+ 433 5950
= 5951 1
+ 137 1773
+ 2014 5953
+ 433 1939
+ 5949 5955
+ 5949 1
= 5956 5957
spec 5735 1773 5736
refl 5954
law 5960
subst 5958 5953 5941 5959 5961
+ 433 5957
+ 5949 4440
= 5963 5964
+ 725 8
+ 5 4445
= 5966 5967
all 5968
spec 34 137 974
spec 5969 2014 5970
spec 5965 1773 5971
subst 5952 5954 5942 5962 5972
= 5944 4440
= 5943 1
* 1284 42
+ 5 122
* 1331 5977
= 5978 1
+ 1310 1920
+ 2059 1928
= 5981 1
+ 2014 1920
+ 5949 1928
= 5984 5957
refl 5983
law 5986
subst 5985 1920 1773 1965 5987
+ 1 1928
= 5981 5989
spec 1948 1 1949
refl 5980
law 5992
subst 5990 1310 2014 5991 5993
subst 5982 5983 5947 5988 5994
* 1331 8
+ 2059 1356
= 5996 5997
* 1793 8
+ 1972 5899
= 5999 6000
all 6001
spec 74 1284 974
spec 6002 1 6003
spec 5998 17 6004
subst 5979 5980 5947 5995 6005
= 5943 1356
+ 1 122
= 123 6008
spec 15 17 974
spec 6009 1 6010
refl 5917
law 6012
subst 6007 25 42 6011 6013
subst 5975 5976 5947 6006 6014
refl 5918
law 6016
subst 5974 5917 5947 6015 6017
subst 5946 5948 5942 5973 6018
subst 5945 5918 5942 6019 6017
+ 2014 137
+ 6021 1773
+ 5949 433
+ 6023 1939
= 6024 1
+ 6023 1
= 6026 5964
+ 1838 5
+ 6028 1
+ 1838 8
= 6029 6030
all 6031
spec 23 2014 974
spec 6032 137 6033
spec 6027 1773 6034
subst 6025 5954 5942 5962 6035
+ 6021 1920
+ 6023 1928
= 6038 6026
refl 6037
law 6040
subst 6039 1920 1773 1965 6041
= 5939 5989
= 5938 1
+ 137 2014
spec 5735 2014 5736
= 5938 4440
refl 5577
law 6048
subst 6047 1310 2014 5991 6049
subst 6044 6045 6021 6046 6050
refl 5937
law 6052
subst 6043 5577 6021 6051 6053
subst 5940 6037 6022 6042 6054
subst 5940 6022 5942 6036 6055
subst 5940 5942 5918 6020 6056
= 5935 5989
refl 5933
law 6059
subst 6058 3927 5577 974 6060
subst 5936 5937 5918 6057 6061
+ 1773 433
+ 2004 6063
= 1 5935
+ 2004 433
+ 6066 1773
+ 1807 725
+ 6068 1939
= 6069 1
+ 433 1773
+ 2004 6071
+ 725 1939
+ 1807 6073
+ 1807 1
= 6074 6075
+ 1 725
= 4445 6077
spec 15 433 974
spec 6078 1773 6079
refl 6072
law 6081
subst 6076 6071 6063 6080 6082
+ 6068 1
+ 1807 4445
= 6084 6085
* 122 1793
+ 6087 5
+ 6088 1
+ 6087 8
= 6089 6090
all 6091
spec 23 2004 974
spec 6092 433 6093
spec 6086 1773 6094
subst 6070 6072 6064 6083 6095
+ 6066 1920
+ 6068 1928
= 6098 6084
refl 6097
law 6100
subst 6099 1920 1773 1965 6101
= 5934 1
+ 433 2004
spec 6078 2004 6079
= 5934 4445
refl 3927
law 6107
subst 6106 1529 2004 2016 6108
subst 6103 6104 6066 6105 6109
subst 6058 3927 6066 6110 6060
subst 5936 6097 6067 6102 6111
subst 5936 6067 6064 6096 6112
subst 6065 5933 6064 6113 6060
+ 6063 2004
+ 1939 725
+ 6116 1807
= 6117 1
+ 1773 6066
+ 1939 6075
+ 1939 1
+ 1807 6121
= 6120 6122
* 137 1793
+ 6124 8
+ 6124 1
+ 5 6126
= 6125 6127
all 6128
spec 34 1773 974
spec 6129 2004 6130
spec 6123 433 6131
+ 1773 6104
+ 725 1807
+ 1939 6134
= 6135 6121
refl 6133
law 6137
subst 6136 6104 6066 6105 6138
+ 6116 1
+ 1939 4445
= 6140 6141
+ 6124 5
+ 6143 1
= 6144 6125
all 6145
spec 23 1773 974
spec 6146 433 6147
spec 6142 2004 6148
subst 6118 6133 6119 6139 6149
subst 6118 6119 6064 6132 6150
+ 6063 1529
+ 6116 2012
= 6153 6140
refl 6152
law 6155
subst 6154 1529 2004 2016 6156
+ 1 2012
= 5931 6158
= 5930 1
= 5930 4445
refl 5928
law 6162
subst 6161 1920 1773 1965 6163
subst 6160 6071 6063 6080 6164
refl 5929
law 6166
subst 6159 5928 6063 6165 6167
subst 5932 6152 6115 6157 6168
subst 5932 6115 6064 6151 6169
subst 5932 6064 5933 6114 6170
subst 5932 5933 5918 6062 6171
= 5926 6158
refl 5923
law 6174
subst 6173 5922 5928 974 6175
subst 5927 5929 5918 6172 6176
+ 5673 725
+ 2004 6178
= 1 5926
+ 6178 2004
* 137 1331
+ 6182 1284
+ 6183 1807
= 6184 1
+ 2004 725
+ 5673 6186
+ 6182 6075
+ 6182 1
+ 1807 6189
= 6188 6190
* 433 1793
+ 6192 8
+ 6192 1
+ 5 6194
= 6193 6195
all 6196
spec 34 5673 974
spec 6197 2004 6198
spec 6191 725 6199
+ 725 2004
+ 5673 6201
+ 1284 1807
+ 6182 6203
= 6204 6189
+ 1284 1
+ 1 1284
= 6206 6207
spec 15 725 974
spec 6208 2004 6209
refl 6202
law 6211
subst 6205 6201 6186 6210 6212
+ 6183 1
+ 6182 6206
= 6214 6215
+ 6192 5
+ 6217 1
= 6218 6193
all 6219
spec 23 5673 974
spec 6220 725 6221
spec 6216 2004 6222
subst 6185 6202 6187 6213 6223
subst 6185 6187 6179 6200 6224
+ 6178 1529
+ 6183 2012
= 6227 6214
refl 6226
law 6229
subst 6228 1529 2004 2016 6230
= 5925 1
+ 725 5673
spec 6208 5673 6209
= 5925 6206
spec 1948 122 1949
refl 5922
law 6237
subst 6235 1344 5673 6236 6238
subst 6232 6233 6178 6234 6239
subst 6173 5922 6178 6240 6175
subst 5927 6226 6181 6231 6241
subst 5927 6181 6179 6225 6242
subst 6180 5923 6179 6243 6175
+ 2004 5673
+ 725 6245
+ 1807 6182
+ 1284 6247
= 6248 1
+ 2004 6233
+ 1284 6182
+ 1807 6251
= 6252 6075
refl 6250
law 6254
subst 6253 6233 6178 6234 6255
+ 1284 6075
+ 1807 6206
= 6257 6258
+ 1331 8
+ 1331 1
+ 5 6261
= 6260 6262
all 6263
spec 34 725 974
spec 6264 2004 6265
spec 6259 5673 6266
subst 6249 6250 6179 6256 6267
= 5909 6206
= 5908 1
* 1284 5977
+ 17 137
* 1331 6272
= 6273 1
+ 1529 1344
+ 2012 5924
= 6276 1
+ 2004 1344
+ 1807 5924
= 6279 6075
refl 6278
law 6281
subst 6280 1344 5673 6236 6282
+ 1 5924
= 6276 6284
refl 6275
law 6286
subst 6285 1529 2004 2016 6287
subst 6277 6278 6245 6283 6288
* 1331 25
+ 2012 1356
= 6290 6291
spec 6002 5 6003
spec 6292 122 6293
subst 6274 6275 6245 6289 6294
= 5908 1356
spec 5626 5 5627
refl 5915
law 6298
subst 6296 145 5977 6297 6299
subst 6270 6271 6245 6295 6300
refl 5916
law 6302
subst 6269 5915 6245 6301 6303
subst 5921 6246 6179 6268 6304
subst 5921 6179 5923 6244 6305
subst 5921 5923 5918 6177 6306
mp 5919 5920 6307
intro 6308
mp 5913 5914 6309
intro 6310
mp 5907 974 6311
intro 6312
gen 6313
mp 5580 974 6314
intro 6315
dne 6316
mp 5897 974 6317
intro 6318
gen 6319
mp 5583 974 6320
intro 6321
dne 6322
mp 5889 974 6323
intro 6324
gen 6325
mp 440 974 6326
intro 6327
dne 6328
mp 5882 974 6329
intro 6330
gen 6331
mp 443 974 6332
intro 6333
dne 6334
intro 6335
intro 6336
gen 6337
gen 6338
gen 6339
gen 6340
mp 466 5875 6341
intro 6342
+ 122 156
= 469 6344
imp 6345 89
all 6346
imp 6347 89
= 469 156
imp 6349 89
all 6350
imp 6351 89
+ 137 5
= 436 6353
imp 6354 89
all 6355
imp 6356 89
imp 6357 1074
imp 921 6358
= 1011 18
imp 6360 89
all 6361
imp 6362 89
imp 6363 1047
imp 1015 6364
all 6365
spec 415 122 974
spec 6366 17 6367
spec 6359 158 6368
= 158 158
spec 6350 5 974
mp 6370 6371 2584
intro 6372
mp 6352 6369 6373
= 316 417
spec 6346 1 974
= 467 1
= 1 6344
refl 417
law 6379
subst 6378 417 418 974 6380
+ 0 467
= 1 6382
= 6382 1
+ 0 1191
spec 3 1191 974
= 6382 2
refl 418
law 6388
subst 6387 316 1191 2564 6389
subst 6384 6385 1191 6386 6390
subst 6383 418 1191 6391 6389
subst 6377 1191 418 6392 2564
subst 6377 418 417 6381 6393
mp 6375 6376 6394
intro 6395
mp 6348 6374 6396
mp 494 974 6397
intro 6398
gen 6399
mp 421 974 6400
intro 6401
dne 6402
mp 398 974 6403
intro 6404
gen 6405
mp 424 974 6406
intro 6407
dne 6408
intro 6409
gen 6410
gen 6411
mp 432 6343 6412
intro 6413
+ 5 17
= 316 6415
imp 6416 89
all 6417
imp 6418 89
= 469 18
imp 6420 89
all 6421
imp 6422 89
imp 6423 917
imp 1037 6424
= 436 18
imp 6426 89
all 6427
imp 6428 89
imp 6429 921
imp 1021 6430
all 6431
spec 410 17 974
spec 6432 1 6433
spec 6425 5 6434
mp 406 6435 974
spec 4181 1 4182
subst 917 8 13 6437 974
mp 6419 6436 6438
intro 6439
intro 6440
gen 6441
gen 6442
gen 6443
mp 416 6414 6444
intro 6445
+ 122 17
= 469 6447
imp 6448 89
all 6449
+ 137 122
+ 6451 1
= 6452 137
imp 6453 89
all 6454
imp 6455 89
spec 102 137 974
subst 1015 0 17 5163 6457
intro 6458
= 123 0
imp 6460 89
all 6461
imp 6462 89
spec 244 17 974
+ 122 137
+ 6465 1
+ 0 137
= 6466 6467
imp 6468 89
all 6469
imp 6470 89
+ 6353 1
+ 0 5
= 6472 6473
imp 6474 89
all 6475
imp 6476 89
= 138 0
imp 6478 89
all 6479
imp 6480 89
imp 6477 6481
+ 433 5
+ 6483 1
= 6484 18
imp 6485 89
all 6486
imp 6487 89
= 4440 17
imp 6489 89
all 6490
imp 6491 89
imp 6488 6492
all 6493
spec 176 17 974
spec 6494 0 6495
spec 6482 122 6496
= 6452 6467
imp 6498 89
all 6499
imp 6500 89
= 6466 6451
imp 6502 89
all 6503
imp 6504 89
+ 137 433
+ 6506 1
+ 433 137
= 6507 6508
imp 6509 89
all 6510
imp 6511 89
+ 6508 1
= 6513 5
imp 6514 89
all 6515
imp 6516 89
= 6507 5
imp 6518 89
all 6519
imp 6520 89
imp 6517 6521
imp 6512 6522
+ 0 122
+ 433 725
+ 6525 1
= 6526 17
imp 6527 89
all 6528
imp 6529 89
= 6526 5
imp 6531 89
all 6532
imp 6533 89
imp 118 6534
imp 6530 6535
all 6536
+ 17 122
spec 135 6538 974
spec 6537 6447 6539
spec 6523 6524 6540
= 6538 6447
= 6465 1
imp 6543 6521
spec 120 6538 974
spec 6544 6447 6545
= 1 6451
spec 5626 17 5627
refl 6447
law 6549
subst 6547 6447 6538 6548 6550
mp 6542 6546 6551
mp 6505 6541 6552
= 138 6467
imp 6554 89
all 6555
imp 6556 89
= 6513 433
imp 6558 89
all 6559
imp 6560 89
= 4440 5
imp 6562 89
all 6563
imp 6564 89
imp 6565 6517
imp 6561 6566
+ 725 433
+ 6568 1
= 6569 17
imp 6570 89
all 6571
imp 6572 89
= 6569 5
imp 6574 89
all 6575
imp 6576 89
imp 118 6577
imp 6573 6578
all 6579
spec 135 6447 974
spec 6580 122 6581
spec 6567 6524 6582
mp 6456 6583 974
= 122 6524
= 137 1
imp 6586 6565
spec 120 122 974
spec 6587 6524 6588
= 1 6467
spec 3 122 974
refl 6524
law 6592
subst 6590 6524 122 6591 6593
mp 6585 6589 6594
mp 6557 6584 6595
mp 6501 6553 6596
mp 6471 6497 6597
mp 6463 6464 6598
mp 309 6459 6599
intro 6600
all 2440
imp 6602 89
= 6452 434
imp 6604 89
all 6605
imp 6606 89
= 6513 1419
imp 6608 89
all 6609
imp 6610 89
= 2453 5
imp 6612 89
all 6613
imp 6614 89
imp 6615 6517
imp 6611 6616
spec 6580 469 6581
spec 6617 122 6618
= 6447 469
= 6451 1
imp 6621 6517
spec 120 6447 974
spec 6622 469 6623
= 1 434
refl 469
law 6626
subst 6625 469 6447 974 6627
mp 6620 6624 6628
mp 6607 6619 6629
all 2518
imp 6631 89
= 1478 1663
imp 6633 89
all 6634
imp 6635 89
= 2453 1668
imp 6637 89
all 6638
imp 6639 89
+ 1668 1
= 6641 5
imp 6642 89
all 6643
imp 6644 89
imp 6645 6615
imp 6640 6646
+ 1344 1
= 6648 17
imp 6649 89
all 6650
imp 6651 89
= 6648 5
imp 6653 89
all 6654
imp 6655 89
imp 118 6656
imp 6652 6657
all 6658
spec 135 469 974
spec 6659 467 6660
spec 6647 122 6661
= 4440 433
imp 6663 89
all 6664
imp 6665 89
= 4445 725
imp 6667 89
all 6668
imp 6669 89
= 2453 1502
imp 6671 89
all 6672
imp 6673 89
imp 118 6674
imp 6670 6675
= 6206 1284
imp 6677 89
all 6678
imp 6679 89
+ 1920 1
= 6681 1529
imp 6682 89
all 6683
imp 6684 89
imp 118 6685
imp 6680 6686
all 6687
= 6261 122
imp 6689 89
all 6690
imp 6691 89
+ 2012 1
= 6693 158
imp 6694 89
all 6695
imp 6696 89
imp 118 6697
imp 6692 6698
all 6699
all 6700
spec 167 137 974
spec 6701 137 6702
spec 6688 1 6703
spec 6676 5 6704
spec 107 137 974
mp 6666 6705 6706
mp 214 6707 5030
mp 6636 6662 6708
= 1663 1
imp 6710 6645
spec 120 467 974
spec 6711 122 6712
mp 1901 6713 974
mp 6632 6709 6714
mp 6603 6630 6715
mp 6456 6601 6716
mp 1041 974 6717
intro 6718
= 1011 137
imp 6720 89
all 6721
imp 6722 89
spec 6721 1 974
= 3908 6451
+ 1 1502
= 6726 4576
= 1502 137
imp 6727 6728
+ 1 1920
= 6730 13
= 1920 5
imp 6731 6732
all 6733
spec 46 436 974
spec 6734 122 6735
spec 6729 137 6736
= 5277 1
+ 1663 436
+ 1668 1502
= 6740 1
* 433 25
* 725 145
= 6743 1
= 6743 1011
refl 6742
law 6746
subst 6745 25 5 974 6747
subst 6744 434 6451 974 6748
= 1 6743
* 725 123
+ 1668 1011
= 6751 6752
* 1284 8
+ 1529 1310
= 6754 6755
all 6756
spec 74 433 974
spec 6757 17 6758
spec 6753 1 6759
subst 6750 6742 6739 6760 6747
subst 6741 6742 6451 6749 6761
= 5277 6726
= 1 1668
refl 1663
law 6765
subst 6764 1663 137 974 6766
refl 3908
law 6768
subst 6763 137 1663 6767 6769
subst 6738 6739 6451 6762 6770
mp 6725 6737 6771
mp 1038 6724 6772
intro 6773
mp 6723 974 6774
intro 6775
gen 6776
mp 117 974 6777
intro 6778
dne 6779
mp 1041 974 6780
intro 6781
mp 210 6719 6782
intro 6783
dne 6784
mp 1041 974 6785
intro 6786
gen 6787
mp 6450 974 6788
intro 6789
dne 6790
mp 1037 974 6791
intro 6792
gen 6793
mp 397 974 6794
intro 6795
dne 6796
intro 6797
intro 6798
gen 6799
gen 6800
gen 6801
mp 411 6446 6802
intro 6803
mp 378 974 974
intro 6805
intro 6806
mp 380 974 6807
intro 6808
dne 6809
mp 249 974 974
intro 6811
intro 6812
mp 377 6810 6813
intro 6814
dne 6815
mp 249 974 6816
mp 380 974 5328
intro 6818
dne 6819
mp 368 974 6820
mp 896 974 974
intro 6822
intro 6823
mp 898 1403 6824
intro 6825
dne 6826
spec 895 1 6827
mp 372 6828 974
mp 368 6829 974
intro 6830
intro 6831
gen 6832
mp 384 6821 6833
intro 6834
mp 387 6817 6835
intro 6836
intro 6837
gen 6838
gen 6839
gen 6840
mp 394 6804 6841
intro 6842
+ 17 51
+ 6844 1
+ 5 51
= 6845 6846
imp 6847 89
all 6848
imp 6849 89
= 6472 18
imp 6851 89
all 6852
imp 6853 89
= 138 17
imp 6855 89
all 6856
imp 6857 89
imp 6854 6858
all 6859
spec 176 5 974
spec 6860 1 6861
spec 174 51 6862
= 179 6846
imp 6864 89
all 6865
imp 6866 89
= 6845 178
imp 6868 89
all 6869
imp 6870 89
+ 122 51
+ 6872 1
= 6873 272
imp 6874 89
all 6875
imp 6876 89
= 6873 5
imp 6878 89
all 6879
imp 6880 89
imp 3703 6881
imp 6877 6882
+ 1 51
+ 137 51
+ 6885 1
= 6886 17
imp 6887 89
all 6888
imp 6889 89
= 6886 5
imp 6891 89
all 6892
imp 6893 89
imp 118 6894
imp 6890 6895
all 6896
spec 135 6846 974
spec 6897 6 6898
spec 6883 6884 6899
= 6846 6
= 6844 1
imp 6902 6881
spec 120 6846 974
spec 6903 6 6904
+ 51 5
= 1 178
= 178 1
spec 4181 51 4182
= 1 6844
s 5545
+ 17 0
s 6912
= 6913 203
refl 6911
law 6915
subst 6914 5545 5 5547 6916
addS 5 0
law 6918
subst 6902 6911 6 6917 6919
refl 6846
law 6921
subst 6910 6846 6 6920 6922
subst 6908 6846 6906 6909 6923
refl 6
law 6925
subst 6907 6 6906 6924 6926
subst 6902 6906 6 6927 6909
mp 6901 6905 6928
mp 6871 6900 6929
= 7 6846
imp 6931 89
all 6932
imp 6933 89
imp 196 3703
imp 4462 6935
= 568 17
imp 6937 89
all 6938
imp 6939 89
imp 118 4395
imp 6940 6941
all 6942
spec 135 6 974
spec 6943 203 6944
spec 6936 6884 6945
mp 183 6946 974
= 203 6884
= 6 1
imp 6949 196
spec 120 203 974
spec 6950 6884 6951
= 1 6846
spec 15 1 974
spec 14 51 6954
refl 6884
law 6956
subst 6953 6884 260 6955 6957
= 6846 1
s 2571
= 6911 203
add0 1
law 6962
refl 6960
law 6964
subst 6961 2571 1 6963 6965
addS 1 0
law 6967
subst 6959 6960 203 6966 6968
subst 6953 6884 203 6969 6957
subst 6949 6884 260 6955 6970
subst 6949 260 6884 6958 6971
mp 6948 6952 6972
mp 6934 6947 6973
mp 6867 6930 6974
mp 6850 6863 6975
intro 6976
gen 6977
gen 6978
mp 364 6843 6979
intro 6980
imp 328 89
all 6982
imp 6983 89
imp 4108 89
all 6985
imp 6986 89
spec 6985 1 974
imp 541 4108
imp 608 4133
all 6990
imp 4227 4160
all 6992
all 6993
spec 332 122 974
spec 6994 17 6995
spec 6991 5 6996
spec 6989 1 6997
mp 299 6998 974
mp 328 6988 6999
intro 7000
mp 6987 974 7001
intro 7002
gen 7003
mp 301 974 7004
intro 7005
dne 7006
mp 6984 974 7007
intro 7008
gen 7009
mp 304 5065 7010
intro 7011
dne 7012
mp 359 974 7013
intro 7014
= 5 5
imp 201 7016
+ 59 17
= 7018 17
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
imp 196 7023
imp 7024 89
imp 264 7025
imp 7026 89
imp 7017 7027
imp 7028 89
spec 357 5 974
intro 3324
mp 7017 974 7031
mp 7026 7032 5130
intro 7033
mp 7029 7030 7034
intro 7035
mp 359 974 7036
intro 7037
mp 202 7015 7038
intro 7039
dne 7040
gen 7041
gen 7042
mp 361 6981 7043
intro 7044
mp 311 974 5167
mp 294 974 5158
spec 319 5 974
mp 298 974 4242
intro 7049
dne 7050
mp 296 7048 7051
intro 7052
mp 321 7047 7053
intro 7054
intro 7055
mp 325 7046 7056
intro 7057
intro 7058
gen 7059
gen 7060
gen 7061
gen 7062
mp 333 7045 7063
intro 7064
spec 265 1 974
mp 264 7066 974
imp 833 89
all 7068
imp 7069 89
imp 4035 89
all 7071
imp 7072 89
subst 335 5 203 974 3324
= 7 178
imp 7075 89
all 7076
imp 7077 89
+ 4478 5
= 7079 137
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
imp 7078 7084
imp 7085 89
imp 7086 89
all 7087
spec 289 1 974
spec 288 17 7089
+ 4490 1
= 7091 433
imp 7092 89
imp 3683 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
= 7 569
imp 7102 89
all 7103
imp 7104 89
+ 574 1
= 7106 725
imp 7107 89
imp 7105 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
spec 7114 1 974
= 179 272
imp 7118 89
all 7119
imp 7120 89
imp 7121 7081
imp 7122 89
spec 7096 5 974
mp 7121 974 974
mp 7080 7125 974
intro 7126
mp 7123 7124 7127
intro 7128
mp 7098 7117 7129
intro 7130
mp 7116 974 7131
intro 7132
gen 7133
mp 7082 974 7134
intro 7135
dne 7136
intro 7137
mp 7083 974 974
intro 7139
intro 7140
mp 7085 974 7141
intro 7142
dne 7143
mp 7083 7138 7144
intro 7145
mp 7078 974 974
intro 7147
intro 7148
mp 7085 974 7149
intro 7150
dne 7151
mp 7078 7146 7152
intro 7153
mp 7086 7154 974
mp 7101 974 7155
intro 7156
gen 7157
mp 7088 7090 7158
intro 7159
dne 7160
subst 7073 203 5 7074 7161
mp 7070 974 7162
intro 7163
gen 7164
mp 206 7067 7165
intro 7166
dne 7167
intro 7168
gen 7169
gen 7170
mp 308 7065 7171
intro 7172
= 278 178
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
imp 276 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
imp 288 7183
all 7184
= 7079 0
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
imp 7078 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
ind 288
+ 58 0
= 7197 0
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
imp 270 7202
imp 7203 89
spec 7193 0 974
spec 270 1 974
mp 270 974 7206
* 203 0
+ 7208 0
= 7209 0
spec 7199 0 974
* 6 0
+ 7212 0
= 7213 1
mul0 203
law 7215
add0 7208
law 7217
subst 7214 7208 0 7216 7218
mp 7210 7211 7219
intro 7220
mp 7201 7207 7221
intro 7222
mp 7204 7205 7223
intro 7224
mp 7195 7196 7225
+ 577 5
= 7227 272
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
imp 3683 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
mp 282 974 974
intro 7238
intro 7239
mp 284 974 7240
intro 7241
dne 7242
* 569 1
+ 7244 5
= 7245 567
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
imp 7105 7250
imp 7251 89
imp 7252 89
all 7253
imp 7254 89
= 6 272
imp 7256 89
s 178
+ 7258 1
= 7259 567
imp 7260 89
all 7261
imp 7262 89
+ 577 178
= 7264 272
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
imp 7263 7269
imp 7270 89
spec 7253 6 974
= 179 567
imp 7273 89
all 7274
imp 7275 89
imp 6908 89
s 272
+ 7278 1
= 7279 5
imp 7280 89
all 7281
imp 7282 89
imp 7277 7283
imp 3703 7284
spec 220 6 974
spec 7285 272 7286
mp 7276 7287 974
mp 7257 7288 974
mp 7263 974 7289
+ 277 6
= 7291 178
spec 7266 1 974
+ 574 178
= 7294 1
s 278
+ 574 17
s 7297
= 7298 203
refl 7296
law 7300
subst 7299 278 17 974 7301
addS 277 5
law 7303
subst 7295 7296 178 7302 7304
mp 7292 7293 7305
intro 7306
mp 7268 7290 7307
intro 7308
mp 7271 7272 7309
intro 7310
mp 7255 974 7311
intro 7312
+ 577 0
= 7314 272
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
imp 4391 7319
imp 7320 89
spec 7253 0 974
spec 270 122 974
mp 4391 974 7323
* 272 203
+ 7325 0
= 7326 178
spec 7316 203 974
+ 4909 0
= 7329 1
+ 277 272
= 4752 1
+ 64 1
+ 64 178
= 7333 7334
= 1 567
subst 6907 6 272 974 6926
refl 272
law 7338
subst 7336 272 6 7337 7339
+ 58 6
refl 7341
law 7342
subst 7335 6 272 7340 7343
subst 7332 7291 178 7305 7344
mulS 272 1
law 7346
add0 7325
law 7348
subst 7330 7325 7331 7347 7349
subst 7330 7331 178 7345 7350
mp 7327 7328 7351
intro 7352
mp 7318 7324 7353
intro 7354
mp 7321 7322 7355
intro 7356
mp 7255 974 7357
intro 7358
mp 7257 7313 7359
intro 7360
dne 7361
mp 7255 974 7362
intro 7363
gen 7364
mp 281 7243 7365
intro 7366
dne 7367
intro 7368
mp 276 974 974
intro 7370
intro 7371
mp 284 974 7372
intro 7373
dne 7374
mp 276 7369 7375
mp 7237 974 7376
intro 7377
gen 7378
mp 287 974 7379
intro 7380
dne 7381
intro 7382
gen 7383
mp 7185 7226 7384
gen 7385
mp 290 7173 7386
intro 7387
gen 5154
mp 271 7388 7389
intro 7390
spec 208 1 974
mp 202 7392 5128
intro 7393
gen 7394
mp 266 7391 7395
intro 7396
mp 102 974 3331
spec 92 1 974
mp 92 974 7399
intro 974
intro 7401
gen 7402
mp 252 7400 7403
intro 7404
mp 255 7398 7405
intro 7406
gen 7407
mp 259 7397 7408
intro 7409
spec 224 1 974
spec 223 0 7411
mp 243 7412 974
mp 112 7413 5059
intro 7414
gen 7415
mp 245 7410 7416
intro 7417
imp 127 89
= 231 230
= 123 137
imp 7421 89
all 7422
imp 7423 89
= 230 1421
imp 7425 3739
imp 7424 7426
= 1421 231
imp 7428 609
imp 6858 7429
all 7430
spec 236 5 974
spec 7431 17 7432
spec 7427 1 7433
imp 3693 89
imp 7435 3666
spec 216 17 974
spec 7436 5 7437
mp 7419 7438 974
mp 687 7434 7439
* 122 6
= 1 7441
refl 230
law 7443
subst 7442 230 231 974 7444
mp 7420 7440 7445
subst 335 5 17 7446 3324
mp 37 974 7447
intro 7448
= 1421 230
imp 7450 2664
imp 142 7451
= 1903 231
imp 7453 4306
imp 6492 7454
all 7455
spec 236 17 974
spec 7456 5 7457
spec 7452 1 7458
mp 127 7459 974
mp 232 7460 974
mp 37 974 7461
intro 7462
mp 7419 7449 7463
intro 7464
dne 7465
intro 7466
gen 7467
gen 7468
gen 7469
mp 240 7418 7470
intro 7471
* 1 6
= 7473 0
= 137 138
+ 137 0
= 1 7476
refl 4066
law 7478
subst 7477 4066 122 4068 7479
subst 7475 0 1 5126 7480
subst 6586 123 17 974 7481
intro 7482
= 7333 0
= 2309 0
imp 7485 201
spec 228 64 974
spec 7486 1 7487
+ 1187 5
= 7489 1
* 5 178
= 1 7491
mulS 1 5
law 7493
refl 7473
law 7495
subst 7492 7473 7333 7494 7496
subst 7490 7473 0 974 7497
mp 7484 7488 7498
mp 201 7483 7499
intro 7500
+ 7441 7473
+ 7441 0
= 7502 7503
+ 1 7491
= 7505 2571
= 7491 0
imp 7506 7507
* 17 272
+ 1 7509
= 7510 13
= 7509 5
imp 7511 7512
all 7513
spec 46 7473 974
spec 7514 0 7515
spec 7508 7441 7516
* 137 178
+ 7518 7491
= 7519 1
* 123 6
* 6353 178
= 7522 1
* 17 6
* 122 178
= 7525 1
+ 7518 0
= 1 7527
add0 7441
law 7529
refl 7503
law 7531
subst 7528 7503 7441 7530 7532
= 1 7518
refl 7441
law 7535
subst 7534 7441 7524 974 7536
subst 7526 7441 7503 7533 7537
* 1 178
= 7522 7539
refl 7521
law 7541
subst 7540 123 17 974 7542
subst 7523 7524 7503 7538 7543
+ 1577 122
+ 64 7545
+ 1 7546
= 1 7522
* 6008 6906
+ 5 137
+ 51 17
* 7550 7551
= 7552 1
+ 1 64
+ 7554 7545
+ 5 1187
+ 7556 1
+ 5 2309
= 7557 7558
spec 23 1 974
spec 22 64 7560
spec 7559 7545 7561
* 1 6906
* 122 6906
+ 7563 7564
* 5 7551
* 137 7551
+ 7566 7567
= 7568 1
+ 7554 7564
+ 7556 7567
= 7571 7557
= 7567 1
+ 122 1577
spec 5626 1577 5627
* 122 51
+ 7576 158
+ 2945 156
= 7578 1
+ 122 158
+ 137 156
= 7581 138
refl 7580
law 7583
subst 7582 158 1577 1626 7584
+ 1 156
= 7578 7586
spec 53 122 974
refl 7577
law 7589
subst 7587 7576 122 7588 7590
subst 7579 7580 7574 7585 7591
* 137 260
+ 2945 469
= 7593 7594
* 433 8
+ 434 436
= 7596 7597
all 7598
spec 74 122 974
spec 7599 51 7600
spec 7595 5 7601
subst 7573 7577 7574 7592 7602
subst 7573 7574 7545 7575 7603
refl 7570
law 7605
subst 7572 7564 7545 7604 7606
+ 1 7567
= 7568 7608
= 7566 1
+ 52 64
* 5 51
+ 7612 1187
+ 1 1187
= 7613 7614
spec 53 1 974
refl 7611
law 7617
subst 7615 52 1 7616 7618
* 5 260
+ 7612 59
= 7620 7621
spec 74 1 974
spec 73 51 7623
spec 7622 5 7624
subst 7610 7611 7554 7619 7625
refl 7565
law 7627
subst 7609 7563 7554 7626 7628
subst 7569 7570 7555 7607 7629
* 7550 1
+ 59 469
= 7631 7632
spec 80 1 974
spec 79 122 7634
spec 7633 6906 7635
subst 7553 7565 7555 7630 7636
subst 7553 7555 7547 7562 7637
* 6008 6
* 7550 178
= 7640 7631
refl 7639
law 7642
subst 7641 6 6906 6924 7643
spec 5626 1 5627
subst 7540 123 6008 7645 7542
subst 7523 7639 7549 7644 7646
subst 7523 7549 7547 7638 7647
subst 7548 7521 7547 7648 7542
+ 7545 7554
+ 744 137
+ 7651 7556
= 7652 1
+ 64 122
+ 1 7654
+ 1577 7655
+ 1187 137
+ 5 7657
+ 744 7658
= 7659 1
+ 1577 7654
+ 1 7661
+ 744 7657
+ 5 7663
= 7664 8
+ 744 2309
+ 744 1
+ 1187 7667
= 7666 7668
+ 1574 8
+ 1574 1
+ 5 7671
= 7670 7672
all 7673
spec 34 1577 974
spec 7674 64 7675
spec 7669 122 7676
refl 7662
law 7678
subst 7665 7661 7546 7677 7679
+ 744 8
+ 5 7667
= 7681 7682
spec 7674 1 7675
spec 7683 7654 7684
subst 7660 7662 7547 7680 7685
+ 122 7554
+ 1577 7687
+ 137 7556
+ 744 7689
= 7690 7667
= 7689 1
+ 122 64
+ 1 7693
+ 137 1187
+ 5 7695
= 7696 8
spec 5626 64 5627
refl 7694
law 7699
subst 7697 7693 7654 7698 7700
+ 137 8
+ 5 138
= 7702 7703
+ 433 8
+ 5 4440
= 7705 7706
all 7707
spec 34 122 974
spec 7708 1 7709
spec 7704 64 7710
subst 7692 7694 7655 7701 7711
refl 7688
law 7713
subst 7691 7687 7655 7712 7714
+ 7651 1
+ 744 138
= 7716 7717
+ 1574 5
+ 7719 1
= 7720 7670
all 7721
spec 23 1577 974
spec 7722 122 7723
spec 7718 7554 7724
subst 7653 7688 7656 7715 7725
subst 7653 7656 7547 7686 7726
+ 7545 7473
+ 7651 7491
= 7729 7716
= 7491 1
= 7491 59
subst 7732 6 6906 6924 7496
subst 7731 7563 7554 7626 7733
refl 7728
law 7735
subst 7730 7473 7554 7734 7736
= 7519 7505
= 7518 1
= 7518 469
subst 7740 6 6906 6924 7536
subst 7739 7564 7545 7604 7741
refl 7502
law 7743
subst 7738 7441 7545 7742 7744
subst 7520 7728 7650 7737 7745
subst 7520 7650 7547 7727 7746
subst 7520 7547 7521 7649 7747
subst 7520 7521 7503 7544 7748
mp 7504 7517 7749
mp 7474 7501 7750
mp 2664 974 7751
intro 7752
gen 7753
mp 126 974 7754
intro 7755
dne 7756
intro 7757
intro 7758
gen 7759
gen 7760
gen 7761
mp 237 7472 7762
intro 7763
+ 5 203
= 7765 0
= 203 0
imp 7766 7767
imp 227 7768
all 7769
= 2571 0
imp 7771 860
ind 227
mp 7772 7773 5120
= 9 0
nz 8
law 7776
s 18
= 7778 1
+ 17 6
= 1 7780
addS 5 1
law 7782
refl 7765
law 7784
subst 7781 7765 9 7783 7785
subst 7779 7765 0 974 7786
mp 7775 7777 7787
intro 7788
dne 7789
intro 7790
intro 7791
gen 7792
mp 7770 7774 7793
gen 7794
mp 229 7764 7795
intro 7796
= 179 17
imp 7798 89
all 7799
imp 7800 89
spec 191 5 974
spec 6943 1 6944
spec 3705 5 7803
imp 611 3703
imp 131 7805
spec 220 5 974
spec 7806 1 7807
mp 118 7808 974
mp 197 7809 974
mp 196 7804 7810
mp 214 7811 974
mp 7801 7802 7812
intro 7813
dne 7814
intro 7815
intro 7816
gen 7817
gen 7818
mp 225 7797 7819
intro 7820
mp 202 7392 974
= 568 122
imp 7823 89
all 7824
imp 7825 89
spec 7824 1 974
+ 567 5
= 7828 1
= 1 143
refl 145
law 7831
subst 7830 145 17 974 7832
subst 310 17 145 7833 5162
= 7828 138
+ 51 6008
+ 122 203
+ 137 6
= 1 7838
= 7838 1
+ 122 260
+ 137 6906
= 7842 1
+ 51 123
+ 51 6353
= 7845 260
refl 7844
law 7847
subst 7846 123 6008 7645 7848
+ 137 260
+ 51 138
= 7850 7851
spec 7708 51 7709
spec 7852 1 7853
subst 7843 7844 7836 7849 7854
= 7838 138
refl 7837
law 7857
subst 7856 203 260 6971 7858
subst 7840 7841 7836 7855 7859
subst 7839 7837 7836 7860 7858
+ 51 122
+ 7862 1
+ 51 137
+ 7864 5
= 7865 1
+ 7864 1
= 7867 7851
+ 6906 1
+ 51 8
= 7869 7870
all 7871
spec 23 51 974
spec 7872 122 7873
spec 7868 1 7874
subst 7866 7844 7836 7849 7875
= 7828 13
= 567 1
spec 5626 51 5627
= 1 6885
= 6885 1
s 4066
s 7476
= 7883 203
refl 7882
law 7885
subst 7884 4066 122 4068 7886
addS 122 0
law 7888
subst 7881 7882 272 7887 7889
refl 6872
law 7891
subst 7880 6872 272 7890 7892
subst 7878 6872 7862 7879 7893
refl 589
law 7895
subst 7877 272 7862 7894 7896
subst 7829 7863 7836 7876 7897
subst 7829 7836 7837 7861 7898
subst 7835 203 5 7074 7899
subst 7829 145 17 7834 7900
mp 3696 7827 7901
intro 7902
mp 7826 974 7903
intro 7904
gen 7905
mp 206 7822 7906
intro 7907
dne 7908
mp 3699 974 7909
intro 7910
= 122 123
= 1 4066
add0 17
law 7914
refl 6912
law 7916
subst 7913 6912 17 7915 7917
subst 7912 0 1 5126 7918
subst 2707 25 5 974 7919
mp 37 974 7920
intro 7921
dne 7922
mp 3699 974 7923
intro 7924
mp 202 7911 7925
intro 7926
dne 7927
mp 3699 974 7928
intro 7929
gen 7930
mp 117 974 7931
intro 7932
dne 7933
intro 7934
intro 7935
gen 7936
gen 7937
mp 221 7821 7938
intro 7939
imp 196 89
= 8 178
imp 7942 89
all 7943
imp 7944 89
imp 7941 7945
all 7946
imp 216 7947
all 7948
imp 112 89
imp 7950 243
all 7951
ind 216
mp 112 974 5059
intro 7954
dne 7955
intro 7956
gen 7957
mp 7952 7953 7958
= 8 567
imp 7960 89
all 7961
imp 7962 89
spec 185 1 974
spec 184 17 7964
spec 7436 1 974
imp 3693 4423
spec 185 17 974
spec 7967 1 7968
mp 131 7969 974
subst 4395 203 5 7074 7970
mp 3699 974 7971
intro 7972
mp 5022 7966 7973
mp 5026 7965 7974
subst 7963 203 5 7074 7975
mp 3595 974 7976
intro 7977
gen 7978
mp 206 7822 7979
intro 7980
dne 7981
mp 7945 974 7982
intro 7983
= 8 272
imp 7985 89
all 7986
imp 7987 89
spec 112 6 974
subst 7988 0 1 5126 7989
mp 7945 974 7990
intro 7991
mp 202 7984 7992
intro 7993
dne 7994
intro 7995
gen 7996
intro 7997
gen 7998
mp 7949 7959 7999
mp 217 7940 8000
intro 8001
imp 7767 89
= 6 203
imp 8004 89
all 8005
imp 8006 89
imp 8003 8007
imp 208 8008
all 8009
imp 860 89
= 0 203
imp 8012 89
all 8013
imp 8014 89
imp 8011 8015
ind 208
mp 860 974 2391
intro 8018
dne 8019
intro 8020
mp 8016 8017 8021
= 203 203
spec 8005 1 974
refl 203
law 8025
mp 8023 8024 8026
intro 8027
intro 8028
intro 8029
gen 8030
mp 8010 8022 8031
mp 209 8002 8032
intro 8033
mp 196 7804 974
spec 120 1 974
spec 119 5 8036
subst 335 5 1 974 3324
mp 2282 8037 8038
mp 214 8035 8039
mp 7801 7802 8040
intro 8041
intro 8042
gen 8043
gen 8044
mp 200 8034 8045
intro 8046
nz 1
law 8048
= 7765 5545
+ 1 6
= 8051 2571
= 6 0
imp 8052 8053
+ 1 178
= 8055 13
= 178 5
imp 8056 8057
all 8058
spec 46 203 974
spec 8059 0 8060
spec 8054 5 8061
= 7780 1
+ 178 5
= 8064 1
= 1 6912
refl 5545
law 8067
subst 8066 5545 5 5547 8068
subst 8065 5 5545 8069 974
+ 51 13
= 1 8064
+ 7551 5
= 8073 1
+ 51 18
= 8075 260
refl 7870
law 8077
subst 8076 8 13 6437 8078
+ 7551 1
+ 51 25
= 8080 8081
spec 7872 5 7873
spec 8082 1 8083
subst 8074 7870 8071 8079 8084
= 8064 13
refl 7
law 8087
subst 8086 6 6906 6924 8088
subst 8065 7869 8071 8085 8089
subst 8072 7 8071 8090 8088
+ 5 260
+ 17 6906
= 8093 1
+ 17 260
= 8095 8081
+ 122 8
+ 5 123
= 8097 8098
all 8099
spec 34 5 974
spec 8100 51 8101
spec 8096 1 8102
subst 8094 7870 8071 8079 8103
= 7780 25
subst 8105 203 260 6971 7785
subst 8063 8092 8071 8104 8106
subst 8063 8071 7 8091 8107
subst 8063 7 5545 8070 8108
mp 8050 8062 8109
mp 7767 8049 8110
mp 89 974 8111
intro 8112
gen 8113
mp 189 974 8114
intro 8115
dne 8116
intro 8117
gen 8118
mp 192 8047 8119
intro 8120
spec 4460 1 974
+ 272 5
= 8123 203
= 1 145
refl 25
law 8126
subst 8125 25 5 974 8127
subst 335 5 25 8128 3324
= 8123 1
+ 51 42
s 25
s 145
= 1 8133
= 8133 1
+ 42 51
+ 5977 51
= 8137 1
+ 1 7551
= 8092 7870
spec 34 1 974
spec 33 51 8141
spec 8140 17 8142
+ 1 6844
+ 5 6872
= 8145 8
spec 6009 51 6010
refl 8144
law 8148
subst 8146 6844 7551 8147 8149
+ 5977 1
= 8151 8098
spec 22 17 7560
spec 8152 51 8153
subst 8138 8144 8139 8150 8154
subst 8138 8139 8131 8143 8155
s 42
= 1 8137
+ 42 0
s 8159
+ 5977 0
s 8161
= 8162 203
add0 42
law 8164
refl 8160
law 8166
subst 8163 8159 42 8165 8167
addS 42 0
law 8169
subst 8138 8160 8157 8168 8170
refl 8136
law 8172
subst 8158 8136 8157 8171 8173
= 8133 203
refl 8132
law 8176
subst 8175 25 42 6011 8177
subst 8135 8157 8136 8174 8178
subst 8135 8136 8131 8156 8179
subst 8134 8132 8131 8180 8177
+ 7862 5
= 8182 1
+ 51 145
= 8184 260
refl 8081
law 8186
subst 8185 25 42 6011 8187
= 7863 7844
spec 7872 17 7873
spec 8189 1 8190
subst 8183 8081 8131 8188 8191
= 8123 13
= 272 1
= 1 6872
= 6872 1
= 7882 203
refl 6913
law 8198
subst 8197 6912 17 7915 8199
addS 17 0
law 8201
subst 8196 6913 178 8200 8202
refl 6844
law 8204
subst 8195 6844 178 8203 8205
subst 8194 6844 7551 8147 8206
refl 179
law 8208
subst 8193 178 7551 8207 8209
subst 8130 8080 8131 8192 8210
subst 8130 8131 8132 8181 8211
subst 8124 25 5 8129 8212
mp 180 8122 8213
intro 8214
mp 4462 974 8215
intro 8216
gen 8217
mp 117 974 8218
intro 8219
dne 8220
intro 8221
gen 8222
gen 8223
mp 186 8121 8224
intro 8225
spec 140 1 974
+ 123 5
= 8228 18
= 6472 123
= 6353 122
imp 8230 8231
+ 433 17
+ 8233 1
= 8234 8
= 8233 5
imp 8235 8236
all 8237
spec 40 123 974
spec 8238 17 8239
spec 8232 5 8240
+ 6353 17
= 8242 1
+ 1 5977
+ 143 5
= 1 8245
= 8245 1
+ 6272 5
= 8248 1
+ 5 6008
spec 8100 1 8101
spec 32 122 8251
+ 17 6353
= 8253 25
refl 8098
law 8255
subst 8254 123 6008 7645 8256
+ 6272 1
+ 17 138
= 8258 8259
= 169 8097
all 8261
spec 23 5 974
spec 8262 122 8263
spec 8260 1 8264
subst 8249 8098 8250 8257 8265
subst 8249 8250 8244 8252 8266
= 8245 13
refl 169
law 8269
subst 8268 145 5977 6297 8270
subst 8247 8151 8244 8267 8271
subst 8246 169 8244 8272 8270
+ 6008 5
+ 7550 17
= 8275 1
+ 1 145
+ 5 143
= 8278 8
refl 8277
law 8280
subst 8279 145 5977 6297 8281
+ 7550 1
= 8283 7703
spec 22 122 7560
spec 8284 5 8285
subst 8276 8277 8244 8282 8286
= 8242 42
refl 8228
law 8289
subst 8288 123 6008 7645 8290
subst 8243 8274 8244 8287 8291
subst 8243 8244 169 8273 8292
subst 8243 169 18 974 8293
mp 8229 8241 8294
mp 124 8227 8295
intro 8296
mp 142 974 8297
intro 8298
gen 8299
mp 172 974 8300
intro 8301
dne 8302
intro 8303
gen 8304
gen 8305
gen 8306
mp 177 8226 8307
intro 8308
= 2427 156
imp 8310 89
all 8311
imp 8312 89
+ 1583 1
= 8314 1581
imp 8315 89
all 8316
imp 8317 89
+ 1577 469
+ 1581 8319
= 8320 156
spec 8316 8319 974
+ 744 64
+ 1583 8323
= 8324 1191
+ 725 17
= 1 8326
refl 6483
law 8328
subst 8327 6483 137 974 8329
subst 1004 137 6483 8330 4590
* 8326 5
+ 744 8332
+ 1583 8333
* 8326 1
= 8334 8335
= 1 6353
refl 123
law 8338
subst 8337 123 17 974 8339
subst 310 17 123 8340 5162
= 8334 1
+ 1577 1574
+ 1684 8343
+ 64 8344
* 6483 123
* 8326 6353
= 1 8347
= 8347 1
+ 5 433
* 8350 6008
+ 17 725
* 8352 7550
= 8353 1
+ 64 1577
+ 1684 1574
+ 8355 8356
+ 1187 744
+ 1754 3105
+ 8358 8359
= 8360 1
+ 1577 8356
+ 64 8362
+ 744 8359
+ 1187 8364
= 8365 2309
+ 1754 1
+ 744 8367
+ 1754 7667
= 8368 8369
spec 7674 1684 7675
spec 8370 1574 8371
refl 8363
law 8373
subst 8366 8362 8344 8372 8374
+ 8358 1
= 8376 7668
+ 749 5
+ 8378 1
+ 749 8
= 8379 8380
all 8381
spec 23 64 974
spec 8382 1577 8383
spec 8377 8356 8384
subst 8361 8363 8345 8375 8385
* 5 6008
* 433 6008
+ 8387 8388
* 17 7550
* 725 7550
+ 8390 8391
= 8392 1
+ 8355 8388
+ 8358 8391
= 8395 8376
= 8391 1
+ 436 1581
+ 1502 1583
= 8399 1
+ 1684 1581
+ 1754 1583
= 8402 8367
refl 8401
law 8404
subst 8403 1581 1574 1589 8405
+ 1 1583
= 8399 8407
refl 8398
law 8409
subst 8408 436 1684 1881 8410
subst 8400 8401 8356 8406 8411
* 725 8
+ 1502 1011
= 8413 8414
spec 6757 1 6758
spec 8415 122 8416
subst 8397 8398 8356 8412 8417
refl 8394
law 8419
subst 8396 8388 8356 8418 8420
+ 1 8391
= 8392 8422
= 8390 1
+ 59 1577
+ 69 744
+ 1 744
= 8426 8427
= 70 2083
spec 66 5 974
spec 8429 1 8430
refl 8425
law 8432
subst 8428 59 64 8431 8433
* 122 8
+ 158 316
= 8435 8436
all 8437
spec 74 5 974
spec 8438 1 8439
spec 72 122 8440
subst 8424 8425 8355 8434 8441
refl 8389
law 8443
subst 8423 8387 8355 8442 8444
subst 8393 8394 8357 8421 8445
* 8352 1
+ 70 1011
= 8447 8448
* 145 1
+ 316 59
= 8450 8451
all 8452
spec 80 5 974
spec 8453 433 8454
spec 8449 6008 8455
subst 8354 8389 8357 8446 8456
subst 8354 8357 8345 8386 8457
* 8350 123
* 8352 6353
= 8460 8447
refl 8459
law 8462
subst 8461 123 6008 7645 8463
* 1 6353
= 8347 8465
spec 6078 5 6079
refl 8346
law 8468
subst 8466 6483 8350 8467 8469
subst 8349 8459 8351 8464 8470
subst 8349 8351 8345 8458 8471
subst 8348 8346 8345 8472 8469
+ 1684 1577
+ 64 8474
+ 1574 8475
+ 1754 744
+ 1187 8477
+ 3105 8478
= 8479 1
+ 1574 8474
+ 64 8481
+ 3105 8477
+ 1187 8483
= 8484 2309
= 8483 1
+ 1574 1577
+ 1684 8487
+ 3105 744
+ 1754 8489
= 8490 8367
+ 3105 1
+ 1 3105
= 8492 8493
spec 15 1574 974
spec 8494 1577 8495
refl 8488
law 8497
subst 8491 8487 8343 8496 8498
+ 3105 8367
+ 1754 8492
= 8500 8501
+ 1934 8
+ 1934 1
+ 5 8504
= 8503 8505
all 8506
spec 34 1574 974
spec 8507 1684 8508
spec 8502 1577 8509
subst 8486 8488 8344 8499 8510
refl 8482
law 8512
subst 8485 8481 8344 8511 8513
+ 3105 2309
+ 1187 8492
= 8515 8516
spec 8507 64 8508
spec 8517 8474 8518
subst 8480 8482 8345 8514 8519
* 6483 1
+ 1577 8521
+ 1574 8522
+ 3105 8333
= 8524 8492
= 8333 1
+ 64 1684
+ 1577 8527
+ 1187 1754
+ 744 8529
= 8530 1
+ 1577 1684
+ 64 8532
+ 744 1754
+ 1187 8534
= 8535 2309
= 7667 8427
spec 15 1577 974
spec 8537 1684 8538
refl 8533
law 8540
subst 8536 8532 8474 8539 8541
spec 7669 1684 7676
subst 8531 8533 8475 8542 8543
= 8333 7667
= 8332 1
* 8350 1
* 8352 5
= 8548 1
+ 59 436
+ 69 1502
= 8551 1
+ 64 436
+ 1187 1502
= 8554 2309
refl 8553
law 8556
subst 8555 436 1684 1881 8557
= 8551 6726
refl 8550
law 8560
subst 8559 59 64 8431 8561
subst 8552 8553 8527 8558 8562
spec 8449 1 8455
subst 8549 8550 8527 8563 8564
= 8332 64
refl 8521
law 8567
subst 8566 6483 8350 8467 8568
subst 8546 8547 8527 8565 8569
refl 8522
law 8571
subst 8545 8521 8527 8570 8572
subst 8526 8528 8475 8544 8573
refl 8523
law 8575
subst 8525 8522 8475 8574 8576
+ 1 8333
= 8334 8578
+ 1581 8522
refl 8580
law 8581
subst 8579 1581 1574 1589 8582
subst 8342 8523 8476 8577 8583
subst 8342 8476 8345 8520 8584
subst 8342 8345 8346 8473 8585
subst 8336 123 17 8341 8586
subst 8325 6483 137 8331 8587
mp 8321 8322 8588
intro 8589
mp 8318 974 8590
intro 8591
gen 8592
mp 126 974 8593
intro 8594
dne 8595
mp 8313 974 8596
intro 8597
gen 8598
mp 141 974 8599
intro 8600
dne 8601
intro 8602
intro 8603
gen 8604
gen 8605
gen 8606
gen 8607
mp 168 8309 8608
intro 8609
+ 433 122
+ 8611 1
= 8612 143
imp 8613 89
all 8614
imp 8615 89
+ 725 137
+ 8617 1
= 8618 8611
imp 8619 89
all 8620
imp 8621 89
+ 8611 8
= 8623 143
spec 8620 8 974
+ 8617 18
= 8626 6008
+ 8326 1
= 8626 8628
= 8626 1
+ 122 433
+ 5 8631
+ 1 8632
+ 6483 123
+ 8326 6353
= 1 8635
= 8635 1
+ 8350 6008
+ 8352 7550
= 8639 1
+ 1 8631
+ 5 8641
spec 32 8631 8251
+ 433 6008
+ 5 8644
+ 725 7550
+ 17 8646
= 8647 25
= 8646 1
+ 1 8611
+ 5 8617
= 8651 8
spec 6078 122 6079
refl 8650
law 8654
subst 8652 8611 8631 8653 8655
+ 1284 8
+ 5 6206
= 8657 8658
all 8659
spec 34 433 974
spec 8660 1 8661
spec 5968 122 8662
subst 8649 8650 8641 8656 8663
refl 8645
law 8665
subst 8648 8644 8641 8664 8666
+ 8352 1
+ 17 4445
= 8668 8669
spec 8262 433 8263
spec 8670 6008 8671
subst 8640 8645 8642 8667 8672
subst 8640 8642 8633 8643 8673
+ 8350 123
+ 8352 6353
= 8676 8668
refl 8675
law 8678
subst 8677 123 6008 7645 8679
+ 1 6353
= 8635 8681
refl 8634
law 8683
subst 8682 6483 8350 8467 8684
subst 8637 8675 8638 8680 8685
subst 8637 8638 8633 8674 8686
subst 8636 8634 8633 8687 8684
+ 8631 13
+ 137 725
+ 8690 6415
= 8691 1
+ 1 8350
+ 122 8693
+ 5 8352
+ 137 8695
= 8696 1
+ 122 8350
+ 1 8698
+ 137 8352
+ 5 8700
= 8701 8
+ 137 25
= 8703 8259
spec 7708 5 7709
spec 8704 433 8705
refl 8699
law 8707
subst 8702 8698 8632 8706 8708
spec 7704 8350 7710
subst 8697 8699 8633 8709 8710
+ 433 13
+ 122 8712
+ 725 6415
+ 137 8714
= 8715 138
= 8714 1
+ 1 6483
+ 5 8326
= 8719 8
refl 8718
law 8721
subst 8720 6483 8350 8467 8722
spec 5968 5 8662
subst 8717 8718 8693 8723 8724
refl 8713
law 8726
subst 8716 8712 8693 8725 8727
+ 8690 1
+ 137 4445
= 8729 8730
= 6484 7705
all 8732
spec 23 122 974
spec 8733 433 8734
spec 8731 13 8735
subst 8692 8713 8694 8728 8736
subst 8692 8694 8633 8711 8737
+ 8631 8
+ 8690 18
= 8740 8729
refl 8739
law 8742
subst 8741 8 13 6437 8743
+ 1 18
= 8626 8745
refl 8623
law 8747
subst 8746 8611 8631 8653 8748
subst 8630 8739 8689 8744 8749
subst 8630 8689 8633 8738 8750
subst 8630 8633 8634 8688 8751
subst 8629 123 17 8341 8752
subst 8627 6483 137 8331 8753
mp 8624 8625 8754
intro 8755
mp 8622 974 8756
intro 8757
gen 8758
mp 126 974 8759
intro 8760
dne 8761
mp 8616 974 8762
intro 8763
gen 8764
mp 141 974 8765
intro 8766
dne 8767
intro 8768
intro 8769
gen 8770
gen 8771
gen 8772
gen 8773
mp 155 8610 8774
intro 8775
= 7702 17
spec 4442 8 974
+ 433 18
= 8779 1
= 8779 13
= 1 8233
refl 6353
law 8783
subst 8782 6353 122 974 8784
subst 979 122 6353 8785 2594
+ 1 7550
+ 8233 5
= 1 8788
= 8788 1
+ 17 433
+ 8791 5
= 8792 1
+ 5 4576
spec 32 137 8251
+ 17 6483
= 8796 25
spec 5735 1 5736
refl 7703
law 8799
subst 8797 138 4576 8798 8800
+ 8791 1
+ 17 4440
= 8802 8803
spec 8262 137 8263
spec 8804 1 8805
subst 8793 7703 8794 8801 8806
subst 8793 8794 8787 8795 8807
= 8788 13
spec 5735 5 5736
refl 6472
law 8811
subst 8809 6353 7550 8810 8812
subst 8790 8283 8787 8808 8813
subst 8789 6472 8787 8814 8812
+ 137 13
+ 433 6415
= 8817 1
+ 5 8233
= 8819 8
refl 8681
law 8821
subst 8820 6353 7550 8810 8822
spec 5969 1 5970
spec 7707 5 8824
subst 8818 8681 8787 8823 8825
= 8779 4440
refl 7702
law 8828
subst 8827 8 13 6437 8829
subst 8780 8816 8787 8826 8830
subst 8780 8787 6472 8815 8831
subst 8781 6353 122 8786 8832
subst 8780 123 17 8341 8833
mp 8777 8778 8834
intro 8835
mp 4444 974 8836
intro 8837
gen 8838
mp 126 974 8839
intro 8840
dne 8841
mp 6858 974 8842
intro 8843
gen 8844
mp 126 974 8845
intro 8846
dne 8847
intro 8848
intro 8849
gen 8850
gen 8851
gen 8852
mp 136 8776 8853
intro 8854
= 5545 1
spec 116 0 974
= 6912 1
subst 8858 5 1 974 5547
mp 8856 8857 8859
intro 8860
intro 8861
gen 8862
gen 8863
mp 121 8855 8864
intro 8865
spec 110 1 974
mp 3 8867 4257
intro 8868
gen 8869
mp 113 8866 8870
intro 8871
= 2571 1
spec 105 0 974
mp 8873 8874 6963
intro 8875
gen 8876
mp 108 8872 8877
intro 8878
* 1 0
= 8880 0
spec 100 0 974
mul0 1
law 8883
mp 8881 8882 8884
intro 8885
gen 8886
mp 103 8879 8887
intro 8888
spec 95 1 974
spec 56 1 974
mp 56 8890 8891
intro 8892
gen 8893
mp 98 8889 8894
intro 8895
spec 90 51 974
mp 53 8897 7616
intro 8898
gen 8899
mp 93 8896 8900
intro 8901
* 69 203
* 17 231
= 8903 8904
imp 84 8905
all 8906
* 59 0
* 5 8880
= 8908 8909
ind 84
* 69 0
= 8912 1
= 4055 70
= 1 5106
refl 8880
law 8916
subst 8915 8880 0 8884 8917
refl 5106
law 8919
subst 8914 0 8880 8918 8920
= 1 4055
mul0 5
law 8923
subst 8922 5106 0 8924 8920
subst 2548 5106 8909 8921 8925
mul0 59
law 8927
subst 8913 0 8909 8926 8928
mp 8910 8911 8929
* 536 6
= 8931 1
+ 82 69
* 536 5
+ 8934 536
= 8935 1
+ 83 69
* 122 69
+ 8938 536
= 8939 1
+ 59 5
* 17 8941
+ 69 17
* 122 8943
= 8944 316
= 1 7524
mulS 5 1
law 8947
refl 231
law 8949
subst 8946 231 8941 8948 8950
refl 8942
law 8952
subst 8945 8941 231 8951 8953
= 1 8944
* 122 295
+ 8938 316
= 8956 8957
* 137 8
+ 467 469
= 8959 8960
all 8961
spec 74 17 974
spec 8962 59 8963
spec 8958 5 8964
subst 8955 8942 8937 8965 8953
subst 8940 8942 8904 8954 8966
+ 1 536
= 8935 8968
refl 8933
law 8970
subst 8969 82 83 974 8971
subst 8936 8937 8904 8967 8972
mulS 69 1
law 8974
subst 8932 8933 8904 8973 8975
intro 8976
gen 8977
mp 8907 8930 8978
gen 8979
gen 8980
mp 87 8902 8981
intro 8982
* 6447 5
= 8984 1
* 1 18
* 5 6447
= 8987 1
+ 2083 64
+ 1577 1187
= 8990 1
+ 70 64
+ 158 1187
= 8993 826
spec 66 1 974
spec 65 5 8995
refl 8992
law 8997
subst 8994 64 59 8996 8998
= 8990 7614
spec 65 17 8995
refl 8989
law 9002
subst 9000 2083 70 9001 9003
subst 8991 8992 77 8999 9004
* 5 123
+ 1577 59
= 9006 9007
spec 73 17 7623
spec 9008 5 9009
subst 8988 8989 77 9005 9010
* 6447 1
* 1 6447
= 9012 9013
spec 66 18 974
spec 9014 1 9015
subst 8985 8986 77 9011 9016
gen 9017
gen 9018
gen 9019
mp 81 8983 9020
intro 9021
* 17 7765
+ 69 230
= 9023 9024
imp 72 9025
all 9026
* 5 2571
+ 59 5106
= 9028 9029
ind 72
* 17 5545
= 9032 1
= 69 1
+ 59 0
+ 69 0
= 9036 295
refl 9035
law 9038
subst 9037 0 5106 8925 9039
= 1 9036
add0 59
law 9042
subst 9041 9035 59 9043 9039
subst 9034 9035 9029 9040 9044
= 9032 70
refl 9028
law 9047
subst 9046 2571 1 6963 9048
subst 9033 59 9029 9045 9049
mp 9030 9031 9050
* 122 7780
= 9052 1
* 17 9
* 122 7778
= 9055 1
+ 68 17
* 122 18
+ 9058 122
= 9059 1
+ 71 17
+ 536 158
+ 9062 122
= 9063 1
+ 70 17
+ 69 9065
+ 158 122
+ 536 9067
= 9068 537
mulS 17 1
law 9070
subst 7442 230 9065 9071 7444
refl 9066
law 9073
subst 9069 9065 230 9072 9074
+ 9062 1
+ 536 826
= 9076 9077
+ 2670 1
+ 594 8
= 9079 9080
all 9081
spec 23 69 974
spec 9082 70 9083
spec 9078 17 9084
subst 9064 9066 9024 9075 9085
= 9059 6008
refl 9057
law 9088
subst 9087 68 71 974 9089
subst 9060 9061 9024 9086 9090
mulS 17 8
law 9092
subst 9056 9057 9024 9091 9093
= 9052 316
refl 9023
law 9096
subst 9095 7765 9 7783 9097
subst 9053 9054 9024 9094 9098
intro 9099
gen 9100
mp 9027 9051 9101
gen 9102
gen 9103
mp 75 9022 9104
intro 9105
* 203 5
= 231 9107
imp 65 9108
all 9109
= 8880 48
ind 65
= 5106 1
subst 9113 0 48 2602 8884
mp 9111 9112 9114
= 7524 1
= 8943 1
+ 64 5
* 6 17
= 1 9119
spec 62 1 974
spec 61 5 9121
refl 9107
law 9123
subst 9120 9107 9118 9122 9124
= 8943 42
refl 8941
law 9127
subst 9126 59 64 974 9128
subst 9117 9118 9107 9125 9129
subst 9116 8941 9107 9130 8948
intro 9131
gen 9132
mp 9110 9115 9133
gen 9134
mp 67 9106 9135
intro 9136
* 6 203
+ 231 203
= 9138 9139
imp 61 9140
all 9141
+ 8880 0
= 7208 9143
ind 61
= 7212 1
+ 5106 0
= 1 9147
add0 8880
law 9149
refl 9143
law 9151
subst 9148 9143 8880 9150 9152
subst 2548 8880 9143 9153 8918
subst 9146 0 9143 9154 7216
mp 9144 9145 9155
* 178 6
= 9157 1
+ 4475 178
= 9159 1
+ 60 6
+ 69 5
+ 9162 178
= 9163 1
+ 60 5
s 9165
+ 9162 17
s 9167
= 9168 1
+ 8941 1
s 9170
+ 8943 5
s 9172
= 9173 1
+ 8941 203
+ 8943 6
= 9176 8051
refl 9175
law 9178
subst 9177 8941 231 8951 9179
= 1 9176
addS 8941 1
law 9182
subst 9181 9175 9171 9183 9179
subst 9174 9175 9139 9180 9184
= 9168 203
+ 9162 1
+ 295 5
= 9187 9188
+ 4248 1
+ 537 5
= 9190 9191
all 9192
spec 29 59 974
spec 9193 1 9194
spec 9189 5 9195
refl 9166
law 9197
subst 9186 9165 9170 9196 9198
subst 9169 9171 9139 9185 9199
addS 60 5
law 9201
subst 9164 9166 9139 9200 9202
= 9159 8055
subst 9204 58 60 974 7343
subst 9160 9161 9139 9203 9205
mulS 6 1
law 9207
subst 9158 7341 9139 9206 9208
intro 9209
gen 9210
mp 9142 9156 9211
gen 9212
mp 63 9137 9213
intro 9214
* 51 203
= 9216 203
imp 56 9217
all 9218
* 51 0
= 9220 0
ind 56
mul0 51
law 9223
mp 9221 9222 9224
* 51 6
= 9226 1
+ 55 51
* 51 5
+ 9229 51
= 9230 1
+ 55 0
s 9232
+ 9229 0
s 9234
= 9235 1
s 55
s 9229
= 9238 203
refl 9237
law 9240
subst 9239 55 1 974 9241
= 9235 203
add0 55
law 9244
refl 9233
law 9246
subst 9243 9232 55 9245 9247
subst 9236 9237 203 9242 9248
addS 55 0
law 9250
subst 9231 9233 203 9249 9251
mulS 51 1
law 9253
subst 9227 9228 203 9252 9254
intro 9255
gen 9256
mp 9219 9225 9257
mp 57 9215 9258
intro 9259
= 7612 1
+ 8880 1
+ 5106 5
= 9263 1
= 9263 13
refl 9262
law 9266
subst 9265 8880 0 8884 9267
subst 9264 2 1 4257 9268
mulS 1 0
law 9270
subst 9261 9262 1 9269 9271
gen 9272
mp 54 9260 9273
intro 9274
* 0 203
= 9276 0
imp 49 9277
all 9278
* 0 0
= 9280 0
ind 49
mul0 0
law 9283
mp 9281 9282 9284
* 0 6
= 9286 1
+ 48 0
+ 870 0
= 9289 1
add0 48
law 9291
subst 9290 48 0 974 9292
mulS 0 1
law 9294
subst 9287 9288 0 9293 9295
intro 9296
gen 9297
mp 9279 9285 9298
mp 50 9275 9299
intro 9300
= 123 25
imp 9302 2664
= 138 8
imp 9304 4306
all 9305
spec 40 17 974
spec 9306 5 9307
spec 9303 1 9308
= 145 1
= 5977 1
spec 14 5 6954
subst 9311 13 8 9312 974
subst 9310 42 8 9313 6011
mp 36 9309 9314
intro 9315
gen 9316
gen 9317
gen 9318
mp 47 9301 9319
intro 9320
+ 17 203
= 9322 7765
imp 9323 37
imp 38 9324
all 9325
= 5545 2571
imp 9327 114
ind 38
subst 8858 2571 1 6963 974
subst 610 5545 1 9330 8069
intro 9331
mp 9328 9329 9332
= 8132 9
inj 25 8
law 9335
+ 122 6
= 9337 1
subst 9338 7765 9 7783 974
= 1 9337
addS 17 1
law 9341
refl 9322
law 9343
subst 9340 9322 8132 9342 9344
subst 8135 9322 9 9339 9345
mp 9334 9336 9346
mp 36 974 9347
intro 9348
intro 9349
gen 9350
mp 9326 9333 9351
gen 9352
gen 9353
mp 41 9321 9354
intro 9355
+ 122 18
= 9357 1
+ 6447 5
= 9359 1
+ 6415 1
+ 6538 1
+ 17 123
= 9362 9363
spec 8262 17 8263
spec 9364 1 9365
= 9359 13
spec 6009 5 6010
refl 19
law 9369
subst 9367 18 6415 9368 9370
subst 9360 9361 31 9366 9371
= 1 9359
+ 6447 1
+ 122 25
= 9374 9375
= 6472 7702
all 9377
spec 23 17 974
spec 9378 5 9379
spec 9376 1 9380
subst 9373 19 20 9381 9370
subst 9358 19 31 9372 9382
gen 9383
gen 9384
gen 9385
mp 35 9356 9386
intro 9387
+ 17 13
+ 145 17
= 1 9390
spec 9378 1 9379
spec 8261 5 9392
refl 26
law 9394
subst 9391 26 9389 9393 9395
= 9357 123
refl 20
law 9398
subst 9397 8 13 6437 9399
subst 9358 9389 26 9396 9400
subst 9360 20 26 9401 9381
gen 9402
gen 9403
gen 9404
mp 30 9388 9405
intro 9406
+ 18 203
+ 17 7765
= 9408 9409
imp 21 9410
all 9411
+ 8 0
+ 5 2571
= 9413 9414
ind 21
+ 18 0
= 9417 1
= 18 25
= 1 5545
refl 2571
law 9421
subst 9420 2571 1 6963 9422
refl 8
law 9424
subst 9419 1 2571 9423 9425
add0 8
law 9427
subst 9418 8 9414 9426 9428
mp 9415 9416 9429
+ 6447 6
= 9431 1
s 19
s 9359
= 9434 1
s 20
s 9357
= 9437 1
+ 17 9
+ 122 7778
= 9440 123
refl 9439
law 9442
subst 9441 9 7765 7786 9443
= 1 9440
addS 17 8
law 9446
subst 9445 9439 9436 9447 9443
subst 9438 9439 9409 9444 9448
= 9434 203
refl 9433
law 9451
subst 9450 19 20 974 9452
subst 9435 9436 9409 9449 9453
addS 18 1
law 9455
subst 9432 9433 9409 9454 9456
intro 9457
gen 9458
mp 9412 9430 9459
gen 9460
gen 9461
mp 24 9407 9462
intro 9463
+ 203 5
= 7765 9465
imp 14 9466
all 9467
= 2571 2
ind 14
= 1 6473
refl 2
law 9472
subst 9471 2 1 4257 9473
subst 8856 1 2 9474 6963
mp 9469 9470 9475
s 13
+ 6 17
= 1 9478
spec 11 1 974
spec 10 5 9480
refl 9465
law 9482
subst 9479 9465 9477 9481 9483
= 7778 203
refl 9
law 9486
subst 9485 8 13 974 9487
subst 7779 9477 9465 9484 9488
subst 8063 9 9465 9489 7783
intro 9490
gen 9491
mp 9468 9476 9492
gen 9493
mp 16 9464 9494
intro 9495
+ 6 203
s 7765
= 9497 9498
imp 10 9499
all 9500
+ 203 0
= 9502 6960
ind 10
+ 6 0
= 9505 1
subst 8004 1 2571 9423 8026
add0 203
law 9508
subst 9506 203 6960 9507 9509
mp 9503 9504 9510
+ 178 6
= 9512 1
s 7
s 8064
= 9515 1
s 9
s 7778
= 9518 203
refl 9517
law 9520
subst 9519 9 7765 7786 9521
= 9515 203
refl 9514
law 9524
subst 9523 7 9 974 9525
subst 9516 9517 9498 9522 9526
addS 6 1
law 9528
subst 9513 9514 9498 9527 9529
intro 9530
gen 9531
mp 9501 9511 9532
gen 9533
mp 12 9496 9534
intro 9535
+ 0 203
= 9537 203
imp 3 9538
all 9539
+ 0 0
= 9541 0
ind 3
add0 0
law 9544
mp 9542 9543 9545
+ 0 6
= 9547 1
s 2
s 6473
= 9550 203
refl 9549
law 9552
subst 9551 2 1 974 9553
addS 0 1
law 9555
subst 9548 9549 203 9554 9556
intro 9557
gen 9558
mp 9540 9546 9559
mp 4 9536 9560"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 13
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 13 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 3 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → ((((∀ n3 : Nat, (((((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 * n5) = n4) → False)) → False) → (((∀ n5 : Nat, (((n2 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False)))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False))) → ((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False))) → ((((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False)) → (∀ n3 : Nat, (((((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 * n5) = n4) → False)) → False) → (((∀ n5 : Nat, (((n2 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False)))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False)))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (((∀ n3 : Nat, (((∃ n4 : Nat, ((n1 * n4) = n3)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n1 * n5) = n4)) → ((∃ n5 : Nat, ((n2 * n5) = n4)) → (∃ n5 : Nat, ((n3 * n5) = n4))))))) → (∃ n4 : Nat, ((n0 * n4) = n3)))) → (((∃ n3 : Nat, ((n0 * n3) = n1)) → False) → (∃ n3 : Nat, ((n0 * n3) = n2)))) ∧ ((((∃ n3 : Nat, ((n0 * n3) = n1)) → False) → (∃ n3 : Nat, ((n0 * n3) = n2))) → (∀ n3 : Nat, (((∃ n4 : Nat, ((n1 * n4) = n3)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n1 * n5) = n4)) → ((∃ n5 : Nat, ((n2 * n5) = n4)) → (∃ n5 : Nat, ((n3 * n5) = n4))))))) → (∃ n4 : Nat, ((n0 * n4) = n3)))))))))) :=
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
