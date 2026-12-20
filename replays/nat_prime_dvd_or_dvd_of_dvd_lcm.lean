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
imp 26 60
all 61
all 62
all 63"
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
imp 792 406
imp 406 792
imp 952 89
imp 951 953
imp 372 797
all 955
imp 507 765
imp 249 957
all 958
= 59 156
imp 960 89
all 961
imp 962 89
imp 963 249
imp 249 963
imp 965 89
imp 964 966
imp 967 89
imp 959 968
all 969
hyp
spec 823 5 971
spec 970 1 972
spec 821 17 973
imp 765 89
= 1 137
imp 975 976
imp 507 977
s 51
+ 979 1
= 980 137
imp 981 89
all 982
imp 983 89
all 978
imp 985 89
imp 984 986
mp 985 971 971
intro 988
intro 989
mp 987 971 990
intro 991
dne 992
spec 978 1 993
mp 372 994 971
mp 975 995 971
subst 372 1 122 996 971
mp 494 971 997
intro 998
dne 999
intro 1000
intro 1001
gen 1002
mp 956 974 1003
mp 951 971 971
intro 1005
intro 1006
mp 954 1004 1007
intro 1008
dne 1009
imp 921 937
all 1011
imp 1012 89
imp 429 1013
imp 1014 89
imp 1015 89
imp 917 1016
imp 1017 89
imp 1018 89
all 1019
imp 1020 89
spec 949 5 971
spec 1021 1 1022
= 469 536
imp 1024 89
all 1025
imp 1026 89
= 436 17
imp 1028 89
all 1029
imp 1030 89
imp 429 921
imp 1031 1032
* 725 1
= 1034 17
imp 1035 89
all 1036
imp 1037 89
= 1034 5
imp 1039 89
all 1040
imp 1041 89
imp 429 1042
imp 1038 1043
all 1044
spec 700 122 971
spec 1045 1 1046
spec 1033 69 1047
imp 930 921
spec 1049 1 971
mp 945 1050 971
mp 917 1048 1051
= 70 536
imp 1053 89
all 1054
imp 1055 89
= 316 536
imp 1057 89
all 1058
imp 1059 89
mp 942 971 971
intro 1061
intro 1062
mp 944 971 1063
intro 1064
dne 1065
mp 939 971 971
intro 1067
intro 1068
mp 941 1066 1069
intro 1070
dne 1071
spec 938 69 1072
= 69 69
spec 1058 5 971
refl 69
law 1076
mp 1074 1075 1077
intro 1078
mp 1060 1073 1079
* 5 17
= 1081 69
spec 1054 17 971
= 1 536
* 1 122
= 316 1085
spec 66 17 971
spec 1086 5 1087
subst 1084 69 1081 1088 1077
mp 1082 1083 1089
intro 1090
mp 1056 1080 1091
mp 803 1052 1092
mp 1027 971 1093
intro 1094
gen 1095
mp 947 1023 1096
intro 1097
dne 1098
mp 792 1010 1099
intro 1100
intro 1101
intro 1102
gen 1103
gen 1104
gen 1105
intro 1106
imp 507 373
all 1108
imp 1109 89
imp 249 1110
imp 1111 89
imp 1112 89
imp 372 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
spec 695 5 971
spec 1118 1 1119
imp 930 89
all 1121
imp 1122 89
imp 913 89
all 1124
* 433 137
= 295 1126
imp 1127 89
imp 294 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
imp 340 1133
imp 1134 89
imp 554 1135
imp 1136 89
imp 1137 89
all 1138
imp 1139 89
spec 562 69 971
spec 1140 1 1141
imp 921 429
imp 1042 1143
all 1144
imp 1145 89
imp 917 1146
imp 1147 89
imp 1148 89
imp 921 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
spec 1152 1 971
= 826 1126
imp 1156 89
imp 535 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
imp 315 1162
imp 1163 89
imp 825 1164
imp 1165 89
imp 1166 1151
imp 738 1167
= 70 725
imp 1169 89
all 1170
imp 1171 89
= 70 433
imp 1173 89
all 1174
imp 1175 89
v n7
= 59 1177
imp 1178 89
all 1179
imp 1180 89
imp 729 368
imp 1181 1182
all 1183
imp 1184 89
imp 1176 1185
imp 1186 89
imp 1187 89
imp 1172 1188
imp 1189 89
* 725 433
= 295 1191
imp 1192 89
imp 294 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 340 1198
imp 1199 89
imp 554 1200
imp 1201 89
* 1177 1
= 1203 5
imp 1204 89
all 1205
imp 1206 89
imp 1042 429
imp 1207 1208
all 1209
imp 1210 89
imp 921 1211
imp 1212 89
imp 1213 89
imp 1042 1214
imp 1215 89
imp 1202 1216
imp 1190 1217
all 1218
= 70 1177
imp 1220 89
all 1221
imp 1222 89
v n8
= 59 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 894
all 1229
imp 1230 89
imp 893 1231
imp 1232 89
imp 1233 89
imp 1223 1234
imp 1235 89
* 1177 122
= 295 1237
imp 1238 89
imp 294 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 340 1244
imp 1245 89
imp 554 1246
imp 1247 89
* 1224 1
= 1249 5
imp 1250 89
all 1251
imp 1252 89
imp 1253 922
all 1254
imp 1255 89
imp 406 1256
imp 1257 89
imp 1258 89
imp 1207 1259
imp 1260 89
imp 1248 1261
imp 1236 1262
all 1263
all 1264
spec 935 122 971
spec 1265 17 1266
spec 1219 5 1267
spec 1168 1 1268
mp 902 1269 971
mp 913 1270 971
mp 930 1155 1271
intro 1272
mp 1154 971 1273
intro 1274
gen 1275
mp 1125 1142 1276
intro 1277
dne 1278
mp 1123 971 1279
intro 1280
gen 1281
mp 689 1120 1282
intro 1283
dne 1284
gen 1285
gen 1286
mp 950 1107 1287
intro 1288
imp 334 89
mp 899 971 971
intro 1291
intro 1292
mp 901 971 1293
intro 1294
dne 1295
mp 893 971 971
intro 1297
intro 1298
mp 898 1296 1299
intro 1300
dne 1301
spec 1029 1 971
= 122 203
imp 1304 89
all 1305
spec 208 17 971
mp 711 1307 971
= 434 17
* 434 203
= 1310 230
* 725 17
* 1312 203
* 122 203
= 1313 1314
= 1312 122
imp 1315 1316
* 1237 203
= 1318 231
= 1237 5
imp 1319 1320
all 1321
spec 239 434 971
spec 1322 17 1323
spec 1317 1 1324
* 1312 1
= 1326 316
* 1312 137
= 1328 1
* 433 158
* 725 156
= 1331 1
= 1191 1
* 1 137
= 469 1334
spec 66 122 971
spec 1335 17 1336
= 1 594
imp 647 309
+ 594 1
= 1340 1191
imp 1341 89
imp 603 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 653 1347
imp 1348 89
imp 1339 1349
imp 1350 89
= 469 1191
imp 1352 89
all 1353
imp 1354 89
* 1177 725
= 436 1356
imp 1357 89
all 1358
imp 1359 89
= 137 0
imp 1361 201
= 260 433
imp 1363 89
all 1364
imp 1365 89
= 7 725
imp 1367 89
all 1368
imp 1369 89
+ 434 1
= 1371 1356
imp 1372 89
imp 1370 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1366 1378
imp 1379 89
imp 1362 1380
imp 1381 89
imp 1382 1352
imp 1360 1383
= 433 0
imp 1385 201
= 260 725
imp 1387 89
all 1388
imp 1389 89
= 7 1177
imp 1391 89
all 1392
imp 1393 89
* 725 5
+ 1395 1
= 1396 17
imp 1397 89
imp 1394 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
imp 1390 1403
imp 1404 89
imp 1386 1405
imp 1406 89
imp 1407 918
imp 1038 1408
all 1409
spec 858 122 971
spec 1410 1126 1411
spec 1384 17 1412
= 469 725
imp 1414 89
all 1415
imp 1416 89
= 436 1177
imp 1418 89
all 1419
imp 1420 89
* 1177 5
= 436 1422
imp 1423 89
all 1424
imp 1425 89
imp 1421 1426
= 1034 69
imp 1428 89
all 1429
imp 1430 89
imp 1038 1431
all 1432
spec 795 122 971
spec 1433 433 1434
spec 1427 137 1435
= 469 433
imp 1437 89
all 1438
imp 1439 89
imp 729 507
imp 1181 1441
all 1442
imp 1443 89
imp 1440 1444
imp 1445 89
imp 1446 89
imp 1417 1447
mp 1417 971 971
intro 1449
intro 1450
mp 1448 971 1451
intro 1452
dne 1453
mp 1417 1436 1454
mp 1355 1413 1455
mp 1351 1456 971
refl 536
law 1458
subst 1338 536 1126 1457 1459
subst 1333 536 749 1337 1460
= 1331 1034
refl 1330
law 1463
subst 1462 158 137 971 1464
subst 1332 1126 749 1461 1465
* 122 433
* 5 1467
= 1 1331
* 5 122
* 433 1470
* 725 744
= 1472 1
* 433 122
* 5 1474
* 725 137
* 17 1476
= 1477 70
* 1 725
= 1034 1479
spec 66 433 971
spec 1480 122 1481
refl 1475
law 1483
subst 1478 1474 1467 1482 1484
* 5 433
* 1486 122
* 17 725
* 1488 1
* 17 1034
= 1489 1490
* 158 1
* 122 59
= 1492 1493
all 1494
spec 86 5 971
spec 1495 433 1496
spec 1491 122 1497
* 434 122
= 1328 1334
spec 1480 5 1481
refl 1499
law 1502
subst 1500 434 1486 1501 1503
= 1 1328
* 725 70
= 1326 1506
* 1422 1
* 1177 59
= 1508 1509
all 1510
spec 86 433 971
spec 1511 5 1512
spec 1507 122 1513
subst 1505 1499 1471 1514 1503
subst 1473 1499 1487 1504 1515
subst 1473 1487 1475 1498 1516
subst 1473 1475 1468 1485 1517
spec 1335 5 1336
subst 1462 158 1470 1519 1464
subst 1332 1471 1468 1518 1520
subst 1469 1330 1468 1521 1464
* 1488 137
= 1523 1
subst 1524 1475 1468 1485 1498
subst 1329 1487 1468 1525 1504
subst 1329 1468 1330 1522 1526
subst 1329 1330 749 1466 1527
subst 1327 122 203 971 1528
mp 1311 1325 1529
mp 1309 971 1530
intro 1531
gen 1532
mp 1306 1308 1533
intro 1534
dne 1535
mp 914 1303 1536
intro 1537
mp 1031 971 1538
intro 1539
gen 1540
mp 892 1302 1541
intro 1542
dne 1543
mp 917 971 1544
mp 889 971 971
intro 1546
intro 1547
mp 901 971 1548
intro 1549
dne 1550
= 469 17
imp 1552 89
all 1553
imp 1554 89
spec 1553 1 971
= 467 17
* 467 203
= 1558 230
* 433 17
* 1560 203
= 1561 1314
= 1560 122
imp 1562 1563
* 725 122
* 1565 203
= 1566 231
= 1565 5
imp 1567 1568
all 1569
spec 239 467 971
spec 1570 17 1571
spec 1564 1 1572
* 1560 1
= 1574 316
* 1560 137
= 1576 1
* 158 137
* 156 433
= 1579 1
* 1 433
= 1579 1581
refl 1578
law 1583
subst 1582 158 433 971 1584
subst 1580 1126 749 1461 1585
* 122 137
* 5 1587
= 1 1579
* 1470 137
* 744 1
* 17 469
= 1591 1592
spec 1495 122 1496
spec 1593 137 1594
subst 1582 158 1470 1519 1584
subst 1580 1590 1588 1595 1596
subst 1589 1578 1588 1597 1584
* 5 137
* 1599 122
* 739 137
= 1601 1
* 5 594
* 17 1126
= 1604 70
= 436 1581
spec 66 137 971
spec 1606 122 1607
refl 1603
law 1609
subst 1605 594 1587 1608 1610
* 739 1
* 17 436
= 1612 1613
spec 1495 137 1496
spec 1614 122 1615
subst 1602 1603 1588 1611 1616
= 1576 1334
spec 1606 5 1607
* 467 122
refl 1620
law 1621
subst 1618 467 1599 1619 1622
subst 1577 1600 1588 1617 1623
subst 1577 1588 1578 1598 1624
subst 1577 1578 749 1586 1625
subst 1575 122 203 971 1626
mp 1559 1573 1627
mp 1557 971 1628
intro 1629
gen 1630
mp 1306 1308 1631
intro 1632
dne 1633
mp 403 1556 1634
intro 1635
mp 1555 971 1636
intro 1637
gen 1638
mp 888 1551 1639
intro 1640
dne 1641
mp 406 971 1642
= 436 1599
imp 1644 89
all 1645
= 436 1486
imp 1647 89
all 1648
imp 1649 89
* 5 725
= 436 1651
imp 1652 89
all 1653
imp 1654 89
imp 1448 89
= 436 725
imp 1657 89
all 1658
imp 1659 89
imp 1181 729
imp 1228 1661
all 1662
imp 1663 89
imp 1660 1664
imp 1665 89
imp 1666 89
imp 1421 1667
imp 1668 89
* 17 1177
= 59 1670
imp 1671 89
all 1672
imp 1673 89
= 59 1488
imp 1675 89
all 1676
imp 1677 89
imp 1678 743
imp 1674 1679
imp 1669 1680
= 1034 1224
imp 1682 89
all 1683
imp 1684 89
= 1034 1177
imp 1686 89
all 1687
imp 1688 89
v n9
= 59 1690
imp 1691 89
all 1692
imp 1693 89
imp 1228 1181
imp 1694 1695
all 1696
imp 1697 89
imp 1689 1698
imp 1699 89
imp 1700 89
imp 1685 1701
imp 1702 89
* 17 1224
= 59 1704
imp 1705 89
all 1706
imp 1707 89
imp 1674 1678
imp 1708 1709
imp 1703 1710
all 1711
= 316 1690
imp 1713 89
all 1714
imp 1715 89
= 316 1224
imp 1717 89
all 1718
imp 1719 89
v n10
= 59 1721
imp 1722 89
all 1723
imp 1724 89
imp 1694 372
imp 1725 1726
all 1727
imp 1728 89
imp 1720 1729
imp 1730 89
imp 1731 89
imp 1716 1732
imp 1733 89
* 17 1690
= 59 1735
imp 1736 89
all 1737
imp 1738 89
imp 1708 753
imp 1739 1740
imp 1734 1741
all 1742
all 1743
= 316 1721
imp 1745 89
all 1746
imp 1747 89
v n11
= 59 1749
imp 1750 89
all 1751
imp 1752 89
imp 1753 730
all 1754
imp 1755 89
imp 724 1756
imp 1757 89
imp 1758 89
imp 1748 1759
imp 1760 89
* 17 1721
= 59 1762
imp 1763 89
all 1764
imp 1765 89
imp 1766 754
imp 1761 1767
all 1768
all 1769
all 1770
spec 760 433 971
spec 1771 137 1772
spec 1744 122 1773
spec 1712 1 1774
spec 1681 137 1775
mp 1656 1776 971
spec 1480 1 1481
= 1 1395
refl 436
law 1780
subst 1779 436 5 971 1781
subst 610 436 1581 1778 1782
subst 1042 5 1581 1783 971
mp 1655 1777 1784
spec 1648 1 971
spec 1606 1 1607
mp 1335 1786 1787
intro 1788
mp 1650 1785 1789
spec 492 1 971
= 433 203
imp 1792 89
all 1793
imp 1361 89
spec 208 137 971
mp 1795 1796 971
= 467 122
= 1558 1314
* 137 203
= 1561 1800
= 1560 137
imp 1801 1802
spec 1570 122 1571
spec 1803 1 1804
= 1574 469
* 1560 725
= 1807 1
* 1126 5
* 1191 17
= 1810 1
* 1356 5
* 1224 1177
* 1813 17
= 1814 1
* 1177 1395
* 1177 17
* 1224 1817
= 1818 1
* 1177 739
* 122 725
* 1224 1821
= 1822 1
* 1817 433
* 1224 122
* 1825 725
= 1826 1479
refl 1824
law 1828
subst 1827 1817 122 971 1829
* 433 1177
* 17 1831
= 1 1826
= 1826 1
* 1670 433
* 122 1224
* 1836 725
= 1837 1
* 1177 433
* 17 1839
* 1224 725
* 122 1841
= 1842 316
* 1 1224
= 1249 1844
spec 66 1177 971
spec 1845 433 1846
refl 1840
law 1848
subst 1843 1839 1831 1847 1849
* 1836 1
* 122 1249
= 1851 1852
* 467 1
* 137 59
= 1854 1855
all 1856
spec 86 17 971
spec 1857 1177 1858
spec 1853 433 1859
subst 1838 1840 1832 1850 1860
spec 1845 17 1846
subst 1827 1817 1670 1862 1829
subst 1834 1835 1832 1861 1863
subst 1833 1824 1832 1864 1829
* 1825 1
* 1224 316
= 1866 1867
* 1690 5
* 1869 1
* 1690 59
= 1870 1871
all 1872
spec 86 1177 971
spec 1873 17 1874
spec 1868 433 1875
subst 1833 1824 1820 1876 1829
subst 1823 1824 1835 1863 1877
subst 1823 1835 1840 1860 1878
subst 1823 1840 1832 1850 1879
subst 1823 1832 1824 1865 1880
subst 1823 1824 1467 1830 1881
= 1818 1249
refl 1816
law 1884
subst 1883 1395 739 971 1885
subst 1819 1820 1467 1882 1886
* 725 1177
* 5 1888
= 1 1818
* 1177 1651
* 1224 1670
= 1892 1
* 5 1356
* 17 1813
= 1895 70
spec 1845 725 1846
refl 1894
law 1898
subst 1896 1356 1888 1897 1899
* 5 1177
* 1901 725
* 1704 1
* 17 1249
= 1903 1904
spec 1495 1177 1496
spec 1905 725 1906
* 1422 725
* 1224 17
* 1909 1177
* 1 1177
= 1910 1911
spec 1845 5 1846
refl 1908
law 1914
subst 1912 1422 1901 1913 1915
= 1 1910
* 1909 1
* 1224 70
= 1918 1919
spec 1873 5 1874
spec 1920 725 1921
subst 1917 1908 1891 1922 1915
subst 1893 1908 1902 1916 1923
subst 1893 1902 1894 1907 1924
subst 1893 1894 1889 1900 1925
= 1203 1911
spec 66 725 971
spec 1927 5 1928
subst 1883 1395 1651 1929 1885
subst 1819 1891 1889 1926 1930
subst 1890 1816 1889 1931 1885
* 1888 5
* 1177 1224
* 1934 17
= 1935 1
* 725 1901
* 1177 1704
= 1938 1
* 1651 1177
* 1670 1
* 17 1203
= 1941 1942
spec 1495 725 1496
spec 1943 1177 1944
* 1395 1177
* 1817 1224
= 1947 1844
refl 1946
law 1949
subst 1948 1395 1651 1929 1950
= 1 1947
* 1817 1
* 1177 70
= 1953 1954
* 1224 5
* 1956 1
* 1224 59
= 1957 1958
all 1959
spec 86 725 971
spec 1960 5 1961
spec 1955 1177 1962
subst 1952 1946 1937 1963 1950
subst 1939 1946 1940 1951 1964
subst 1939 1940 1889 1945 1965
* 725 1422
* 1177 1909
= 1968 1203
refl 1967
law 1970
subst 1969 1422 1901 1913 1971
* 1934 1
* 1177 1249
= 1973 1974
spec 1960 1177 1961
spec 1975 5 1976
subst 1936 1967 1937 1972 1977
subst 1936 1937 1889 1966 1978
* 1 17
= 1814 1980
refl 1812
law 1982
subst 1981 1356 1888 1897 1983
subst 1815 1933 1889 1979 1984
subst 1815 1889 1816 1932 1985
subst 1815 1816 1467 1887 1986
= 1810 1980
imp 1385 1361
+ 1191 1
= 1990 1813
imp 1991 89
imp 1394 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 1390 1997
imp 1998 89
imp 1989 1999
imp 2000 89
= 1034 1813
imp 2002 89
all 2003
imp 2004 89
* 1690 1224
= 1203 2006
imp 2007 89
all 2008
imp 2009 89
= 725 0
imp 2011 201
= 260 1177
imp 2013 89
all 2014
imp 2015 89
= 7 1224
imp 2017 89
all 2018
imp 2019 89
+ 1422 1
= 2021 2006
imp 2022 89
imp 2020 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2016 2028
imp 2029 89
imp 2012 2030
imp 2031 89
imp 2032 2002
imp 2010 2033
= 1249 17
imp 2035 89
all 2036
imp 2037 89
= 1177 0
imp 2039 201
= 260 1224
imp 2041 89
all 2042
imp 2043 89
= 7 1690
imp 2045 89
all 2046
imp 2047 89
+ 1956 1
= 2049 17
imp 2050 89
imp 2048 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 2044 2056
imp 2057 89
imp 2040 2058
imp 2059 89
imp 2060 1204
imp 2038 2061
all 2062
spec 858 433 971
spec 2063 1356 2064
spec 2034 137 2065
= 1203 1690
imp 2067 89
all 2068
imp 2069 89
= 1203 1869
imp 2071 89
all 2072
imp 2073 89
imp 2070 2074
= 1249 69
imp 2076 89
all 2077
imp 2078 89
imp 2038 2079
all 2080
spec 795 433 971
spec 2081 1177 2082
spec 2075 725 2083
mp 1685 971 971
intro 2085
intro 2086
mp 1702 971 2087
intro 2088
dne 2089
mp 1685 2084 2090
mp 2005 2066 2091
mp 2001 2092 971
refl 1809
law 2094
subst 1988 1126 1356 2093 2095
subst 1811 1812 1467 1987 2096
* 137 433
* 5 2098
= 1 1810
* 2098 5
* 433 725
* 2102 17
= 2103 1
* 137 1486
* 433 1488
= 2106 1
* 1599 433
spec 1614 433 1615
* 467 433
= 1807 1479
refl 2110
law 2112
subst 2111 467 1599 1619 2113
= 1 1807
* 433 70
= 1574 2116
* 1395 1
* 725 59
= 2118 2119
all 2120
spec 86 137 971
spec 2121 5 2122
spec 2117 433 2123
subst 2115 2110 2105 2124 2113
subst 2107 2110 2108 2114 2125
subst 2107 2108 2099 2109 2126
* 137 434
* 433 1312
= 2129 436
refl 2128
law 2131
subst 2130 434 1486 1501 2132
* 2102 1
* 433 1034
= 2134 2135
spec 2121 433 2122
spec 2136 5 2137
subst 2104 2128 2105 2133 2138
subst 2104 2105 2099 2127 2139
spec 1480 137 1481
subst 1988 1126 2098 2141 2095
subst 1811 2101 2099 2140 2142
subst 2100 1809 2099 2143 2095
subst 1808 2108 2099 2109 2114
subst 1808 2099 1809 2144 2145
subst 1808 1809 1467 2097 2146
subst 1806 433 203 971 2147
mp 1799 1805 2148
mp 1798 971 2149
intro 2150
gen 2151
mp 1794 1797 2152
intro 2153
dne 2154
mp 395 1791 2155
intro 2156
mp 494 971 2157
intro 2158
gen 2159
mp 1646 1790 2160
intro 2161
dne 2162
mp 398 971 2163
intro 2164
gen 2165
mp 920 971 2166
intro 2167
dne 2168
intro 2169
intro 2170
gen 2171
mp 924 1643 2172
intro 2173
mp 927 1545 2174
intro 2175
mp 930 971 2176
intro 2177
= 1 5
= 871 594
imp 2180 89
imp 869 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 865 2186
imp 2187 89
imp 861 2188
imp 2189 89
= 871 1126
imp 2191 89
imp 869 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 865 2197
imp 2198 89
imp 861 2199
imp 2200 89
imp 2201 201
spec 884 536 971
spec 2202 1 2203
imp 201 334
+ 1081 1
= 2206 1126
imp 2207 89
imp 344 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 264 2213
imp 2214 89
imp 2205 2215
imp 2216 89
subst 2217 5 0 971 971
mp 2190 2204 2218
refl 1
law 2220
subst 2179 1 0 2219 2221
= 316 0
imp 2223 89
all 2224
imp 2225 89
= 48 5
imp 2227 89
all 2228
imp 2229 89
imp 917 2230
imp 921 2231
all 2232
imp 2233 89
imp 2226 2234
imp 2235 89
= 469 0
imp 2237 89
all 2238
imp 2239 89
spec 102 122 971
mp 2240 971 2241
spec 102 17 971
mp 2226 971 2243
imp 1042 917
imp 1417 2245
all 1033
spec 700 17 971
spec 2247 137 2248
spec 2246 1 2249
mp 720 971 971
intro 2251
intro 2252
mp 737 971 2253
intro 2254
dne 2255
mp 720 2250 2256
mp 921 2257 971
subst 249 17 0 971 2258
intro 2259
intro 2260
gen 2261
mp 2233 2244 2262
intro 2263
mp 2236 2242 2264
intro 2265
subst 1151 0 1 2222 2266
mp 930 971 2267
intro 2268
mp 1290 2178 2269
intro 2270
dne 2271
intro 2272
intro 2273
gen 2274
gen 2275
gen 2276
gen 2277
mp 936 1289 2278
intro 2279
mp 861 971 971
intro 2281
intro 2282
mp 881 971 2283
intro 2284
dne 2285
refl 0
law 2287
mp 860 2286 2288
intro 2289
gen 2290
gen 2291
mp 885 2280 2292
intro 2293
= 158 17
imp 647 89
= 156 1
= 156 469
imp 647 201
= 604 122
imp 2300 89
imp 603 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 653 2306
imp 2307 89
imp 2299 2308
imp 2309 89
imp 647 334
= 157 122
imp 2312 89
imp 603 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 653 2318
imp 2319 89
imp 2311 2320
imp 2321 89
imp 1361 309
+ 1474 1
= 2324 137
imp 2325 89
imp 1370 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 1366 2331
imp 2332 89
imp 2323 2333
imp 2334 89
= 1371 137
imp 2336 89
imp 1370 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 1366 2342
imp 2343 89
imp 1362 2344
imp 2345 89
imp 2346 610
imp 2335 2347
imp 1385 334
+ 1312 1
= 2350 433
imp 2351 89
imp 1394 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 1390 2357
imp 2358 89
imp 2349 2359
imp 2360 89
= 1396 433
imp 2362 89
imp 1394 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 1390 2368
imp 2369 89
imp 1386 2370
imp 2371 89
imp 2372 114
imp 2361 2373
all 2374
= 537 725
imp 2376 89
imp 535 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 315 2382
imp 2383 89
imp 531 2384
imp 2385 89
= 826 725
imp 2387 89
imp 535 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 315 2393
imp 2394 89
imp 825 2395
imp 2396 89
imp 2397 114
imp 2386 2398
all 2399
all 2400
spec 842 17 971
spec 2401 122 2402
spec 2375 5 2403
spec 2348 1 2404
mp 2322 2405 971
+ 316 0
= 2407 17
imp 2408 89
imp 653 2409
imp 2410 89
imp 1361 334
+ 1560 1
= 2413 137
imp 2414 89
imp 1370 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 1366 2420
imp 2421 89
imp 2412 2422
imp 2423 89
imp 2303 2424
imp 2339 2361
all 2426
= 295 433
imp 2428 89
imp 294 2429
imp 2430 89
imp 2431 2386
all 2432
all 2433
spec 552 17 971
spec 2434 122 2435
spec 2427 1 2436
spec 2425 0 2437
= 0 122
imp 2439 89
= 2 137
imp 2441 89
all 2442
imp 2443 89
= 0 1
imp 2445 89
imp 2446 264
imp 112 2447
spec 220 0 971
spec 2448 122 2449
spec 112 122 971
mp 2444 2450 2451
subst 201 0 122 971 2288
mp 647 971 2453
intro 2454
mp 2440 2452 2455
mp 653 971 2456
+ 467 0
= 2458 1
= 1 467
spec 1335 1 1336
refl 316
law 2462
subst 2460 316 1085 2461 2463
+ 1085 0
add0 1085
law 2466
+ 1 0
= 2458 2468
refl 2407
law 2470
subst 2469 316 1085 2461 2471
subst 2459 2465 1085 2467 2472
subst 2459 1085 316 2464 2473
subst 2459 316 17 971 2474
mp 2408 2457 2475
intro 2476
mp 2411 2438 2477
mp 2310 2406 2478
refl 158
law 2480
subst 2298 5 1 2479 2481
subst 2297 316 17 971 2482
mp 2295 971 2483
intro 2484
* 0 17
= 2486 1
= 870 1
= 870 64
refl 122
law 2490
subst 976 122 0 971 2491
refl 48
law 2493
subst 2489 0 122 2492 2494
subst 2488 316 17 971 2495
= 1 870
spec 49 1 971
subst 2497 48 0 2498 2494
spec 49 5 971
subst 2487 0 48 2499 2500
subst 2487 48 17 2496 2501
= 156 1980
subst 2503 122 0 971 2481
subst 2297 870 17 2502 2504
mp 2295 971 2505
intro 2506
mp 2296 2485 2507
intro 2508
dne 2509
mp 2295 971 2510
intro 2511
gen 2512
mp 397 971 2513
intro 2514
dne 2515
intro 2516
intro 2517
gen 2518
gen 2519
gen 2520
mp 859 2294 2521
intro 2522
mp 545 971 971
intro 2524
intro 2525
mp 547 971 2526
intro 2527
dne 2528
= 0 17
imp 2530 89
= 2 122
imp 2532 89
all 2533
imp 2534 89
spec 2448 17 2449
spec 112 17 971
mp 2535 2536 2537
subst 201 0 17 971 2288
mp 309 971 2539
intro 2540
mp 2531 2538 2541
mp 315 2529 2542
= 157 433
imp 2544 89
imp 603 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 653 2550
imp 2551 89
imp 2311 2552
mp 2551 971 971
intro 2554
intro 2555
mp 2553 971 2556
intro 2557
dne 2558
mp 653 2559 2456
= 122 17
imp 2561 197
= 179 433
imp 2563 89
all 2564
imp 2565 89
+ 594 5
= 2567 433
imp 2568 89
imp 2566 2569
imp 2570 89
= 589 725
imp 2572 89
all 2573
imp 2574 89
+ 1126 17
= 2576 725
imp 2577 89
imp 2575 2578
imp 2579 89
= 2324 725
imp 2581 89
imp 1370 2582
imp 2583 89
= 137 122
imp 2585 611
imp 2586 89
imp 2584 2587
imp 2580 2588
= 568 1177
imp 2590 89
all 2591
imp 2592 89
+ 1191 122
= 2594 1177
imp 2595 89
imp 2593 2596
imp 2597 89
= 1396 1177
imp 2599 89
imp 1394 2600
imp 2601 89
= 433 5
= 122 1
imp 2604 89
imp 2603 2605
imp 2606 89
imp 2602 2607
imp 2598 2608
all 2609
= 589 1224
imp 2611 89
all 2612
imp 2613 89
+ 1356 17
= 2615 1224
imp 2616 89
imp 2614 2617
imp 2618 89
= 2021 1224
imp 2620 89
imp 2020 2621
imp 2622 89
= 725 5
imp 2624 611
imp 2625 89
imp 2623 2626
imp 2619 2627
all 2628
all 2629
= 589 1690
imp 2631 89
all 2632
imp 2633 89
+ 1825 17
= 2635 1690
imp 2636 89
imp 2634 2637
imp 2638 89
= 2049 1690
imp 2640 89
imp 2048 2641
imp 2642 89
imp 2643 613
imp 2639 2644
all 2645
all 2646
all 2647
= 595 1721
imp 2649 89
imp 593 2650
imp 2651 89
= 604 1721
imp 2653 89
imp 603 2654
imp 2655 89
imp 2656 613
imp 2652 2657
all 2658
all 2659
all 2660
all 2661
spec 620 433 971
spec 2662 137 2663
spec 2648 122 2664
spec 2630 5 2665
spec 2610 17 2666
spec 2589 1 2667
mp 2571 2668 971
mp 2547 2669 971
mp 2561 971 971
intro 2671
intro 2672
mp 2562 2670 2673
intro 2674
dne 2675
intro 2676
mp 2544 971 971
intro 2678
intro 2679
mp 2546 971 2680
intro 2681
dne 2682
mp 2544 2677 2683
intro 2684
mp 603 971 971
intro 2686
intro 2687
mp 2546 971 2688
intro 2689
dne 2690
mp 603 2685 2691
intro 2692
mp 2547 2693 971
mp 2561 971 2694
intro 2695
gen 2696
mp 2549 2560 2697
intro 2698
dne 2699
intro 2700
mp 538 971 971
intro 2702
intro 2703
mp 540 971 2704
intro 2705
dne 2706
mp 538 2701 2707
intro 2708
mp 535 971 971
intro 2710
intro 2711
mp 540 971 2712
intro 2713
dne 2714
mp 535 2709 2715
intro 2716
mp 541 2717 971
mp 37 971 2718
intro 2719
gen 2720
mp 543 2543 2721
intro 2722
dne 2723
mp 114 971 2724
intro 2725
mp 825 971 971
intro 2727
intro 2728
mp 836 971 2729
intro 2730
dne 2731
mp 309 2732 971
subst 2179 1 0 2733 2221
mp 531 971 971
intro 2735
intro 2736
mp 547 971 2737
intro 2738
dne 2739
mp 309 2740 971
subst 610 0 1 2734 2741
mp 114 971 2742
intro 2743
mp 711 2726 2744
intro 2745
dne 2746
intro 2747
intro 2748
gen 2749
gen 2750
gen 2751
gen 2752
mp 843 2523 2753
intro 2754
imp 753 249
imp 249 753
imp 2757 89
imp 2756 2758
= 59 1587
imp 2760 89
all 2761
imp 2762 89
imp 2763 368
imp 368 2763
imp 2765 89
imp 2764 2766
imp 2767 89
imp 959 2768
imp 963 372
imp 372 963
imp 2771 89
imp 2770 2772
imp 2773 89
imp 799 2774
all 2775
spec 811 5 971
spec 2776 17 2777
spec 2769 1 2778
mp 815 2779 971
mp 2756 971 971
intro 2781
intro 2782
mp 2759 2780 2783
intro 2784
dne 2785
subst 429 69 1081 1088 971
mp 753 2786 2787
intro 2788
mp 816 971 2789
= 70 158
imp 2791 89
all 2792
imp 2793 89
imp 893 2794
spec 795 1 971
spec 794 5 2796
spec 2795 17 2797
mp 249 2798 971
subst 429 1081 69 1089 2799
intro 2800
mp 817 2790 2801
intro 2802
intro 2803
gen 2804
gen 2805
gen 2806
mp 824 2755 2807
intro 2808
* 17 51
spec 53 17 971
= 59 158
imp 2812 89
all 2813
imp 2814 89
imp 368 776
imp 249 2816
all 2817
imp 2818 89
imp 772 2819
imp 2820 89
imp 2821 89
imp 97 2822
imp 2823 89
= 55 122
imp 2825 89
all 2826
imp 2827 89
imp 372 776
imp 368 2829
all 2830
imp 2831 89
imp 2828 2832
imp 2833 89
imp 2834 89
imp 772 2835
imp 2836 89
= 59 594
imp 2838 89
all 2839
imp 2840 89
* 137 51
= 59 2842
imp 2843 89
all 2844
imp 2845 89
imp 2841 2846
imp 963 2847
imp 2837 2848
= 55 137
imp 2850 89
all 2851
imp 2852 89
imp 507 776
imp 372 2854
all 2855
imp 2856 89
imp 2853 2857
imp 2858 89
imp 2859 89
imp 2828 2860
imp 2861 89
= 59 2810
imp 2863 89
all 2864
imp 2865 89
imp 748 2866
imp 753 2867
imp 2862 2868
all 2869
imp 729 372
imp 507 2871
all 2872
imp 2873 89
imp 720 2874
imp 2875 89
imp 2876 89
imp 724 2877
imp 2878 89
imp 743 753
imp 748 2880
imp 2879 2881
all 2882
all 2883
spec 760 1 971
spec 759 5 2885
spec 2884 51 2886
spec 2870 17 2887
spec 2849 1 2888
spec 787 1 971
spec 786 5 2890
mp 799 2891 971
mp 2824 2889 2892
= 1980 70
spec 2813 17 971
= 1 158
spec 1086 1 1087
refl 70
law 2898
subst 2896 70 1980 2897 2899
mp 2894 2895 2900
intro 2901
mp 2815 2893 2902
mp 803 2903 971
subst 429 2810 17 2811 2904
intro 2905
mp 804 971 2906
= 70 467
imp 2908 89
all 2909
imp 2910 89
imp 889 2911
spec 794 17 2796
spec 2912 5 2913
mp 368 2914 971
intro 2915
mp 805 2907 2916
intro 2917
intro 2918
gen 2919
gen 2920
gen 2921
mp 812 2809 2922
intro 2923
* 122 64
= 2925 69
spec 1025 64 971
* 137 1081
= 2928 1
* 316 5
* 467 17
= 2931 1980
refl 2930
law 2933
subst 2932 316 17 971 2934
= 1 2931
* 434 1
* 433 59
= 2937 2938
all 2939
spec 86 122 971
spec 2940 1 2941
spec 1856 5 2942
subst 2936 2930 2925 2943 2934
subst 2929 2930 69 2935 2944
mp 2926 2927 2945
intro 2946
mp 1027 971 2947
intro 2948
gen 2949
mp 397 971 2950
intro 2951
dne 2952
intro 2953
gen 2954
gen 2955
gen 2956
mp 796 2924 2957
intro 2958
spec 97 5 971
mp 772 971 2960
spec 97 1 971
mp 97 971 2962
spec 763 1 971
spec 762 51 2964
spec 955 1 971
mp 368 2966 971
mp 249 2967 971
mp 765 2965 2968
intro 2969
intro 2970
gen 2971
mp 779 2963 2972
intro 2973
mp 782 2961 2974
intro 2975
intro 2976
gen 2977
gen 2978
mp 788 2959 2979
intro 2980
spec 92 5 971
subst 406 5 1 971 2982
intro 2983
gen 2984
gen 2985
mp 764 2981 2986
intro 2987
= 59 1821
imp 2989 89
all 2990
imp 2991 89
= 59 1467
imp 2993 89
all 2994
imp 2995 89
* 137 1177
= 59 2997
imp 2998 89
all 2999
imp 3000 89
* 137 725
= 59 3002
imp 3003 89
all 3004
imp 3005 89
imp 3006 249
imp 3001 3007
all 3008
imp 3009 89
imp 2996 3010
imp 3011 89
imp 3012 89
imp 2992 3013
imp 3014 89
imp 3015 89
all 3016
* 433 1224
= 59 3018
imp 3019 89
all 3020
imp 3021 89
imp 3022 373
all 3023
imp 3024 89
imp 249 3025
imp 3026 89
imp 3027 89
imp 3001 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
spec 695 1599 971
spec 3033 1470 3034
= 70 1587
imp 3036 89
all 3037
imp 3038 89
= 316 1467
imp 3040 89
all 3041
imp 3042 89
= 316 1821
imp 3044 89
all 3045
imp 3046 89
mp 3012 971 971
intro 3048
intro 3049
mp 3014 971 3050
intro 3051
dne 3052
mp 3009 971 971
intro 3054
intro 3055
mp 3011 3053 3056
intro 3057
dne 3058
spec 3008 17 3059
= 739 739
spec 3045 433 971
refl 739
law 3063
mp 3061 3062 3064
intro 3065
mp 3047 3060 3066
= 744 744
spec 3041 137 971
refl 744
law 3070
mp 3068 3069 3071
intro 3072
mp 3043 3067 3073
= 316 2098
imp 3075 89
all 3076
imp 3077 89
= 70 2098
imp 3079 89
all 3080
imp 3081 89
imp 406 917
imp 494 3083
spec 2247 5 2248
spec 3084 1587 3085
= 316 3002
imp 3087 89
all 3088
imp 3089 89
= 316 2997
imp 3091 89
all 3092
imp 3093 89
= 59 1831
imp 3095 89
all 3096
imp 3097 89
imp 3098 368
imp 3022 3099
= 70 3002
imp 3101 89
all 3102
imp 3103 89
all 3100
imp 3105 89
imp 3104 3106
= 70 2997
imp 3108 89
all 3109
imp 3110 89
imp 3107 89
imp 3112 89
imp 3111 3113
mp 3112 971 971
intro 3115
intro 3116
mp 3114 971 3117
intro 3118
dne 3119
mp 3105 971 971
intro 3121
intro 3122
mp 3107 3120 3123
intro 3124
dne 3125
spec 3100 17 3126
mp 3094 3127 971
mp 3090 3128 971
mp 398 3086 3129
= 59 2102
imp 3131 89
all 3132
imp 3133 89
= 1574 434
imp 3135 89
all 3136
imp 3137 89
imp 429 3138
= 1326 1395
imp 3140 89
all 3141
imp 3142 89
imp 429 3143
all 3144
spec 709 122 971
spec 3145 1 3146
spec 3139 137 3147
mp 1666 971 971
intro 3149
intro 3150
mp 1668 971 3151
intro 3152
dne 3153
mp 1663 971 971
intro 3155
intro 3156
mp 1665 3154 3157
intro 3158
dne 3159
spec 1662 1 3160
= 1854 2997
imp 3162 89
all 3163
imp 3164 89
imp 3138 429
imp 1795 3166
imp 1385 89
imp 3143 429
imp 3168 3169
all 3170
spec 715 122 971
spec 3171 1 3172
spec 3167 725 3173
mp 2296 3174 971
subst 2460 316 5 971 2463
mp 3111 971 971
intro 3177
intro 3178
mp 3114 971 3179
intro 3180
dne 3181
subst 3022 5 316 3176 3182
mp 3165 3175 3183
mp 1181 3161 3184
= 1854 3002
imp 3186 89
all 3187
imp 3188 89
spec 3167 433 3173
mp 2296 3190 971
mp 3104 971 971
intro 3192
intro 3193
mp 3107 3120 3194
intro 3195
dne 3196
subst 3098 5 316 3176 3197
mp 3189 3191 3198
mp 729 3185 3199
mp 507 3148 3200
subst 3134 316 5 971 3201
mp 3082 3130 3202
mp 3078 971 3203
intro 3204
gen 3205
mp 405 3074 3206
intro 3207
dne 3208
mp 3039 971 3209
intro 3210
gen 3211
mp 3017 3035 3212
intro 3213
dne 3214
mp 753 971 3215
intro 3216
= 1 749
= 1085 0
refl 5
law 3220
subst 335 5 0 971 3221
spec 49 17 971
subst 3219 0 5 3222 3223
refl 1081
law 3225
subst 3218 1081 0 3224 3226
spec 102 1 971
subst 429 0 1081 3227 3228
mp 753 971 3229
intro 3230
mp 1290 3217 3231
intro 3232
dne 3233
intro 3234
intro 3235
intro 3236
gen 3237
gen 3238
gen 3239
gen 3240
gen 3241
mp 761 2988 3242
intro 3243
spec 396 1 971
= 137 203
imp 3246 89
all 3247
spec 208 122 971
mp 2296 3249 971
* 158 203
= 3251 230
* 156 203
= 3253 1314
= 156 122
imp 3254 3255
* 1474 203
= 3257 231
= 1474 5
imp 3258 3259
all 3260
spec 239 158 971
spec 3261 17 3262
spec 3256 1 3263
* 156 1
= 3265 316
* 594 5
* 1126 17
= 3268 1
spec 1606 17 1607
subst 3269 156 744 3270 971
= 1 3268
* 1587 5
* 2098 17
= 3274 1
* 122 1599
* 137 739
= 3277 1
* 137 70
= 3265 3279
spec 2940 5 2941
spec 3280 137 3281
subst 1589 1578 3276 3282 1584
subst 3278 1578 1590 1596 3283
subst 3278 1590 1588 1595 3284
* 122 467
* 137 1560
= 3287 469
refl 3286
law 3289
subst 3288 467 1599 1619 3290
* 2098 1
* 137 436
= 3292 3293
spec 2940 137 2941
spec 3294 5 3295
subst 3275 3286 3276 3291 3296
subst 3275 3276 1588 3285 3297
= 3268 1980
refl 3267
law 3300
subst 3299 594 1587 1608 3301
subst 3269 3273 1588 3298 3302
subst 3272 3267 1588 3303 3301
subst 1580 1588 3267 3304 1597
subst 1580 3267 744 3271 3305
subst 3266 137 203 971 3306
mp 3252 3264 3307
mp 2295 971 3308
intro 3309
gen 3310
mp 3248 3250 3311
intro 3312
dne 3313
mp 426 3245 3314
intro 3315
mp 398 971 3316
intro 3317
gen 3318
mp 705 971 3319
intro 3320
dne 3321
intro 3322
intro 3323
gen 3324
gen 3325
gen 3326
mp 716 3244 3327
intro 3328
* 594 1
= 3330 156
imp 3331 89
all 3332
imp 3333 89
spec 3332 1 971
= 3267 1
* 122 70
* 137 158
= 3338 469
refl 3337
law 3340
subst 3339 70 5 971 3341
* 1 749
= 1 3338
= 3338 1
* 122 1980
* 137 1470
= 3347 1
* 1 536
= 1603 59
refl 3349
law 3351
subst 3350 536 749 1337 3352
* 1085 17
* 1599 1
* 5 469
= 3355 3356
spec 86 1 971
spec 85 122 3358
spec 3357 17 3359
* 316 17
= 1620 1085
refl 3361
law 3363
subst 3362 316 1085 2461 3364
= 1 1620
spec 1856 17 2942
subst 3366 3361 3346 3367 3364
subst 3348 3361 3354 3365 3368
subst 3348 3354 3349 3360 3369
subst 3348 3349 3343 3353 3370
subst 3339 70 1980 2897 3341
subst 3345 3346 3343 3371 3372
subst 3344 3337 3343 3373 3341
* 749 1
= 3273 1
* 17 1085
= 3276 1
* 1980 122
* 1470 1
* 5 316
= 3380 3381
spec 85 17 3358
spec 3382 122 3383
* 70 122
= 1578 1334
refl 3385
law 3387
subst 3386 70 1980 2897 3388
= 1 1578
spec 1857 1 1858
spec 1494 122 3391
subst 3390 3385 3377 3392 3388
subst 3378 3385 3379 3389 3393
subst 3378 3379 3343 3384 3394
* 17 316
= 3286 316
refl 3396
law 3398
subst 3397 316 1085 2461 3399
* 1587 1
* 122 469
= 3401 3402
spec 1857 122 1858
spec 3403 1 3404
subst 3376 3396 3377 3400 3405
subst 3376 3377 3343 3395 3406
= 3267 64
refl 702
law 3409
subst 3408 536 749 1337 3410
subst 3336 3375 3343 3407 3411
subst 3336 3343 3337 3374 3412
subst 3336 3337 158 3342 3413
mp 703 3335 3414
intro 3415
mp 3334 971 3416
intro 3417
gen 3418
mp 428 971 3419
intro 3420
dne 3421
intro 3422
gen 3423
gen 3424
gen 3425
mp 710 3329 3426
intro 3427
= 436 122
imp 3429 89
all 3430
imp 3431 89
= 1855 17
spec 3430 59 971
* 433 69
= 3435 1
* 1560 5
= 3437 1
= 3437 64
refl 1854
law 3440
subst 3439 467 122 971 3441
subst 3438 316 17 971 3442
= 1 3437
spec 2117 1 2123
subst 3444 1854 1855 3445 3441
subst 3436 1854 17 3443 3446
mp 3433 3434 3447
intro 3448
mp 3432 971 3449
intro 3450
gen 3451
mp 397 971 3452
intro 3453
dne 3454
mp 1555 971 3455
intro 3456
gen 3457
mp 397 971 3458
intro 3459
dne 3460
intro 3461
intro 3462
gen 3463
gen 3464
gen 3465
mp 701 3428 3466
intro 3467
= 25 17
imp 3469 89
all 3470
imp 3471 89
= 123 122
imp 3473 89
all 3474
imp 3475 89
imp 3476 1118
= 25 137
imp 3478 89
all 3479
imp 3480 89
imp 3481 690
all 3482
spec 693 5 971
spec 3483 5 3484
spec 3477 1 3485
spec 107 5 971
mp 3472 3486 3487
gen 3488
gen 3489
mp 696 3468 3490
intro 3491
= 25 272
imp 3493 89
all 3494
imp 3495 89
imp 3496 690
all 3497
all 3498
imp 693 3499
all 3500
= 25 0
imp 3502 89
all 3503
imp 3504 89
imp 3505 690
all 3506
all 3507
ind 693
imp 368 250
all 3510
imp 3511 89
imp 92 3512
imp 3513 89
imp 3514 89
imp 249 3515
imp 3516 89
spec 688 1 971
= 70 17
imp 3519 89
all 3520
imp 3521 89
imp 368 368
imp 249 3523
all 3524
imp 3525 89
imp 3522 3526
imp 3527 89
imp 3528 89
imp 429 3529
imp 3530 89
spec 244 5 971
mp 3505 3532 971
subst 335 5 0 3533 3221
spec 258 1 971
subst 3531 0 5 3534 3535
mp 3517 3518 3536
intro 3537
intro 3538
gen 3539
gen 3540
mp 3508 3509 3541
imp 309 2179
= 317 17
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
imp 294 3548
imp 3549 89
imp 315 3550
imp 3551 89
imp 3543 3552
imp 3553 89
imp 3554 89
all 3555
spec 360 1 971
spec 359 5 3557
imp 677 89
all 3559
imp 3560 89
imp 524 89
all 3562
= 8 137
imp 3564 89
all 3565
imp 3566 89
= 25 433
imp 3568 89
all 3569
imp 3570 89
imp 3571 690
= 25 725
imp 3573 89
all 3574
imp 3575 89
imp 3576 690
all 3577
spec 3578 1 971
spec 3572 17 3579
= 7 567
imp 3581 89
all 3582
imp 3583 89
spec 363 1 971
spec 362 122 3585
= 123 567
imp 3587 89
all 3588
imp 3589 89
= 138 5
imp 3591 89
all 3592
imp 3593 89
imp 3594 196
imp 657 3595
= 589 17
imp 3597 89
all 3598
imp 3599 89
= 589 5
imp 3601 89
all 3602
imp 3603 89
imp 118 3604
imp 3600 3605
all 3606
spec 135 203 971
spec 3607 17 3608
spec 3596 272 3609
mp 3551 971 971
intro 3611
intro 3612
mp 3553 971 3613
intro 3614
dne 3615
mp 315 3616 2542
mp 294 971 971
intro 3618
intro 3619
mp 3549 3617 3620
intro 3621
dne 3622
mp 294 3610 3623
mp 3590 3624 971
mp 3584 3586 3625
mp 3567 3580 3626
imp 729 508
all 3628
imp 3629 89
imp 372 3630
imp 3631 89
imp 3632 89
imp 507 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
spec 3636 1 971
= 17 122
imp 1361 3640
+ 436 122
= 3642 137
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
imp 593 3647
imp 3648 89
imp 1366 3649
imp 3650 89
imp 3641 3651
imp 3652 89
imp 729 249
imp 372 3654
all 3655
imp 3656 89
imp 507 3657
imp 3658 89
imp 3659 89
imp 368 3660
imp 3661 89
imp 3662 3635
imp 3653 3663
= 5 137
imp 1385 3665
= 179 725
imp 3667 89
all 3668
imp 3669 89
+ 1034 17
= 3671 433
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 3670 3676
imp 3677 89
imp 1390 3678
imp 3679 89
imp 3666 3680
imp 3681 89
imp 1181 249
imp 368 3683
all 3684
imp 3685 89
imp 729 3686
imp 3687 89
imp 3688 89
imp 249 3689
imp 3690 89
imp 1181 3654
all 3692
imp 3693 89
imp 507 3694
imp 3695 89
imp 3696 89
imp 729 3697
imp 3698 89
imp 3691 3699
imp 3682 3700
all 3701
imp 2011 648
= 179 1177
imp 3704 89
all 3705
imp 3706 89
+ 1203 17
= 3708 122
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
imp 3707 3713
imp 3714 89
imp 2016 3715
imp 3716 89
imp 3703 3717
imp 3718 89
imp 1228 249
imp 368 3720
all 3721
imp 3722 89
imp 1181 3723
imp 3724 89
imp 3725 89
imp 249 3726
imp 3727 89
imp 1228 382
all 3729
imp 3730 89
imp 368 3731
imp 3732 89
imp 3733 89
imp 1181 3734
imp 3735 89
imp 3728 3736
imp 3719 3737
all 3738
all 3739
spec 682 122 971
spec 3740 17 3741
spec 3702 5 3742
spec 3664 1 3743
mp 669 3744 971
mp 524 3745 971
mp 677 3639 3746
intro 3747
mp 3638 971 3748
intro 3749
gen 3750
mp 3563 3627 3751
intro 3752
dne 3753
mp 3561 971 3754
intro 3755
gen 3756
mp 3556 3558 3757
intro 3758
dne 3759
mp 690 971 3760
intro 3761
subst 3531 0 5 3222 3535
mp 3517 3518 3763
intro 3764
mp 690 971 3765
intro 3766
mp 1290 3762 3767
intro 3768
dne 3769
intro 3770
gen 3771
gen 3772
intro 3773
gen 3774
mp 3501 3542 3775
mp 694 3492 3776
intro 3777
imp 507 3654
all 3779
imp 3780 89
imp 507 3781
imp 3782 89
imp 3783 89
imp 372 3784
imp 3785 89
imp 3786 3635
imp 729 373
all 3788
imp 3789 89
imp 249 3790
imp 3791 89
imp 3792 89
imp 507 3793
imp 3794 89
imp 368 3654
all 3796
imp 3797 89
imp 507 3798
imp 3799 89
imp 3800 89
imp 249 3801
imp 3802 89
imp 3795 3803
all 3804
spec 393 17 971
spec 3805 122 3806
spec 3787 1 3807
+ 137 436
= 445 3809
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
+ 137 1395
+ 433 1034
= 3817 3818
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3662 3786
imp 3825 3826
+ 433 1422
+ 122 1203
= 3828 3829
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 507 3683
all 3837
imp 3838 89
imp 729 3839
imp 3840 89
imp 3841 89
imp 372 3842
imp 3843 89
imp 3844 3691
imp 3836 3845
all 3846
+ 137 1956
+ 122 1249
= 3848 3849
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 372 3720
all 3857
imp 3858 89
imp 1181 3859
imp 3860 89
imp 3861 89
imp 368 3862
imp 3863 89
imp 3864 3728
imp 3856 3865
all 3866
all 3867
spec 529 122 971
spec 3868 5 3869
spec 3847 17 3870
spec 3827 1 3871
imp 1361 310
+ 436 5
= 3874 137
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
imp 603 3879
imp 3880 89
imp 1366 3881
imp 3882 89
imp 3873 3883
imp 3884 89
+ 17 1395
= 3886 3818
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3885 3893
imp 334 976
= 345 433
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
imp 344 3900
imp 3901 89
imp 340 3902
imp 3903 89
imp 3895 3904
imp 3905 89
+ 725 316
= 417 3907
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3906 3914
all 3915
spec 645 17 971
spec 3916 122 3917
spec 3894 5 3918
mp 669 3919 971
mp 3816 3872 3920
mp 524 3921 971
mp 516 3808 3922
intro 3923
intro 3924
gen 3925
gen 3926
gen 3927
gen 3928
mp 683 3778 3929
intro 3930
imp 837 89
all 3932
imp 2431 89
all 3934
imp 3935 89
imp 340 3936
imp 3937 89
imp 554 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
spec 562 17 971
spec 3943 5 3944
+ 433 469
= 468 3946
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
spec 3951 1 971
+ 5 70
* 17 0
+ 122 3956
= 3955 3957
spec 637 0 971
= 417 1
+ 158 17
= 3961 1
* 122 0
+ 137 3963
= 1 3964
= 3964 1
+ 122 0
add0 122
law 3968
= 3964 138
mul0 17
law 3971
refl 3957
law 3973
subst 3970 3956 0 3972 3974
subst 3966 3967 122 3969 3975
subst 3965 3957 122 3976 3974
= 5 122
imp 309 3978
= 179 122
imp 3980 89
all 3981
imp 3982 89
+ 316 17
= 3984 137
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
imp 3983 3989
imp 3990 89
imp 315 3991
imp 3992 89
imp 3979 3993
imp 3994 89
imp 2553 89
imp 647 976
+ 469 5
= 3998 433
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
imp 535 4003
imp 4004 89
imp 653 4005
imp 4006 89
imp 3997 4007
imp 4008 89
imp 4009 827
imp 3996 4010
= 2413 725
imp 4012 89
imp 1370 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 1366 4018
imp 4019 89
imp 2412 4020
imp 4021 89
= 1 433
imp 1361 4023
= 3874 725
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 603 4029
imp 4030 89
imp 1366 4031
imp 4032 89
imp 4024 4033
imp 4034 89
imp 4035 605
imp 4022 4036
all 4037
= 537 1177
imp 4039 89
imp 535 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 315 4045
imp 4046 89
imp 531 4047
imp 4048 89
= 1 725
imp 309 4050
= 317 1177
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
imp 294 4056
imp 4057 89
imp 315 4058
imp 4059 89
imp 4051 4060
imp 4061 89
= 295 725
imp 4062 4063
imp 4049 4064
all 4065
all 4066
spec 633 122 971
spec 4067 17 4068
spec 4038 1 4069
spec 4011 5 4070
mp 837 4071 971
mp 3995 4072 971
subst 3962 122 3957 3977 4073
+ 1980 5
= 1 3961
= 3961 42
refl 345
law 4078
subst 4077 70 1980 2897 4079
subst 4076 345 4075 4080 4079
+ 5 1980
= 25 42
spec 15 5 971
spec 4083 1980 4084
= 417 25
refl 3955
law 4087
subst 4086 70 1980 2897 4088
subst 3960 4082 4075 4085 4089
subst 3960 4075 345 4081 4090
subst 3960 345 3957 4074 4091
mp 3958 3959 4092
intro 4093
mp 639 3954 4094
intro 4095
mp 3953 971 4096
intro 4097
gen 4098
mp 3933 3945 4099
intro 4100
dne 4101
intro 4102
gen 4103
gen 4104
gen 4105
mp 646 3931 4106
intro 4107
= 1340 433
imp 4109 89
imp 603 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 653 4115
imp 4116 89
imp 1339 4117
imp 4118 89
imp 4009 541
imp 4119 4120
imp 653 4121
imp 4035 608
imp 4022 4123
imp 1366 4124
all 4125
imp 4063 89
imp 294 4127
imp 4128 89
imp 4062 4129
imp 4049 4130
imp 315 4131
all 4132
all 4133
spec 627 122 971
spec 4134 17 4135
spec 4126 5 4136
spec 4122 1 4137
mp 315 4138 2542
mp 548 4139 971
mp 328 4140 971
mp 296 971 971
intro 4142
intro 4143
mp 298 4141 4144
intro 4145
dne 4146
mp 296 971 4147
intro 4148
+ 536 5
= 4150 1
mp 311 971 971
intro 4152
intro 4153
mp 327 971 4154
intro 4155
dne 4156
mp 309 4157 971
spec 3 1 971
= 4150 13
= 536 1
= 536 1980
subst 4162 17 0 971 1077
subst 4161 870 0 2500 4163
refl 295
law 4165
subst 4160 69 0 4164 4166
subst 4151 2 1 4159 4167
subst 4151 1 122 4158 4168
mp 296 971 4169
intro 4170
mp 711 4149 4171
intro 4172
dne 4173
intro 4174
intro 4175
gen 4176
gen 4177
gen 4178
gen 4179
mp 634 4108 4180
intro 4181
mp 315 2529 971
= 4150 137
imp 4184 89
imp 657 4185
imp 4186 89
= 658 433
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
imp 657 4192
imp 4193 89
imp 593 4189
imp 4195 89
+ 1126 1
= 4197 725
imp 4198 89
imp 1370 4199
imp 4200 89
imp 648 89
imp 2604 4202
= 1371 725
imp 4204 89
imp 1370 4205
imp 4206 89
= 137 5
imp 4208 611
imp 4209 89
imp 4207 4210
imp 2580 4211
spec 2610 1 2666
spec 4212 17 4213
mp 2571 4214 971
mp 4196 4215 971
mp 648 971 971
intro 4217
intro 4218
mp 4203 4216 4219
intro 4220
dne 4221
subst 4201 5 17 4222 971
intro 4223
mp 593 971 971
mp 4188 4225 971
intro 4226
mp 4196 4224 4227
mp 599 971 4228
intro 4229
gen 4230
mp 4190 971 4231
intro 4232
dne 4233
intro 4234
mp 4191 971 971
intro 4236
intro 4237
mp 4193 971 4238
intro 4239
dne 4240
mp 4191 4235 4241
intro 4242
mp 657 971 971
intro 4244
intro 4245
mp 4193 971 4246
intro 4247
dne 4248
mp 657 4243 4249
intro 4250
imp 647 3665
imp 653 4194
imp 4253 89
imp 4252 4254
mp 4253 971 971
intro 4256
intro 4257
mp 4255 971 4258
intro 4259
dne 4260
mp 653 4261 971
mp 4194 4251 4262
intro 4263
mp 538 4264 2707
intro 4265
mp 535 4266 2715
intro 4267
mp 541 4268 971
mp 4187 971 4269
intro 4270
gen 4271
mp 543 4183 4272
intro 4273
dne 4274
intro 4275
intro 4276
intro 4277
gen 4278
gen 4279
gen 4280
gen 4281
mp 628 4182 4282
intro 4283
spec 265 137 971
= 260 272
imp 4286 89
all 4287
imp 4288 89
= 260 567
imp 4290 89
all 4291
imp 4292 89
= 568 5
imp 4294 89
all 4295
imp 4296 89
imp 4297 264
imp 4293 4298
imp 118 264
imp 340 4300
all 4301
spec 135 51 971
spec 4302 178 4303
spec 4299 137 4304
imp 112 270
spec 185 0 971
spec 4306 17 4307
mp 2535 4308 2537
mp 4289 4305 4309
intro 4225
intro 4311
mp 598 971 4312
intro 4313
dne 4314
mp 593 4310 4315
mp 1366 4285 4316
= 137 17
imp 609 89
imp 4318 4319
imp 4320 89
= 568 6
imp 4322 89
all 4323
imp 4324 89
* 203 137
+ 4326 122
= 4327 725
imp 4328 89
imp 4325 4329
imp 4330 89
* 203 17
+ 4332 5
= 4333 725
imp 4334 89
imp 183 4335
imp 4336 89
= 123 433
imp 4338 89
all 4339
imp 4340 89
+ 433 1
= 4342 122
imp 4343 89
all 4344
imp 4345 89
+ 725 1
= 4347 5
imp 4348 89
all 4349
imp 4350 89
= 8 725
imp 4352 89
all 4353
imp 4354 89
= 433 1
imp 4355 4356
imp 4351 4357
spec 224 137 971
spec 4358 17 4359
= 589 178
imp 4361 89
all 4362
imp 4363 89
* 6 122
+ 4365 17
= 4366 1177
+ 58 137
= 4368 1177
imp 4369 3567
imp 4367 4370
imp 4364 4371
= 568 272
imp 4373 89
all 4374
imp 4375 89
* 178 5
+ 4377 122
= 4378 1224
* 178 1
+ 4380 433
= 4381 1224
imp 4382 214
imp 4379 4383
imp 4376 4384
all 4385
+ 569 1
= 4387 567
imp 4388 89
all 4389
imp 4390 89
* 272 5
+ 4392 137
= 4393 1690
+ 277 17
= 4395 1690
imp 4396 214
imp 4394 4397
imp 4391 4398
all 4399
all 4400
= 575 1721
= 578 1721
imp 4403 214
imp 4402 4404
imp 573 4405
all 4406
all 4407
all 4408
= 575 1749
= 578 1749
imp 4411 214
imp 4410 4412
imp 573 4413
all 4414
all 4415
all 4416
all 4417
spec 587 725 971
spec 4418 1 4419
spec 4409 5 4420
spec 4401 122 4421
spec 4386 17 4422
spec 4372 137 4423
mp 183 4424 971
mp 4334 4425 971
mp 4328 4426 971
mp 4346 4360 4427
= 4387 178
imp 4429 89
all 4430
imp 4431 89
* 6 433
+ 4433 137
= 4434 1177
+ 58 17
= 4436 1177
imp 4437 4355
imp 4435 4438
imp 4432 4439
s 725
+ 4441 1
= 4442 272
imp 4443 89
all 4444
imp 4445 89
+ 4377 433
= 4447 1224
+ 4380 122
= 4449 1224
imp 4450 214
imp 4448 4451
imp 4446 4452
all 4453
s 1177
+ 4455 1
= 4456 567
imp 4457 89
all 4458
imp 4459 89
+ 4392 725
= 4461 1690
imp 4462 4397
imp 4460 4463
all 4464
all 4465
spec 4409 122 4420
spec 4466 5 4467
spec 4454 137 4468
spec 4440 17 4469
mp 4325 4470 971
mp 4328 4471 971
mp 4334 4472 971
mp 4341 4428 4473
mp 4318 971 4474
+ 4326 5
= 4327 4476
+ 1 137
= 4478 42
imp 4479 4318
+ 1 433
= 4481 13
imp 4482 2603
all 4483
spec 46 122 971
spec 4484 5 4485
spec 4480 4326 4486
= 4434 1
= 1177 1
= 4366 4436
refl 137
law 4491
subst 4023 137 17 4474 4492
refl 4333
law 4494
subst 4490 17 137 4493 4495
= 1 4366
subst 4497 4333 725 971 4495
subst 4489 4333 4476 4496 4498
subst 4488 725 4476 4499 971
mp 4477 4487 4500
mp 609 4475 4501
intro 4502
intro 4503
mp 4334 971 971
intro 4505
intro 4506
mp 4336 971 4507
intro 4508
dne 4509
mp 4334 4504 4510
intro 4511
mp 183 971 971
intro 4513
intro 4514
mp 4336 971 4515
intro 4516
dne 4517
mp 183 4512 4518
intro 4519
+ 1085 17
= 4521 1177
imp 4522 89
imp 3604 4523
imp 4524 89
subst 4525 433 203 971 971
mp 4337 4520 4526
intro 4527
mp 4328 971 971
intro 4529
intro 4530
mp 4330 971 4531
intro 4532
dne 4533
mp 4328 4528 4534
intro 4535
mp 4325 971 971
intro 4537
intro 4538
mp 4330 971 4539
intro 4540
dne 4541
mp 4325 4536 4542
intro 4543
= 4387 5
imp 4545 89
all 4546
imp 4547 89
+ 1581 137
= 4549 1177
imp 4550 89
imp 4548 4551
imp 4552 89
subst 4553 433 203 971 971
mp 4331 4544 4554
mp 4321 971 4555
intro 4556
gen 4557
mp 1794 4317 4558
intro 4559
dne 4560
intro 4561
intro 4562
gen 4563
gen 4564
gen 4565
gen 4566
gen 4567
gen 4568
mp 621 4284 4569
intro 4570
* 569 17
+ 4572 137
s 4573
+ 4574 1
= 4575 4573
imp 4576 89
all 4577
imp 4578 89
spec 191 575 971
* 569 5
+ 4581 122
+ 4582 1
= 4583 4573
imp 4584 89
all 4585
imp 4586 89
= 4575 4582
imp 4588 89
all 4589
imp 4590 89
* 4441 122
+ 4592 433
s 4593
+ 4594 1
* 4441 17
+ 4596 137
= 4595 4597
imp 4598 89
all 4599
imp 4600 89
+ 4597 1
= 4602 5
imp 4603 89
all 4604
imp 4605 89
= 4595 5
imp 4607 89
all 4608
imp 4609 89
imp 4606 4610
imp 4601 4611
* 4455 137
+ 4613 725
s 4614
+ 4615 1
= 4616 17
imp 4617 89
all 4618
imp 4619 89
= 4616 5
imp 4621 89
all 4622
imp 4623 89
imp 118 4624
imp 4620 4625
all 4626
s 575
spec 135 4628 971
spec 4627 578 4629
spec 4612 575 4630
+ 4572 569
+ 4632 1
= 4633 4582
imp 4634 89
all 4635
imp 4636 89
= 4575 4632
imp 4638 89
all 4639
imp 4640 89
+ 4592 4441
= 4595 4642
imp 4643 89
all 4644
imp 4645 89
+ 4642 1
= 4647 5
imp 4648 89
all 4649
imp 4650 89
imp 4651 4610
imp 4646 4652
+ 574 567
spec 4627 4654 4629
spec 4653 578 4655
+ 4572 567
+ 4657 1
= 4658 4632
imp 4659 89
all 4660
imp 4661 89
= 4575 4657
imp 4663 89
all 4664
imp 4665 89
+ 4592 569
= 4595 4667
imp 4668 89
all 4669
imp 4670 89
+ 4667 1
= 4672 5
imp 4673 89
all 4674
imp 4675 89
imp 4676 4610
imp 4671 4677
+ 574 272
spec 4627 4679 4629
spec 4678 4654 4680
= 4628 4679
= 4574 1
imp 4683 4610
spec 120 4628 971
spec 4684 4679 4685
= 1 4657
addS 574 122
law 4688
refl 4679
law 4690
subst 4687 4679 4628 4689 4691
mp 4682 4686 4692
mp 4666 4681 4693
+ 4572 1
= 4695 4572
imp 4696 89
all 4697
imp 4698 89
+ 4592 1
= 4700 4592
imp 4701 89
all 4702
imp 4703 89
+ 4592 5
= 4672 4705
imp 4706 89
all 4707
imp 4708 89
imp 4548 4709
imp 4704 4710
+ 4613 1
= 4712 4613
imp 4713 89
all 4714
imp 4715 89
+ 4613 17
+ 4717 1
+ 4613 5
= 4718 4719
imp 4720 89
all 4721
imp 4722 89
imp 118 4723
imp 4716 4724
all 4725
s 1224
* 4727 433
+ 4728 1
= 4729 122
imp 4730 89
all 4731
imp 4732 89
+ 4728 17
+ 4734 1
= 4735 145
imp 4736 89
all 4737
imp 4738 89
imp 118 4739
imp 4733 4740
all 4741
all 4742
spec 154 574 971
spec 4743 574 4744
spec 4726 272 4745
spec 4711 567 4746
spec 107 574 971
mp 4699 4747 4748
mp 573 4749 971
mp 4662 4694 4750
mp 4641 4656 4751
+ 4581 1
= 4753 4582
imp 4754 89
all 4755
imp 4756 89
= 4633 4581
imp 4758 89
all 4759
imp 4760 89
= 4647 4596
imp 4762 89
all 4763
imp 4764 89
+ 4596 1
= 4766 5
imp 4767 89
all 4768
imp 4769 89
imp 4770 4651
imp 4765 4771
+ 4613 4455
+ 4773 1
= 4774 17
imp 4775 89
all 4776
imp 4777 89
= 4774 5
imp 4779 89
all 4780
imp 4781 89
imp 118 4782
imp 4778 4783
all 4784
spec 135 4654 971
spec 4785 577 4786
spec 4772 578 4787
* 569 178
+ 4789 1
= 4790 4581
imp 4791 89
all 4792
imp 4793 89
= 4633 4789
imp 4795 89
all 4796
imp 4797 89
* 4441 272
= 4647 4799
imp 4800 89
all 4801
imp 4802 89
+ 4799 1
= 4804 5
imp 4805 89
all 4806
imp 4807 89
imp 4808 4651
imp 4803 4809
* 567 6
spec 4785 4811 4786
spec 4810 577 4812
= 4654 4811
= 4632 1
imp 4815 4651
spec 120 4654 971
spec 4816 4811 4817
= 1 4789
mulS 567 5
law 4820
refl 4811
law 4822
subst 4819 4811 4654 4821 4823
mp 4814 4818 4824
mp 4798 4813 4825
= 4387 569
imp 4827 89
all 4828
imp 4829 89
= 4442 4441
imp 4831 89
all 4832
imp 4833 89
* 4441 5
= 4804 4835
imp 4836 89
all 4837
imp 4838 89
imp 3604 4839
imp 4834 4840
= 4456 4455
imp 4842 89
all 4843
imp 4844 89
* 4455 17
+ 4846 1
* 4455 5
= 4847 4848
imp 4849 89
all 4850
imp 4851 89
imp 118 4852
imp 4845 4853
all 4854
+ 4727 1
= 4856 122
imp 4857 89
all 4858
imp 4859 89
* 4727 17
+ 4861 1
= 4862 158
imp 4863 89
all 4864
imp 4865 89
imp 118 4866
imp 4860 4867
all 4868
all 4869
spec 167 567 971
spec 4870 567 4871
spec 4855 6 4872
spec 4841 1 4873
spec 107 567 971
mp 4830 4874 4875
mp 196 4876 971
mp 4794 4826 4877
mp 4761 4788 4878
= 578 578
spec 4755 17 971
refl 578
law 4882
mp 4880 4881 4883
intro 4884
mp 4757 4879 4885
mp 4637 4752 4886
mp 4591 4631 4887
= 578 575
= 4582 1
imp 4890 4606
spec 120 578 971
spec 4891 575 4892
= 1 4573
refl 575
law 4895
subst 4894 575 433 971 4896
subst 4890 433 575 4897 971
mp 4889 4893 4898
mp 4587 4888 4899
mp 4579 4580 4900
intro 4901
imp 214 89
spec 565 1 971
spec 564 5 4904
mp 4903 4905 971
mp 196 4902 4906
intro 4907
dne 4908
intro 4909
intro 4910
intro 4911
gen 4912
gen 4913
gen 4914
gen 4915
gen 4916
gen 4917
mp 588 4571 4918
intro 4919
imp 2179 89
spec 220 1 971
spec 219 5 4922
imp 131 89
= 8 122
imp 4925 89
all 4926
imp 4927 89
imp 4924 4928
spec 216 5 971
spec 4929 1 4930
mp 210 4931 971
mp 214 4923 4932
imp 610 131
spec 120 5 971
spec 4934 1 4935
subst 2179 1 5 971 2221
mp 114 4936 4937
mp 118 971 4938
intro 4939
mp 4921 4933 4940
intro 4941
gen 4942
gen 4943
mp 566 4920 4944
intro 4945
= 295 137
imp 4947 89
imp 294 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 264 4956
spec 307 5 971
spec 4957 1 4958
spec 2448 1 2449
spec 112 1 971
mp 112 4960 4961
subst 201 0 1 971 2288
mp 201 971 4963
intro 4964
mp 2446 4962 4965
mp 264 4959 4966
imp 3933 89
imp 608 89
all 4969
imp 4970 89
imp 653 4971
imp 4972 89
imp 2299 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
spec 4976 5 971
imp 541 4119
imp 608 4022
all 4981
imp 4129 4049
all 4983
all 4984
spec 552 122 971
spec 4985 17 4986
spec 4982 5 4987
spec 4980 1 4988
mp 299 4989 971
mp 548 4979 4990
intro 4991
mp 4978 971 4992
intro 4993
gen 4994
mp 301 971 4995
intro 4996
dne 4997
mp 4968 971 4998
intro 4999
gen 5000
mp 304 4967 5001
intro 5002
dne 5003
mp 561 971 5004
intro 5005
imp 201 860
* 5 0
+ 5008 1
= 5009 17
imp 5010 89
imp 344 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 264 5016
imp 5017 89
imp 5007 5018
imp 5019 89
spec 559 0 971
intro 2288
mp 5007 971 5022
imp 264 2446
spec 199 0 971
spec 5024 1 5025
mp 264 5026 971
subst 2179 1 0 971 2221
mp 2445 5027 5028
intro 5029
dne 5030
intro 5031
mp 5017 5023 5032
intro 5033
mp 5020 5021 5034
intro 5035
mp 561 971 5036
intro 5037
mp 202 5006 5038
intro 5039
dne 5040
gen 5041
gen 5042
mp 563 4946 5043
intro 5044
spec 5024 17 5025
= 260 178
imp 5047 89
all 5048
imp 5049 89
imp 196 264
imp 5050 5051
spec 4302 203 4303
spec 5052 17 5053
spec 4306 1 4307
mp 112 5055 4961
mp 270 5054 5056
mp 298 971 3620
intro 5058
dne 5059
mp 294 5057 5060
mp 315 5046 5061
refl 17
law 5063
subst 310 17 0 971 5064
mp 2530 5062 5065
intro 5066
dne 5067
intro 5068
mp 531 971 5069
spec 542 1 971
mp 299 5071 971
intro 5072
intro 5073
mp 545 5070 5074
intro 5075
intro 5076
gen 5077
gen 5078
gen 5079
gen 5080
mp 553 5045 5081
intro 5082
+ 122 69
+ 0 70
= 5084 5085
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
spec 431 1 971
spec 430 5 5093
+ 137 69
= 5095 5085
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
+ 137 70
= 5084 5103
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
+ 137 158
+ 433 316
= 5111 5112
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
+ 433 158
+ 17 316
= 5120 5121
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
= 5111 5121
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 5128 5135
imp 5119 5136
+ 433 467
= 5138 479
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
= 5138 470
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 477 5152
imp 5145 5153
all 5154
spec 465 1 971
spec 464 5 5156
spec 5155 17 5157
spec 5137 0 5158
+ 122 70
= 5095 5160
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
= 417 5112
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5128 5174
spec 489 1 971
spec 488 17 5176
spec 5175 5 5177
+ 433 1395
+ 17 1034
= 5179 5180
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5187 5128
imp 1176 5188
= 316 725
imp 5190 89
all 5191
imp 5192 89
+ 122 1422
+ 17 1203
= 5194 5195
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 5202 477
imp 5193 5203
all 5204
spec 499 1 971
spec 498 122 5206
spec 5205 17 5207
spec 5189 5 5208
mp 513 971 971
intro 5210
intro 5211
mp 515 971 5212
intro 5213
dne 5214
mp 372 971 971
intro 5216
intro 5217
mp 512 5215 5218
intro 5219
dne 5220
mp 372 5209 5221
mp 444 5222 971
mp 5167 5178 5223
mp 5110 5159 5224
spec 502 1 971
spec 501 17 5226
mp 368 971 971
intro 5228
intro 5229
mp 515 971 5230
intro 5231
dne 5232
mp 368 5227 5233
mp 5102 5225 5234
mp 5092 5094 5235
mp 249 971 5236
mp 372 971 5221
imp 507 1182
all 5239
imp 5240 89
imp 1176 5241
imp 5242 89
imp 5243 89
imp 889 5244
mp 5243 971 971
intro 5246
intro 5247
mp 5245 971 5248
intro 5249
dne 5250
mp 5240 971 971
intro 5252
intro 5253
mp 5242 5251 5254
intro 5255
dne 5256
spec 5239 1 5257
+ 433 69
= 5259 5085
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
spec 430 122 5093
= 5259 5103
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
+ 725 158
= 5275 5112
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
= 5275 5121
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 5128 5289
imp 5282 5290
+ 1177 467
= 5292 479
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
= 5292 470
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 477 5306
imp 5299 5307
all 5308
spec 464 122 5156
spec 5309 17 5310
spec 5291 0 5311
+ 433 70
= 5095 5313
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
spec 5175 122 5177
= 3828 5195
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 5128
imp 1172 5329
= 316 1177
imp 5331 89
all 5332
imp 5333 89
+ 122 1956
+ 17 1249
= 5335 5336
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5343 477
imp 5334 5344
all 5345
spec 498 137 5206
spec 5346 17 5347
spec 5330 122 5348
mp 507 5349 971
+ 137 1034
= 5179 5351
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
+ 725 1422
= 5359 5195
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
+ 17 1422
+ 725 1203
= 5367 5368
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 5366 5375
+ 17 1956
= 5377 3849
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5343 5384
all 5385
spec 489 137 971
spec 5386 122 5387
spec 5376 17 5388
mp 5358 5389 971
mp 3825 5350 5390
mp 5320 5321 5391
mp 5274 5312 5392
mp 368 5227 971
mp 5102 5393 5394
mp 5266 5267 5395
mp 372 5258 5396
mp 507 5397 971
intro 5398
intro 5399
gen 5400
mp 518 5238 5401
intro 5402
mp 521 5237 5403
intro 5404
intro 5405
intro 5406
gen 5407
gen 5408
gen 5409
gen 5410
mp 530 5083 5411
intro 5412
+ 0 469
= 468 5414
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
+ 17 3963
= 5422 418
imp 5423 89
all 5424
imp 5425 89
spec 5419 0 971
+ 5 3956
= 5428 5085
spec 5424 1 971
= 5422 1
= 158 1
+ 0 158
= 1 5433
= 5433 1
+ 0 1980
spec 3 1980 971
= 5433 2
refl 5085
law 5439
subst 5438 70 1980 2897 5440
subst 5435 5436 1980 5437 5441
subst 5434 5085 1980 5442 5440
subst 5432 1980 5085 5443 2897
subst 2896 70 5 971 2899
subst 610 70 5085 5444 5445
+ 5 0
add0 5
law 5448
= 5422 25
refl 5428
law 5451
subst 5450 3956 0 3972 5452
subst 5431 5447 5 5449 5453
subst 5431 5 5085 5446 5454
mp 5429 5430 5455
intro 5456
mp 5426 5427 5457
intro 5458
mp 5421 971 5459
intro 5460
gen 5461
mp 428 971 5462
intro 5463
dne 5464
intro 5465
gen 5466
gen 5467
mp 503 5413 5468
intro 5469
+ 122 1034
= 3817 5471
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
+ 137 1203
= 3828 5479
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
+ 725 1956
+ 433 1249
= 5487 5488
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
* 1177 536
+ 433 5496
= 5497 5479
imp 5498 89
all 5499
imp 5500 89
spec 5493 69 971
* 725 69
+ 137 5503
+ 122 1506
= 5504 5505
spec 5499 70 971
= 5497 1
* 1312 5
+ 137 5509
* 1237 17
+ 433 5511
= 5512 1
+ 433 1312
= 5514 1
= 3817 1
+ 122 1326
* 1237 5
+ 137 5518
= 5519 1
* 1 1488
+ 5521 122
* 1177 158
+ 137 5523
= 1 5524
= 5524 1
+ 122 5521
= 138 4478
spec 15 122 971
spec 5528 5521 5529
= 5524 138
= 5523 1
* 725 1980
* 1177 1470
= 5534 1
* 1 1312
* 5 1237
= 5537 59
spec 1927 17 1928
refl 5536
law 5540
subst 5538 1312 1488 5539 5541
* 1479 17
* 1901 1
* 5 1203
= 5544 5545
spec 85 725 3358
spec 5546 17 5547
* 1034 17
* 1422 122
= 5550 1085
spec 1927 1 1928
refl 5549
law 5553
subst 5551 1034 1479 5552 5554
= 1 5550
spec 1960 1 1961
spec 1510 17 5557
subst 5556 5549 5533 5558 5554
subst 5535 5549 5543 5555 5559
subst 5535 5543 5536 5548 5560
subst 5535 5536 5521 5542 5561
= 5523 1203
refl 1506
law 5564
subst 5563 70 1980 2897 5565
subst 5532 5533 5521 5562 5566
refl 5505
law 5568
subst 5531 1506 5521 5567 5569
subst 5526 5527 5522 5530 5570
subst 5525 5505 5522 5571 5569
= 5519 138
= 5518 1
* 122 1177
* 5575 5
= 5576 1
* 17 1479
* 122 1901
= 5579 1
* 1980 725
spec 3382 725 3383
* 70 725
* 158 1177
= 5584 1911
refl 5583
law 5586
subst 5585 70 1980 2897 5587
= 1 5584
spec 1494 725 3391
subst 5589 5583 5578 5590 5587
subst 5580 5583 5581 5588 5591
subst 5580 5581 5521 5582 5592
* 122 1422
= 5594 316
refl 1490
law 5596
subst 5595 1034 1479 5552 5597
* 5575 1
* 122 1203
= 5599 5600
spec 1857 725 1858
spec 5601 1 5602
subst 5577 1490 5578 5598 5603
subst 5577 5578 5521 5593 5604
= 5518 64
refl 1326
law 5607
subst 5606 1312 1488 5539 5608
subst 5574 1489 5521 5605 5609
refl 5517
law 5611
subst 5573 1326 5521 5610 5612
subst 5520 5527 5522 5530 5613
subst 5520 5522 5505 5572 5614
+ 137 64
= 3817 5616
= 1 1237
refl 1312
law 5619
subst 5618 1312 433 971 5620
refl 437
law 5622
subst 5617 433 1312 5621 5623
subst 5516 5517 5505 5615 5624
subst 5515 437 5505 5625 971
+ 433 1980
= 5512 5627
refl 5510
law 5629
subst 5628 1312 433 971 5630
subst 5513 435 5505 5626 5631
* 5 1488
+ 5633 137
= 1 5512
+ 137 5633
= 4342 4481
spec 15 137 971
spec 5637 5633 5638
= 5512 4342
= 5511 1
* 1488 5
* 5575 17
= 5643 1
* 17 1651
* 122 1670
= 5646 1
* 1081 725
= 3375 3396
spec 1495 17 1496
spec 5649 725 5650
* 69 725
* 536 1177
= 5653 1911
refl 5652
law 5655
subst 5654 69 1081 1088 5656
= 1 5653
= 702 3337
spec 1857 5 1858
spec 5659 725 5660
subst 5658 5652 5645 5661 5656
subst 5647 5652 5648 5657 5662
subst 5647 5648 5633 5651 5663
* 17 1395
* 122 1817
= 5666 316
refl 5665
law 5668
subst 5667 1395 1651 1929 5669
spec 5601 5 5602
subst 5644 5665 5645 5670 5671
subst 5644 5645 5633 5664 5672
= 5511 1980
refl 5509
law 5675
subst 5674 1312 1488 5539 5676
subst 5641 5642 5633 5673 5677
subst 5640 5509 5633 5678 5630
subst 5513 5636 5634 5639 5679
subst 5635 5510 5634 5680 5630
= 5497 4342
= 5496 1
* 725 1081
* 1177 749
= 5685 1
* 5 1312
* 17 1237
= 5688 70
refl 5687
law 5690
subst 5689 1312 1488 5539 5691
* 1651 17
spec 1943 17 1944
* 1395 17
* 1817 122
= 5696 1085
refl 5695
law 5698
subst 5697 1395 1651 1929 5699
= 1 5696
spec 1955 17 1962
subst 5701 5695 5684 5702 5699
subst 5686 5695 5693 5700 5703
subst 5686 5693 5687 5694 5704
subst 5686 5687 5633 5692 5705
= 5496 1203
refl 5503
law 5708
subst 5707 69 1081 1088 5709
subst 5683 5684 5633 5706 5710
refl 5504
law 5712
subst 5682 5503 5633 5711 5713
subst 5508 5636 5634 5639 5714
subst 5508 5634 5510 5681 5715
subst 5508 5510 5505 5632 5716
mp 5506 5507 5717
intro 5718
mp 5501 5502 5719
intro 5720
mp 5495 971 5721
intro 5722
gen 5723
mp 440 971 5724
intro 5725
dne 5726
mp 5486 971 5727
intro 5728
gen 5729
mp 443 971 5730
intro 5731
dne 5732
mp 5478 971 5733
intro 5734
gen 5735
mp 493 971 5736
intro 5737
dne 5738
intro 5739
intro 5740
gen 5741
gen 5742
gen 5743
gen 5744
mp 500 5470 5745
intro 5746
spec 3823 1 971
= 470 468
spec 3811 5 971
+ 137 1560
= 1 5751
refl 468
law 5753
subst 5752 468 470 971 5754
mp 5749 5750 5755
intro 5756
mp 3813 5748 5757
intro 5758
mp 3825 971 5759
intro 5760
gen 5761
mp 473 971 5762
intro 5763
dne 5764
mp 3816 971 5765
intro 5766
gen 5767
mp 476 971 5768
intro 5769
dne 5770
intro 5771
gen 5772
gen 5773
gen 5774
mp 490 5747 5775
intro 5776
= 5179 5471
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
= 5359 5479
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
+ 1177 1956
= 5792 5488
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
+ 1224 1869
* 1690 1
+ 725 5801
= 5800 5802
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
* 1224 143
+ 1177 5810
= 5811 5488
imp 5812 89
all 5813
imp 5814 89
spec 5807 145 971
* 1177 145
+ 725 5817
* 1177 25
+ 137 5819
= 5818 5820
spec 5813 25 971
= 5811 1
+ 725 1237
+ 5824 1422
* 1224 137
+ 1177 5826
+ 5827 1909
= 5828 1
+ 433 1817
+ 5830 1422
+ 725 1825
+ 5832 1909
= 5833 1
+ 3828 1817
+ 725 1909
+ 5836 1825
= 5837 1
+ 5479 1817
+ 433 1956
+ 5840 1825
= 5841 1
+ 1670 137
+ 1911 5843
* 1224 145
+ 433 5845
= 1 5846
= 5846 1
+ 1911 1670
+ 137 5849
* 5 1224
+ 5851 1836
+ 433 5852
= 5853 1
+ 137 1670
+ 1911 5855
+ 433 1836
+ 5851 5857
+ 5851 1
= 5858 5859
spec 5637 1670 5638
refl 5856
law 5862
subst 5860 5855 5843 5861 5863
+ 433 5859
+ 5851 4342
= 5865 5866
+ 725 8
+ 5 4347
= 5868 5869
all 5870
spec 34 137 971
spec 5871 1911 5872
spec 5867 1670 5873
subst 5854 5856 5844 5864 5874
= 5846 4342
= 5845 1
* 1177 42
+ 5 122
* 1224 5879
= 5880 1
+ 1203 1817
+ 1956 1825
= 5883 1
+ 1911 1817
+ 5851 1825
= 5886 5859
refl 5885
law 5888
subst 5887 1817 1670 1862 5889
+ 1 1825
= 5883 5891
spec 1845 1 1846
refl 5882
law 5894
subst 5892 1203 1911 5893 5895
subst 5884 5885 5849 5890 5896
* 1224 8
+ 1956 1249
= 5898 5899
* 1690 8
+ 1869 5801
= 5901 5902
all 5903
spec 74 1177 971
spec 5904 1 5905
spec 5900 17 5906
subst 5881 5882 5849 5897 5907
= 5845 1249
+ 1 122
= 123 5910
spec 15 17 971
spec 5911 1 5912
refl 5819
law 5914
subst 5909 25 42 5913 5915
subst 5877 5878 5849 5908 5916
refl 5820
law 5918
subst 5876 5819 5849 5917 5919
subst 5848 5850 5844 5875 5920
subst 5847 5820 5844 5921 5919
+ 1911 137
+ 5923 1670
+ 5851 433
+ 5925 1836
= 5926 1
+ 5925 1
= 5928 5866
+ 1735 5
+ 5930 1
+ 1735 8
= 5931 5932
all 5933
spec 23 1911 971
spec 5934 137 5935
spec 5929 1670 5936
subst 5927 5856 5844 5864 5937
+ 5923 1817
+ 5925 1825
= 5940 5928
refl 5939
law 5942
subst 5941 1817 1670 1862 5943
= 5841 5891
= 5840 1
+ 137 1911
spec 5637 1911 5638
= 5840 4342
refl 5479
law 5950
subst 5949 1203 1911 5893 5951
subst 5946 5947 5923 5948 5952
refl 5839
law 5954
subst 5945 5479 5923 5953 5955
subst 5842 5939 5924 5944 5956
subst 5842 5924 5844 5938 5957
subst 5842 5844 5820 5922 5958
= 5837 5891
refl 5835
law 5961
subst 5960 3828 5479 971 5962
subst 5838 5839 5820 5959 5963
+ 1670 433
+ 1901 5965
= 1 5837
+ 1901 433
+ 5968 1670
+ 1704 725
+ 5970 1836
= 5971 1
+ 433 1670
+ 1901 5973
+ 725 1836
+ 1704 5975
+ 1704 1
= 5976 5977
+ 1 725
= 4347 5979
spec 15 433 971
spec 5980 1670 5981
refl 5974
law 5983
subst 5978 5973 5965 5982 5984
+ 5970 1
+ 1704 4347
= 5986 5987
* 122 1690
+ 5989 5
+ 5990 1
+ 5989 8
= 5991 5992
all 5993
spec 23 1901 971
spec 5994 433 5995
spec 5988 1670 5996
subst 5972 5974 5966 5985 5997
+ 5968 1817
+ 5970 1825
= 6000 5986
refl 5999
law 6002
subst 6001 1817 1670 1862 6003
= 5836 1
+ 433 1901
spec 5980 1901 5981
= 5836 4347
refl 3828
law 6009
subst 6008 1422 1901 1913 6010
subst 6005 6006 5968 6007 6011
subst 5960 3828 5968 6012 5962
subst 5838 5999 5969 6004 6013
subst 5838 5969 5966 5998 6014
subst 5967 5835 5966 6015 5962
+ 5965 1901
+ 1836 725
+ 6018 1704
= 6019 1
+ 1670 5968
+ 1836 5977
+ 1836 1
+ 1704 6023
= 6022 6024
* 137 1690
+ 6026 8
+ 6026 1
+ 5 6028
= 6027 6029
all 6030
spec 34 1670 971
spec 6031 1901 6032
spec 6025 433 6033
+ 1670 6006
+ 725 1704
+ 1836 6036
= 6037 6023
refl 6035
law 6039
subst 6038 6006 5968 6007 6040
+ 6018 1
+ 1836 4347
= 6042 6043
+ 6026 5
+ 6045 1
= 6046 6027
all 6047
spec 23 1670 971
spec 6048 433 6049
spec 6044 1901 6050
subst 6020 6035 6021 6041 6051
subst 6020 6021 5966 6034 6052
+ 5965 1422
+ 6018 1909
= 6055 6042
refl 6054
law 6057
subst 6056 1422 1901 1913 6058
+ 1 1909
= 5833 6060
= 5832 1
= 5832 4347
refl 5830
law 6064
subst 6063 1817 1670 1862 6065
subst 6062 5973 5965 5982 6066
refl 5831
law 6068
subst 6061 5830 5965 6067 6069
subst 5834 6054 6017 6059 6070
subst 5834 6017 5966 6053 6071
subst 5834 5966 5835 6016 6072
subst 5834 5835 5820 5964 6073
= 5828 6060
refl 5825
law 6076
subst 6075 5824 5830 971 6077
subst 5829 5831 5820 6074 6078
+ 5575 725
+ 1901 6080
= 1 5828
+ 6080 1901
* 137 1224
+ 6084 1177
+ 6085 1704
= 6086 1
+ 1901 725
+ 5575 6088
+ 6084 5977
+ 6084 1
+ 1704 6091
= 6090 6092
* 433 1690
+ 6094 8
+ 6094 1
+ 5 6096
= 6095 6097
all 6098
spec 34 5575 971
spec 6099 1901 6100
spec 6093 725 6101
+ 725 1901
+ 5575 6103
+ 1177 1704
+ 6084 6105
= 6106 6091
+ 1177 1
+ 1 1177
= 6108 6109
spec 15 725 971
spec 6110 1901 6111
refl 6104
law 6113
subst 6107 6103 6088 6112 6114
+ 6085 1
+ 6084 6108
= 6116 6117
+ 6094 5
+ 6119 1
= 6120 6095
all 6121
spec 23 5575 971
spec 6122 725 6123
spec 6118 1901 6124
subst 6087 6104 6089 6115 6125
subst 6087 6089 6081 6102 6126
+ 6080 1422
+ 6085 1909
= 6129 6116
refl 6128
law 6131
subst 6130 1422 1901 1913 6132
= 5827 1
+ 725 5575
spec 6110 5575 6111
= 5827 6108
spec 1845 122 1846
refl 5824
law 6139
subst 6137 1237 5575 6138 6140
subst 6134 6135 6080 6136 6141
subst 6075 5824 6080 6142 6077
subst 5829 6128 6083 6133 6143
subst 5829 6083 6081 6127 6144
subst 6082 5825 6081 6145 6077
+ 1901 5575
+ 725 6147
+ 1704 6084
+ 1177 6149
= 6150 1
+ 1901 6135
+ 1177 6084
+ 1704 6153
= 6154 5977
refl 6152
law 6156
subst 6155 6135 6080 6136 6157
+ 1177 5977
+ 1704 6108
= 6159 6160
+ 1224 8
+ 1224 1
+ 5 6163
= 6162 6164
all 6165
spec 34 725 971
spec 6166 1901 6167
spec 6161 5575 6168
subst 6151 6152 6081 6158 6169
= 5811 6108
= 5810 1
* 1177 5879
+ 17 137
* 1224 6174
= 6175 1
+ 1422 1237
+ 1909 5826
= 6178 1
+ 1901 1237
+ 1704 5826
= 6181 5977
refl 6180
law 6183
subst 6182 1237 5575 6138 6184
+ 1 5826
= 6178 6186
refl 6177
law 6188
subst 6187 1422 1901 1913 6189
subst 6179 6180 6147 6185 6190
* 1224 25
+ 1909 1249
= 6192 6193
spec 5904 5 5905
spec 6194 122 6195
subst 6176 6177 6147 6191 6196
= 5810 1249
spec 5528 5 5529
refl 5817
law 6200
subst 6198 145 5879 6199 6201
subst 6172 6173 6147 6197 6202
refl 5818
law 6204
subst 6171 5817 6147 6203 6205
subst 5823 6148 6081 6170 6206
subst 5823 6081 5825 6146 6207
subst 5823 5825 5820 6079 6208
mp 5821 5822 6209
intro 6210
mp 5815 5816 6211
intro 6212
mp 5809 971 6213
intro 6214
gen 6215
mp 5482 971 6216
intro 6217
dne 6218
mp 5799 971 6219
intro 6220
gen 6221
mp 5485 971 6222
intro 6223
dne 6224
mp 5791 971 6225
intro 6226
gen 6227
mp 440 971 6228
intro 6229
dne 6230
mp 5784 971 6231
intro 6232
gen 6233
mp 443 971 6234
intro 6235
dne 6236
intro 6237
intro 6238
gen 6239
gen 6240
gen 6241
gen 6242
mp 466 5777 6243
intro 6244
+ 122 156
= 469 6246
imp 6247 89
all 6248
imp 6249 89
= 469 156
imp 6251 89
all 6252
imp 6253 89
+ 137 5
= 436 6255
imp 6256 89
all 6257
imp 6258 89
= 436 137
imp 6260 89
all 6261
imp 6262 89
imp 6259 6263
imp 921 6264
= 1034 18
imp 6266 89
all 6267
imp 6268 89
imp 6269 1038
imp 1042 6270
all 6271
spec 415 122 971
spec 6272 17 6273
spec 6265 158 6274
= 158 158
spec 6252 5 971
mp 6276 6277 2481
intro 6278
mp 6254 6275 6279
= 316 417
spec 6248 1 971
= 467 1
= 1 6246
refl 417
law 6285
subst 6284 417 418 971 6286
+ 0 467
= 1 6288
= 6288 1
+ 0 1085
spec 3 1085 971
= 6288 2
refl 418
law 6294
subst 6293 316 1085 2461 6295
subst 6290 6291 1085 6292 6296
subst 6289 418 1085 6297 6295
subst 6283 1085 418 6298 2461
subst 6283 418 417 6287 6299
mp 6281 6282 6300
intro 6301
mp 6250 6280 6302
mp 494 971 6303
intro 6304
gen 6305
mp 421 971 6306
intro 6307
dne 6308
mp 398 971 6309
intro 6310
gen 6311
mp 424 971 6312
intro 6313
dne 6314
intro 6315
gen 6316
gen 6317
mp 432 6245 6318
intro 6319
+ 5 17
= 316 6321
imp 6322 89
all 6323
imp 6324 89
= 469 18
imp 6326 89
all 6327
imp 6328 89
imp 6329 917
imp 1555 6330
= 436 18
imp 6332 89
all 6333
imp 6334 89
imp 6335 921
imp 1031 6336
all 6337
spec 410 17 971
spec 6338 1 6339
spec 6331 5 6340
mp 406 6341 971
spec 4083 1 4084
subst 917 8 13 6343 971
mp 6325 6342 6344
intro 6345
intro 6346
gen 6347
gen 6348
gen 6349
mp 416 6320 6350
intro 6351
+ 122 17
= 469 6353
imp 6354 89
all 6355
+ 137 122
+ 6357 1
= 6358 137
imp 6359 89
all 6360
imp 6361 89
spec 102 137 971
subst 1042 0 17 5065 6363
intro 6364
= 123 0
imp 6366 89
all 6367
imp 6368 89
spec 244 17 971
+ 122 137
+ 6371 1
+ 0 137
= 6372 6373
imp 6374 89
all 6375
imp 6376 89
+ 6255 1
+ 0 5
= 6378 6379
imp 6380 89
all 6381
imp 6382 89
= 138 0
imp 6384 89
all 6385
imp 6386 89
imp 6383 6387
+ 433 5
+ 6389 1
= 6390 18
imp 6391 89
all 6392
imp 6393 89
= 4342 17
imp 6395 89
all 6396
imp 6397 89
imp 6394 6398
all 6399
spec 176 17 971
spec 6400 0 6401
spec 6388 122 6402
= 6358 6373
imp 6404 89
all 6405
imp 6406 89
= 6372 6357
imp 6408 89
all 6409
imp 6410 89
+ 137 433
+ 6412 1
+ 433 137
= 6413 6414
imp 6415 89
all 6416
imp 6417 89
+ 6414 1
= 6419 5
imp 6420 89
all 6421
imp 6422 89
= 6413 5
imp 6424 89
all 6425
imp 6426 89
imp 6423 6427
imp 6418 6428
+ 0 122
+ 433 725
+ 6431 1
= 6432 17
imp 6433 89
all 6434
imp 6435 89
= 6432 5
imp 6437 89
all 6438
imp 6439 89
imp 118 6440
imp 6436 6441
all 6442
+ 17 122
spec 135 6444 971
spec 6443 6353 6445
spec 6429 6430 6446
= 6444 6353
= 6371 1
imp 6449 6427
spec 120 6444 971
spec 6450 6353 6451
= 1 6357
spec 5528 17 5529
refl 6353
law 6455
subst 6453 6353 6444 6454 6456
mp 6448 6452 6457
mp 6411 6447 6458
= 138 6373
imp 6460 89
all 6461
imp 6462 89
= 6419 433
imp 6464 89
all 6465
imp 6466 89
= 4342 5
imp 6468 89
all 6469
imp 6470 89
imp 6471 6423
imp 6467 6472
+ 725 433
+ 6474 1
= 6475 17
imp 6476 89
all 6477
imp 6478 89
= 6475 5
imp 6480 89
all 6481
imp 6482 89
imp 118 6483
imp 6479 6484
all 6485
spec 135 6353 971
spec 6486 122 6487
spec 6473 6430 6488
mp 6362 6489 971
= 122 6430
= 137 1
imp 6492 6471
spec 120 122 971
spec 6493 6430 6494
= 1 6373
spec 3 122 971
refl 6430
law 6498
subst 6496 6430 122 6497 6499
mp 6491 6495 6500
mp 6463 6490 6501
mp 6407 6459 6502
mp 6377 6403 6503
mp 6369 6370 6504
mp 309 6365 6505
intro 6506
all 2337
imp 6508 89
= 6358 434
imp 6510 89
all 6511
imp 6512 89
= 6419 1312
imp 6514 89
all 6515
imp 6516 89
= 2350 5
imp 6518 89
all 6519
imp 6520 89
imp 6521 6423
imp 6517 6522
spec 6486 469 6487
spec 6523 122 6524
= 6353 469
= 6357 1
imp 6527 6423
spec 120 6353 971
spec 6528 469 6529
= 1 434
refl 469
law 6532
subst 6531 469 6353 971 6533
mp 6526 6530 6534
mp 6513 6525 6535
all 2415
imp 6537 89
= 1371 1560
imp 6539 89
all 6540
imp 6541 89
= 2350 1565
imp 6543 89
all 6544
imp 6545 89
+ 1565 1
= 6547 5
imp 6548 89
all 6549
imp 6550 89
imp 6551 6521
imp 6546 6552
+ 1237 1
= 6554 17
imp 6555 89
all 6556
imp 6557 89
= 6554 5
imp 6559 89
all 6560
imp 6561 89
imp 118 6562
imp 6558 6563
all 6564
spec 135 469 971
spec 6565 467 6566
spec 6553 122 6567
= 4342 433
imp 6569 89
all 6570
imp 6571 89
= 4347 725
imp 6573 89
all 6574
imp 6575 89
= 2350 1395
imp 6577 89
all 6578
imp 6579 89
imp 118 6580
imp 6576 6581
= 6108 1177
imp 6583 89
all 6584
imp 6585 89
+ 1817 1
= 6587 1422
imp 6588 89
all 6589
imp 6590 89
imp 118 6591
imp 6586 6592
all 6593
= 6163 122
imp 6595 89
all 6596
imp 6597 89
+ 1909 1
= 6599 158
imp 6600 89
all 6601
imp 6602 89
imp 118 6603
imp 6598 6604
all 6605
all 6606
spec 167 137 971
spec 6607 137 6608
spec 6594 1 6609
spec 6582 5 6610
spec 107 137 971
mp 6572 6611 6612
mp 214 6613 4932
mp 6542 6568 6614
= 1560 1
imp 6616 6551
spec 120 467 971
spec 6617 122 6618
mp 1798 6619 971
mp 6538 6615 6620
mp 6509 6536 6621
mp 6362 6507 6622
mp 3432 971 6623
intro 6624
= 1034 137
imp 6626 89
all 6627
imp 6628 89
spec 6627 1 971
= 3809 6357
+ 1 1395
= 6632 4478
= 1395 137
imp 6633 6634
+ 1 1817
= 6636 13
= 1817 5
imp 6637 6638
all 6639
spec 46 436 971
spec 6640 122 6641
spec 6635 137 6642
= 5179 1
+ 1560 436
+ 1565 1395
= 6646 1
* 433 25
* 725 145
= 6649 1
= 6649 1034
refl 6648
law 6652
subst 6651 25 5 971 6653
subst 6650 434 6357 971 6654
= 1 6649
* 725 123
+ 1565 1034
= 6657 6658
* 1177 8
+ 1422 1203
= 6660 6661
all 6662
spec 74 433 971
spec 6663 17 6664
spec 6659 1 6665
subst 6656 6648 6645 6666 6653
subst 6647 6648 6357 6655 6667
= 5179 6632
= 1 1565
refl 1560
law 6671
subst 6670 1560 137 971 6672
refl 3809
law 6674
subst 6669 137 1560 6673 6675
subst 6644 6645 6357 6668 6676
mp 6631 6643 6677
mp 3429 6630 6678
intro 6679
mp 6629 971 6680
intro 6681
gen 6682
mp 117 971 6683
intro 6684
dne 6685
mp 3432 971 6686
intro 6687
mp 210 6625 6688
intro 6689
dne 6690
mp 3432 971 6691
intro 6692
gen 6693
mp 6356 971 6694
intro 6695
dne 6696
mp 1555 971 6697
intro 6698
gen 6699
mp 397 971 6700
intro 6701
dne 6702
intro 6703
intro 6704
gen 6705
gen 6706
gen 6707
mp 411 6352 6708
intro 6709
mp 378 971 971
intro 6711
intro 6712
mp 380 971 6713
intro 6714
dne 6715
mp 249 971 971
intro 6717
intro 6718
mp 377 6716 6719
intro 6720
dne 6721
mp 249 971 6722
mp 380 971 5230
intro 6724
dne 6725
mp 368 971 6726
mp 896 971 971
intro 6728
intro 6729
mp 898 1296 6730
intro 6731
dne 6732
spec 895 1 6733
mp 372 6734 971
mp 368 6735 971
intro 6736
intro 6737
gen 6738
mp 384 6727 6739
intro 6740
mp 387 6723 6741
intro 6742
intro 6743
gen 6744
gen 6745
gen 6746
mp 394 6710 6747
intro 6748
+ 17 51
+ 6750 1
+ 5 51
= 6751 6752
imp 6753 89
all 6754
imp 6755 89
= 6378 18
imp 6757 89
all 6758
imp 6759 89
= 138 17
imp 6761 89
all 6762
imp 6763 89
imp 6760 6764
all 6765
spec 176 5 971
spec 6766 1 6767
spec 174 51 6768
= 179 6752
imp 6770 89
all 6771
imp 6772 89
= 6751 178
imp 6774 89
all 6775
imp 6776 89
+ 122 51
+ 6778 1
= 6779 272
imp 6780 89
all 6781
imp 6782 89
= 6779 5
imp 6784 89
all 6785
imp 6786 89
imp 3604 6787
imp 6783 6788
+ 1 51
+ 137 51
+ 6791 1
= 6792 17
imp 6793 89
all 6794
imp 6795 89
= 6792 5
imp 6797 89
all 6798
imp 6799 89
imp 118 6800
imp 6796 6801
all 6802
spec 135 6752 971
spec 6803 6 6804
spec 6789 6790 6805
= 6752 6
= 6750 1
imp 6808 6787
spec 120 6752 971
spec 6809 6 6810
+ 51 5
= 1 178
= 178 1
spec 4083 51 4084
= 1 6750
s 5447
+ 17 0
s 6818
= 6819 203
refl 6817
law 6821
subst 6820 5447 5 5449 6822
addS 5 0
law 6824
subst 6808 6817 6 6823 6825
refl 6752
law 6827
subst 6816 6752 6 6826 6828
subst 6814 6752 6812 6815 6829
refl 6
law 6831
subst 6813 6 6812 6830 6832
subst 6808 6812 6 6833 6815
mp 6807 6811 6834
mp 6777 6806 6835
= 7 6752
imp 6837 89
all 6838
imp 6839 89
imp 196 3604
imp 4364 6841
= 568 17
imp 6843 89
all 6844
imp 6845 89
imp 118 4297
imp 6846 6847
all 6848
spec 135 6 971
spec 6849 203 6850
spec 6842 6790 6851
mp 183 6852 971
= 203 6790
= 6 1
imp 6855 196
spec 120 203 971
spec 6856 6790 6857
= 1 6752
spec 15 1 971
spec 14 51 6860
refl 6790
law 6862
subst 6859 6790 260 6861 6863
= 6752 1
s 2468
= 6817 203
add0 1
law 6868
refl 6866
law 6870
subst 6867 2468 1 6869 6871
addS 1 0
law 6873
subst 6865 6866 203 6872 6874
subst 6859 6790 203 6875 6863
subst 6855 6790 260 6861 6876
subst 6855 260 6790 6864 6877
mp 6854 6858 6878
mp 6840 6853 6879
mp 6773 6836 6880
mp 6756 6769 6881
intro 6882
gen 6883
gen 6884
mp 364 6749 6885
intro 6886
imp 328 89
all 6888
imp 6889 89
imp 4009 89
all 6891
imp 6892 89
spec 6891 1 971
imp 541 4009
imp 608 4035
all 6896
imp 4129 4062
all 6898
all 6899
spec 332 122 971
spec 6900 17 6901
spec 6897 5 6902
spec 6895 1 6903
mp 299 6904 971
mp 328 6894 6905
intro 6906
mp 6893 971 6907
intro 6908
gen 6909
mp 301 971 6910
intro 6911
dne 6912
mp 6890 971 6913
intro 6914
gen 6915
mp 304 4967 6916
intro 6917
dne 6918
mp 359 971 6919
intro 6920
= 5 5
imp 201 6922
+ 59 17
= 6924 17
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
imp 196 6929
imp 6930 89
imp 264 6931
imp 6932 89
imp 6923 6933
imp 6934 89
spec 357 5 971
intro 3221
mp 6923 971 6937
mp 6932 6938 5032
intro 6939
mp 6935 6936 6940
intro 6941
mp 359 971 6942
intro 6943
mp 202 6921 6944
intro 6945
dne 6946
gen 6947
gen 6948
mp 361 6887 6949
intro 6950
mp 311 971 5069
mp 294 971 5060
spec 319 5 971
mp 298 971 4144
intro 6955
dne 6956
mp 296 6954 6957
intro 6958
mp 321 6953 6959
intro 6960
intro 6961
mp 325 6952 6962
intro 6963
intro 6964
gen 6965
gen 6966
gen 6967
gen 6968
mp 333 6951 6969
intro 6970
spec 265 1 971
mp 264 6972 971
imp 833 89
all 6974
imp 6975 89
imp 3936 89
all 6977
imp 6978 89
subst 335 5 203 971 3221
= 7 178
imp 6981 89
all 6982
imp 6983 89
+ 4380 5
= 6985 137
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
imp 6984 6990
imp 6991 89
imp 6992 89
all 6993
spec 289 1 971
spec 288 17 6995
+ 4392 1
= 6997 433
imp 6998 89
imp 3584 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
all 7005
imp 7006 89
= 7 569
imp 7008 89
all 7009
imp 7010 89
+ 574 1
= 7012 725
imp 7013 89
imp 7011 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
spec 7020 1 971
= 179 272
imp 7024 89
all 7025
imp 7026 89
imp 7027 6987
imp 7028 89
spec 7002 5 971
mp 7027 971 971
mp 6986 7031 971
intro 7032
mp 7029 7030 7033
intro 7034
mp 7004 7023 7035
intro 7036
mp 7022 971 7037
intro 7038
gen 7039
mp 6988 971 7040
intro 7041
dne 7042
intro 7043
mp 6989 971 971
intro 7045
intro 7046
mp 6991 971 7047
intro 7048
dne 7049
mp 6989 7044 7050
intro 7051
mp 6984 971 971
intro 7053
intro 7054
mp 6991 971 7055
intro 7056
dne 7057
mp 6984 7052 7058
intro 7059
mp 6992 7060 971
mp 7007 971 7061
intro 7062
gen 7063
mp 6994 6996 7064
intro 7065
dne 7066
subst 6979 203 5 6980 7067
mp 6976 971 7068
intro 7069
gen 7070
mp 206 6973 7071
intro 7072
dne 7073
intro 7074
gen 7075
gen 7076
mp 308 6971 7077
intro 7078
= 278 178
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
imp 276 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 288 7089
all 7090
= 6985 0
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
imp 6984 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
ind 288
+ 58 0
= 7103 0
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
imp 270 7108
imp 7109 89
spec 7099 0 971
spec 270 1 971
mp 270 971 7112
* 203 0
+ 7114 0
= 7115 0
spec 7105 0 971
* 6 0
+ 7118 0
= 7119 1
mul0 203
law 7121
add0 7114
law 7123
subst 7120 7114 0 7122 7124
mp 7116 7117 7125
intro 7126
mp 7107 7113 7127
intro 7128
mp 7110 7111 7129
intro 7130
mp 7101 7102 7131
+ 577 5
= 7133 272
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
imp 3584 7138
imp 7139 89
imp 7140 89
all 7141
imp 7142 89
mp 282 971 971
intro 7144
intro 7145
mp 284 971 7146
intro 7147
dne 7148
* 569 1
+ 7150 5
= 7151 567
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
imp 7011 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
= 6 272
imp 7162 89
s 178
+ 7164 1
= 7165 567
imp 7166 89
all 7167
imp 7168 89
+ 577 178
= 7170 272
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
imp 7169 7175
imp 7176 89
spec 7159 6 971
= 179 567
imp 7179 89
all 7180
imp 7181 89
imp 6814 89
s 272
+ 7184 1
= 7185 5
imp 7186 89
all 7187
imp 7188 89
imp 7183 7189
imp 3604 7190
spec 220 6 971
spec 7191 272 7192
mp 7182 7193 971
mp 7163 7194 971
mp 7169 971 7195
+ 277 6
= 7197 178
spec 7172 1 971
+ 574 178
= 7200 1
s 278
+ 574 17
s 7203
= 7204 203
refl 7202
law 7206
subst 7205 278 17 971 7207
addS 277 5
law 7209
subst 7201 7202 178 7208 7210
mp 7198 7199 7211
intro 7212
mp 7174 7196 7213
intro 7214
mp 7177 7178 7215
intro 7216
mp 7161 971 7217
intro 7218
+ 577 0
= 7220 272
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
imp 4293 7225
imp 7226 89
spec 7159 0 971
spec 270 122 971
mp 4293 971 7229
* 272 203
+ 7231 0
= 7232 178
spec 7222 203 971
+ 4811 0
= 7235 1
+ 277 272
= 4654 1
+ 64 1
+ 64 178
= 7239 7240
= 1 567
subst 6813 6 272 971 6832
refl 272
law 7244
subst 7242 272 6 7243 7245
+ 58 6
refl 7247
law 7248
subst 7241 6 272 7246 7249
subst 7238 7197 178 7211 7250
mulS 272 1
law 7252
add0 7231
law 7254
subst 7236 7231 7237 7253 7255
subst 7236 7237 178 7251 7256
mp 7233 7234 7257
intro 7258
mp 7224 7230 7259
intro 7260
mp 7227 7228 7261
intro 7262
mp 7161 971 7263
intro 7264
mp 7163 7219 7265
intro 7266
dne 7267
mp 7161 971 7268
intro 7269
gen 7270
mp 281 7149 7271
intro 7272
dne 7273
intro 7274
mp 276 971 971
intro 7276
intro 7277
mp 284 971 7278
intro 7279
dne 7280
mp 276 7275 7281
mp 7143 971 7282
intro 7283
gen 7284
mp 287 971 7285
intro 7286
dne 7287
intro 7288
gen 7289
mp 7091 7132 7290
gen 7291
mp 290 7079 7292
intro 7293
gen 5056
mp 271 7294 7295
intro 7296
spec 208 1 971
mp 202 7298 5030
intro 7299
gen 7300
mp 266 7297 7301
intro 7302
mp 102 971 3228
spec 92 1 971
mp 92 971 7305
intro 971
intro 7307
gen 7308
mp 252 7306 7309
intro 7310
mp 255 7304 7311
intro 7312
gen 7313
mp 259 7303 7314
intro 7315
spec 224 1 971
spec 223 0 7317
mp 243 7318 971
mp 112 7319 4961
intro 7320
gen 7321
mp 245 7316 7322
intro 7323
imp 127 89
= 231 230
= 123 137
imp 7327 89
all 7328
imp 7329 89
= 230 1314
imp 7331 3640
imp 7330 7332
= 1314 231
imp 7334 609
imp 6764 7335
all 7336
spec 236 5 971
spec 7337 17 7338
spec 7333 1 7339
imp 3594 89
imp 7341 3567
spec 216 17 971
spec 7342 5 7343
mp 7325 7344 971
mp 687 7340 7345
* 122 6
= 1 7347
refl 230
law 7349
subst 7348 230 231 971 7350
mp 7326 7346 7351
subst 335 5 17 7352 3221
mp 37 971 7353
intro 7354
= 1314 230
imp 7356 2561
imp 142 7357
= 1800 231
imp 7359 4208
imp 6398 7360
all 7361
spec 236 17 971
spec 7362 5 7363
spec 7358 1 7364
mp 127 7365 971
mp 232 7366 971
mp 37 971 7367
intro 7368
mp 7325 7355 7369
intro 7370
dne 7371
intro 7372
gen 7373
gen 7374
gen 7375
mp 240 7324 7376
intro 7377
* 1 6
= 7379 0
= 137 138
+ 137 0
= 1 7382
refl 3967
law 7384
subst 7383 3967 122 3969 7385
subst 7381 0 1 5028 7386
subst 6492 123 17 971 7387
intro 7388
= 7239 0
= 2206 0
imp 7391 201
spec 228 64 971
spec 7392 1 7393
+ 1081 5
= 7395 1
* 5 178
= 1 7397
mulS 1 5
law 7399
refl 7379
law 7401
subst 7398 7379 7239 7400 7402
subst 7396 7379 0 971 7403
mp 7390 7394 7404
mp 201 7389 7405
intro 7406
+ 7347 7379
+ 7347 0
= 7408 7409
+ 1 7397
= 7411 2468
= 7397 0
imp 7412 7413
* 17 272
+ 1 7415
= 7416 13
= 7415 5
imp 7417 7418
all 7419
spec 46 7379 971
spec 7420 0 7421
spec 7414 7347 7422
* 137 178
+ 7424 7397
= 7425 1
* 123 6
* 6255 178
= 7428 1
* 17 6
* 122 178
= 7431 1
+ 7424 0
= 1 7433
add0 7347
law 7435
refl 7409
law 7437
subst 7434 7409 7347 7436 7438
= 1 7424
refl 7347
law 7441
subst 7440 7347 7430 971 7442
subst 7432 7347 7409 7439 7443
* 1 178
= 7428 7445
refl 7427
law 7447
subst 7446 123 17 971 7448
subst 7429 7430 7409 7444 7449
+ 1470 122
+ 64 7451
+ 1 7452
= 1 7428
* 5910 6812
+ 5 137
+ 51 17
* 7456 7457
= 7458 1
+ 1 64
+ 7460 7451
+ 5 1081
+ 7462 1
+ 5 2206
= 7463 7464
spec 23 1 971
spec 22 64 7466
spec 7465 7451 7467
* 1 6812
* 122 6812
+ 7469 7470
* 5 7457
* 137 7457
+ 7472 7473
= 7474 1
+ 7460 7470
+ 7462 7473
= 7477 7463
= 7473 1
+ 122 1470
spec 5528 1470 5529
* 122 51
+ 7482 158
+ 2842 156
= 7484 1
+ 122 158
+ 137 156
= 7487 138
refl 7486
law 7489
subst 7488 158 1470 1519 7490
+ 1 156
= 7484 7492
spec 53 122 971
refl 7483
law 7495
subst 7493 7482 122 7494 7496
subst 7485 7486 7480 7491 7497
* 137 260
+ 2842 469
= 7499 7500
* 433 8
+ 434 436
= 7502 7503
all 7504
spec 74 122 971
spec 7505 51 7506
spec 7501 5 7507
subst 7479 7483 7480 7498 7508
subst 7479 7480 7451 7481 7509
refl 7476
law 7511
subst 7478 7470 7451 7510 7512
+ 1 7473
= 7474 7514
= 7472 1
+ 52 64
* 5 51
+ 7518 1081
+ 1 1081
= 7519 7520
spec 53 1 971
refl 7517
law 7523
subst 7521 52 1 7522 7524
* 5 260
+ 7518 59
= 7526 7527
spec 74 1 971
spec 73 51 7529
spec 7528 5 7530
subst 7516 7517 7460 7525 7531
refl 7471
law 7533
subst 7515 7469 7460 7532 7534
subst 7475 7476 7461 7513 7535
* 7456 1
+ 59 469
= 7537 7538
spec 80 1 971
spec 79 122 7540
spec 7539 6812 7541
subst 7459 7471 7461 7536 7542
subst 7459 7461 7453 7468 7543
* 5910 6
* 7456 178
= 7546 7537
refl 7545
law 7548
subst 7547 6 6812 6830 7549
spec 5528 1 5529
subst 7446 123 5910 7551 7448
subst 7429 7545 7455 7550 7552
subst 7429 7455 7453 7544 7553
subst 7454 7427 7453 7554 7448
+ 7451 7460
+ 744 137
+ 7557 7462
= 7558 1
+ 64 122
+ 1 7560
+ 1470 7561
+ 1081 137
+ 5 7563
+ 744 7564
= 7565 1
+ 1470 7560
+ 1 7567
+ 744 7563
+ 5 7569
= 7570 8
+ 744 2206
+ 744 1
+ 1081 7573
= 7572 7574
+ 1467 8
+ 1467 1
+ 5 7577
= 7576 7578
all 7579
spec 34 1470 971
spec 7580 64 7581
spec 7575 122 7582
refl 7568
law 7584
subst 7571 7567 7452 7583 7585
+ 744 8
+ 5 7573
= 7587 7588
spec 7580 1 7581
spec 7589 7560 7590
subst 7566 7568 7453 7586 7591
+ 122 7460
+ 1470 7593
+ 137 7462
+ 744 7595
= 7596 7573
= 7595 1
+ 122 64
+ 1 7599
+ 137 1081
+ 5 7601
= 7602 8
spec 5528 64 5529
refl 7600
law 7605
subst 7603 7599 7560 7604 7606
+ 137 8
+ 5 138
= 7608 7609
+ 433 8
+ 5 4342
= 7611 7612
all 7613
spec 34 122 971
spec 7614 1 7615
spec 7610 64 7616
subst 7598 7600 7561 7607 7617
refl 7594
law 7619
subst 7597 7593 7561 7618 7620
+ 7557 1
+ 744 138
= 7622 7623
+ 1467 5
+ 7625 1
= 7626 7576
all 7627
spec 23 1470 971
spec 7628 122 7629
spec 7624 7460 7630
subst 7559 7594 7562 7621 7631
subst 7559 7562 7453 7592 7632
+ 7451 7379
+ 7557 7397
= 7635 7622
= 7397 1
= 7397 59
subst 7638 6 6812 6830 7402
subst 7637 7469 7460 7532 7639
refl 7634
law 7641
subst 7636 7379 7460 7640 7642
= 7425 7411
= 7424 1
= 7424 469
subst 7646 6 6812 6830 7442
subst 7645 7470 7451 7510 7647
refl 7408
law 7649
subst 7644 7347 7451 7648 7650
subst 7426 7634 7556 7643 7651
subst 7426 7556 7453 7633 7652
subst 7426 7453 7427 7555 7653
subst 7426 7427 7409 7450 7654
mp 7410 7423 7655
mp 7380 7407 7656
mp 2561 971 7657
intro 7658
gen 7659
mp 126 971 7660
intro 7661
dne 7662
intro 7663
intro 7664
gen 7665
gen 7666
gen 7667
mp 237 7378 7668
intro 7669
+ 5 203
= 7671 0
= 203 0
imp 7672 7673
imp 227 7674
all 7675
= 2468 0
imp 7677 860
ind 227
mp 7678 7679 5022
= 9 0
nz 8
law 7682
s 18
= 7684 1
+ 17 6
= 1 7686
addS 5 1
law 7688
refl 7671
law 7690
subst 7687 7671 9 7689 7691
subst 7685 7671 0 971 7692
mp 7681 7683 7693
intro 7694
dne 7695
intro 7696
intro 7697
gen 7698
mp 7676 7680 7699
gen 7700
mp 229 7670 7701
intro 7702
= 179 17
imp 7704 89
all 7705
imp 7706 89
spec 191 5 971
spec 6849 1 6850
spec 3606 5 7709
imp 611 3604
imp 131 7711
spec 220 5 971
spec 7712 1 7713
mp 118 7714 971
mp 197 7715 971
mp 196 7710 7716
mp 214 7717 971
mp 7707 7708 7718
intro 7719
dne 7720
intro 7721
intro 7722
gen 7723
gen 7724
mp 225 7703 7725
intro 7726
mp 202 7298 971
= 568 122
imp 7729 89
all 7730
imp 7731 89
spec 7730 1 971
+ 567 5
= 7734 1
= 1 143
refl 145
law 7737
subst 7736 145 17 971 7738
subst 310 17 145 7739 5064
= 7734 138
+ 51 5910
+ 122 203
+ 137 6
= 1 7744
= 7744 1
+ 122 260
+ 137 6812
= 7748 1
+ 51 123
+ 51 6255
= 7751 260
refl 7750
law 7753
subst 7752 123 5910 7551 7754
+ 137 260
+ 51 138
= 7756 7757
spec 7614 51 7615
spec 7758 1 7759
subst 7749 7750 7742 7755 7760
= 7744 138
refl 7743
law 7763
subst 7762 203 260 6877 7764
subst 7746 7747 7742 7761 7765
subst 7745 7743 7742 7766 7764
+ 51 122
+ 7768 1
+ 51 137
+ 7770 5
= 7771 1
+ 7770 1
= 7773 7757
+ 6812 1
+ 51 8
= 7775 7776
all 7777
spec 23 51 971
spec 7778 122 7779
spec 7774 1 7780
subst 7772 7750 7742 7755 7781
= 7734 13
= 567 1
spec 5528 51 5529
= 1 6791
= 6791 1
s 3967
s 7382
= 7789 203
refl 7788
law 7791
subst 7790 3967 122 3969 7792
addS 122 0
law 7794
subst 7787 7788 272 7793 7795
refl 6778
law 7797
subst 7786 6778 272 7796 7798
subst 7784 6778 7768 7785 7799
refl 589
law 7801
subst 7783 272 7768 7800 7802
subst 7735 7769 7742 7782 7803
subst 7735 7742 7743 7767 7804
subst 7741 203 5 6980 7805
subst 7735 145 17 7740 7806
mp 3597 7733 7807
intro 7808
mp 7732 971 7809
intro 7810
gen 7811
mp 206 7728 7812
intro 7813
dne 7814
mp 3600 971 7815
intro 7816
= 122 123
= 1 3967
add0 17
law 7820
refl 6818
law 7822
subst 7819 6818 17 7821 7823
subst 7818 0 1 5028 7824
subst 2604 25 5 971 7825
mp 37 971 7826
intro 7827
dne 7828
mp 3600 971 7829
intro 7830
mp 202 7817 7831
intro 7832
dne 7833
mp 3600 971 7834
intro 7835
gen 7836
mp 117 971 7837
intro 7838
dne 7839
intro 7840
intro 7841
gen 7842
gen 7843
mp 221 7727 7844
intro 7845
imp 196 89
= 8 178
imp 7848 89
all 7849
imp 7850 89
imp 7847 7851
all 7852
imp 216 7853
all 7854
imp 112 89
imp 7856 243
all 7857
ind 216
mp 112 971 4961
intro 7860
dne 7861
intro 7862
gen 7863
mp 7858 7859 7864
= 8 567
imp 7866 89
all 7867
imp 7868 89
spec 185 1 971
spec 184 17 7870
spec 7342 1 971
imp 3594 4325
spec 185 17 971
spec 7873 1 7874
mp 131 7875 971
subst 4297 203 5 6980 7876
mp 3600 971 7877
intro 7878
mp 4924 7872 7879
mp 4928 7871 7880
subst 7869 203 5 6980 7881
mp 3496 971 7882
intro 7883
gen 7884
mp 206 7728 7885
intro 7886
dne 7887
mp 7851 971 7888
intro 7889
= 8 272
imp 7891 89
all 7892
imp 7893 89
spec 112 6 971
subst 7894 0 1 5028 7895
mp 7851 971 7896
intro 7897
mp 202 7890 7898
intro 7899
dne 7900
intro 7901
gen 7902
intro 7903
gen 7904
mp 7855 7865 7905
mp 217 7846 7906
intro 7907
imp 7673 89
= 6 203
imp 7910 89
all 7911
imp 7912 89
imp 7909 7913
imp 208 7914
all 7915
imp 860 89
= 0 203
imp 7918 89
all 7919
imp 7920 89
imp 7917 7921
ind 208
mp 860 971 2288
intro 7924
dne 7925
intro 7926
mp 7922 7923 7927
= 203 203
spec 7911 1 971
refl 203
law 7931
mp 7929 7930 7932
intro 7933
intro 7934
intro 7935
gen 7936
mp 7916 7928 7937
mp 209 7908 7938
intro 7939
mp 196 7710 971
spec 120 1 971
spec 119 5 7942
subst 335 5 1 971 3221
mp 2179 7943 7944
mp 214 7941 7945
mp 7707 7708 7946
intro 7947
intro 7948
gen 7949
gen 7950
mp 200 7940 7951
intro 7952
nz 1
law 7954
= 7671 5447
+ 1 6
= 7957 2468
= 6 0
imp 7958 7959
+ 1 178
= 7961 13
= 178 5
imp 7962 7963
all 7964
spec 46 203 971
spec 7965 0 7966
spec 7960 5 7967
= 7686 1
+ 178 5
= 7970 1
= 1 6818
refl 5447
law 7973
subst 7972 5447 5 5449 7974
subst 7971 5 5447 7975 971
+ 51 13
= 1 7970
+ 7457 5
= 7979 1
+ 51 18
= 7981 260
refl 7776
law 7983
subst 7982 8 13 6343 7984
+ 7457 1
+ 51 25
= 7986 7987
spec 7778 5 7779
spec 7988 1 7989
subst 7980 7776 7977 7985 7990
= 7970 13
refl 7
law 7993
subst 7992 6 6812 6830 7994
subst 7971 7775 7977 7991 7995
subst 7978 7 7977 7996 7994
+ 5 260
+ 17 6812
= 7999 1
+ 17 260
= 8001 7987
+ 122 8
+ 5 123
= 8003 8004
all 8005
spec 34 5 971
spec 8006 51 8007
spec 8002 1 8008
subst 8000 7776 7977 7985 8009
= 7686 25
subst 8011 203 260 6877 7691
subst 7969 7998 7977 8010 8012
subst 7969 7977 7 7997 8013
subst 7969 7 5447 7976 8014
mp 7956 7968 8015
mp 7673 7955 8016
mp 89 971 8017
intro 8018
gen 8019
mp 189 971 8020
intro 8021
dne 8022
intro 8023
gen 8024
mp 192 7953 8025
intro 8026
spec 4362 1 971
+ 272 5
= 8029 203
= 1 145
refl 25
law 8032
subst 8031 25 5 971 8033
subst 335 5 25 8034 3221
= 8029 1
+ 51 42
s 25
s 145
= 1 8039
= 8039 1
+ 42 51
+ 5879 51
= 8043 1
+ 1 7457
= 7998 7776
spec 34 1 971
spec 33 51 8047
spec 8046 17 8048
+ 1 6750
+ 5 6778
= 8051 8
spec 5911 51 5912
refl 8050
law 8054
subst 8052 6750 7457 8053 8055
+ 5879 1
= 8057 8004
spec 22 17 7466
spec 8058 51 8059
subst 8044 8050 8045 8056 8060
subst 8044 8045 8037 8049 8061
s 42
= 1 8043
+ 42 0
s 8065
+ 5879 0
s 8067
= 8068 203
add0 42
law 8070
refl 8066
law 8072
subst 8069 8065 42 8071 8073
addS 42 0
law 8075
subst 8044 8066 8063 8074 8076
refl 8042
law 8078
subst 8064 8042 8063 8077 8079
= 8039 203
refl 8038
law 8082
subst 8081 25 42 5913 8083
subst 8041 8063 8042 8080 8084
subst 8041 8042 8037 8062 8085
subst 8040 8038 8037 8086 8083
+ 7768 5
= 8088 1
+ 51 145
= 8090 260
refl 7987
law 8092
subst 8091 25 42 5913 8093
= 7769 7750
spec 7778 17 7779
spec 8095 1 8096
subst 8089 7987 8037 8094 8097
= 8029 13
= 272 1
= 1 6778
= 6778 1
= 7788 203
refl 6819
law 8104
subst 8103 6818 17 7821 8105
addS 17 0
law 8107
subst 8102 6819 178 8106 8108
refl 6750
law 8110
subst 8101 6750 178 8109 8111
subst 8100 6750 7457 8053 8112
refl 179
law 8114
subst 8099 178 7457 8113 8115
subst 8036 7986 8037 8098 8116
subst 8036 8037 8038 8087 8117
subst 8030 25 5 8035 8118
mp 180 8028 8119
intro 8120
mp 4364 971 8121
intro 8122
gen 8123
mp 117 971 8124
intro 8125
dne 8126
intro 8127
gen 8128
gen 8129
mp 186 8027 8130
intro 8131
spec 140 1 971
+ 123 5
= 8134 18
= 6378 123
= 6255 122
imp 8136 8137
+ 433 17
+ 8139 1
= 8140 8
= 8139 5
imp 8141 8142
all 8143
spec 40 123 971
spec 8144 17 8145
spec 8138 5 8146
+ 6255 17
= 8148 1
+ 1 5879
+ 143 5
= 1 8151
= 8151 1
+ 6174 5
= 8154 1
+ 5 5910
spec 8006 1 8007
spec 32 122 8157
+ 17 6255
= 8159 25
refl 8004
law 8161
subst 8160 123 5910 7551 8162
+ 6174 1
+ 17 138
= 8164 8165
= 169 8003
all 8167
spec 23 5 971
spec 8168 122 8169
spec 8166 1 8170
subst 8155 8004 8156 8163 8171
subst 8155 8156 8150 8158 8172
= 8151 13
refl 169
law 8175
subst 8174 145 5879 6199 8176
subst 8153 8057 8150 8173 8177
subst 8152 169 8150 8178 8176
+ 5910 5
+ 7456 17
= 8181 1
+ 1 145
+ 5 143
= 8184 8
refl 8183
law 8186
subst 8185 145 5879 6199 8187
+ 7456 1
= 8189 7609
spec 22 122 7466
spec 8190 5 8191
subst 8182 8183 8150 8188 8192
= 8148 42
refl 8134
law 8195
subst 8194 123 5910 7551 8196
subst 8149 8180 8150 8193 8197
subst 8149 8150 169 8179 8198
subst 8149 169 18 971 8199
mp 8135 8147 8200
mp 124 8133 8201
intro 8202
mp 142 971 8203
intro 8204
gen 8205
mp 172 971 8206
intro 8207
dne 8208
intro 8209
gen 8210
gen 8211
gen 8212
mp 177 8132 8213
intro 8214
= 2324 156
imp 8216 89
all 8217
imp 8218 89
+ 1476 1
= 8220 1474
imp 8221 89
all 8222
imp 8223 89
+ 1470 469
+ 1474 8225
= 8226 156
spec 8222 8225 971
+ 744 64
+ 1476 8229
= 8230 1085
+ 725 17
= 1 8232
refl 6389
law 8234
subst 8233 6389 137 971 8235
subst 4023 137 6389 8236 4492
* 8232 5
+ 744 8238
+ 1476 8239
* 8232 1
= 8240 8241
= 1 6255
refl 123
law 8244
subst 8243 123 17 971 8245
subst 310 17 123 8246 5064
= 8240 1
+ 1470 1467
+ 1581 8249
+ 64 8250
* 6389 123
* 8232 6255
= 1 8253
= 8253 1
+ 5 433
* 8256 5910
+ 17 725
* 8258 7456
= 8259 1
+ 64 1470
+ 1581 1467
+ 8261 8262
+ 1081 744
+ 1651 3002
+ 8264 8265
= 8266 1
+ 1470 8262
+ 64 8268
+ 744 8265
+ 1081 8270
= 8271 2206
+ 1651 1
+ 744 8273
+ 1651 7573
= 8274 8275
spec 7580 1581 7581
spec 8276 1467 8277
refl 8269
law 8279
subst 8272 8268 8250 8278 8280
+ 8264 1
= 8282 7574
+ 749 5
+ 8284 1
+ 749 8
= 8285 8286
all 8287
spec 23 64 971
spec 8288 1470 8289
spec 8283 8262 8290
subst 8267 8269 8251 8281 8291
* 5 5910
* 433 5910
+ 8293 8294
* 17 7456
* 725 7456
+ 8296 8297
= 8298 1
+ 8261 8294
+ 8264 8297
= 8301 8282
= 8297 1
+ 436 1474
+ 1395 1476
= 8305 1
+ 1581 1474
+ 1651 1476
= 8308 8273
refl 8307
law 8310
subst 8309 1474 1467 1482 8311
+ 1 1476
= 8305 8313
refl 8304
law 8315
subst 8314 436 1581 1778 8316
subst 8306 8307 8262 8312 8317
* 725 8
+ 1395 1034
= 8319 8320
spec 6663 1 6664
spec 8321 122 8322
subst 8303 8304 8262 8318 8323
refl 8300
law 8325
subst 8302 8294 8262 8324 8326
+ 1 8297
= 8298 8328
= 8296 1
+ 59 1470
+ 69 744
+ 1 744
= 8332 8333
= 70 1980
spec 66 5 971
spec 8335 1 8336
refl 8331
law 8338
subst 8334 59 64 8337 8339
* 122 8
+ 158 316
= 8341 8342
all 8343
spec 74 5 971
spec 8344 1 8345
spec 72 122 8346
subst 8330 8331 8261 8340 8347
refl 8295
law 8349
subst 8329 8293 8261 8348 8350
subst 8299 8300 8263 8327 8351
* 8258 1
+ 70 1034
= 8353 8354
* 145 1
+ 316 59
= 8356 8357
all 8358
spec 80 5 971
spec 8359 433 8360
spec 8355 5910 8361
subst 8260 8295 8263 8352 8362
subst 8260 8263 8251 8292 8363
* 8256 123
* 8258 6255
= 8366 8353
refl 8365
law 8368
subst 8367 123 5910 7551 8369
* 1 6255
= 8253 8371
spec 5980 5 5981
refl 8252
law 8374
subst 8372 6389 8256 8373 8375
subst 8255 8365 8257 8370 8376
subst 8255 8257 8251 8364 8377
subst 8254 8252 8251 8378 8375
+ 1581 1470
+ 64 8380
+ 1467 8381
+ 1651 744
+ 1081 8383
+ 3002 8384
= 8385 1
+ 1467 8380
+ 64 8387
+ 3002 8383
+ 1081 8389
= 8390 2206
= 8389 1
+ 1467 1470
+ 1581 8393
+ 3002 744
+ 1651 8395
= 8396 8273
+ 3002 1
+ 1 3002
= 8398 8399
spec 15 1467 971
spec 8400 1470 8401
refl 8394
law 8403
subst 8397 8393 8249 8402 8404
+ 3002 8273
+ 1651 8398
= 8406 8407
+ 1831 8
+ 1831 1
+ 5 8410
= 8409 8411
all 8412
spec 34 1467 971
spec 8413 1581 8414
spec 8408 1470 8415
subst 8392 8394 8250 8405 8416
refl 8388
law 8418
subst 8391 8387 8250 8417 8419
+ 3002 2206
+ 1081 8398
= 8421 8422
spec 8413 64 8414
spec 8423 8380 8424
subst 8386 8388 8251 8420 8425
* 6389 1
+ 1470 8427
+ 1467 8428
+ 3002 8239
= 8430 8398
= 8239 1
+ 64 1581
+ 1470 8433
+ 1081 1651
+ 744 8435
= 8436 1
+ 1470 1581
+ 64 8438
+ 744 1651
+ 1081 8440
= 8441 2206
= 7573 8333
spec 15 1470 971
spec 8443 1581 8444
refl 8439
law 8446
subst 8442 8438 8380 8445 8447
spec 7575 1581 7582
subst 8437 8439 8381 8448 8449
= 8239 7573
= 8238 1
* 8256 1
* 8258 5
= 8454 1
+ 59 436
+ 69 1395
= 8457 1
+ 64 436
+ 1081 1395
= 8460 2206
refl 8459
law 8462
subst 8461 436 1581 1778 8463
= 8457 6632
refl 8456
law 8466
subst 8465 59 64 8337 8467
subst 8458 8459 8433 8464 8468
spec 8355 1 8361
subst 8455 8456 8433 8469 8470
= 8238 64
refl 8427
law 8473
subst 8472 6389 8256 8373 8474
subst 8452 8453 8433 8471 8475
refl 8428
law 8477
subst 8451 8427 8433 8476 8478
subst 8432 8434 8381 8450 8479
refl 8429
law 8481
subst 8431 8428 8381 8480 8482
+ 1 8239
= 8240 8484
+ 1474 8428
refl 8486
law 8487
subst 8485 1474 1467 1482 8488
subst 8248 8429 8382 8483 8489
subst 8248 8382 8251 8426 8490
subst 8248 8251 8252 8379 8491
subst 8242 123 17 8247 8492
subst 8231 6389 137 8237 8493
mp 8227 8228 8494
intro 8495
mp 8224 971 8496
intro 8497
gen 8498
mp 126 971 8499
intro 8500
dne 8501
mp 8219 971 8502
intro 8503
gen 8504
mp 141 971 8505
intro 8506
dne 8507
intro 8508
intro 8509
gen 8510
gen 8511
gen 8512
gen 8513
mp 168 8215 8514
intro 8515
+ 433 122
+ 8517 1
= 8518 143
imp 8519 89
all 8520
imp 8521 89
+ 725 137
+ 8523 1
= 8524 8517
imp 8525 89
all 8526
imp 8527 89
+ 8517 8
= 8529 143
spec 8526 8 971
+ 8523 18
= 8532 5910
+ 8232 1
= 8532 8534
= 8532 1
+ 122 433
+ 5 8537
+ 1 8538
+ 6389 123
+ 8232 6255
= 1 8541
= 8541 1
+ 8256 5910
+ 8258 7456
= 8545 1
+ 1 8537
+ 5 8547
spec 32 8537 8157
+ 433 5910
+ 5 8550
+ 725 7456
+ 17 8552
= 8553 25
= 8552 1
+ 1 8517
+ 5 8523
= 8557 8
spec 5980 122 5981
refl 8556
law 8560
subst 8558 8517 8537 8559 8561
+ 1177 8
+ 5 6108
= 8563 8564
all 8565
spec 34 433 971
spec 8566 1 8567
spec 5870 122 8568
subst 8555 8556 8547 8562 8569
refl 8551
law 8571
subst 8554 8550 8547 8570 8572
+ 8258 1
+ 17 4347
= 8574 8575
spec 8168 433 8169
spec 8576 5910 8577
subst 8546 8551 8548 8573 8578
subst 8546 8548 8539 8549 8579
+ 8256 123
+ 8258 6255
= 8582 8574
refl 8581
law 8584
subst 8583 123 5910 7551 8585
+ 1 6255
= 8541 8587
refl 8540
law 8589
subst 8588 6389 8256 8373 8590
subst 8543 8581 8544 8586 8591
subst 8543 8544 8539 8580 8592
subst 8542 8540 8539 8593 8590
+ 8537 13
+ 137 725
+ 8596 6321
= 8597 1
+ 1 8256
+ 122 8599
+ 5 8258
+ 137 8601
= 8602 1
+ 122 8256
+ 1 8604
+ 137 8258
+ 5 8606
= 8607 8
+ 137 25
= 8609 8165
spec 7614 5 7615
spec 8610 433 8611
refl 8605
law 8613
subst 8608 8604 8538 8612 8614
spec 7610 8256 7616
subst 8603 8605 8539 8615 8616
+ 433 13
+ 122 8618
+ 725 6321
+ 137 8620
= 8621 138
= 8620 1
+ 1 6389
+ 5 8232
= 8625 8
refl 8624
law 8627
subst 8626 6389 8256 8373 8628
spec 5870 5 8568
subst 8623 8624 8599 8629 8630
refl 8619
law 8632
subst 8622 8618 8599 8631 8633
+ 8596 1
+ 137 4347
= 8635 8636
= 6390 7611
all 8638
spec 23 122 971
spec 8639 433 8640
spec 8637 13 8641
subst 8598 8619 8600 8634 8642
subst 8598 8600 8539 8617 8643
+ 8537 8
+ 8596 18
= 8646 8635
refl 8645
law 8648
subst 8647 8 13 6343 8649
+ 1 18
= 8532 8651
refl 8529
law 8653
subst 8652 8517 8537 8559 8654
subst 8536 8645 8595 8650 8655
subst 8536 8595 8539 8644 8656
subst 8536 8539 8540 8594 8657
subst 8535 123 17 8247 8658
subst 8533 6389 137 8237 8659
mp 8530 8531 8660
intro 8661
mp 8528 971 8662
intro 8663
gen 8664
mp 126 971 8665
intro 8666
dne 8667
mp 8522 971 8668
intro 8669
gen 8670
mp 141 971 8671
intro 8672
dne 8673
intro 8674
intro 8675
gen 8676
gen 8677
gen 8678
gen 8679
mp 155 8516 8680
intro 8681
= 7608 17
spec 4344 8 971
+ 433 18
= 8685 1
= 8685 13
= 1 8139
refl 6255
law 8689
subst 8688 6255 122 971 8690
subst 976 122 6255 8691 2491
+ 1 7456
+ 8139 5
= 1 8694
= 8694 1
+ 17 433
+ 8697 5
= 8698 1
+ 5 4478
spec 32 137 8157
+ 17 6389
= 8702 25
spec 5637 1 5638
refl 7609
law 8705
subst 8703 138 4478 8704 8706
+ 8697 1
+ 17 4342
= 8708 8709
spec 8168 137 8169
spec 8710 1 8711
subst 8699 7609 8700 8707 8712
subst 8699 8700 8693 8701 8713
= 8694 13
spec 5637 5 5638
refl 6378
law 8717
subst 8715 6255 7456 8716 8718
subst 8696 8189 8693 8714 8719
subst 8695 6378 8693 8720 8718
+ 137 13
+ 433 6321
= 8723 1
+ 5 8139
= 8725 8
refl 8587
law 8727
subst 8726 6255 7456 8716 8728
spec 5871 1 5872
spec 7613 5 8730
subst 8724 8587 8693 8729 8731
= 8685 4342
refl 7608
law 8734
subst 8733 8 13 6343 8735
subst 8686 8722 8693 8732 8736
subst 8686 8693 6378 8721 8737
subst 8687 6255 122 8692 8738
subst 8686 123 17 8247 8739
mp 8683 8684 8740
intro 8741
mp 4346 971 8742
intro 8743
gen 8744
mp 126 971 8745
intro 8746
dne 8747
mp 6764 971 8748
intro 8749
gen 8750
mp 126 971 8751
intro 8752
dne 8753
intro 8754
intro 8755
gen 8756
gen 8757
gen 8758
mp 136 8682 8759
intro 8760
= 5447 1
spec 116 0 971
= 6818 1
subst 8764 5 1 971 5449
mp 8762 8763 8765
intro 8766
intro 8767
gen 8768
gen 8769
mp 121 8761 8770
intro 8771
spec 110 1 971
mp 3 8773 4159
intro 8774
gen 8775
mp 113 8772 8776
intro 8777
= 2468 1
spec 105 0 971
mp 8779 8780 6869
intro 8781
gen 8782
mp 108 8778 8783
intro 8784
* 1 0
= 8786 0
spec 100 0 971
mul0 1
law 8789
mp 8787 8788 8790
intro 8791
gen 8792
mp 103 8785 8793
intro 8794
spec 95 1 971
spec 56 1 971
mp 56 8796 8797
intro 8798
gen 8799
mp 98 8795 8800
intro 8801
spec 90 51 971
mp 53 8803 7522
intro 8804
gen 8805
mp 93 8802 8806
intro 8807
* 69 203
* 17 231
= 8809 8810
imp 84 8811
all 8812
* 59 0
* 5 8786
= 8814 8815
ind 84
* 69 0
= 8818 1
= 3956 70
= 1 5008
refl 8786
law 8822
subst 8821 8786 0 8790 8823
refl 5008
law 8825
subst 8820 0 8786 8824 8826
= 1 3956
mul0 5
law 8829
subst 8828 5008 0 8830 8826
subst 2445 5008 8815 8827 8831
mul0 59
law 8833
subst 8819 0 8815 8832 8834
mp 8816 8817 8835
* 536 6
= 8837 1
+ 82 69
* 536 5
+ 8840 536
= 8841 1
+ 83 69
* 122 69
+ 8844 536
= 8845 1
+ 59 5
* 17 8847
+ 69 17
* 122 8849
= 8850 316
= 1 7430
mulS 5 1
law 8853
refl 231
law 8855
subst 8852 231 8847 8854 8856
refl 8848
law 8858
subst 8851 8847 231 8857 8859
= 1 8850
* 122 295
+ 8844 316
= 8862 8863
* 137 8
+ 467 469
= 8865 8866
all 8867
spec 74 17 971
spec 8868 59 8869
spec 8864 5 8870
subst 8861 8848 8843 8871 8859
subst 8846 8848 8810 8860 8872
+ 1 536
= 8841 8874
refl 8839
law 8876
subst 8875 82 83 971 8877
subst 8842 8843 8810 8873 8878
mulS 69 1
law 8880
subst 8838 8839 8810 8879 8881
intro 8882
gen 8883
mp 8813 8836 8884
gen 8885
gen 8886
mp 87 8808 8887
intro 8888
* 6353 5
= 8890 1
* 1 18
* 5 6353
= 8893 1
+ 1980 64
+ 1470 1081
= 8896 1
+ 70 64
+ 158 1081
= 8899 826
spec 66 1 971
spec 65 5 8901
refl 8898
law 8903
subst 8900 64 59 8902 8904
= 8896 7520
spec 65 17 8901
refl 8895
law 8908
subst 8906 1980 70 8907 8909
subst 8897 8898 77 8905 8910
* 5 123
+ 1470 59
= 8912 8913
spec 73 17 7529
spec 8914 5 8915
subst 8894 8895 77 8911 8916
* 6353 1
* 1 6353
= 8918 8919
spec 66 18 971
spec 8920 1 8921
subst 8891 8892 77 8917 8922
gen 8923
gen 8924
gen 8925
mp 81 8889 8926
intro 8927
* 17 7671
+ 69 230
= 8929 8930
imp 72 8931
all 8932
* 5 2468
+ 59 5008
= 8934 8935
ind 72
* 17 5447
= 8938 1
= 69 1
+ 59 0
+ 69 0
= 8942 295
refl 8941
law 8944
subst 8943 0 5008 8831 8945
= 1 8942
add0 59
law 8948
subst 8947 8941 59 8949 8945
subst 8940 8941 8935 8946 8950
= 8938 70
refl 8934
law 8953
subst 8952 2468 1 6869 8954
subst 8939 59 8935 8951 8955
mp 8936 8937 8956
* 122 7686
= 8958 1
* 17 9
* 122 7684
= 8961 1
+ 68 17
* 122 18
+ 8964 122
= 8965 1
+ 71 17
+ 536 158
+ 8968 122
= 8969 1
+ 70 17
+ 69 8971
+ 158 122
+ 536 8973
= 8974 537
mulS 17 1
law 8976
subst 7348 230 8971 8977 7350
refl 8972
law 8979
subst 8975 8971 230 8978 8980
+ 8968 1
+ 536 826
= 8982 8983
+ 2567 1
+ 594 8
= 8985 8986
all 8987
spec 23 69 971
spec 8988 70 8989
spec 8984 17 8990
subst 8970 8972 8930 8981 8991
= 8965 5910
refl 8963
law 8994
subst 8993 68 71 971 8995
subst 8966 8967 8930 8992 8996
mulS 17 8
law 8998
subst 8962 8963 8930 8997 8999
= 8958 316
refl 8929
law 9002
subst 9001 7671 9 7689 9003
subst 8959 8960 8930 9000 9004
intro 9005
gen 9006
mp 8933 8957 9007
gen 9008
gen 9009
mp 75 8928 9010
intro 9011
* 203 5
= 231 9013
imp 65 9014
all 9015
= 8786 48
ind 65
= 5008 1
subst 9019 0 48 2499 8790
mp 9017 9018 9020
= 7430 1
= 8849 1
+ 64 5
* 6 17
= 1 9025
spec 62 1 971
spec 61 5 9027
refl 9013
law 9029
subst 9026 9013 9024 9028 9030
= 8849 42
refl 8847
law 9033
subst 9032 59 64 971 9034
subst 9023 9024 9013 9031 9035
subst 9022 8847 9013 9036 8854
intro 9037
gen 9038
mp 9016 9021 9039
gen 9040
mp 67 9012 9041
intro 9042
* 6 203
+ 231 203
= 9044 9045
imp 61 9046
all 9047
+ 8786 0
= 7114 9049
ind 61
= 7118 1
+ 5008 0
= 1 9053
add0 8786
law 9055
refl 9049
law 9057
subst 9054 9049 8786 9056 9058
subst 2445 8786 9049 9059 8824
subst 9052 0 9049 9060 7122
mp 9050 9051 9061
* 178 6
= 9063 1
+ 4377 178
= 9065 1
+ 60 6
+ 69 5
+ 9068 178
= 9069 1
+ 60 5
s 9071
+ 9068 17
s 9073
= 9074 1
+ 8847 1
s 9076
+ 8849 5
s 9078
= 9079 1
+ 8847 203
+ 8849 6
= 9082 7957
refl 9081
law 9084
subst 9083 8847 231 8857 9085
= 1 9082
addS 8847 1
law 9088
subst 9087 9081 9077 9089 9085
subst 9080 9081 9045 9086 9090
= 9074 203
+ 9068 1
+ 295 5
= 9093 9094
+ 4150 1
+ 537 5
= 9096 9097
all 9098
spec 29 59 971
spec 9099 1 9100
spec 9095 5 9101
refl 9072
law 9103
subst 9092 9071 9076 9102 9104
subst 9075 9077 9045 9091 9105
addS 60 5
law 9107
subst 9070 9072 9045 9106 9108
= 9065 7961
subst 9110 58 60 971 7249
subst 9066 9067 9045 9109 9111
mulS 6 1
law 9113
subst 9064 7247 9045 9112 9114
intro 9115
gen 9116
mp 9048 9062 9117
gen 9118
mp 63 9043 9119
intro 9120
* 51 203
= 9122 203
imp 56 9123
all 9124
* 51 0
= 9126 0
ind 56
mul0 51
law 9129
mp 9127 9128 9130
* 51 6
= 9132 1
+ 55 51
* 51 5
+ 9135 51
= 9136 1
+ 55 0
s 9138
+ 9135 0
s 9140
= 9141 1
s 55
s 9135
= 9144 203
refl 9143
law 9146
subst 9145 55 1 971 9147
= 9141 203
add0 55
law 9150
refl 9139
law 9152
subst 9149 9138 55 9151 9153
subst 9142 9143 203 9148 9154
addS 55 0
law 9156
subst 9137 9139 203 9155 9157
mulS 51 1
law 9159
subst 9133 9134 203 9158 9160
intro 9161
gen 9162
mp 9125 9131 9163
mp 57 9121 9164
intro 9165
= 7518 1
+ 8786 1
+ 5008 5
= 9169 1
= 9169 13
refl 9168
law 9172
subst 9171 8786 0 8790 9173
subst 9170 2 1 4159 9174
mulS 1 0
law 9176
subst 9167 9168 1 9175 9177
gen 9178
mp 54 9166 9179
intro 9180
* 0 203
= 9182 0
imp 49 9183
all 9184
* 0 0
= 9186 0
ind 49
mul0 0
law 9189
mp 9187 9188 9190
* 0 6
= 9192 1
+ 48 0
+ 870 0
= 9195 1
add0 48
law 9197
subst 9196 48 0 971 9198
mulS 0 1
law 9200
subst 9193 9194 0 9199 9201
intro 9202
gen 9203
mp 9185 9191 9204
mp 50 9181 9205
intro 9206
= 123 25
imp 9208 2561
= 138 8
imp 9210 4208
all 9211
spec 40 17 971
spec 9212 5 9213
spec 9209 1 9214
= 145 1
= 5879 1
spec 14 5 6860
subst 9217 13 8 9218 971
subst 9216 42 8 9219 5913
mp 36 9215 9220
intro 9221
gen 9222
gen 9223
gen 9224
mp 47 9207 9225
intro 9226
+ 17 203
= 9228 7671
imp 9229 37
imp 38 9230
all 9231
= 5447 2468
imp 9233 114
ind 38
subst 8764 2468 1 6869 971
subst 610 5447 1 9236 7975
intro 9237
mp 9234 9235 9238
= 8038 9
inj 25 8
law 9241
+ 122 6
= 9243 1
subst 9244 7671 9 7689 971
= 1 9243
addS 17 1
law 9247
refl 9228
law 9249
subst 9246 9228 8038 9248 9250
subst 8041 9228 9 9245 9251
mp 9240 9242 9252
mp 36 971 9253
intro 9254
intro 9255
gen 9256
mp 9232 9239 9257
gen 9258
gen 9259
mp 41 9227 9260
intro 9261
+ 122 18
= 9263 1
+ 6353 5
= 9265 1
+ 6321 1
+ 6444 1
+ 17 123
= 9268 9269
spec 8168 17 8169
spec 9270 1 9271
= 9265 13
spec 5911 5 5912
refl 19
law 9275
subst 9273 18 6321 9274 9276
subst 9266 9267 31 9272 9277
= 1 9265
+ 6353 1
+ 122 25
= 9280 9281
= 6378 7608
all 9283
spec 23 17 971
spec 9284 5 9285
spec 9282 1 9286
subst 9279 19 20 9287 9276
subst 9264 19 31 9278 9288
gen 9289
gen 9290
gen 9291
mp 35 9262 9292
intro 9293
+ 17 13
+ 145 17
= 1 9296
spec 9284 1 9285
spec 8167 5 9298
refl 26
law 9300
subst 9297 26 9295 9299 9301
= 9263 123
refl 20
law 9304
subst 9303 8 13 6343 9305
subst 9264 9295 26 9302 9306
subst 9266 20 26 9307 9287
gen 9308
gen 9309
gen 9310
mp 30 9294 9311
intro 9312
+ 18 203
+ 17 7671
= 9314 9315
imp 21 9316
all 9317
+ 8 0
+ 5 2468
= 9319 9320
ind 21
+ 18 0
= 9323 1
= 18 25
= 1 5447
refl 2468
law 9327
subst 9326 2468 1 6869 9328
refl 8
law 9330
subst 9325 1 2468 9329 9331
add0 8
law 9333
subst 9324 8 9320 9332 9334
mp 9321 9322 9335
+ 6353 6
= 9337 1
s 19
s 9265
= 9340 1
s 20
s 9263
= 9343 1
+ 17 9
+ 122 7684
= 9346 123
refl 9345
law 9348
subst 9347 9 7671 7692 9349
= 1 9346
addS 17 8
law 9352
subst 9351 9345 9342 9353 9349
subst 9344 9345 9315 9350 9354
= 9340 203
refl 9339
law 9357
subst 9356 19 20 971 9358
subst 9341 9342 9315 9355 9359
addS 18 1
law 9361
subst 9338 9339 9315 9360 9362
intro 9363
gen 9364
mp 9318 9336 9365
gen 9366
gen 9367
mp 24 9313 9368
intro 9369
+ 203 5
= 7671 9371
imp 14 9372
all 9373
= 2468 2
ind 14
= 1 6379
refl 2
law 9378
subst 9377 2 1 4159 9379
subst 8762 1 2 9380 6869
mp 9375 9376 9381
s 13
+ 6 17
= 1 9384
spec 11 1 971
spec 10 5 9386
refl 9371
law 9388
subst 9385 9371 9383 9387 9389
= 7684 203
refl 9
law 9392
subst 9391 8 13 971 9393
subst 7685 9383 9371 9390 9394
subst 7969 9 9371 9395 7689
intro 9396
gen 9397
mp 9374 9382 9398
gen 9399
mp 16 9370 9400
intro 9401
+ 6 203
s 7671
= 9403 9404
imp 10 9405
all 9406
+ 203 0
= 9408 6866
ind 10
+ 6 0
= 9411 1
subst 7910 1 2468 9329 7932
add0 203
law 9414
subst 9412 203 6866 9413 9415
mp 9409 9410 9416
+ 178 6
= 9418 1
s 7
s 7970
= 9421 1
s 9
s 7684
= 9424 203
refl 9423
law 9426
subst 9425 9 7671 7692 9427
= 9421 203
refl 9420
law 9430
subst 9429 7 9 971 9431
subst 9422 9423 9404 9428 9432
addS 6 1
law 9434
subst 9419 9420 9404 9433 9435
intro 9436
gen 9437
mp 9407 9417 9438
gen 9439
mp 12 9402 9440
intro 9441
+ 0 203
= 9443 203
imp 3 9444
all 9445
+ 0 0
= 9447 0
ind 3
add0 0
law 9450
mp 9448 9449 9451
+ 0 6
= 9453 1
s 2
s 6379
= 9456 203
refl 9455
law 9458
subst 9457 2 1 971 9459
addS 0 1
law 9461
subst 9454 9455 203 9460 9462
intro 9463
gen 9464
mp 9446 9452 9465
mp 4 9442 9466"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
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
    (link Peanis.Theory.pa target part6.rest 2 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 * n5) = n4) → False)) → False) → (((∀ n5 : Nat, (((n2 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False)))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False))) → ((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → ((∀ n3 : Nat, (((∃ n4 : Nat, ((n1 * n4) = n3)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n1 * n5) = n4)) → ((∃ n5 : Nat, ((n2 * n5) = n4)) → (∃ n5 : Nat, ((n3 * n5) = n4))))))) → (∃ n4 : Nat, ((n0 * n4) = n3)))) → (((∃ n3 : Nat, ((n0 * n3) = n1)) → False) → (∃ n3 : Nat, ((n0 * n3) = n2)))))))) :=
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
