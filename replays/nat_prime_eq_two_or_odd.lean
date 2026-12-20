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
= 3 2
imp 26 7
= 2 0
imp 28 19
+ 1 3
= 30 2
imp 31 7
all 32
imp 33 7
s 5
+ 35 3
= 36 2
imp 37 7
all 38
imp 39 7
* 2 3
+ 41 5
= 42 12
imp 43 7
all 44
imp 45 7
imp 46 7
imp 40 47
imp 48 7
imp 34 49
imp 50 7
imp 29 51
imp 52 7
imp 53 17
all 54
imp 27 55
imp 25 56
all 57"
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
= 59 0
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 8 6
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
* 126 17
+ 145 1
* 111 5
= 146 147
imp 148 83
all 149
imp 150 83
imp 107 151
imp 131 152
all 153
all 154
all 155
all 156
+ 134 1
= 158 18
imp 159 83
all 160
imp 161 83
imp 162 116
all 163
all 164
all 165
s 17
+ 167 1
= 168 6
imp 169 83
all 170
imp 171 83
imp 107 172
all 173
all 174
= 7 5
imp 176 83
all 177
imp 178 83
imp 179 83
all 180
= 168 5
imp 182 83
all 183
imp 184 83
imp 103 83
imp 185 186
all 187
all 188
= 1 0
imp 190 83
s 1
= 5 192
imp 193 83
all 194
imp 195 83
imp 191 196
all 197
imp 107 83
= 8 17
imp 200 83
all 201
imp 202 83
imp 199 203
all 204
all 205
imp 186 185
imp 107 207
all 208
all 209
imp 203 103
imp 107 211
all 212
all 213
imp 172 107
all 215
all 216
+ 51 1
= 218 6
imp 219 83
all 220
imp 221 83
all 222
s 51
= 224 0
= 1 5
imp 225 226
= 218 224
imp 228 83
all 229
imp 230 83
= 7 224
imp 232 83
all 233
imp 234 83
* 224 1
+ 236 5
= 237 17
imp 238 83
all 239
imp 240 83
imp 241 83
imp 235 242
imp 243 83
imp 231 244
imp 245 83
imp 227 246
imp 247 83
= 1 51
imp 191 249
imp 248 250
all 251
all 252
+ 1 1
= 5 254
imp 255 83
all 256
imp 257 83
= 236 5
imp 259 83
all 260
imp 261 83
imp 258 262
imp 262 258
imp 264 83
imp 263 265
imp 266 83
all 267
= 8 0
imp 269 83
all 270
imp 271 83
imp 272 190
all 273
* 111 1
= 275 17
imp 276 83
all 277
imp 278 83
= 275 18
imp 280 83
all 281
imp 282 83
= 275 5
imp 284 83
all 285
imp 286 83
imp 283 287
imp 279 288
all 289
all 290
all 291
imp 283 279
imp 287 293
all 294
all 295
all 296
+ 17 147
+ 0 275
= 298 299
imp 300 83
all 301
imp 302 83
imp 303 83
all 304
imp 305 83
= 70 5
imp 307 83
all 308
imp 309 83
imp 306 310
all 311
all 312
* 126 5
+ 111 314
* 126 1
+ 17 316
= 315 317
imp 318 83
all 319
imp 320 83
imp 321 83
all 322
imp 323 83
+ 17 314
+ 111 316
= 325 326
imp 327 83
all 328
imp 329 83
imp 330 83
all 331
imp 332 83
imp 324 333
all 334
all 335
all 336
= 218 5
imp 338 83
all 339
imp 340 83
imp 341 196
all 342
s 111
= 7 344
imp 345 83
all 346
imp 347 83
* 344 1
+ 349 5
= 350 17
imp 351 83
all 352
imp 353 83
imp 354 83
imp 348 355
imp 356 83
imp 357 83
all 358
imp 359 83
all 360
all 361
= 7 111
imp 363 83
all 364
imp 365 83
+ 69 1
= 367 111
imp 368 83
imp 366 369
imp 370 83
imp 371 83
all 372
imp 373 83
imp 374 83
all 375
imp 376 83
imp 341 377
all 378
all 379
= 17 0
= 5 0
imp 381 382
= 218 111
imp 384 83
all 385
imp 386 83
= 7 126
imp 388 83
all 389
imp 390 83
* 111 17
+ 392 1
= 393 126
imp 394 83
imp 391 395
imp 396 83
imp 397 83
all 398
imp 399 83
imp 387 400
imp 401 83
imp 383 402
imp 403 83
imp 371 404
all 405
all 406
all 407
all 408
imp 382 190
= 218 17
imp 411 83
all 412
imp 413 83
imp 414 374
imp 415 83
imp 410 416
imp 417 83
imp 418 83
all 419
imp 420 83
all 421
all 422
= 7 17
imp 424 83
all 425
imp 426 83
imp 199 427
all 428
all 429
s 126
+ 431 1
v n5
s 433
= 432 434
imp 435 83
all 436
imp 437 83
* 431 5
+ 439 111
= 440 433
* 431 1
+ 442 17
= 443 433
imp 444 203
imp 441 445
imp 438 446
all 447
all 448
all 449
all 450
all 451
all 452
+ 344 1
= 454 433
imp 455 83
all 456
imp 457 83
* 126 111
+ 459 17
= 460 433
imp 461 83
imp 458 462
imp 463 83
= 7 433
imp 465 83
all 466
imp 467 83
+ 314 1
= 469 433
imp 470 83
imp 468 471
imp 472 83
= 111 5
= 17 1
imp 475 83
imp 474 476
imp 477 83
imp 473 478
imp 464 479
all 480
all 481
all 482
all 483
all 484
all 485
= 1 111
imp 381 487
+ 275 5
= 489 126
imp 490 83
all 491
imp 492 83
imp 493 83
imp 366 494
imp 495 83
imp 387 496
imp 497 83
imp 488 498
imp 499 83
imp 500 371
imp 404 501
imp 387 502
all 503
all 504
all 505
all 506
imp 500 368
imp 404 508
all 509
all 510
all 511
all 512
= 1 17
imp 382 514
+ 70 5
= 516 111
imp 517 83
all 518
imp 519 83
imp 520 83
imp 427 521
imp 522 83
imp 414 523
imp 524 83
imp 515 525
imp 526 83
+ 126 275
= 298 528
imp 529 83
all 530
imp 531 83
imp 532 83
all 533
imp 534 83
imp 527 535
all 536
all 537
all 538
imp 371 500
all 540
all 541
all 542
all 543
imp 527 83
all 545
imp 546 83
all 547
all 548
= 25 69
imp 550 83
all 551
imp 552 83
imp 341 553
all 554
all 555
imp 191 107
imp 310 557
all 558
all 559
+ 17 126
* 433 5
+ 561 562
+ 17 111
* 433 1
+ 564 565
= 563 566
imp 567 83
all 568
imp 569 83
imp 570 83
all 571
imp 572 83
+ 126 562
+ 111 565
= 574 575
imp 576 83
all 577
imp 578 83
imp 579 83
all 580
imp 581 83
imp 573 582
all 583
all 584
all 585
all 586
imp 582 573
all 588
all 589
all 590
all 591
imp 310 306
all 593
all 594
+ 111 17
+ 596 316
= 315 597
imp 598 83
all 599
imp 600 83
imp 601 83
all 602
imp 603 83
imp 604 287
imp 287 604
imp 606 83
imp 605 607
imp 608 83
all 609
all 610
all 611
+ 564 1
= 613 5
imp 614 83
all 615
imp 616 83
imp 185 617
imp 324 618
all 619
all 620
all 621
+ 5 111
= 168 623
imp 624 83
all 625
imp 626 83
imp 627 107
imp 324 628
all 629
all 630
all 631
= 168 111
imp 633 83
all 634
imp 635 83
imp 366 103
imp 636 637
imp 324 638
all 639
all 640
all 641
+ 111 562
+ 17 565
= 643 644
imp 645 83
all 646
imp 647 83
imp 648 83
all 649
imp 650 83
= 574 644
imp 652 83
all 653
imp 654 83
imp 655 83
all 656
imp 657 83
imp 651 658
imp 582 659
all 660
all 661
all 662
all 663
+ 17 275
= 298 665
imp 666 83
all 667
imp 668 83
imp 669 83
all 670
imp 671 83
all 672
all 673
* 0 5
+ 111 675
+ 17 48
= 676 677
imp 678 83
all 679
imp 680 83
imp 681 83
all 682
imp 683 83
imp 684 103
imp 103 684
imp 686 83
imp 685 687
imp 688 83
all 689
all 690
= 126 0
= 5 111
imp 692 693
= 218 433
imp 695 83
all 696
imp 697 83
= 168 433
imp 699 83
all 700
imp 701 83
+ 565 17
= 703 126
imp 704 83
all 705
imp 706 83
imp 707 83
imp 702 708
imp 709 83
imp 698 710
imp 711 83
imp 694 712
imp 713 83
imp 692 514
+ 565 5
= 716 111
imp 717 83
all 718
imp 719 83
imp 720 83
imp 468 721
imp 722 83
imp 698 723
imp 724 83
imp 715 725
imp 726 83
v n6
* 728 5
+ 433 729
* 728 1
+ 126 731
= 730 732
imp 733 83
all 734
imp 735 83
imp 736 83
all 737
imp 738 83
imp 739 103
imp 103 739
imp 741 83
imp 740 742
imp 743 83
imp 727 744
imp 714 745
all 746
all 747
all 748
all 749
all 750
imp 381 693
+ 275 17
= 753 126
imp 754 83
all 755
imp 756 83
imp 757 83
imp 636 758
imp 759 83
imp 387 760
imp 761 83
imp 752 762
imp 763 83
imp 500 103
imp 764 765
all 766
all 767
all 768
all 769
= 516 0
imp 771 83
all 772
imp 773 83
imp 774 83
imp 427 775
imp 776 83
imp 414 777
imp 778 83
imp 410 779
imp 780 83
imp 781 190
all 782
all 783
= 70 111
imp 785 83
all 786
imp 787 83
imp 190 788
imp 788 190
imp 790 83
imp 789 791
imp 792 83
imp 527 793
all 794
all 795
all 796
+ 126 69
+ 111 70
= 798 799
imp 800 83
all 801
imp 802 83
imp 803 83
all 804
imp 805 83
imp 382 487
= 516 126
imp 808 83
all 809
imp 810 83
imp 811 83
imp 427 812
imp 813 83
imp 414 814
imp 815 83
imp 807 816
imp 817 83
imp 818 514
all 819
imp 185 820
imp 806 821
all 822
all 823
all 824
imp 248 190
all 826
imp 258 827
imp 827 258
imp 829 83
imp 828 830
imp 831 83
all 832
imp 258 83
imp 248 249
all 835
imp 834 836
imp 836 834
imp 838 83
imp 837 839
imp 840 83
all 841
* 224 5
+ 843 51
= 236 844
imp 845 83
all 846
all 847
imp 847 83
imp 849 83
all 850
= 844 254
imp 852 83
all 853
imp 854 83
imp 855 83
all 856
+ 236 51
= 5 858
imp 859 83
all 860
imp 861 83
imp 834 862
imp 862 834
imp 864 83
imp 863 865
imp 866 83
all 867
* 0 0
+ 869 1
= 870 0
imp 871 83
all 872
imp 873 83
* 51 51
= 218 875
imp 876 83
all 877
imp 878 83
imp 879 83
imp 874 880
imp 881 83
imp 185 83
imp 883 203
all 884
all 885
* 5 5
s 887
+ 888 1
* 6 6
= 889 890
imp 891 83
all 892
imp 893 83
all 894
+ 887 1
= 896 887
imp 897 83
all 898
imp 899 83
imp 894 83
imp 900 901
imp 902 83
all 903
= 896 17
imp 905 83
all 906
imp 907 83
= 168 890
imp 909 83
all 910
imp 911 83
imp 912 83
imp 908 913
imp 914 83
= 896 344
imp 916 83
all 917
imp 918 83
s 344
+ 920 1
= 921 890
imp 922 83
all 923
imp 924 83
imp 925 83
imp 919 926
imp 927 83
imp 928 83
all 929
imp 930 83
imp 915 931
all 932
all 933
imp 915 83
all 935
imp 936 83
all 937
= 5 51
imp 939 83
+ 224 1
= 941 5
imp 942 83
all 943
imp 944 83
= 59 17
imp 946 83
all 947
imp 948 83
imp 249 83
imp 950 226
imp 949 951
all 952
imp 953 83
imp 945 954
imp 955 83
imp 956 83
imp 186 957
imp 940 958
imp 310 959
all 960
all 961
= 941 17
imp 963 83
all 964
imp 965 83
imp 185 957
imp 966 967
imp 310 968
all 969
all 970
= 432 111
imp 972 83
all 973
imp 974 83
s 145
+ 976 1
= 977 147
imp 978 83
all 979
imp 980 83
imp 107 981
imp 414 982
imp 975 983
all 984
all 985
all 986
all 987
= 7 887
imp 989 83
all 990
imp 991 83
imp 945 992
all 993
imp 915 427
imp 966 995
all 996
all 997
all 995
imp 945 999
all 1000
imp 226 83
imp 1002 83
imp 950 1003
imp 1004 83
imp 1005 83
imp 949 1006
imp 1007 83
imp 1008 83
all 1009
imp 1010 83
imp 957 1011
imp 945 1012
all 1013
= 48 5
imp 1015 83
all 1016
imp 1017 83
imp 1018 190
all 1019
imp 382 83
imp 191 1021
imp 310 1022
all 1023
all 1024
imp 427 83
imp 945 1026
imp 1027 83
imp 1028 83
imp 949 1029
imp 1030 83
imp 1031 83
all 1032
imp 1033 83
imp 957 1034
imp 945 1035
all 1036
* 17 17
+ 1038 1
= 1039 111
imp 1040 83
all 1041
imp 1042 83
= 896 111
imp 1044 83
all 1045
imp 1046 83
= 454 890
imp 1048 83
all 1049
imp 1050 83
imp 1051 83
imp 1047 1052
imp 1053 83
imp 1054 107
imp 1043 1055
all 1056
all 1057
all 1058
all 1055
imp 949 83
imp 1060 1061
imp 945 1062
all 1063
imp 1064 83
imp 945 1065
imp 1066 83
imp 956 1067
imp 1067 956
imp 1069 83
imp 1068 1070
imp 1071 83
all 1072
= 59 111
imp 1074 83
all 1075
imp 1076 83
imp 1077 83
imp 203 1078
imp 945 1079
all 1080
imp 950 514
imp 1077 1082
all 1083
imp 1084 83
imp 966 1085
imp 1086 83
imp 1081 1087
imp 912 1088
imp 966 1089
all 1090
all 1091
= 941 224
imp 1093 83
all 1094
imp 1095 83
= 59 224
imp 1097 83
all 1098
imp 1099 83
= 1 224
imp 950 1101
imp 1100 1102
all 1103
imp 1104 83
imp 1096 1105
imp 1106 83
hyp
spec 841 1 1108
mp 837 1108 1108
intro 1110
intro 1111
mp 840 1109 1112
intro 1113
dne 1114
spec 867 1 1108
mp 864 1108 1108
intro 1117
intro 1118
mp 866 1116 1119
intro 1120
dne 1121
mp 863 1108 1108
intro 1123
intro 1124
mp 866 1116 1125
intro 1126
dne 1127
= 224 51
imp 1129 83
mp 953 1108 1108
intro 1131
intro 1132
mp 955 1108 1133
intro 1134
dne 1135
spec 952 224 1136
spec 267 1 1108
mp 263 1108 1108
intro 1139
intro 1140
mp 266 1138 1141
intro 1142
dne 1143
mp 258 1144 1108
mp 262 1137 1145
= 51 224
= 51 1
imp 1148 83
imp 945 1149
spec 188 51 1108
spec 1150 224 1151
mp 1096 1108 1108
intro 1153
intro 1154
mp 1106 1108 1155
intro 1156
dne 1157
mp 1096 1152 1158
refl 224
law 1160
subst 1101 224 51 1108 1161
mp 1147 1159 1162
intro 1163
mp 1130 1146 1164
subst 1101 224 1 1165 1161
mp 1101 1108 1166
intro 1167
mp 834 1128 1168
mp 862 1122 1169
mp 834 1115 1170
intro 1171
intro 1172
gen 1173
intro 1174
= 8 51
imp 1176 83
all 1177
imp 1178 83
imp 1100 83
imp 1179 1180
imp 945 1181
all 1182
s 224
+ 1184 1
* 224 224
= 1185 1186
imp 1187 83
all 1188
imp 1189 83
= 1185 890
imp 1191 83
all 1192
imp 1193 83
imp 203 1180
imp 945 1195
all 1196
imp 1197 1107
imp 1194 1198
imp 1096 1199
spec 1091 224 1108
spec 1200 51 1201
+ 224 0
= 1203 224
spec 1094 0 1108
= 1203 1
+ 51 51
= 1 1207
= 1207 1
+ 51 0
s 1210
= 1211 192
add0 51
law 1213
refl 1211
law 1215
subst 1212 1210 51 1214 1216
addS 51 0
law 1218
subst 1209 1211 224 1217 1219
refl 1207
law 1221
subst 1208 1207 224 1220 1222
subst 1101 224 1207 1223 1161
+ 1207 0
add0 1207
law 1226
+ 1 0
= 1203 1228
refl 1203
law 1230
subst 1229 224 1207 1223 1231
subst 1206 1225 1207 1227 1232
subst 1206 1207 224 1224 1233
mp 1204 1205 1234
intro 1235
mp 1096 1202 1236
+ 1184 51
= 1238 1186
spec 1188 51 1108
= 1238 1
+ 51 1207
+ 51 1242
= 1 1186
= 1186 1
* 1207 1207
= 1246 1
+ 1207 1207
+ 1207 1
+ 51 218
= 1249 1250
+ 51 5
+ 1252 1
+ 51 8
= 1253 1254
all 1255
spec 23 51 1108
spec 1256 51 1257
spec 1251 1207 1258
* 51 1207
+ 1260 1260
= 1261 1
+ 1207 1260
= 1263 1249
= 1260 1
+ 875 875
= 1266 1
+ 51 875
= 1268 218
spec 56 51 1108
refl 1268
law 1271
subst 1269 875 51 1270 1272
+ 1 875
= 1266 1274
refl 1266
law 1276
subst 1275 875 51 1270 1277
subst 1267 1268 1207 1273 1278
* 51 218
+ 875 55
= 1280 1281
* 51 8
* 51 5
+ 1284 55
= 1283 1285
all 1286
spec 74 51 1108
spec 1287 51 1288
spec 1282 51 1289
subst 1265 1266 1207 1279 1290
refl 1263
law 1292
subst 1264 1260 1207 1291 1293
+ 1 1260
= 1261 1295
refl 1261
law 1297
subst 1296 1260 1207 1291 1298
subst 1262 1263 1248 1294 1299
* 1207 1
+ 55 55
= 1301 1302
* 1252 1
+ 55 59
= 1304 1305
all 1306
spec 80 51 1108
spec 1307 51 1308
spec 1303 1207 1309
subst 1247 1261 1248 1300 1310
subst 1247 1248 1243 1259 1311
* 1207 224
= 1313 1301
refl 1313
law 1315
subst 1314 224 1207 1223 1316
* 1 224
= 1186 1318
refl 1186
law 1320
subst 1319 224 1207 1223 1321
subst 1245 1313 1246 1317 1322
subst 1245 1246 1243 1312 1323
subst 1244 1186 1243 1324 1321
+ 1242 51
= 1326 1
+ 1207 51
+ 51 1328
= 1329 218
spec 1251 51 1258
refl 1329
law 1332
subst 1330 1328 1242 1331 1333
+ 1242 1
+ 51 1249
= 1335 1336
spec 1256 1207 1257
spec 1337 51 1338
subst 1327 1329 1243 1334 1339
+ 1 51
= 1238 1341
= 1184 1
s 1207
= 1 1328
= 1328 1
s 1225
= 1347 192
refl 1347
law 1349
subst 1348 1225 1207 1227 1350
addS 1207 0
law 1352
subst 1346 1347 1344 1351 1353
refl 1328
law 1355
subst 1345 1328 1344 1354 1356
= 1184 192
refl 1184
law 1359
subst 1358 224 1207 1223 1360
subst 1343 1344 1328 1357 1361
subst 1343 1328 1242 1331 1362
refl 1238
law 1364
subst 1342 1184 1242 1363 1365
subst 1241 1326 1243 1340 1366
subst 1241 1243 1186 1325 1367
mp 1239 1240 1368
intro 1369
mp 1190 1237 1370
= 941 51
imp 1372 83
all 1373
imp 1374 83
spec 180 51 1108
imp 107 945
imp 966 1377
all 1378
spec 124 224 1108
spec 1379 1 1380
spec 1378 51 1381
mp 945 1382 1108
mp 1179 1383 1108
mp 1375 1376 1384
intro 1385
intro 1386
intro 1387
gen 1388
mp 1183 1371 1389
mp 1107 1175 1390
intro 1391
= 896 126
imp 1393 83
all 1394
imp 1395 83
= 432 890
imp 1397 83
all 1398
imp 1399 83
imp 1400 83
imp 1396 1401
imp 1402 83
imp 1403 107
all 1404
imp 1405 1078
imp 945 1406
all 1407
imp 1408 83
imp 966 1409
imp 1410 83
imp 1087 1411
imp 1411 1087
imp 1413 83
imp 1412 1414
spec 1072 5 1108
mp 1413 1108 1108
intro 1417
intro 1418
mp 1415 1416 1419
intro 1420
dne 1421
mp 966 1108 1108
= 8 111
imp 1424 83
all 1425
imp 1426 83
= 59 126
imp 1428 83
all 1429
imp 1430 83
imp 1431 83
imp 1427 1432
imp 945 1433
spec 1434 1 1108
mp 945 1435 1108
= 454 5
imp 1437 83
all 1438
imp 1439 83
imp 1440 83
imp 1441 1427
spec 885 5 1108
spec 1442 1 1443
imp 1403 83
all 1445
spec 937 17 1108
= 432 126
imp 1448 83
all 1449
imp 1450 83
spec 180 111 1108
* 344 344
+ 1453 1
= 1454 126
imp 1455 83
all 1456
imp 1457 83
= 432 1453
imp 1459 83
all 1460
imp 1461 83
+ 434 1
* 431 431
= 1463 1464
imp 1465 83
all 1466
imp 1467 83
+ 1464 1
= 1469 5
imp 1470 83
all 1471
imp 1472 83
= 1463 5
imp 1474 83
all 1475
imp 1476 83
imp 1473 1477
imp 1468 1478
s 728
+ 1480 1
= 1481 17
imp 1482 83
all 1483
imp 1484 83
= 1481 5
imp 1486 83
all 1487
imp 1488 83
imp 107 1489
imp 1485 1490
all 1491
* 167 167
spec 124 344 1108
spec 1492 1493 1494
spec 1479 111 1495
mp 1462 1496 1108
= 1454 887
imp 1498 83
all 1499
imp 1500 83
= 1469 1038
imp 1502 83
all 1503
imp 1504 83
= 1039 5
imp 1506 83
all 1507
imp 1508 83
imp 1509 1473
imp 1505 1510
* 434 434
+ 1512 1
= 1513 17
imp 1514 83
all 1515
imp 1516 83
= 1513 5
imp 1518 83
all 1519
imp 1520 83
imp 107 1521
imp 1517 1522
all 1523
* 1 1
spec 124 1493 1108
spec 1524 1525 1526
spec 1511 111 1527
= 432 17
imp 1529 83
all 1530
imp 1531 83
= 432 5
imp 1533 83
all 1534
imp 1535 83
= 1469 69
imp 1537 83
all 1538
imp 1539 83
imp 1536 1540
imp 1532 1541
= 1463 111
imp 1543 83
all 1544
imp 1545 83
* 434 17
+ 1547 1
= 1548 147
imp 1549 83
all 1550
imp 1551 83
imp 107 1552
imp 1546 1553
all 1554
= 1481 111
imp 1556 83
all 1557
imp 1558 83
* 1480 17
+ 1560 1
= 1561 147
imp 1562 83
all 1563
imp 1564 83
imp 107 1565
imp 1559 1566
all 1567
all 1568
spec 156 167 1108
spec 1569 1 1570
spec 1555 167 1571
spec 1542 1 1572
= 454 17
imp 1574 83
all 1575
imp 1576 83
imp 120 1536
imp 975 1578
= 1463 17
imp 1580 83
all 1581
imp 1582 83
imp 107 1477
imp 1583 1584
all 1585
spec 124 167 1108
spec 1586 5 1587
spec 1579 1 1588
mp 1577 1589 1108
= 896 433
imp 1591 83
all 1592
imp 1593 83
= 1463 890
imp 1595 83
all 1596
imp 1597 83
imp 1598 83
imp 1594 1599
imp 1600 83
imp 1601 120
spec 1602 1 1108
mp 1403 1603 1108
mp 107 1590 1604
mp 1440 1573 1605
mp 1440 1606 1605
mp 1501 1528 1607
mp 1396 1108 1108
intro 1609
intro 1610
mp 1402 1108 1611
intro 1612
dne 1613
mp 1396 1608 1614
mp 1458 1497 1615
mp 1451 1452 1616
mp 83 1108 1617
intro 1618
gen 1619
mp 1446 1447 1620
intro 1621
dne 1622
intro 1623
mp 883 1444 1624
mp 203 1436 1625
mp 1077 1626 1108
intro 1627
intro 1628
intro 1629
gen 1630
mp 1408 1423 1631
intro 1632
mp 1411 1422 1633
intro 1634
intro 1635
intro 1636
gen 1637
gen 1638
mp 1092 1392 1639
intro 1640
mp 945 1108 1108
intro 1642
intro 1643
mp 955 1108 1644
intro 1645
dne 1646
mp 945 1108 1647
imp 1054 83
all 1649
spec 937 5 1108
= 941 111
imp 1652 83
all 1653
imp 1654 83
imp 950 487
imp 1431 1656
all 1657
imp 1658 83
imp 1655 1659
imp 1660 83
imp 1440 957
imp 1655 1662
imp 287 1663
spec 970 5 1108
spec 1664 17 1665
mp 788 1666 1108
mp 966 1667 1108
= 454 167
imp 1669 83
all 1670
imp 1671 83
imp 185 1440
imp 1672 1673
imp 107 1536
imp 1532 1675
all 1676
spec 124 6 1108
spec 1677 192 1678
spec 1674 17 1679
= 454 6
imp 1681 83
all 1682
imp 1683 83
imp 120 1684
spec 174 5 1108
spec 1685 1 1686
imp 1403 120
spec 1688 1 1108
mp 1054 1689 1108
mp 107 1687 1690
mp 172 1680 1691
imp 1403 391
spec 1000 17 1108
mp 1655 1108 1108
intro 1695
intro 1696
mp 1660 1108 1697
intro 1698
dne 1699
mp 1655 1694 1700
spec 1693 1 1701
mp 1054 1702 1108
mp 366 1692 1703
mp 636 1668 1704
mp 1661 1705 1108
mp 83 1108 1706
intro 1707
gen 1708
mp 1650 1651 1709
intro 1710
dne 1711
intro 1712
intro 1713
intro 1714
gen 1715
mp 1064 1648 1716
intro 1717
intro 1718
mp 1068 1108 1719
spec 1036 1 1108
mp 945 1721 1108
mp 957 1722 1108
imp 1601 107
all 1724
imp 1725 1432
imp 945 1726
spec 1727 1 1108
imp 1149 945
imp 341 1729
spec 209 51 1108
spec 1730 1 1731
= 0 1
imp 1733 83
imp 1734 341
imp 96 1735
spec 209 0 1108
spec 1736 1 1737
spec 96 1 1108
mp 96 1738 1739
imp 381 83
spec 1024 1 1108
spec 1023 17 1742
= 64 17
spec 1075 5 1108
* 5 17
= 1746 1
= 1 69
* 1 17
= 70 1749
spec 66 5 1108
spec 1750 1 1751
refl 59
law 1753
subst 1748 59 64 1752 1754
subst 1747 59 17 1108 1755
mp 1744 1745 1756
intro 1757
mp 1077 1743 1758
= 0 17
imp 341 1734
spec 188 0 1108
spec 1761 17 1762
imp 945 341
imp 231 1764
imp 107 341
imp 414 1766
all 1767
spec 124 51 1108
spec 1768 224 1769
spec 1765 17 1770
spec 101 51 1108
mp 231 1771 1772
mp 1655 1773 1108
mp 387 1763 1774
refl 17
law 1776
subst 487 17 0 1108 1777
mp 1760 1775 1778
intro 1779
mp 1741 1759 1780
refl 0
law 1782
subst 190 0 1 1108 1783
mp 190 1781 1784
intro 1785
mp 1734 1740 1786
mp 341 1732 1787
= 5 17
imp 1440 476
spec 188 5 1108
spec 1790 17 1791
mp 636 1792 1108
= 70 17
refl 1
law 1795
subst 226 1 51 1108 1796
spec 53 5 1108
subst 1794 51 1 1797 1798
subst 1748 59 5 1799 1754
subst 475 59 17 1108 1800
mp 1789 1793 1801
intro 1802
refl 51
law 1804
subst 249 51 1 1108 1805
mp 249 1803 1806
intro 1807
mp 1149 1788 1808
mp 945 1728 1809
= 1039 126
imp 1811 83
all 1812
imp 1813 83
* 111 111
+ 1815 1
= 1816 433
imp 1817 83
all 1818
imp 1819 83
imp 1820 1602
= 1039 728
imp 1822 83
all 1823
imp 1824 83
= 896 728
imp 1826 83
all 1827
imp 1828 83
= 1481 890
imp 1830 83
all 1831
imp 1832 83
imp 1833 83
imp 1829 1834
imp 1835 83
imp 1836 107
imp 1825 1837
all 1838
spec 1058 111 1108
spec 1839 5 1840
spec 1821 1 1841
all 395
imp 1843 83
= 1039 392
imp 1845 83
all 1846
imp 1847 83
= 1816 459
imp 1849 83
all 1850
imp 1851 83
+ 459 1
= 1853 5
imp 1854 83
all 1855
imp 1856 83
= 1816 5
imp 1858 83
all 1859
imp 1860 83
imp 1857 1861
imp 1852 1862
* 126 126
+ 1864 1
= 1865 17
imp 1866 83
all 1867
imp 1868 83
= 1865 5
imp 1870 83
all 1871
imp 1872 83
imp 107 1873
imp 1869 1874
all 1875
spec 124 887 1108
spec 1876 69 1877
spec 1863 111 1878
= 25 17
imp 1880 83
all 1881
imp 1882 83
= 25 111
imp 1884 83
all 1885
imp 1886 83
= 112 126
imp 1888 83
all 1889
imp 1890 83
= 1816 314
imp 1892 83
all 1893
imp 1894 83
imp 120 1895
imp 1891 1896
= 127 433
imp 1898 83
all 1899
imp 1900 83
= 146 562
imp 1902 83
all 1903
imp 1904 83
imp 107 1905
imp 1901 1906
all 1907
+ 433 1
= 1909 111
imp 1910 83
all 1911
imp 1912 83
* 433 17
+ 1914 1
= 1915 147
imp 1916 83
all 1917
imp 1918 83
imp 107 1919
imp 1913 1920
all 1921
all 1922
spec 156 5 1108
spec 1923 17 1924
spec 1908 5 1925
spec 1897 5 1926
imp 116 83
= 127 5
imp 1929 83
all 1930
imp 1931 83
imp 1932 83
= 8 126
imp 1934 83
all 1935
imp 1936 83
imp 1933 1937
spec 205 17 1108
spec 1938 5 1939
mp 1928 1940 1108
mp 1887 1927 1941
spec 91 5 1108
mp 1883 1942 1943
mp 1848 1879 1944
= 69 111
= 392 1
imp 1947 1857
spec 109 69 1108
spec 1948 111 1949
mp 1946 1950 1108
mp 1844 1945 1951
mp 1814 1842 1952
mp 1403 1953 1108
intro 1954
gen 1955
mp 1405 1810 1956
mp 1077 1957 1758
mp 83 1108 1958
intro 1959
all 1688
spec 1727 5 1108
mp 966 1962 1108
= 1816 126
imp 1964 83
all 1965
imp 1966 83
= 1865 433
imp 1968 83
all 1969
imp 1970 83
imp 1601 1932
imp 1971 1972
spec 1839 17 1840
spec 1973 1 1974
= 1816 392
imp 1976 83
all 1977
imp 1978 83
= 1865 459
imp 1980 83
all 1981
imp 1982 83
imp 1857 1873
imp 1983 1984
* 433 433
+ 1986 1
= 1987 17
imp 1988 83
all 1989
imp 1990 83
= 1987 5
imp 1992 83
all 1993
imp 1994 83
imp 107 1995
imp 1991 1996
all 1997
spec 124 1038 1108
spec 1998 69 1999
spec 1985 111 2000
= 112 111
imp 2002 83
all 2003
imp 2004 83
= 127 126
imp 2006 83
all 2007
imp 2008 83
= 1865 314
imp 2010 83
all 2011
imp 2012 83
imp 1932 2013
imp 2009 2014
= 1909 433
imp 2016 83
all 2017
imp 2018 83
= 1915 562
imp 2020 83
all 2021
imp 2022 83
imp 107 2023
imp 2019 2024
all 2025
+ 728 1
= 2027 111
imp 2028 83
all 2029
imp 2030 83
* 728 17
+ 2032 1
= 2033 147
imp 2034 83
all 2035
imp 2036 83
imp 107 2037
imp 2031 2038
all 2039
all 2040
spec 156 17 1108
spec 2041 17 2042
spec 2026 17 2043
spec 2015 5 2044
spec 91 17 1108
mp 2005 2045 2046
mp 116 2047 1108
mp 1979 2001 2048
mp 1844 2049 1951
mp 1967 1975 2050
mp 1403 2051 1108
intro 2052
gen 2053
mp 1961 1963 2054
mp 788 2055 1108
mp 83 1108 2056
intro 2057
mp 199 1960 2058
intro 2059
dne 2060
mp 83 1108 2061
intro 2062
gen 2063
mp 948 1108 2064
intro 2065
dne 2066
intro 2067
mp 427 1108 1108
intro 2069
intro 2070
mp 1027 1108 2071
intro 2072
dne 2073
mp 427 2068 2074
intro 2075
mp 1027 1108 1644
intro 2077
dne 2078
mp 945 2076 2079
intro 2080
mp 1028 1108 1108
intro 2082
intro 2083
mp 1030 1108 2084
intro 2085
dne 2086
mp 1028 2081 2087
intro 2088
mp 949 1108 1108
intro 2090
intro 2091
mp 1030 1108 2092
intro 2093
dne 2094
mp 949 2089 2095
intro 2096
mp 1031 2097 1108
mp 83 1108 2098
intro 2099
gen 2100
mp 1033 1723 2101
intro 2102
dne 2103
intro 2104
dne 2105
intro 2106
mp 1064 1108 1108
intro 2108
intro 2109
mp 1066 1108 2110
intro 2111
dne 2112
mp 1064 2107 2113
intro 2114
mp 1066 1108 1644
intro 2116
dne 2117
mp 945 2115 2118
intro 2119
mp 1067 2120 1108
intro 2121
mp 1069 1720 2122
intro 2123
gen 2124
mp 1073 1641 2125
intro 2126
spec 885 1 1108
spec 884 5 2128
= 454 111
imp 2130 83
all 2131
imp 2132 83
spec 180 17 1108
+ 890 1
= 2135 111
imp 2136 83
all 2137
imp 2138 83
= 432 1493
imp 2140 83
all 2141
imp 2142 83
+ 1493 1
= 2144 5
imp 2145 83
all 2146
imp 2147 83
imp 2148 1536
imp 2143 2149
* 192 192
spec 1586 2151 1587
spec 2150 17 2152
mp 1051 1108 1108
intro 2154
intro 2155
mp 1053 1108 2156
intro 2157
dne 2158
mp 1051 2153 2159
= 2135 1038
imp 2161 83
all 2162
imp 2163 83
= 2144 1815
imp 2165 83
all 2166
imp 2167 83
imp 1861 2148
imp 2168 2169
= 1454 17
imp 2171 83
all 2172
imp 2173 83
= 1454 5
imp 2175 83
all 2176
imp 2177 83
imp 107 2178
imp 2174 2179
all 2180
spec 124 2151 1108
spec 2181 887 2182
spec 2170 17 2183
= 2144 147
imp 2185 83
all 2186
imp 2187 83
imp 185 2188
imp 636 2189
= 454 126
imp 2191 83
all 2192
imp 2193 83
* 344 17
+ 2195 1
= 2196 314
imp 2197 83
all 2198
imp 2199 83
imp 107 2200
imp 2194 2201
all 2202
* 431 17
+ 2204 1
= 2205 147
imp 2206 83
all 2207
imp 2208 83
imp 107 2209
imp 975 2210
all 2211
all 2212
spec 156 192 1108
spec 2213 5 2214
spec 2203 192 2215
spec 2190 5 2216
mp 427 2217 1108
mp 427 2218 1108
mp 2164 2184 2219
mp 1043 2220 1108
mp 2139 2160 2221
mp 2133 2134 2222
intro 2223
mp 1026 2129 2224
intro 2225
intro 2226
gen 2227
gen 2228
gen 2229
mp 1059 2127 2230
intro 2231
spec 1013 1 1108
mp 945 2233 1108
mp 957 2234 1108
imp 366 83
imp 945 2236
imp 2237 83
imp 2238 83
imp 1077 2239
imp 2240 83
imp 2241 83
all 2242
imp 2243 83
spec 2242 1 1108
spec 1023 5 1742
mp 949 2246 1108
= 0 5
spec 1761 5 1762
spec 1765 5 1770
mp 231 2250 1772
mp 966 2251 1108
mp 414 2249 2252
refl 5
law 2254
subst 514 5 0 1108 2255
mp 2248 2253 2256
intro 2257
mp 1021 2247 2258
mp 190 2259 1784
intro 2260
mp 1734 1740 2261
mp 341 1732 2262
mp 249 1108 1806
intro 2264
mp 1149 2263 2265
mp 945 1108 2266
spec 209 1 1108
spec 208 5 2268
spec 559 1 1108
spec 558 5 2270
mp 949 2271 1108
mp 1021 2272 2258
mp 203 2269 2273
mp 1002 2274 1108
mp 427 2267 2275
intro 2276
mp 1028 2090 2277
intro 2278
mp 1031 2245 2279
intro 2280
intro 2281
mp 1002 1108 1108
intro 2283
intro 2284
mp 1004 1108 2285
intro 2286
dne 2287
mp 1002 2282 2288
intro 2289
mp 950 1108 1108
intro 2291
intro 2292
mp 1004 1108 2293
intro 2294
dne 2295
mp 950 2290 2296
intro 2297
mp 1005 1108 1108
intro 2299
intro 2300
mp 1007 1108 2301
intro 2302
dne 2303
mp 1005 2298 2304
intro 2305
mp 1007 1108 2092
intro 2307
dne 2308
mp 949 2306 2309
intro 2310
mp 1008 2311 1108
mp 2244 1108 2312
intro 2313
gen 2314
mp 1010 2235 2315
intro 2316
dne 2317
intro 2318
intro 2319
gen 2320
mp 1037 2232 2321
intro 2322
spec 1019 1 1108
subst 949 5 0 1108 1108
mp 1018 2324 2325
mp 190 1108 2326
intro 2327
intro 2328
intro 2329
gen 2330
gen 2331
mp 1025 2323 2332
intro 2333
spec 49 1 1108
= 1 675
refl 48
law 2337
subst 2336 48 5 1108 2338
subst 475 48 0 2335 2339
mp 382 1108 2340
intro 2341
gen 2342
mp 1017 1108 2343
intro 2344
dne 2345
intro 2346
gen 2347
mp 1020 2334 2348
intro 2349
imp 514 83
imp 2351 83
imp 950 2352
imp 2353 83
imp 2354 83
imp 1077 2355
imp 2356 83
imp 2357 83
all 2358
imp 2359 83
spec 2358 1 1108
mp 1002 2291 1108
intro 2362
mp 1005 2090 2363
intro 2364
mp 1008 2361 2365
intro 2366
mp 2360 1108 2367
intro 2368
dne 2369
intro 2370
intro 2371
gen 2372
mp 953 1642 2373
intro 2374
mp 956 1108 2375
intro 2376
dne 2377
intro 2378
intro 2379
gen 2380
mp 1014 2350 2381
intro 2382
imp 1054 366
imp 1655 2384
spec 997 5 1108
spec 2385 1 2386
mp 966 2387 1108
mp 915 2388 1108
intro 2389
gen 2390
intro 2391
gen 2392
mp 1001 2383 2393
intro 2394
imp 120 83
imp 2396 366
spec 429 5 1108
spec 2397 1 2398
= 168 17
imp 2400 83
all 2401
imp 2402 83
spec 180 5 1108
= 1039 17
imp 2405 83
all 2406
imp 2407 83
= 168 1038
imp 2409 83
all 2410
imp 2411 83
= 454 1815
imp 2413 83
all 2414
imp 2415 83
imp 1861 1440
imp 2416 2417
spec 1677 887 1678
spec 2418 5 2419
spec 993 5 1108
mp 966 2421 1108
mp 2412 2420 2422
= 1039 887
imp 2424 83
all 2425
imp 2426 83
= 1816 1038
imp 2428 83
all 2429
imp 2430 83
imp 1509 1861
imp 2431 2432
spec 1876 1525 1877
spec 2433 5 2434
= 1816 69
imp 2436 83
all 2437
imp 2438 83
imp 120 2439
imp 116 2440
spec 1923 1 1924
spec 154 5 2442
spec 2441 1 2443
mp 107 2444 1108
mp 107 2445 1108
mp 2427 2435 2446
mp 908 1108 1108
intro 2448
intro 2449
mp 914 1108 2450
intro 2451
dne 2452
mp 908 2447 2453
mp 2408 2423 2454
mp 2403 2404 2455
intro 2456
mp 199 2399 2457
intro 2458
intro 2459
gen 2460
gen 2461
mp 998 2395 2462
intro 2463
s 1284
+ 2465 1
= 2466 887
imp 2467 83
all 2468
imp 2469 83
= 7 2465
imp 2471 83
all 2472
imp 2473 83
* 51 17
s 2475
= 168 2476
imp 2477 83
all 2478
imp 2479 83
+ 2476 1
= 2481 5
imp 2482 83
all 2483
imp 2484 83
imp 2485 185
imp 2480 2486
imp 107 1440
imp 1577 2488
all 2489
s 55
spec 124 192 1108
spec 2490 2491 2492
spec 2487 1525 2493
= 192 2491
= 6 1
imp 2496 185
spec 109 192 1108
spec 2497 2491 2498
= 1 2465
= 2465 1
spec 15 1 1108
spec 14 51 2502
+ 5 51
= 1 2504
= 2504 1
s 1228
+ 5 0
s 2508
= 2509 192
add0 1
law 2511
refl 2507
law 2513
subst 2510 1228 1 2512 2514
addS 1 0
law 2516
subst 2506 2507 192 2515 2517
refl 1341
law 2519
subst 2505 1341 192 2518 2520
= 2465 192
spec 56 1 1108
refl 2491
law 2524
subst 2522 55 1 2523 2525
subst 2501 192 1341 2521 2526
subst 2501 1341 218 2503 2527
subst 2500 2491 218 2528 2525
subst 2496 1341 218 2503 2521
subst 2496 218 2491 2529 2530
mp 2495 2499 2531
mp 2474 2494 2532
= 2481 1038
imp 2534 83
all 2535
imp 2536 83
imp 1509 2485
imp 2537 2538
* 51 111
s 2540
+ 2541 1
= 2542 17
imp 2543 83
all 2544
imp 2545 83
= 2542 5
imp 2547 83
all 2548
imp 2549 83
imp 107 2550
imp 2546 2551
all 2552
spec 124 2491 1108
spec 2553 1525 2554
spec 2539 1525 2555
= 2481 69
imp 2557 83
all 2558
imp 2559 83
imp 107 2560
imp 414 2561
imp 966 2562
= 2481 147
imp 2564 83
all 2565
imp 2566 83
imp 107 2567
imp 414 2568
imp 1655 2569
all 2570
all 2571
spec 987 51 1108
spec 2572 1 2573
spec 2571 1 2574
spec 2563 1 2575
mp 945 2576 1108
spec 1765 1 1770
mp 231 2578 1772
mp 945 2579 1108
mp 341 2577 2580
spec 91 1 1108
mp 91 2581 2582
mp 2470 2556 2583
= 1525 1525
= 887 1
imp 2586 1509
spec 109 1525 1108
spec 2587 1525 2588
refl 1525
law 2590
mp 2585 2589 2591
mp 900 2584 2592
mp 2470 2533 2593
intro 2594
gen 2595
mp 994 2464 2596
intro 2597
= 977 2204
imp 2599 83
all 2600
imp 2601 83
* 433 111
s 2603
+ 2604 1
* 434 111
= 2605 2606
imp 2607 83
all 2608
imp 2609 83
+ 2606 1
= 2611 5
imp 2612 83
all 2613
imp 2614 83
= 2605 5
imp 2616 83
all 2617
imp 2618 83
imp 2615 2619
imp 2610 2620
* 728 126
s 2622
+ 2623 1
= 2624 17
imp 2625 83
all 2626
imp 2627 83
= 2624 5
imp 2629 83
all 2630
imp 2631 83
imp 107 2632
imp 2628 2633
all 2634
* 344 5
s 147
spec 124 2637 1108
spec 2635 2636 2638
spec 2621 70 2639
+ 145 51
+ 2641 1
= 2642 2204
imp 2643 83
all 2644
imp 2645 83
= 977 2641
imp 2647 83
all 2648
imp 2649 83
+ 2603 51
= 2605 2651
imp 2652 83
all 2653
imp 2654 83
+ 2651 1
= 2656 5
imp 2657 83
all 2658
imp 2659 83
imp 2660 2619
imp 2655 2661
+ 147 51
spec 2635 2663 2638
spec 2662 2636 2664
= 2637 2663
= 976 1
imp 2667 2619
spec 109 2637 1108
spec 2668 2663 2669
* 5 111
+ 51 2671
= 1 2641
= 2641 1
+ 2671 51
* 17 126
+ 2676 1
+ 1 2676
= 2677 2678
spec 15 2671 1108
spec 2679 51 2680
= 2641 1341
* 1 126
= 316 2683
spec 66 111 1108
spec 2684 5 2685
refl 2663
law 2687
subst 2682 147 2671 2686 2688
subst 2674 2675 2672 2681 2689
subst 2673 2663 2672 2690 2688
s 2671
+ 2676 51
= 1 2693
= 2693 1
+ 2671 0
s 2696
+ 2676 0
s 2698
= 2699 192
add0 2671
law 2701
refl 2697
law 2703
subst 2700 2696 2671 2702 2704
addS 2671 0
law 2706
subst 2695 2697 2692 2705 2707
refl 2675
law 2709
subst 2694 2675 2692 2708 2710
= 976 192
refl 2637
law 2713
subst 2712 147 2671 2686 2714
subst 2667 2692 2675 2711 2715
subst 2667 2675 2672 2681 2716
subst 2667 2672 2663 2691 2717
mp 2666 2670 2718
mp 2650 2665 2719
+ 145 17
+ 2721 1
= 2722 2204
imp 2723 83
all 2724
imp 2725 83
= 2642 2721
imp 2727 83
all 2728
imp 2729 83
+ 2603 111
= 2656 2731
imp 2732 83
all 2733
imp 2734 83
+ 2731 1
= 2736 5
imp 2737 83
all 2738
imp 2739 83
imp 2740 2660
imp 2735 2741
+ 2622 51
+ 2743 1
= 2744 17
imp 2745 83
all 2746
imp 2747 83
= 2744 5
imp 2749 83
all 2750
imp 2751 83
imp 107 2752
imp 2748 2753
all 2754
+ 147 5
spec 124 2663 1108
spec 2755 2756 2757
spec 2742 2636 2758
= 146 145
imp 2760 83
all 2761
imp 2762 83
+ 2603 1
= 2764 2603
imp 2765 83
all 2766
imp 2767 83
+ 2603 5
= 2656 2769
imp 2770 83
all 2771
imp 2772 83
imp 341 2773
imp 2768 2774
+ 2622 1
= 2776 2622
imp 2777 83
all 2778
imp 2779 83
+ 2622 17
+ 2781 1
+ 2622 5
= 2782 2783
imp 2784 83
all 2785
imp 2786 83
imp 107 2787
imp 2780 2788
all 2789
v n7
* 2791 433
+ 2792 1
= 2793 111
imp 2794 83
all 2795
imp 2796 83
+ 2792 17
+ 2798 1
= 2799 134
imp 2800 83
all 2801
imp 2802 83
imp 107 2803
imp 2797 2804
all 2805
all 2806
spec 143 147 1108
spec 2807 147 2808
spec 2790 51 2809
spec 2775 5 2810
spec 91 147 1108
mp 2763 2811 2812
mp 414 2813 1108
mp 2730 2759 2814
= 2756 2636
= 2721 1
imp 2817 2740
spec 109 2756 1108
spec 2818 2636 2819
+ 5 2671
= 1 2204
= 2204 1
+ 51 111
* 2824 5
+ 51 126
* 2826 17
= 2827 1
+ 1284 147
+ 2475 145
= 2830 1
+ 5 147
+ 17 145
= 2833 25
refl 2832
law 2835
subst 2834 147 2671 2686 2836
+ 1 145
= 2830 2838
spec 56 5 1108
refl 2829
law 2841
subst 2839 1284 5 2840 2842
subst 2831 2832 2821 2837 2843
* 2826 1
+ 55 316
= 2845 2846
spec 1307 111 1308
spec 2847 5 2848
subst 2828 2829 2821 2844 2849
= 2204 1749
= 431 1
+ 111 51
+ 1 126
= 127 2854
spec 15 111 1108
spec 2855 51 2856
+ 126 51
= 1 2858
= 2858 1
+ 111 0
s 2861
+ 126 0
s 2863
= 2864 192
add0 111
law 2866
refl 2862
law 2868
subst 2865 2861 111 2867 2869
addS 111 0
law 2871
subst 2860 2862 344 2870 2872
refl 2853
law 2874
subst 2859 2853 344 2873 2875
subst 2852 2853 2824 2857 2876
refl 2636
law 2878
subst 2851 344 2824 2877 2879
subst 2823 2825 2821 2850 2880
subst 2822 2636 2821 2881 2879
+ 2671 5
spec 2679 5 2680
= 2721 42
refl 2756
law 2886
subst 2885 147 2671 2686 2887
subst 2817 2883 2821 2884 2888
subst 2817 2821 2636 2882 2889
mp 2816 2820 2890
mp 2726 2815 2891
mp 2646 2720 2892
mp 2602 2640 2893
= 1463 126
imp 2895 83
all 2896
imp 2897 83
= 2611 314
imp 2899 83
all 2900
imp 2901 83
imp 120 2902
imp 2898 2903
= 1481 433
imp 2905 83
all 2906
imp 2907 83
= 1561 562
imp 2909 83
all 2910
imp 2911 83
imp 107 2912
imp 2908 2913
all 2914
s 2791
+ 2916 1
= 2917 111
imp 2918 83
all 2919
imp 2920 83
* 2916 17
+ 2922 1
= 2923 147
imp 2924 83
all 2925
imp 2926 83
imp 107 2927
imp 2921 2928
all 2929
all 2930
spec 156 344 1108
spec 2931 17 2932
spec 2915 5 2933
spec 2904 1 2934
mp 975 2935 1108
mp 107 2936 1108
mp 2209 2894 2937
intro 2938
intro 2939
intro 2940
gen 2941
gen 2942
gen 2943
gen 2944
mp 988 2598 2945
intro 2946
= 17 51
imp 2948 83
imp 476 957
imp 2949 2950
imp 287 2951
spec 961 5 1108
spec 2952 1 2953
mp 310 2954 1108
= 51 5
spec 1150 5 1151
mp 966 2957 1108
subst 514 5 51 1108 2255
mp 2956 2958 2959
intro 2960
mp 940 2955 2961
spec 1790 1 1791
mp 185 2963 1108
mp 186 2962 2964
intro 2965
intro 2966
intro 2967
gen 2968
gen 2969
mp 971 2947 2970
intro 2971
spec 952 5 1136
mp 310 2973 1108
mp 940 2974 1108
mp 103 1108 2975
intro 2976
intro 2977
intro 2978
intro 2979
gen 2980
gen 2981
mp 962 2972 2982
intro 2983
= 896 167
imp 2985 83
all 2986
imp 2987 83
s 167
+ 2989 1
= 2990 890
imp 2991 83
all 2992
imp 2993 83
imp 2994 83
imp 2988 2995
imp 2996 83
imp 2997 83
all 2998
imp 2999 83
imp 937 3000
all 3001
= 896 0
imp 3003 83
all 3004
imp 3005 83
= 218 890
imp 3007 83
all 3008
imp 3009 83
imp 3010 83
imp 3006 3011
imp 3012 83
imp 3013 83
all 3014
imp 3015 83
ind 937
spec 3014 0 1108
mp 882 3018 1108
intro 3019
mp 3016 3017 3020
= 896 431
imp 3022 83
all 3023
imp 3024 83
s 431
+ 3026 1
= 3027 890
imp 3028 83
all 3029
imp 3030 83
imp 3031 83
imp 3025 3032
imp 3033 83
imp 3034 83
all 3035
imp 3036 83
imp 1054 3037
spec 933 5 1108
spec 3038 1 3039
mp 915 3040 1108
mp 931 1108 3041
intro 3042
gen 3043
mp 936 1108 3044
intro 3045
dne 3046
intro 3047
gen 3048
mp 3002 3021 3049
mp 938 2984 3050
intro 3051
= 2135 167
imp 3053 83
all 3054
imp 3055 83
s 6
* 3057 3057
= 2990 3058
imp 3059 83
all 3060
imp 3061 83
imp 3062 83
imp 3056 3063
imp 3064 83
spec 929 192 1108
* 2989 2989
= 7 3067
imp 3068 83
all 3069
imp 3070 83
imp 3071 83
imp 2148 3072
imp 3073 83
= 8 1493
imp 3075 83
all 3076
imp 3077 83
= 890 1
imp 3078 3079
imp 2148 3080
spec 213 2151 1108
spec 3081 6 3082
= 921 5
imp 3084 83
all 3085
imp 3086 83
imp 3087 83
= 8 344
imp 3089 83
all 3090
imp 3091 83
imp 3088 3092
spec 885 6 1108
spec 3093 2151 3094
mp 2995 3095 1108
mp 3056 3083 3096
mp 912 1108 1108
intro 3098
intro 3099
mp 914 1108 3100
intro 3101
dne 3102
mp 912 3097 3103
spec 903 192 1108
subst 3074 2151 6 3104 3105
mp 3065 3066 3106
intro 3107
mp 931 1108 3108
intro 3109
spec 929 1 1108
= 25 167
imp 3112 83
all 3113
imp 3114 83
imp 120 1509
imp 1043 3116
= 1816 17
imp 3118 83
all 3119
imp 3120 83
imp 107 1861
imp 3121 3122
all 3123
spec 124 1525 1108
spec 3124 5 3125
spec 3117 6 3126
mp 908 3127 2453
spec 101 5 1108
mp 3115 3128 3129
mp 2988 1108 3130
mp 2994 3131 1108
intro 3132
mp 2997 3111 3133
intro 3134
mp 931 1108 3135
intro 3136
mp 2995 3110 3137
intro 3138
dne 3139
intro 3140
gen 3141
gen 3142
mp 934 3052 3143
intro 3144
spec 91 1525 1108
mp 900 1108 3146
spec 894 1 1108
mp 894 3147 3148
intro 3149
gen 3150
mp 904 3145 3151
intro 3152
s 1525
+ 3154 254
= 3155 2151
spec 892 254 1108
+ 5 5
+ 888 3158
= 3159 1
+ 1 1525
+ 1 3161
+ 51 3162
= 1 890
* 218 218
* 1252 1252
= 3166 1
+ 218 3161
spec 1256 1 1257
spec 1255 3161 3169
* 1 218
+ 1280 3171
* 51 1252
* 5 1252
+ 3173 3174
= 3175 1
+ 218 3171
+ 1252 3174
= 3178 1253
= 3174 1
+ 52 1525
* 5 51
+ 3182 887
+ 1 887
= 3183 3184
spec 53 1 1108
refl 3181
law 3187
subst 3185 52 1 3186 3188
* 5 218
+ 3182 59
= 3190 3191
spec 74 1 1108
spec 73 51 3193
spec 3192 1 3194
subst 3180 3181 3161 3189 3195
refl 3177
law 3197
subst 3179 3171 3161 3196 3198
+ 1 3174
= 3175 3200
= 3173 1
+ 875 1284
= 3203 1
+ 51 55
+ 51 1284
= 3206 218
refl 3205
law 3208
subst 3207 55 1 2523 3209
+ 1 1284
= 3203 3211
refl 1281
law 3213
subst 3212 875 51 1270 3214
subst 3204 3205 218 3210 3215
spec 1282 1 1289
subst 3202 1281 218 3216 3217
refl 3172
law 3219
subst 3201 1280 218 3218 3220
subst 3176 3177 3168 3199 3221
spec 1307 1 1308
spec 1306 218 3223
subst 3167 3172 3168 3222 3224
subst 3167 3168 3163 3170 3225
* 218 192
* 1252 6
= 3228 1304
refl 3227
law 3230
subst 3229 192 218 2530 3231
* 1 6
= 890 3233
refl 2151
law 3235
subst 3234 192 218 2530 3236
subst 3079 3227 3165 3232 3237
subst 3079 3165 3163 3226 3238
subst 3164 2151 3163 3239 3236
+ 51 1525
+ 3241 254
+ 51 887
+ 3243 3158
= 3244 1
+ 1525 254
+ 51 3246
+ 887 3158
+ 51 3248
= 3249 218
= 3248 1
+ 1525 1
+ 1 3252
+ 887 5
+ 5 3254
= 3255 8
= 896 3184
spec 15 1525 1108
spec 3257 1 3258
refl 3253
law 3260
subst 3256 3252 3161 3259 3261
+ 887 8
+ 5 896
= 3263 3264
+ 1038 8
+ 5 1039
= 3266 3267
all 3268
spec 34 1525 1108
spec 3269 1 3270
spec 3265 1 3271
subst 3251 3253 3162 3262 3272
refl 3247
law 3274
subst 3250 3246 3162 3273 3275
+ 3243 1
+ 51 896
= 3277 3278
spec 1256 1525 1257
spec 3279 254 3280
subst 3245 3247 3163 3276 3281
+ 1 3158
= 3159 3283
= 888 1
+ 1525 51
spec 3257 51 3258
+ 887 51
= 1 3288
= 3288 1
+ 1525 0
s 3291
+ 887 0
s 3293
= 3294 192
add0 1525
law 3296
refl 3292
law 3298
subst 3295 3291 1525 3297 3299
addS 1525 0
law 3301
subst 3290 3292 3154 3300 3302
refl 3286
law 3304
subst 3289 3286 3154 3303 3305
subst 3285 3286 3241 3287 3306
refl 3155
law 3308
subst 3284 3154 3241 3307 3309
subst 3160 3242 3163 3282 3310
subst 3160 3163 2151 3240 3311
mp 3156 3157 3312
intro 3313
gen 3314
mp 895 3153 3315
intro 3316
imp 203 83
spec 429 1 1108
spec 428 5 3319
mp 3318 3320 1108
mp 185 1108 3321
intro 3322
dne 3323
intro 3324
gen 3325
gen 3326
mp 886 3317 3327
intro 3328
+ 869 0
= 3330 0
spec 872 0 1108
= 3330 1
+ 0 0
add0 0
law 3335
= 3330 1228
mul0 0
law 3338
refl 3330
law 3340
subst 3337 869 0 3339 3341
subst 3333 3334 0 3336 3342
mp 3331 3332 3343
intro 3344
mp 874 1108 3345
= 1210 875
spec 877 0 1108
= 1210 1
= 1 875
refl 875
law 3351
subst 3350 875 51 1270 3352
subst 3349 51 875 3353 1214
mp 3347 3348 3354
intro 3355
mp 879 3346 3356
intro 3357
mp 882 3329 3358
intro 3359
imp 225 190
+ 843 1
= 3362 17
imp 3363 83
imp 235 3364
imp 3365 83
imp 3366 83
all 3367
imp 3368 83
imp 231 3369
imp 3370 83
imp 3361 3371
imp 3372 83
imp 3373 83
all 3374
spec 422 1 1108
spec 421 224 3376
= 17 858
imp 3378 83
all 3379
imp 3380 83
imp 225 514
= 237 111
imp 3383 83
all 3384
imp 3385 83
imp 3386 83
imp 235 3387
imp 3388 83
imp 231 3389
imp 3390 83
imp 3382 3391
imp 3392 83
imp 3393 83
all 3394
imp 818 83
all 3396
imp 3397 83
spec 548 5 1108
spec 3398 224 3399
= 111 858
imp 3401 83
all 3402
imp 3403 83
= 17 844
spec 3402 5 1108
* 224 17
+ 3407 51
= 1 3408
= 3408 1
imp 225 382
+ 3407 1
= 3412 111
imp 3413 83
imp 235 3414
imp 3415 83
imp 3416 83
all 3417
imp 3418 83
imp 231 3419
imp 3420 83
imp 3411 3421
imp 3422 83
imp 225 381
* 224 111
+ 3425 1
= 3426 126
imp 3427 83
imp 235 3428
imp 3429 83
imp 3430 83
all 3431
imp 3432 83
imp 231 3433
imp 3434 83
imp 3424 3435
imp 3436 83
imp 225 487
= 237 126
imp 3439 83
all 3440
imp 3441 83
imp 3442 83
imp 235 3443
imp 3444 83
imp 231 3445
imp 3446 83
imp 3438 3447
imp 3448 83
imp 3449 3413
imp 3437 3450
= 3412 433
imp 3452 83
imp 235 3453
imp 3454 83
imp 3455 83
all 3456
imp 3457 83
imp 231 3458
imp 3459 83
imp 3411 3460
imp 3461 83
= 1 126
imp 225 3463
= 237 433
imp 3465 83
all 3466
imp 3467 83
imp 3468 83
imp 235 3469
imp 3470 83
imp 231 3471
imp 3472 83
imp 3464 3473
imp 3474 83
= 3362 126
imp 3475 3476
imp 3462 3477
all 3478
= 393 728
imp 3480 83
imp 391 3481
imp 3482 83
imp 3483 83
all 3484
imp 3485 83
imp 387 3486
imp 3487 83
imp 383 3488
imp 3489 83
= 1 433
imp 381 3491
= 489 728
imp 3493 83
all 3494
imp 3495 83
imp 3496 83
imp 366 3497
imp 3498 83
imp 387 3499
imp 3500 83
imp 3492 3501
imp 3502 83
= 367 433
imp 3503 3504
imp 3490 3505
all 3506
all 3507
spec 512 17 1108
spec 3508 224 3509
spec 3479 5 3510
spec 3451 1 3511
mp 3423 3512 1108
mp 3393 3513 1108
= 3408 3412
imp 3449 249
= 111 254
imp 3517 83
all 3518
imp 3519 83
imp 3520 83
all 3516
imp 3521 3522
imp 3522 3521
imp 3524 83
imp 3523 3525
spec 841 17 1108
mp 3523 1108 1108
intro 3528
intro 3529
mp 3526 3527 3530
intro 3531
dne 3532
mp 3521 3533 1108
spec 3516 1 3534
mp 3393 3535 1108
subst 226 1 51 3536 1796
refl 844
law 3538
subst 3515 51 1 3537 3539
subst 3410 3362 17 3514 3540
subst 3409 844 17 3541 3539
mp 3405 3406 3542
intro 3543
mp 3404 1108 3544
intro 3545
gen 3546
mp 3395 3400 3547
intro 3548
dne 3549
mp 3381 1108 3550
intro 3551
gen 3552
mp 3375 3377 3553
intro 3554
dne 3555
intro 3556
mp 863 1108 3557
= 17 254
imp 3559 83
all 3560
imp 3561 83
imp 3562 83
subst 514 5 858 1108 2255
spec 856 1 1108
subst 834 858 5 3564 3565
mp 3563 1108 3566
intro 3567
gen 3568
mp 861 1108 3569
intro 3570
dne 3571
intro 3572
mp 864 3558 3573
intro 3574
gen 3575
mp 868 3360 3576
intro 3577
spec 850 1 1108
imp 855 849
imp 849 855
imp 3581 83
imp 3580 3582
spec 267 858 1108
mp 3580 1108 1108
intro 3585
intro 3586
mp 3583 3584 3587
intro 3588
dne 3589
mp 855 3590 1108
mp 849 3579 3591
intro 3592
gen 3593
mp 857 3578 3594
intro 3595
= 236 3408
imp 3597 83
spec 847 5 1108
spec 3598 1 3599
mp 845 3600 1108
mp 83 1108 3601
intro 3602
gen 3603
mp 847 1108 3604
intro 3605
dne 3606
intro 3607
gen 3608
mp 851 3596 3609
intro 3610
s 3408
+ 3612 1
= 3613 3408
imp 3614 83
all 3615
imp 3616 83
spec 180 844 1108
+ 3408 1
= 3619 3408
imp 3620 83
all 3621
imp 3622 83
+ 3425 51
s 3624
+ 3625 1
= 3626 3624
imp 3627 83
all 3628
imp 3629 83
+ 3624 1
= 3631 5
imp 3632 83
all 3633
imp 3634 83
= 3626 5
imp 3636 83
all 3637
imp 3638 83
imp 3635 3639
imp 3630 3640
* 224 126
+ 3642 51
s 3643
+ 3644 1
= 3645 17
imp 3646 83
all 3647
imp 3648 83
= 3645 5
imp 3650 83
all 3651
imp 3652 83
imp 107 3653
imp 3649 3654
all 3655
s 844
spec 124 3657 1108
spec 3656 844 3658
spec 3641 844 3659
* 224 167
+ 3661 1
= 3662 3408
imp 3663 83
all 3664
imp 3665 83
= 3613 3661
imp 3667 83
all 3668
imp 3669 83
* 224 344
= 3626 3671
imp 3672 83
all 3673
imp 3674 83
+ 3671 1
= 3676 5
imp 3677 83
all 3678
imp 3679 83
imp 3680 3639
imp 3675 3681
* 224 6
spec 3656 3683 3658
spec 3682 844 3684
= 3657 3683
= 3612 1
imp 3687 3639
spec 109 3657 1108
spec 3688 3683 3689
+ 51 3158
+ 51 3691
= 1 3661
= 3661 1
* 1207 1252
+ 51 17
* 1207 3696
= 3697 1
+ 1252 1252
+ 3696 3696
= 3700 1
+ 5 1252
+ 51 3702
+ 17 3696
+ 51 3704
= 3705 218
+ 17 218
+ 51 25
= 3707 3708
+ 111 8
+ 5 112
= 3710 3711
all 3712
spec 34 5 1108
spec 3713 51 3714
spec 3709 5 3715
refl 3703
law 3717
subst 3706 3702 3691 3716 3718
+ 3696 1
= 3720 3708
spec 1256 5 1257
spec 3721 1252 3722
subst 3701 3703 3692 3719 3723
+ 3173 3173
* 51 3696
+ 3726 3726
= 3727 1
+ 1252 3173
+ 3696 3726
= 3730 3720
= 3726 1
+ 875 2475
= 3733 1
+ 51 2475
= 3735 218
refl 3206
law 3737
subst 3736 1284 5 2840 3738
+ 1 2475
= 3733 3740
refl 3203
law 3742
subst 3741 875 51 1270 3743
subst 3734 3206 1252 3739 3744
spec 1282 5 1289
subst 3732 3203 1252 3745 3746
refl 3729
law 3748
subst 3731 3173 1252 3747 3749
+ 1 3726
= 3727 3751
refl 3725
law 3753
subst 3752 3173 1252 3747 3754
subst 3728 3729 3699 3750 3755
spec 1303 1252 1309
subst 3698 3725 3699 3756 3757
subst 3698 3699 3692 3724 3758
* 1207 6
* 1207 167
= 3761 1301
= 167 1
= 25 42
spec 15 5 1108
spec 3764 51 3765
+ 17 51
= 1 3767
= 3767 1
+ 17 0
s 3770
= 3771 192
add0 5
law 3773
refl 2509
law 3775
subst 3772 2508 5 3774 3776
addS 5 0
law 3778
subst 3769 2509 6 3777 3779
refl 2504
law 3781
subst 3768 2504 6 3780 3782
subst 3763 2504 1252 3766 3783
refl 3760
law 3785
subst 3762 6 1252 3784 3786
* 1 167
= 3661 3788
refl 3683
law 3790
subst 3789 224 1207 1223 3791
subst 3694 3760 3695 3787 3792
subst 3694 3695 3692 3759 3793
subst 3693 3683 3692 3794 3791
+ 3691 51
+ 17 17
+ 51 3797
+ 3798 51
= 3799 1
+ 3158 51
+ 51 3801
+ 3797 51
+ 51 3803
= 3804 218
= 3803 1
+ 5 2504
+ 17 3767
= 3808 25
refl 3807
law 3810
subst 3809 2504 1252 3766 3811
+ 3797 1
+ 17 25
= 3813 3814
= 158 3710
all 3816
spec 23 5 1108
spec 3817 5 3818
spec 3815 51 3819
subst 3806 3807 3702 3812 3820
subst 3806 3702 3691 3716 3821
refl 3802
law 3823
subst 3805 3801 3691 3822 3824
+ 3798 1
+ 51 3813
= 3826 3827
spec 1256 3158 1257
spec 3828 51 3829
subst 3800 3802 3692 3825 3830
s 3691
= 1 3799
+ 3691 0
s 3834
+ 3798 0
s 3836
= 3837 192
add0 3691
law 3839
refl 3835
law 3841
subst 3838 3834 3691 3840 3842
addS 3691 0
law 3844
subst 3800 3835 3832 3843 3845
refl 3796
law 3847
subst 3833 3796 3832 3846 3848
= 3612 192
= 3408 1341
= 3407 1
* 1207 5
* 1207 17
= 3854 1
+ 1284 1284
+ 2475 2475
= 3857 1
+ 5 1284
+ 17 2475
= 3860 25
refl 3859
law 3862
subst 3861 1284 5 2840 3863
= 3857 3740
refl 3856
law 3866
subst 3865 1284 5 2840 3867
subst 3858 3859 3158 3864 3868
spec 1303 5 1309
subst 3855 3856 3158 3869 3870
= 3407 1749
refl 843
law 3873
subst 3872 224 1207 1223 3874
subst 3852 3853 3158 3871 3875
subst 3851 843 3158 3876 3539
subst 3410 3801 3691 3822 3877
refl 3657
law 3879
subst 3850 844 3691 3878 3880
subst 3687 3832 3796 3849 3881
subst 3687 3796 3692 3831 3882
subst 3687 3692 3683 3795 3883
mp 3686 3690 3884
mp 3670 3685 3885
= 3362 3408
imp 3887 83
all 3888
imp 3889 83
= 3662 843
imp 3891 83
all 3892
imp 3893 83
= 3676 3407
imp 3895 83
all 3896
imp 3897 83
= 3412 5
imp 3899 83
all 3900
imp 3901 83
imp 3902 3680
imp 3898 3903
* 224 431
+ 3905 1
= 3906 17
imp 3907 83
all 3908
imp 3909 83
= 3906 5
imp 3911 83
all 3912
imp 3913 83
imp 107 3914
imp 3910 3915
all 3916
spec 124 3683 1108
spec 3917 236 3918
spec 3904 844 3919
= 3676 843
imp 3921 83
all 3922
imp 3923 83
imp 1440 3924
imp 1096 3925
= 3412 843
imp 3927 83
all 3928
imp 3929 83
imp 107 3930
imp 1096 3931
all 3932
= 3412 147
imp 3934 83
all 3935
imp 3936 83
imp 107 3937
imp 1655 3938
all 3939
all 3940
spec 156 224 1108
spec 3941 224 3942
spec 3933 6 3943
spec 3926 1 3944
spec 91 224 1108
mp 1096 3945 3946
mp 185 3947 3321
mp 3894 3920 3948
= 843 1
imp 3950 3902
spec 109 236 1108
spec 3951 844 3952
mp 845 3953 1108
mp 3890 3949 3954
mp 3666 3886 3955
mp 3617 3660 3956
spec 91 844 1108
mp 3623 3957 3958
mp 3617 3618 3959
mp 83 1108 3960
intro 3961
s 3407
+ 3963 1
= 3964 3407
imp 3965 83
all 3966
imp 3967 83
spec 180 843 1108
= 3412 3407
imp 3970 83
all 3971
imp 3972 83
s 3425
+ 3974 1
= 3975 3425
imp 3976 83
all 3977
imp 3978 83
= 3426 5
imp 3980 83
all 3981
imp 3982 83
= 3975 5
imp 3984 83
all 3985
imp 3986 83
imp 3983 3987
imp 3979 3988
s 3642
+ 3990 1
= 3991 17
imp 3992 83
all 3993
imp 3994 83
= 3991 5
imp 3996 83
all 3997
imp 3998 83
imp 107 3999
imp 3995 4000
all 4001
s 843
spec 124 4003 1108
spec 4002 843 4004
spec 3989 843 4005
= 3362 3407
imp 4007 83
all 4008
imp 4009 83
= 3964 843
imp 4011 83
all 4012
imp 4013 83
= 3975 3407
imp 4015 83
all 4016
imp 4017 83
imp 3902 3987
imp 4018 4019
spec 4002 236 4004
spec 4020 843 4021
= 4003 236
= 3963 1
imp 4024 3987
spec 109 4003 1108
spec 4025 236 4026
= 1 843
refl 236
law 4029
subst 4028 236 844 1108 4030
subst 3409 844 3691 3878 3539
s 3158
= 1 3803
+ 3158 0
s 4035
+ 3797 0
s 4037
= 4038 192
add0 3158
law 4040
refl 4036
law 4042
subst 4039 4035 3158 4041 4043
addS 3158 0
law 4045
subst 3806 4036 4033 4044 4046
refl 3801
law 4048
subst 4034 3801 4033 4047 4049
= 3963 192
refl 4003
law 4052
subst 4051 843 3158 3876 4053
subst 4024 4033 3801 4050 4054
subst 4024 3801 3691 3822 4055
subst 4024 3691 844 4032 4056
subst 4024 844 236 4031 4057
mp 4023 4027 4058
mp 4014 4022 4059
spec 3933 1 3943
spec 3932 5 4061
mp 1096 4062 3946
mp 203 4063 1108
mp 4010 4060 4064
mp 3968 4006 4065
spec 91 843 1108
mp 3973 4066 4067
mp 3968 3969 4068
mp 83 1108 4069
intro 4070
mp 3318 3962 4071
intro 4072
dne 4073
intro 4074
gen 4075
gen 4076
mp 848 3611 4077
intro 4078
imp 3393 250
spec 252 5 1108
spec 4080 1 4081
mp 248 4082 1108
= 236 17
imp 4084 83
all 4085
imp 4086 83
imp 3562 4087
imp 4087 3562
imp 4089 83
imp 4088 4090
spec 267 5 1108
mp 4089 1108 1108
intro 4093
intro 4094
mp 4091 4092 4095
intro 4096
dne 4097
imp 190 4087
imp 4087 190
imp 4100 83
imp 4099 4101
= 236 111
imp 4103 83
all 4104
imp 4105 83
imp 190 4106
imp 4106 190
imp 4108 83
imp 4107 4109
imp 4110 83
imp 3393 4111
= 70 126
imp 4113 83
all 4114
imp 4115 83
imp 190 4116
imp 4116 190
imp 4118 83
imp 4117 4119
imp 4120 83
imp 818 4121
all 4122
spec 796 5 1108
spec 4123 224 4124
spec 4112 1 4125
mp 248 4126 1108
mp 4099 1108 1108
intro 4128
intro 4129
mp 4102 4127 4130
intro 4131
dne 4132
mp 190 4133 1108
mp 4087 4098 4134
mp 3562 1108 4135
intro 4136
mp 191 4083 4137
intro 4138
gen 4139
intro 4140
mp 837 1108 4141
imp 248 83
all 4143
spec 548 1 1108
spec 547 224 4145
= 0 51
= 218 51
imp 4148 83
all 4149
imp 4150 83
spec 1761 51 1762
spec 222 0 1108
mp 4151 4152 4153
imp 3393 249
spec 4155 1 1108
mp 248 4156 1108
imp 3393 190
all 4158
imp 3562 4159
imp 4159 3562
imp 4161 83
imp 4160 4162
spec 832 5 1108
mp 4160 1108 1108
intro 4165
intro 4166
mp 4163 4164 4167
intro 4168
dne 4169
mp 3562 4170 1108
spec 4158 1 4171
mp 248 4172 1108
subst 226 1 0 4173 1796
subst 1733 1 51 4157 4174
mp 4147 4154 4175
mp 83 1108 4176
intro 4177
gen 4178
mp 4144 4146 4179
intro 4180
dne 4181
intro 4182
intro 4183
mp 838 4142 4184
intro 4185
gen 4186
mp 842 4079 4187
intro 4188
+ 17 843
+ 0 236
= 4190 4191
imp 4192 83
all 4193
imp 4194 83
imp 4195 83
all 4196
imp 4197 83
+ 111 69
+ 0 70
= 4199 4200
imp 4201 83
all 4202
imp 4203 83
imp 4204 83
all 4205
imp 4206 83
imp 527 190
all 4208
imp 341 4209
imp 4207 4210
spec 824 1 1108
spec 823 0 4212
spec 4211 224 4213
imp 262 4198
spec 594 224 1108
spec 4215 1 4216
mp 262 4217 1145
mp 4198 4214 4218
= 1207 224
spec 229 51 1108
mp 4220 4221 1224
intro 4222
mp 231 4219 4223
intro 4224
mp 828 1108 4225
mp 264 1108 1108
intro 4227
intro 4228
mp 266 1138 4229
intro 4230
dne 4231
imp 4198 262
spec 312 224 1108
spec 4233 1 4234
+ 111 843
= 4236 4191
imp 4237 83
all 4238
imp 4239 83
imp 4240 83
all 4241
imp 4242 83
+ 126 843
+ 17 236
= 4244 4245
imp 4246 83
all 4247
imp 4248 83
imp 4249 83
all 4250
imp 4251 83
spec 4158 1 1108
mp 248 4253 1108
+ 111 236
= 4190 4255
imp 4256 83
all 4257
imp 4258 83
imp 4259 83
all 4260
imp 4261 83
= 4236 4245
imp 4263 83
all 4264
imp 4265 83
imp 4266 83
all 4267
imp 4268 83
imp 4269 4262
all 4270
spec 336 224 1108
spec 4271 1 4272
spec 4270 5 4273
+ 126 236
= 4190 4275
imp 4276 83
all 4277
imp 4278 83
imp 4279 83
all 4280
imp 4281 83
imp 3393 4282
+ 433 275
= 298 4284
imp 4285 83
all 4286
imp 4287 83
imp 4288 83
all 4289
imp 4290 83
imp 818 4291
all 4292
spec 538 5 1108
spec 4293 224 4294
spec 4283 1 4295
mp 248 4296 1108
mp 4262 4274 4297
subst 4252 1 0 4254 4298
mp 4243 1108 4299
intro 4300
gen 4301
mp 4144 4146 4302
intro 4303
dne 4304
mp 4198 4235 4305
mp 262 4232 4306
intro 4307
mp 829 4226 4308
intro 4309
gen 4310
mp 833 4189 4311
intro 4312
= 168 126
imp 4314 83
all 4315
imp 4316 83
imp 391 103
imp 4317 4318
imp 651 4319
all 4320
spec 641 5 1108
spec 4321 1 4322
spec 639 17 4323
+ 433 147
= 4325 528
imp 4326 83
all 4327
imp 4328 83
imp 4329 83
all 4330
imp 4331 83
+ 728 316
= 315 4333
imp 4334 83
all 4335
imp 4336 83
imp 4337 83
all 4338
imp 4339 83
+ 728 314
= 4341 317
imp 4342 83
all 4343
imp 4344 83
imp 4345 83
all 4346
imp 4347 83
imp 4348 324
imp 4340 4349
+ 126 729
+ 111 731
= 4351 4352
imp 4353 83
all 4354
imp 4355 83
imp 4356 83
all 4357
imp 4358 83
+ 111 729
+ 17 731
= 4360 4361
imp 4362 83
all 4363
imp 4364 83
imp 4365 83
all 4366
imp 4367 83
= 4351 4361
imp 4369 83
all 4370
imp 4371 83
imp 4372 83
all 4373
imp 4374 83
imp 4368 4375
imp 4359 4376
all 4377
all 4378
spec 663 5 1108
spec 4379 1 4380
spec 661 111 4381
spec 4350 17 4382
imp 381 3463
= 489 433
imp 4385 83
all 4386
imp 4387 83
imp 4388 83
imp 366 4389
imp 4390 83
imp 387 4391
imp 4392 83
imp 4384 4393
imp 4394 83
= 325 4333
imp 4396 83
all 4397
imp 4398 83
imp 4399 83
all 4400
imp 4401 83
imp 4395 4402
imp 382 3491
= 516 728
imp 4405 83
all 4406
imp 4407 83
imp 4408 83
imp 427 4409
imp 4410 83
imp 414 4411
imp 4412 83
imp 4404 4413
imp 4414 83
+ 2791 275
= 298 4416
imp 4417 83
all 4418
imp 4419 83
imp 4420 83
all 4421
imp 4422 83
imp 4415 4423
all 4424
spec 538 111 1108
spec 4425 5 4426
spec 4403 1 4427
mp 818 4428 1108
mp 4291 4383 4429
mp 4332 4430 1108
mp 535 4324 4431
mp 815 1108 1108
intro 4433
intro 4434
mp 817 1108 4435
intro 4436
dne 4437
= 218 344
imp 4439 83
all 4440
imp 4441 83
= 218 431
imp 4443 83
all 4444
imp 4445 83
imp 1536 341
imp 4446 4447
spec 1768 167 1769
spec 4448 5 4449
= 2 111
imp 4451 83
all 4452
imp 4453 83
imp 96 222
spec 174 0 1108
spec 4455 17 4456
spec 96 17 1108
mp 4454 4457 4458
mp 4442 4450 4459
mp 1577 4460 1108
mp 414 4438 4461
mp 813 4462 2071
intro 4463
dne 4464
mp 427 4432 4465
mp 1577 4466 1108
intro 4467
gen 4468
intro 4469
intro 4470
gen 4471
gen 4472
gen 4473
mp 825 4313 4474
intro 4475
+ 126 147
= 4477 299
imp 4478 83
all 4479
imp 4480 83
imp 4481 83
all 4482
imp 4483 83
+ 0 316
= 325 4485
imp 4486 83
all 4487
imp 4488 83
imp 4489 83
all 4490
imp 4491 83
imp 4492 287
spec 312 5 1108
spec 4493 17 4494
+ 433 314
= 4496 317
imp 4497 83
all 4498
imp 4499 83
imp 4500 83
all 4501
imp 4502 83
+ 17 562
= 4504 575
imp 4505 83
all 4506
imp 4507 83
imp 4508 83
all 4509
imp 4510 83
imp 651 4511
all 4512
spec 336 5 1108
spec 4513 1 4514
spec 334 17 4515
+ 433 316
= 325 4517
imp 4518 83
all 4519
imp 4520 83
imp 4521 83
all 4522
imp 4523 83
imp 500 4524
imp 382 3463
= 516 433
imp 4527 83
all 4528
imp 4529 83
imp 4530 83
imp 427 4531
imp 4532 83
imp 414 4533
imp 4534 83
imp 4526 4535
imp 4536 83
+ 728 275
= 298 4538
imp 4539 83
all 4540
imp 4541 83
imp 4542 83
all 4543
imp 4544 83
imp 4537 4545
all 4546
spec 538 17 1108
spec 4547 5 4548
spec 4525 1 4549
mp 527 4550 1108
mp 535 4516 4551
subst 4503 1 0 1108 4552
mp 4484 4495 4553
intro 4554
mp 789 1108 4555
imp 381 190
= 489 0
imp 4558 83
all 4559
imp 4560 83
imp 4561 83
imp 366 4562
imp 4563 83
imp 387 4564
imp 4565 83
imp 4557 4566
imp 4567 83
imp 4568 83
all 4569
imp 781 83
all 4571
imp 4572 83
spec 548 0 1108
spec 4573 5 4574
= 111 0
imp 4576 190
= 218 126
imp 4578 83
all 4579
imp 4580 83
+ 316 5
= 4582 0
imp 4583 83
all 4584
imp 4585 83
imp 4586 83
imp 391 4587
imp 4588 83
imp 4581 4589
imp 4590 83
imp 4577 4591
imp 4592 83
imp 4593 190
spec 783 17 1108
spec 4594 1 4595
mp 4568 4596 1108
= 4496 4485
imp 4598 83
all 4599
imp 4600 83
imp 4601 83
all 4602
imp 4603 83
imp 4604 103
imp 103 4604
imp 4606 83
imp 4605 4607
= 17 126
imp 4576 4609
+ 316 111
= 4611 433
imp 4612 83
all 4613
imp 4614 83
imp 4615 83
imp 2194 4616
imp 4617 83
imp 4581 4618
imp 4619 83
imp 4610 4620
imp 4621 83
+ 728 562
+ 0 565
= 4623 4624
imp 4625 83
all 4626
imp 4627 83
imp 4628 83
all 4629
imp 4630 83
imp 4631 475
imp 475 4631
imp 4633 83
imp 4632 4634
imp 4635 83
imp 4593 4636
imp 4622 4637
= 5 433
imp 692 4639
= 703 728
imp 4641 83
all 4642
imp 4643 83
imp 4644 83
imp 702 4645
imp 4646 83
imp 698 4647
imp 4648 83
imp 4640 4649
imp 4650 83
imp 692 190
= 716 0
imp 4653 83
all 4654
imp 4655 83
imp 4656 83
imp 468 4657
imp 4658 83
imp 698 4659
imp 4660 83
imp 4652 4661
imp 4662 83
+ 2791 729
+ 0 731
= 4664 4665
imp 4666 83
all 4667
imp 4668 83
imp 4669 83
all 4670
imp 4671 83
imp 4672 103
imp 103 4672
imp 4674 83
imp 4673 4675
imp 4676 83
imp 4663 4677
imp 4651 4678
all 4679
= 433 0
= 5 728
imp 4681 4682
= 218 728
imp 4684 83
all 4685
imp 4686 83
= 168 728
imp 4688 83
all 4689
imp 4690 83
+ 731 17
= 4692 2791
imp 4693 83
all 4694
imp 4695 83
imp 4696 83
imp 4691 4697
imp 4698 83
imp 4687 4699
imp 4700 83
imp 4683 4701
imp 4702 83
imp 4681 514
= 7 728
imp 4705 83
all 4706
imp 4707 83
+ 731 5
= 4709 111
imp 4710 83
all 4711
imp 4712 83
imp 4713 83
imp 4708 4714
imp 4715 83
imp 4687 4716
imp 4717 83
imp 4704 4718
imp 4719 83
v n8
* 2791 5
+ 4721 4722
* 2791 1
+ 126 4724
= 4723 4725
imp 4726 83
all 4727
imp 4728 83
imp 4729 83
all 4730
imp 4731 83
imp 4732 103
imp 103 4732
imp 4734 83
imp 4733 4735
imp 4736 83
imp 4720 4737
imp 4703 4738
all 4739
all 4740
= 728 0
imp 4742 693
= 218 2791
imp 4744 83
all 4745
imp 4746 83
= 168 2791
imp 4748 83
all 4749
imp 4750 83
+ 4724 17
= 4752 126
imp 4753 83
all 4754
imp 4755 83
imp 4756 83
imp 4751 4757
imp 4758 83
imp 4747 4759
imp 4760 83
imp 4743 4761
imp 4762 83
imp 4742 514
= 7 2791
imp 4765 83
all 4766
imp 4767 83
+ 4724 5
= 4769 111
imp 4770 83
all 4771
imp 4772 83
imp 4773 83
imp 4768 4774
imp 4775 83
imp 4747 4776
imp 4777 83
imp 4764 4778
imp 4779 83
* 4721 5
+ 433 4781
* 4721 1
+ 126 4783
= 4782 4784
imp 4785 83
all 4786
imp 4787 83
imp 4788 83
all 4789
imp 4790 83
imp 4791 103
imp 103 4791
imp 4793 83
imp 4792 4794
imp 4795 83
imp 4780 4796
imp 4763 4797
all 4798
all 4799
all 4800
spec 750 17 1108
spec 4801 111 4802
spec 4741 0 4803
spec 4680 5 4804
spec 4638 1 4805
mp 764 4806 1108
mp 4568 4807 1108
mp 4605 1108 1108
intro 4809
intro 4810
mp 4608 4808 4811
intro 4812
dne 4813
= 275 126
imp 4815 83
all 4816
imp 4817 83
= 316 5
imp 4819 83
all 4820
imp 4821 83
= 4504 4624
imp 4823 83
all 4824
imp 4825 83
imp 4826 83
all 4827
imp 4828 83
imp 4822 4829
spec 594 17 1108
spec 4830 111 4831
mp 4818 4832 1108
mp 4604 4814 4833
subst 475 1 0 4597 4834
mp 382 1108 4835
intro 4836
gen 4837
mp 4570 4575 4838
intro 4839
dne 4840
intro 4841
mp 790 4556 4842
intro 4843
intro 4844
gen 4845
gen 4846
gen 4847
mp 797 4476 4848
intro 4849
= 0 0
imp 382 4851
+ 70 0
= 4853 0
imp 4854 83
all 4855
imp 4856 83
imp 4857 83
imp 414 4858
imp 4859 83
imp 414 4860
imp 4861 83
imp 4852 4862
imp 4863 83
= 753 0
imp 4865 83
all 4866
imp 4867 83
imp 4868 83
imp 636 4869
imp 4870 83
imp 387 4871
imp 4872 83
imp 383 4873
imp 4874 83
imp 4568 103
imp 4875 4876
imp 4576 382
+ 316 17
= 4879 0
imp 4880 83
all 4881
imp 4882 83
imp 4883 83
imp 4317 4884
imp 4885 83
imp 4581 4886
imp 4887 83
imp 4878 4888
imp 4889 83
imp 4593 103
imp 4890 4891
all 4892
all 4877
all 4894
spec 769 0 1108
spec 4895 5 4896
spec 4893 1 4897
spec 4877 0 4898
mp 781 4899 1108
intro 1783
mp 4852 1108 4901
mp 414 1108 1108
* 5 0
+ 4904 0
= 4905 0
spec 4855 0 1108
* 17 0
+ 4908 0
= 4909 1
= 4909 1228
mul0 5
law 4912
refl 4905
law 4914
subst 4911 4904 0 4913 4915
subst 4910 3334 0 3336 4916
mp 4906 4907 4917
intro 4918
mp 4857 4903 4919
intro 4920
intro 4921
mp 4861 4902 4922
intro 4923
mp 4864 4900 4924
intro 4925
gen 4926
gen 4927
mp 784 4850 4928
intro 4929
imp 2194 755
imp 4931 83
= 4879 433
imp 4933 83
all 4934
imp 4935 83
imp 4936 83
imp 4317 4937
imp 4938 83
= 111 17
imp 458 4934
imp 4941 83
imp 4940 83
imp 103 4943
= 432 433
imp 4945 83
all 4946
imp 4947 83
+ 314 111
= 4949 433
imp 4950 83
imp 4948 4951
imp 4952 83
= 1463 728
imp 4954 83
all 4955
imp 4956 83
+ 1914 126
= 4958 728
imp 4959 83
imp 4957 4960
imp 4961 83
+ 562 1
= 4963 728
imp 4964 83
imp 4708 4965
imp 4966 83
= 126 1
imp 4968 83
imp 37 4969
imp 4970 83
imp 4967 4971
imp 4962 4972
= 1481 2791
imp 4974 83
all 4975
imp 4976 83
* 728 111
+ 4978 433
= 4979 2791
imp 4980 83
imp 4977 4981
imp 4982 83
+ 729 1
= 4984 2791
imp 4985 83
imp 4768 4986
imp 4987 83
= 433 1
imp 4989 83
imp 474 4990
imp 4991 83
imp 4988 4992
imp 4983 4993
all 4994
= 454 4721
imp 4996 83
all 4997
imp 4998 83
* 2791 126
+ 5000 17
= 5001 4721
imp 5002 83
imp 4999 5003
imp 5004 83
= 7 4721
imp 5006 83
all 5007
imp 5008 83
+ 4722 1
= 5010 4721
imp 5011 83
imp 5009 5012
imp 5013 83
= 126 5
imp 5015 476
imp 5016 83
imp 5014 5017
imp 5005 5018
all 5019
all 5020
v n9
= 454 5022
imp 5023 83
all 5024
imp 5025 83
* 4721 111
+ 5027 17
= 5028 5022
imp 5029 83
imp 5026 5030
imp 5031 83
= 7 5022
imp 5033 83
all 5034
imp 5035 83
+ 4781 1
= 5037 5022
imp 5038 83
imp 5036 5039
imp 5040 83
imp 5041 478
imp 5032 5042
all 5043
all 5044
all 5045
v n10
= 460 5047
imp 5048 83
imp 458 5049
imp 5050 83
= 469 5047
imp 5052 83
imp 468 5053
imp 5054 83
imp 5055 478
imp 5051 5056
all 5057
all 5058
all 5059
all 5060
spec 485 433 1108
spec 5061 126 5062
spec 5046 5 5063
spec 5021 111 5064
spec 4995 1 5065
spec 4973 17 5066
mp 4953 5067 1108
mp 4942 5068 1108
mp 4940 1108 1108
intro 5070
intro 5071
mp 4944 5069 5072
intro 5073
dne 5074
intro 5075
mp 458 1108 1108
mp 4933 5077 1108
intro 5078
mp 4942 5076 5079
mp 4940 1108 5080
intro 5081
gen 5082
mp 4935 1108 5083
intro 5084
dne 5085
intro 5086
mp 4936 1108 1108
intro 5088
intro 5089
mp 4938 1108 5090
intro 5091
dne 5092
mp 4936 5087 5093
intro 5094
mp 4317 1108 1108
intro 5096
intro 5097
mp 4938 1108 5098
intro 5099
dne 5100
mp 4317 5095 5101
intro 5102
= 5 126
imp 4576 5104
imp 4581 4939
imp 5106 83
imp 5105 5107
mp 5106 1108 1108
intro 5109
intro 5110
mp 5108 1108 5111
intro 5112
dne 5113
= 0 111
imp 5115 83
= 2 126
imp 5117 83
all 5118
imp 5119 83
spec 1736 111 1737
spec 96 111 1108
mp 5120 5121 5122
subst 190 0 111 1108 1783
mp 4576 1108 5124
intro 5125
mp 5116 5123 5126
mp 4581 5114 5127
mp 4939 5103 5128
intro 5129
mp 2194 1108 1108
mp 754 5131 1108
intro 5132
mp 4932 5130 5133
mp 37 1108 5134
intro 5135
gen 5136
mp 756 1108 5137
intro 5138
dne 5139
intro 5140
mp 757 1108 1108
intro 5142
intro 5143
mp 759 1108 5144
intro 5145
dne 5146
mp 757 5141 5147
intro 5148
mp 636 1108 1108
intro 5150
intro 5151
mp 759 1108 5152
intro 5153
dne 5154
mp 636 5149 5155
intro 5156
mp 761 1108 1108
intro 5158
intro 5159
mp 763 1108 5160
intro 5161
dne 5162
imp 1760 83
spec 1736 17 1737
mp 4454 5165 4458
subst 190 0 17 1108 1783
mp 381 1108 5167
intro 5168
mp 5164 5166 5169
mp 387 5163 5170
mp 760 5157 5171
mp 103 1108 5172
intro 5173
mp 488 1108 1108
intro 5175
intro 5176
mp 499 1108 5177
intro 5178
dne 5179
mp 381 5180 1108
subst 226 1 111 5181 1796
mp 752 1108 1108
intro 5183
intro 5184
mp 763 1108 5185
intro 5186
dne 5187
mp 381 5188 1108
subst 475 111 1 5182 5189
mp 103 1108 5190
intro 5191
mp 1741 5174 5192
intro 5193
dne 5194
intro 5195
intro 5196
gen 5197
gen 5198
gen 5199
gen 5200
mp 770 4930 5201
intro 5202
imp 692 83
+ 126 4722
+ 17 4724
= 5205 5206
imp 5207 83
all 5208
imp 5209 83
imp 5210 83
all 5211
imp 5212 83
= 454 728
imp 5214 83
all 5215
imp 5216 83
imp 4708 475
imp 5217 5218
imp 5213 5219
+ 111 4781
+ 17 4783
= 5221 5222
imp 5223 83
all 5224
imp 5225 83
imp 5226 83
all 5227
imp 5228 83
imp 4768 103
imp 4751 5230
imp 5229 5231
all 5232
spec 641 126 1108
spec 5233 5 5234
spec 5220 1 5235
= 730 4361
imp 5237 83
all 5238
imp 5239 83
imp 5240 83
all 5241
imp 5242 83
+ 433 731
= 4360 5244
imp 5245 83
all 5246
imp 5247 83
imp 5248 83
all 5249
imp 5250 83
+ 728 4724
= 5205 5252
imp 5253 83
all 5254
imp 5255 83
imp 5256 83
all 5257
imp 5258 83
+ 728 4722
= 5260 5206
imp 5261 83
all 5262
imp 5263 83
imp 5264 83
all 5265
imp 5266 83
imp 5267 5213
imp 5259 5268
+ 111 4783
= 4782 5270
imp 5271 83
all 5272
imp 5273 83
imp 5274 83
all 5275
imp 5276 83
= 4782 5222
imp 5278 83
all 5279
imp 5280 83
imp 5281 83
all 5282
imp 5283 83
imp 5229 5284
imp 5277 5285
all 5286
* 5022 5
+ 126 5288
* 5022 1
+ 111 5290
= 5289 5291
imp 5292 83
all 5293
imp 5294 83
imp 5295 83
all 5296
imp 5297 83
+ 111 5288
+ 17 5290
= 5299 5300
imp 5301 83
all 5302
imp 5303 83
imp 5304 83
all 5305
imp 5306 83
= 5289 5300
imp 5308 83
all 5309
imp 5310 83
imp 5311 83
all 5312
imp 5313 83
imp 5307 5314
imp 5298 5315
all 5316
all 5317
spec 663 126 1108
spec 5318 5 5319
spec 5287 111 5320
spec 5269 1 5321
imp 4681 3463
= 4709 433
imp 5324 83
all 5325
imp 5326 83
imp 5327 83
imp 4708 5328
imp 5329 83
imp 4687 5330
imp 5331 83
imp 5323 5332
imp 5333 83
+ 17 4722
= 5335 5252
imp 5336 83
all 5337
imp 5338 83
imp 5339 83
all 5340
imp 5341 83
imp 5334 5342
spec 4425 126 4426
spec 5343 5 5344
mp 714 5345 1108
mp 5251 5322 5346
+ 433 4724
= 5260 5348
imp 5349 83
all 5350
imp 5351 83
imp 5352 83
all 5353
imp 5354 83
+ 433 4722
= 5356 5206
imp 5357 83
all 5358
imp 5359 83
imp 5360 83
all 5361
imp 5362 83
imp 5363 5267
imp 5355 5364
+ 2791 4781
= 5366 5270
imp 5367 83
all 5368
imp 5369 83
imp 5370 83
all 5371
imp 5372 83
= 5366 5222
imp 5374 83
all 5375
imp 5376 83
imp 5377 83
all 5378
imp 5379 83
imp 5229 5380
imp 5373 5381
all 5382
spec 5318 111 5319
spec 5383 17 5384
spec 5365 1 5385
mp 739 5386 1108
+ 17 729
= 5388 732
imp 5389 83
all 5390
imp 5391 83
imp 5392 83
all 5393
imp 5394 83
+ 111 4722
= 5396 5206
imp 5397 83
all 5398
imp 5399 83
imp 5400 83
all 5401
imp 5402 83
+ 111 4724
= 5335 5404
imp 5405 83
all 5406
imp 5407 83
imp 5408 83
all 5409
imp 5410 83
imp 5403 5411
+ 17 4781
= 5413 5270
imp 5414 83
all 5415
imp 5416 83
imp 5417 83
all 5418
imp 5419 83
imp 5229 5420
all 5421
spec 336 126 1108
spec 5422 1 5423
spec 5412 17 5424
imp 4681 487
= 4709 126
imp 5427 83
all 5428
imp 5429 83
imp 5430 83
imp 4708 5431
imp 5432 83
imp 4687 5433
imp 5434 83
imp 5426 5435
imp 5436 83
= 5335 5348
imp 5438 83
all 5439
imp 5440 83
imp 5441 83
all 5442
imp 5443 83
imp 5437 5444
spec 4547 126 4548
spec 5445 1 5446
mp 727 5447 1108
mp 5395 5425 5448
mp 4375 5387 5449
mp 5243 5347 5450
mp 4368 5236 5451
mp 711 1108 1108
intro 5453
intro 5454
mp 713 1108 5455
intro 5456
dne 5457
= 0 126
imp 5459 83
= 2 433
imp 5461 83
all 5462
imp 5463 83
spec 1736 126 1737
spec 96 126 1108
mp 5464 5465 5466
subst 190 0 126 1108 1783
mp 692 1108 5468
intro 5469
mp 5460 5467 5470
mp 698 5458 5471
mp 702 1108 1108
intro 5473
intro 5474
mp 709 5472 5475
intro 5476
dne 5477
mp 702 5452 5478
mp 724 1108 1108
intro 5480
intro 5481
mp 726 1108 5482
intro 5483
dne 5484
mp 698 5485 5471
mp 468 1108 1108
intro 5487
intro 5488
mp 722 5486 5489
intro 5490
dne 5491
mp 468 5479 5492
mp 103 1108 5493
intro 5494
mp 715 1108 1108
intro 5496
intro 5497
mp 726 1108 5498
intro 5499
dne 5500
mp 692 5501 1108
subst 226 1 17 5502 1796
+ 433 675
+ 126 48
= 5504 5505
imp 5506 83
all 5507
imp 5508 83
imp 5509 83
all 5510
imp 5511 83
imp 5512 4940
imp 4940 5512
imp 5514 83
imp 5513 5515
+ 728 675
= 5517 677
imp 5518 83
all 5519
imp 5520 83
imp 5521 83
all 5522
imp 5523 83
imp 5524 4968
imp 4968 5524
imp 5526 83
imp 5525 5527
imp 5528 83
spec 690 111 1108
spec 5529 17 5530
mp 5513 1108 1108
intro 5532
intro 5533
mp 5516 5531 5534
intro 5535
dne 5536
+ 728 69
+ 433 70
= 5538 5539
imp 5540 83
all 5541
imp 5542 83
imp 5543 83
all 5544
imp 5545 83
subst 5546 126 0 1108 1108
mp 5512 5537 5547
subst 4968 17 1 5503 5548
mp 694 1108 1108
intro 5550
intro 5551
mp 713 1108 5552
intro 5553
dne 5554
mp 692 5555 1108
subst 475 111 1 5549 5556
mp 103 1108 5557
intro 5558
mp 5204 5495 5559
intro 5560
dne 5561
intro 5562
mp 740 1108 5563
= 4360 732
imp 5565 83
all 5566
imp 5567 83
imp 5568 83
all 5569
imp 5570 83
= 730 4352
imp 5572 83
all 5573
imp 5574 83
imp 5575 83
all 5576
imp 5577 83
= 5260 4725
imp 5579 83
all 5580
imp 5581 83
imp 5582 83
all 5583
imp 5584 83
imp 5213 5267
imp 5585 5586
spec 5383 5 5384
spec 5587 17 5588
= 5335 4725
imp 5590 83
all 5591
imp 5592 83
imp 5593 83
all 5594
imp 5595 83
imp 5213 5596
spec 5422 5 5423
spec 5597 111 5598
mp 5251 5599 5346
mp 5578 5589 5600
subst 514 5 1 1108 2255
subst 5444 1 5 5602 5448
mp 5571 5601 5603
intro 5604
mp 741 5564 5605
intro 5606
intro 5607
intro 5608
gen 5609
gen 5610
gen 5611
gen 5612
gen 5613
mp 751 5203 5614
intro 5615
* 0 17
+ 126 5617
= 5618 1
= 676 1
add0 17
law 5621
= 676 112
refl 677
law 5624
subst 5623 48 0 2335 5625
subst 5620 3770 17 5622 5626
subst 5619 677 17 5627 1108
= 1 5618
= 5618 127
spec 49 5 1108
refl 676
law 5632
subst 5630 675 0 5631 5633
subst 5619 2861 111 2867 5634
subst 5629 676 111 5635 5633
subst 4968 676 17 5628 5636
mp 4940 1108 5637
intro 5638
gen 5639
mp 680 1108 5640
intro 5641
dne 5642
mp 37 1108 5643
intro 5644
gen 5645
mp 683 1108 5646
intro 5647
dne 5648
intro 5649
mp 685 1108 5650
+ 126 675
= 5652 677
imp 5653 83
all 5654
imp 5655 83
imp 5656 83
all 5657
imp 5658 83
+ 17 675
= 5660 677
imp 5661 83
all 5662
imp 5663 83
imp 5664 83
all 5665
imp 5666 83
spec 673 0 1108
spec 5667 5 5668
subst 5659 5 1 1108 5669
intro 5670
mp 686 5651 5671
intro 5672
gen 5673
gen 5674
mp 691 5616 5675
intro 5676
+ 5 4908
+ 5 70
= 5678 5679
imp 5680 83
all 5681
imp 5682 83
spec 670 0 1108
+ 1 4904
= 5685 5685
spec 5681 0 1108
refl 5685
law 5688
mp 5686 5687 5689
intro 5690
mp 5683 5684 5691
intro 5692
gen 5693
gen 5694
mp 674 5677 5695
intro 5696
= 5356 4725
imp 5698 83
all 5699
imp 5700 83
imp 5701 83
all 5702
+ 433 4783
= 5366 5704
imp 5705 83
all 5706
imp 5707 83
imp 5708 83
all 5709
imp 5710 83
+ 4721 5288
+ 728 5290
= 5712 5713
imp 5714 83
all 5715
imp 5716 83
imp 5717 83
all 5718
imp 5719 83
* 4721 132
+ 2791 5721
= 5722 5704
imp 5723 83
all 5724
imp 5725 83
spec 5718 134 1108
* 2791 134
+ 728 5728
* 2791 25
+ 126 5730
= 5729 5731
spec 5724 25 1108
= 5722 1
* 2791 111
+ 728 5735
+ 5736 4722
* 4721 126
+ 2791 5738
* 4721 17
+ 5739 5740
= 5741 1
* 2791 17
+ 433 5743
+ 5744 4722
+ 728 5027
+ 5746 5740
= 5747 1
+ 5356 5743
+ 728 5740
+ 5750 5027
= 5751 1
+ 4725 5743
+ 4782 5027
= 5754 1
* 1 2791
* 17 2791
+ 5757 126
+ 5756 5758
* 4721 134
+ 433 5760
= 1 5761
= 5761 1
+ 5756 5757
+ 126 5764
* 5 4721
* 111 4721
+ 5766 5767
+ 433 5768
= 5769 1
+ 126 5757
+ 5756 5771
+ 433 5767
+ 5766 5773
+ 5766 1
= 5774 5775
+ 1 433
= 1909 5777
spec 15 126 1108
spec 5778 5757 5779
refl 5772
law 5781
subst 5776 5771 5758 5780 5782
+ 433 5775
+ 5766 1909
= 5784 5785
+ 728 8
+ 5 2027
= 5787 5788
all 5789
spec 34 126 1108
spec 5790 5756 5791
spec 5786 5757 5792
subst 5770 5772 5759 5783 5793
= 5761 1909
= 5760 1
* 2791 42
* 4721 623
= 5798 1
+ 4724 5743
+ 4781 5027
= 5801 1
+ 5756 5743
+ 5766 5027
= 5804 5775
* 1 4721
= 4783 5806
spec 66 2791 1108
spec 5807 17 5808
refl 5803
law 5810
subst 5805 5743 5757 5809 5811
+ 1 5027
= 5801 5813
spec 5807 1 5808
refl 5800
law 5816
subst 5814 4724 5756 5815 5817
subst 5802 5803 5764 5812 5818
* 4721 8
+ 4781 4783
= 5820 5821
* 5022 8
+ 5288 5290
= 5823 5824
all 5825
spec 74 2791 1108
spec 5826 1 5827
spec 5822 17 5828
subst 5799 5800 5764 5819 5829
= 5760 4783
+ 1 111
= 112 5832
spec 15 17 1108
spec 5833 1 5834
refl 5730
law 5836
subst 5831 25 42 5835 5837
subst 5796 5797 5764 5830 5838
refl 5731
law 5840
subst 5795 5730 5764 5839 5841
subst 5763 5765 5759 5794 5842
subst 5762 5731 5759 5843 5841
+ 5756 126
+ 5845 5757
+ 5766 433
+ 5847 5767
= 5848 1
+ 5847 1
= 5850 5785
* 17 5022
+ 5852 5
+ 5853 1
+ 5852 8
= 5854 5855
all 5856
spec 23 5756 1108
spec 5857 126 5858
spec 5851 5757 5859
subst 5849 5772 5759 5783 5860
+ 5845 5743
+ 5847 5027
= 5863 5850
refl 5862
law 5865
subst 5864 5743 5757 5809 5866
= 5754 5813
= 4782 1
+ 126 5756
spec 5778 5756 5779
= 4782 1909
refl 4725
law 5873
subst 5872 4724 5756 5815 5874
subst 5869 5870 5845 5871 5875
refl 5753
law 5877
subst 5868 4725 5845 5876 5878
subst 5755 5862 5846 5867 5879
subst 5755 5846 5759 5861 5880
subst 5755 5759 5731 5844 5881
= 5751 5813
refl 5749
law 5884
subst 5883 5356 4725 1108 5885
subst 5752 5753 5731 5882 5886
* 5 2791
+ 5757 433
+ 5888 5889
= 1 5751
+ 5888 433
+ 5892 5757
* 17 4721
+ 5894 728
+ 5895 5767
= 5896 1
+ 433 5757
+ 5888 5898
+ 728 5767
+ 5894 5900
+ 5894 1
= 5901 5902
+ 1 728
= 2027 5904
spec 15 433 1108
spec 5905 5757 5906
refl 5899
law 5908
subst 5903 5898 5889 5907 5909
+ 5895 1
+ 5894 2027
= 5911 5912
* 111 5022
+ 5914 5
+ 5915 1
+ 5914 8
= 5916 5917
all 5918
spec 23 5888 1108
spec 5919 433 5920
spec 5913 5757 5921
subst 5897 5899 5890 5910 5922
+ 5892 5743
+ 5895 5027
= 5925 5911
refl 5924
law 5927
subst 5926 5743 5757 5809 5928
= 5750 1
+ 433 5888
spec 5905 5888 5906
= 5750 2027
spec 5807 5 5808
refl 5356
law 5935
subst 5933 4722 5888 5934 5936
subst 5930 5931 5892 5932 5937
subst 5883 5356 5892 5938 5885
subst 5752 5924 5893 5929 5939
subst 5752 5893 5890 5923 5940
subst 5891 5749 5890 5941 5885
+ 5889 5888
+ 5767 728
+ 5944 5894
= 5945 1
+ 5757 5892
+ 5767 5902
+ 5767 1
+ 5894 5949
= 5948 5950
* 126 5022
+ 5952 8
+ 5952 1
+ 5 5954
= 5953 5955
all 5956
spec 34 5757 1108
spec 5957 5888 5958
spec 5951 433 5959
+ 5757 5931
+ 728 5894
+ 5767 5962
= 5963 5949
refl 5961
law 5965
subst 5964 5931 5892 5932 5966
+ 5944 1
+ 5767 2027
= 5968 5969
+ 5952 5
+ 5971 1
= 5972 5953
all 5973
spec 23 5757 1108
spec 5974 433 5975
spec 5970 5888 5976
subst 5946 5961 5947 5967 5977
subst 5946 5947 5890 5960 5978
+ 5889 4722
+ 5944 5740
= 5981 5968
refl 5980
law 5983
subst 5982 4722 5888 5934 5984
+ 1 5740
= 5747 5986
= 5746 1
= 5746 2027
refl 5744
law 5990
subst 5989 5743 5757 5809 5991
subst 5988 5898 5889 5907 5992
refl 5745
law 5994
subst 5987 5744 5889 5993 5995
subst 5748 5980 5943 5985 5996
subst 5748 5943 5890 5979 5997
subst 5748 5890 5749 5942 5998
subst 5748 5749 5731 5887 5999
= 5741 5986
refl 5737
law 6002
subst 6001 5736 5744 1108 6003
subst 5742 5745 5731 6000 6004
* 111 2791
+ 6006 728
+ 5888 6007
= 1 5741
+ 6007 5888
* 126 4721
+ 6011 2791
+ 6012 5894
= 6013 1
+ 5888 728
+ 6006 6015
+ 6011 5902
+ 6011 1
+ 5894 6018
= 6017 6019
* 433 5022
+ 6021 8
+ 6021 1
+ 5 6023
= 6022 6024
all 6025
spec 34 6006 1108
spec 6026 5888 6027
spec 6020 728 6028
+ 728 5888
+ 6006 6030
+ 2791 5894
+ 6011 6032
= 6033 6018
+ 2791 1
+ 1 2791
= 6035 6036
spec 15 728 1108
spec 6037 5888 6038
refl 6031
law 6040
subst 6034 6030 6015 6039 6041
+ 6012 1
+ 6011 6035
= 6043 6044
+ 6021 5
+ 6046 1
= 6047 6022
all 6048
spec 23 6006 1108
spec 6049 728 6050
spec 6045 5888 6051
subst 6014 6031 6016 6042 6052
subst 6014 6016 6008 6029 6053
+ 6007 4722
+ 6012 5740
= 6056 6043
refl 6055
law 6058
subst 6057 4722 5888 5934 6059
= 5739 1
+ 728 6006
spec 6037 6006 6038
= 5739 6035
spec 5807 111 5808
refl 5736
law 6066
subst 6064 5735 6006 6065 6067
subst 6061 6062 6007 6063 6068
subst 6001 5736 6007 6069 6003
subst 5742 6055 6010 6060 6070
subst 5742 6010 6008 6054 6071
subst 6009 5737 6008 6072 6003
+ 5888 6006
+ 728 6074
+ 5894 6011
+ 2791 6076
= 6077 1
+ 5888 6062
+ 2791 6011
+ 5894 6080
= 6081 5902
refl 6079
law 6083
subst 6082 6062 6007 6063 6084
+ 2791 5902
+ 5894 6035
= 6086 6087
+ 4721 8
+ 4721 1
+ 5 6090
= 6089 6091
all 6092
spec 34 728 1108
spec 6093 5888 6094
spec 6088 6006 6095
subst 6078 6079 6008 6085 6096
= 5722 6035
= 5721 1
* 2791 623
* 4721 561
= 6101 1
+ 4722 5735
+ 5740 5738
= 6104 1
+ 5888 5735
+ 5894 5738
= 6107 5902
refl 6106
law 6109
subst 6108 5735 6006 6065 6110
+ 1 5738
= 6104 6112
refl 6103
law 6114
subst 6113 4722 5888 5934 6115
subst 6105 6106 6074 6111 6116
* 4721 25
+ 5740 4783
= 6118 6119
spec 5826 5 5827
spec 6120 111 6121
subst 6102 6103 6074 6117 6122
= 5721 4783
spec 2855 5 2856
refl 5728
law 6126
subst 6124 134 623 6125 6127
subst 6099 6100 6074 6123 6128
refl 5729
law 6130
subst 6098 5728 6074 6129 6131
subst 5734 6075 6008 6097 6132
subst 5734 6008 5737 6073 6133
subst 5734 5737 5731 6005 6134
mp 5732 5733 6135
intro 6136
mp 5726 5727 6137
intro 6138
mp 5720 1108 6139
intro 6140
gen 6141
mp 5700 1108 6142
intro 6143
dne 6144
mp 5711 1108 6145
intro 6146
gen 6147
mp 5703 1108 6148
intro 6149
dne 6150
mp 5585 1108 6151
intro 6152
gen 6153
mp 578 1108 6154
intro 6155
dne 6156
mp 5578 1108 6157
intro 6158
gen 6159
mp 581 1108 6160
intro 6161
dne 6162
intro 6163
intro 6164
gen 6165
gen 6166
gen 6167
gen 6168
mp 664 5697 6169
intro 6170
imp 1427 475
imp 120 6172
spec 213 5 1108
spec 6173 1 6174
+ 5 126
= 454 6176
imp 6177 83
all 6178
imp 6179 83
imp 6180 120
imp 658 6181
+ 5 433
= 168 6183
imp 6184 83
all 6185
imp 6186 83
imp 6187 107
imp 4368 6188
all 6189
spec 631 17 1108
spec 6190 5 6191
spec 6182 1 6192
mp 324 6193 1108
= 112 623
imp 6195 83
all 6196
imp 6197 83
imp 1932 1440
imp 2194 6199
spec 1677 17 1678
spec 6200 42 6201
mp 636 6202 1108
spec 6196 1 1108
mp 3764 6204 5835
intro 6205
mp 6198 6203 6206
mp 627 6194 6207
mp 107 6175 6208
= 7 564
imp 6210 83
all 6211
imp 6212 83
= 168 6176
imp 6214 83
all 6215
imp 6216 83
imp 6217 107
imp 651 6218
spec 6190 1 6191
spec 6219 5 6220
+ 126 565
= 4504 6222
imp 6223 83
all 6224
imp 6225 83
imp 6226 83
all 6227
imp 6228 83
imp 658 6229
= 5388 4352
imp 6231 83
all 6232
imp 6233 83
imp 6234 83
all 6235
imp 6236 83
imp 4368 6237
all 6238
spec 336 17 1108
spec 6239 5 6240
spec 6230 1 6241
mp 324 6242 1108
mp 333 6221 6243
= 112 564
imp 6245 83
all 6246
imp 6247 83
imp 1932 185
imp 4317 6249
+ 5 17
spec 2490 17 2492
spec 6250 6251 6252
mp 366 6253 1108
= 18 6251
spec 6246 5 1108
spec 5833 5 5834
mp 6255 6256 6257
intro 6258
mp 6248 6254 6259
mp 6213 6244 6260
mp 203 6209 6261
intro 6262
intro 6263
intro 6264
gen 6265
gen 6266
gen 6267
mp 642 6171 6268
intro 6269
+ 623 1
= 6271 17
imp 6272 83
all 6273
imp 6274 83
= 454 561
imp 6276 83
all 6277
imp 6278 83
+ 561 1
= 6280 5
imp 6281 83
all 6282
imp 6283 83
imp 6284 1440
imp 6279 6285
spec 1677 42 1678
spec 6286 5 6287
mp 627 6288 1108
imp 185 6284
imp 651 6290
+ 17 433
+ 6292 1
= 6293 5
imp 6294 83
all 6295
imp 6296 83
imp 185 6297
imp 4368 6298
all 6299
spec 621 17 1108
spec 6300 1 6301
spec 6291 5 6302
mp 333 6303 6243
mp 199 2399 1108
mp 427 6304 6305
mp 6275 6289 6306
mp 2403 2404 6307
intro 6308
dne 6309
intro 6310
intro 6311
gen 6312
gen 6313
gen 6314
mp 632 6270 6315
intro 6316
= 112 344
imp 6318 83
all 6319
imp 6320 83
imp 1440 120
imp 6321 6322
= 127 17
imp 6324 83
all 6325
imp 6326 83
imp 107 1932
imp 6327 6328
all 6329
spec 124 5 1108
spec 6330 6 6331
spec 6323 1 6332
mp 3115 6333 3129
mp 185 6334 1108
+ 111 126
+ 6336 1
= 6337 17
imp 6338 83
all 6339
imp 6340 83
= 158 17
imp 6342 83
all 6343
imp 6344 83
= 6337 134
imp 6346 83
all 6347
imp 6348 83
+ 126 433
+ 6350 1
= 6351 132
imp 6352 83
all 6353
imp 6354 83
= 133 5
imp 6356 83
all 6357
imp 6358 83
= 6351 5
imp 6360 83
all 6361
imp 6362 83
imp 6359 6363
imp 6355 6364
+ 433 728
+ 6366 1
= 6367 17
imp 6368 83
all 6369
imp 6370 83
= 6367 5
imp 6372 83
all 6373
imp 6374 83
imp 107 6375
imp 6371 6376
all 6377
spec 124 564 1108
spec 6378 25 6379
spec 6365 5 6380
= 1909 5
imp 6382 83
all 6383
imp 6384 83
+ 126 5
= 6351 6386
imp 6387 83
all 6388
imp 6389 83
imp 6385 6390
imp 2009 6391
+ 433 17
+ 6393 1
+ 433 5
= 6394 6395
imp 6396 83
all 6397
imp 6398 83
imp 107 6399
imp 2019 6400
all 6401
+ 728 17
+ 6403 1
= 6404 134
imp 6405 83
all 6406
imp 6407 83
imp 107 6408
imp 2031 6409
all 6410
all 6411
spec 143 17 1108
spec 6412 17 6413
spec 6402 111 6414
spec 6392 1 6415
mp 2005 6416 2046
= 565 5
imp 6418 83
all 6419
imp 6420 83
imp 191 6385
imp 6421 6422
spec 559 111 1108
spec 6423 1 6424
+ 132 565
= 574 6426
imp 6427 83
all 6428
imp 6429 83
imp 6430 83
all 6431
imp 6432 83
imp 6433 4822
imp 4822 6433
imp 6435 83
imp 6434 6436
+ 6393 731
= 730 6438
imp 6439 83
all 6440
imp 6441 83
imp 6442 83
all 6443
imp 6444 83
imp 6445 6421
imp 6421 6445
imp 6447 83
imp 6446 6448
imp 6449 83
+ 596 4724
= 5396 6451
imp 6452 83
all 6453
imp 6454 83
imp 6455 83
all 6456
imp 6457 83
= 731 5
imp 6459 83
all 6460
imp 6461 83
imp 6458 6462
imp 6462 6458
imp 6464 83
imp 6463 6465
imp 6466 83
all 6467
spec 611 111 1108
spec 6468 17 6469
spec 6450 1 6470
mp 6434 1108 1108
intro 6472
intro 6473
mp 6437 6471 6474
intro 6475
dne 6476
= 1 134
refl 25
law 6479
subst 6478 25 5 1108 6480
subst 5243 5 25 6481 1108
mp 6433 6477 6482
mp 4822 6425 6483
mp 191 6484 1108
mp 1932 6417 6485
mp 6349 6381 6486
= 134 1
imp 6488 6359
spec 109 25 1108
spec 6489 5 6490
mp 104 6491 1108
mp 6345 6487 6492
intro 6493
= 111 1
imp 6495 83
imp 1536 6496
spec 188 17 1108
spec 6497 5 6498
mp 1577 6499 1108
= 2861 1
= 2861 112
subst 226 1 0 1108 1796
refl 3770
law 6504
subst 6502 0 1 6503 6505
subst 6501 25 5 1108 6506
= 1 2861
subst 6508 3770 17 5622 6505
subst 6495 3770 5 6507 6509
mp 37 6500 6510
intro 6511
mp 191 6494 6512
mp 6341 1108 6513
intro 6514
gen 6515
mp 106 6335 6516
intro 6517
dne 6518
intro 6519
intro 6520
gen 6521
gen 6522
gen 6523
mp 622 6317 6524
intro 6525
imp 4829 4822
spec 312 17 1108
spec 6527 1 6528
+ 596 314
+ 2861 316
= 6530 6531
imp 6532 83
all 6533
imp 6534 83
imp 6535 83
all 6536
imp 6537 83
+ 564 562
+ 3770 565
= 6539 6540
imp 6541 83
all 6542
imp 6543 83
imp 6544 83
all 6545
imp 6546 83
= 643 4624
imp 6548 83
all 6549
imp 6550 83
imp 6551 83
all 6552
imp 6553 83
imp 6547 6554
+ 561 729
+ 564 731
= 6556 6557
imp 6558 83
all 6559
imp 6560 83
imp 6561 83
all 6562
imp 6563 83
imp 6564 4359
all 6565
+ 561 4722
+ 564 4724
= 6567 6568
imp 6569 83
all 6570
imp 6571 83
imp 6572 83
all 6573
imp 6574 83
= 5205 5404
imp 6576 83
all 6577
imp 6578 83
imp 6579 83
all 6580
imp 6581 83
imp 6575 6582
all 6583
all 6584
spec 586 17 1108
spec 6585 1 6586
spec 6566 0 6587
spec 6555 5 6588
+ 126 111
+ 6590 562
= 6591 644
imp 6592 83
all 6593
imp 6594 83
imp 6595 83
all 6596
imp 6597 83
= 1 3770
refl 2508
law 6600
subst 6599 2508 5 3774 6601
refl 8
law 6603
spec 6230 8 6241
mp 604 6605 1108
subst 6229 8 8 6604 6606
subst 6598 5 2508 6602 6607
mp 6538 6589 6608
mp 4492 6529 6609
intro 6610
mp 605 1108 6611
= 6530 326
imp 6613 83
all 6614
imp 6615 83
imp 6616 83
all 6617
imp 6618 83
+ 6590 565
= 4504 6620
imp 6621 83
all 6622
imp 6623 83
imp 6624 83
all 6625
imp 6626 83
imp 6598 6627
spec 6239 8 6240
spec 6628 5 6629
+ 2863 565
= 4504 6631
imp 6632 83
all 6633
imp 6634 83
imp 6635 83
all 6636
imp 6637 83
imp 6554 6547
imp 4359 6564
all 6640
imp 6582 6575
all 6642
all 6643
spec 591 17 1108
spec 6644 1 6645
spec 6641 0 6646
spec 6639 5 6647
spec 4830 1 4831
mp 287 6649 1108
mp 4492 6648 6650
subst 6638 8 8 6604 6651
subst 6598 2508 5 3774 6652
mp 6619 6630 6653
intro 6654
mp 606 6612 6655
intro 6656
gen 6657
gen 6658
gen 6659
mp 612 6526 6660
intro 6661
= 315 4485
imp 6663 83
all 6664
imp 6665 83
imp 6666 83
all 6667
imp 6668 83
* 111 0
+ 17 6670
= 6671 299
imp 6672 83
all 6673
imp 6674 83
spec 6667 0 1108
= 5678 4200
spec 6673 1 1108
= 6671 1
= 147 1
+ 0 147
= 1 6681
= 6681 1
+ 0 1749
spec 3 1749 1108
= 6681 2
* 1 111
= 275 6687
spec 66 17 1108
spec 6688 1 6689
refl 4200
law 6691
subst 6686 70 1749 6690 6692
subst 6683 6684 1749 6685 6693
subst 6682 4200 1749 6694 6692
subst 6680 1749 4200 6695 6690
= 1 147
refl 70
law 6698
subst 6697 70 5 1108 6699
subst 475 70 4200 6696 6700
= 6671 25
mul0 17
law 6703
refl 5678
law 6705
subst 6702 4908 0 6704 6706
subst 6679 2508 5 3774 6707
subst 6679 5 4200 6701 6708
mp 6677 6678 6709
intro 6710
mp 6675 6676 6711
intro 6712
mp 6669 1108 6713
intro 6714
gen 6715
mp 309 1108 6716
intro 6717
dne 6718
intro 6719
gen 6720
gen 6721
mp 595 6662 6722
intro 6723
+ 111 433
+ 6725 729
+ 6336 731
= 6726 6727
imp 6728 83
all 6729
imp 6730 83
imp 6731 83
all 6732
imp 6733 83
+ 126 728
+ 6735 4722
+ 6350 4724
= 6736 6737
imp 6738 83
all 6739
imp 6740 83
imp 6741 83
all 6742
imp 6743 83
+ 6725 2032
= 6745 6727
imp 6746 83
all 6747
imp 6748 83
spec 6742 5 1108
spec 6747 1 1108
= 6745 1
+ 17 574
+ 433 2032
+ 111 6754
= 6755 1
+ 17 575
+ 111 4351
= 6758 1
* 1 433
+ 6760 564
+ 6336 729
= 1 6762
= 6762 1
+ 564 6760
* 5 728
+ 6336 6766
= 6767 1
+ 6760 111
+ 17 6769
+ 6766 1
+ 111 6771
+ 6766 112
= 6772 6773
+ 126 8
+ 5 127
= 6775 6776
all 6777
spec 34 17 1108
spec 6778 6760 6779
spec 6774 111 6780
+ 111 6760
+ 17 6782
+ 126 6766
+ 111 6784
= 6785 112
spec 2855 6760 2856
refl 6783
law 6788
subst 6786 6782 6769 6787 6789
+ 111 127
= 6337 6791
+ 6386 1
= 6793 6775
all 6794
spec 23 17 1108
spec 6795 111 6796
spec 6792 6760 6797
subst 6768 6783 6770 6790 6798
subst 6768 6770 6761 6781 6799
= 6762 6337
* 1 728
= 731 6802
spec 66 433 1108
spec 6803 1 6804
refl 566
law 6806
subst 6801 565 6760 6805 6807
subst 6764 6765 6761 6800 6808
subst 6763 566 6761 6809 6807
= 6758 112
= 4351 1
= 4351 127
refl 575
law 6814
subst 6813 565 6760 6805 6815
subst 6812 6782 6769 6787 6816
refl 6757
law 6818
subst 6811 575 6769 6817 6819
subst 6759 6770 6761 6781 6820
subst 6759 6761 566 6810 6821
= 6755 112
refl 6753
law 6824
subst 6823 574 575 1108 6825
subst 6756 6757 566 6822 6826
* 5 433
+ 6828 561
= 1 6755
+ 6828 126
+ 17 6831
* 17 728
+ 6833 1
+ 111 6834
+ 6833 112
= 6835 6836
spec 6778 6828 6779
spec 6837 126 6838
= 6754 1
+ 126 6828
spec 5778 6828 5779
= 6754 1909
spec 6803 5 6804
refl 574
law 6845
subst 6843 562 6828 6844 6846
subst 6840 6841 6831 6842 6847
subst 6823 574 6831 6848 6825
subst 6756 6832 6829 6839 6849
subst 6830 6753 6829 6850 6825
+ 561 6828
+ 6725 6833
= 6853 1
+ 17 6841
+ 433 6833
+ 111 6856
= 6857 112
refl 6855
law 6859
subst 6858 6841 6831 6842 6860
+ 6725 1
+ 111 1909
= 6862 6863
spec 6795 126 6796
spec 6864 6828 6865
subst 6854 6855 6832 6861 6866
subst 6854 6832 6829 6839 6867
= 6745 6862
refl 563
law 6870
subst 6869 562 6828 6844 6871
subst 6752 6852 6829 6868 6872
subst 6752 6829 6753 6851 6873
subst 6752 6753 566 6827 6874
mp 567 6751 6875
intro 6876
mp 6749 6750 6877
intro 6878
mp 6744 1108 6879
intro 6880
gen 6881
mp 578 1108 6882
intro 6883
dne 6884
mp 6734 1108 6885
intro 6886
gen 6887
mp 581 1108 6888
intro 6889
dne 6890
intro 6891
gen 6892
gen 6893
gen 6894
gen 6895
mp 592 6724 6896
intro 6897
= 6754 732
imp 6899 83
all 6900
imp 6901 83
spec 5353 5 1108
spec 6900 1 1108
= 6753 6757
+ 1 6754
+ 1 4351
= 6906 6907
= 6754 4351
imp 6908 6909
+ 1 5736
= 6911 13
= 5736 5
imp 6912 6913
all 6914
spec 46 574 1108
spec 6915 575 6916
spec 6910 17 6917
= 1 6758
subst 6919 6757 6761 6821 6819
subst 6764 6761 6757 6920 6809
subst 6752 566 6757 6921 1108
= 1 6745
subst 6923 563 6829 6873 6871
subst 6756 6829 563 6924 6850
subst 6756 563 6757 6922 6925
mp 6905 6918 6926
mp 576 6904 6927
intro 6928
mp 6902 6903 6929
intro 6930
mp 5355 1108 6931
intro 6932
gen 6933
mp 569 1108 6934
intro 6935
dne 6936
mp 739 1108 6937
intro 6938
gen 6939
mp 572 1108 6940
intro 6941
dne 6942
intro 6943
gen 6944
gen 6945
gen 6946
gen 6947
mp 587 6898 6948
intro 6949
+ 147 1
= 6951 17
imp 6952 83
all 6953
imp 6954 83
= 112 147
imp 6956 83
all 6957
imp 6958 83
= 127 145
imp 6960 83
all 6961
imp 6962 83
= 146 5
imp 6964 83
all 6965
imp 6966 83
imp 6967 1932
imp 6963 6968
= 1909 17
imp 6970 83
all 6971
imp 6972 83
imp 107 6385
imp 6973 6974
all 6975
spec 124 17 1108
spec 6976 70 6977
spec 6969 5 6978
= 127 314
imp 6980 83
all 6981
imp 6982 83
imp 341 6983
spec 555 17 1108
spec 6984 1 6985
mp 190 1108 1784
intro 6987
mp 1734 1740 6988
mp 341 6986 6989
mp 6959 6979 6990
imp 6680 6967
spec 109 70 1108
spec 6992 5 6993
mp 307 6994 1108
mp 6955 6991 6995
intro 6996
= 147 275
subst 6998 1 0 1108 6699
subst 6680 4908 0 6704 6999
subst 475 70 0 7000 6700
mp 382 1108 7001
intro 7002
mp 191 6997 7003
mp 116 1108 7004
intro 7005
gen 7006
mp 309 1108 7007
intro 7008
dne 7009
intro 7010
intro 7011
gen 7012
gen 7013
mp 560 6950 7014
intro 7015
* 17 51
+ 7017 1
= 7018 69
imp 7019 83
all 7020
imp 7021 83
= 25 7017
imp 7023 83
all 7024
imp 7025 83
* 111 51
= 112 7027
imp 7028 83
all 7029
imp 7030 83
+ 7027 1
= 7032 5
imp 7033 83
all 7034
imp 7035 83
imp 7036 120
imp 7031 7037
spec 6330 3182 6331
spec 7038 59 7039
= 5 3182
imp 475 120
spec 109 5 1108
spec 7042 3182 7043
= 1 7017
refl 3182
law 7046
subst 7045 3182 5 1798 7047
mp 7041 7044 7048
mp 7026 7040 7049
= 7032 147
imp 7051 83
all 7052
imp 7053 83
imp 341 7054
imp 2005 7055
= 146 314
imp 7057 83
all 7058
imp 7059 83
imp 107 7060
imp 2009 7061
all 7062
spec 1923 5 1924
spec 7063 51 7064
spec 7056 1 7065
mp 1883 7066 1943
mp 341 7067 1108
mp 7022 7050 7068
intro 7069
gen 7070
gen 7071
mp 556 7016 7072
intro 7073
= 367 126
imp 7075 83
imp 366 7076
imp 7077 83
imp 7078 83
all 7079
imp 7080 83
imp 7081 83
all 7082
imp 7083 83
imp 341 7084
spec 379 5 1108
spec 7085 1 7086
mp 341 7087 6989
imp 500 83
all 7089
imp 7090 83
imp 4576 3463
= 4582 433
imp 7093 83
all 7094
imp 7095 83
imp 7096 83
imp 391 7097
imp 7098 83
imp 4581 7099
imp 7100 83
imp 7092 7101
imp 7102 83
imp 7103 83
all 7104
imp 7105 83
spec 7104 1 1108
imp 397 7103
imp 692 3491
= 716 728
imp 7110 83
all 7111
imp 7112 83
imp 7113 83
imp 468 7114
imp 7115 83
imp 698 7116
imp 7117 83
imp 7109 7118
imp 7119 83
imp 473 7120
all 7121
= 367 728
imp 7123 83
imp 366 7124
imp 7125 83
= 1 728
imp 381 7127
= 489 2791
imp 7129 83
all 7130
imp 7131 83
imp 7132 83
imp 366 7133
imp 7134 83
imp 387 7135
imp 7136 83
imp 7128 7137
imp 7138 83
imp 7126 7139
all 7140
all 7141
spec 543 111 1108
spec 7142 17 7143
spec 7122 5 7144
spec 7108 1 7145
mp 371 7146 1108
mp 500 7107 7147
intro 7148
mp 7106 1108 7149
intro 7150
gen 7151
mp 373 1108 7152
intro 7153
dne 7154
mp 7091 1108 7155
intro 7156
gen 7157
mp 376 7088 7158
intro 7159
dne 7160
mp 547 1108 7161
intro 7162
= 5 5
imp 190 7164
+ 59 17
= 7166 17
imp 7167 83
all 7168
imp 7169 83
imp 7170 83
imp 185 7171
imp 7172 83
imp 341 7173
imp 7174 83
imp 7165 7175
imp 7176 83
spec 545 5 1108
intro 2255
mp 7165 1108 7179
spec 1761 1 1762
mp 341 7181 1108
mp 1733 7182 6503
intro 7183
dne 7184
intro 7185
mp 7174 7180 7186
intro 7187
mp 7177 7178 7188
intro 7189
mp 547 1108 7190
intro 7191
mp 191 7163 7192
intro 7193
dne 7194
gen 7195
gen 7196
mp 549 7074 7197
intro 7198
= 218 167
imp 7200 83
all 7201
imp 7202 83
imp 185 341
imp 7203 7204
spec 1768 192 1769
spec 7205 17 7206
spec 4455 1 4456
mp 96 7208 1739
mp 222 7207 7209
mp 366 1108 1108
intro 7211
intro 7212
mp 370 1108 7213
intro 7214
dne 7215
mp 366 7210 7216
mp 387 1763 7217
mp 1760 7218 1778
intro 7219
dne 7220
intro 7221
mp 488 1108 7222
mp 366 1108 7216
spec 491 5 1108
mp 368 1108 1108
intro 7226
intro 7227
mp 370 1108 7228
intro 7229
dne 7230
mp 368 7225 7231
intro 7232
mp 493 7224 7233
intro 7234
intro 7235
mp 497 7223 7236
intro 7237
intro 7238
gen 7239
gen 7240
gen 7241
gen 7242
mp 544 7199 7243
intro 7244
= 6951 126
imp 7246 83
imp 391 7247
imp 7248 83
imp 7249 83
all 7250
imp 7251 83
imp 387 7252
imp 7253 83
imp 4557 7254
imp 7255 83
imp 7256 83
all 7257
imp 3504 83
imp 366 7259
imp 7260 83
imp 7261 83
all 7262
imp 7263 83
imp 414 7264
imp 7265 83
imp 410 7266
imp 7267 83
imp 7268 83
all 7269
imp 7270 83
spec 422 17 1108
spec 7271 5 7272
= 315 4517
imp 7274 83
all 7275
imp 7276 83
imp 7277 83
all 7278
imp 7279 83
spec 7278 1 1108
+ 111 4908
= 5679 7282
spec 530 0 1108
= 298 1
+ 147 17
= 7286 1
+ 126 6670
= 1 7288
= 7288 1
= 7288 127
refl 7282
law 7292
subst 7291 4908 0 6704 7293
subst 7290 2861 111 2867 7294
subst 7289 7282 111 7295 7293
= 146 433
imp 7297 83
imp 468 7298
imp 7299 83
imp 7300 83
all 7301
imp 7302 83
imp 4581 7303
imp 7304 83
imp 4878 7305
imp 7306 83
imp 7103 7246
imp 7307 7308
imp 692 382
= 1915 728
imp 7311 83
imp 4708 7312
imp 7313 83
imp 7314 83
all 7315
imp 7316 83
imp 698 7317
imp 7318 83
imp 7310 7319
imp 7320 83
imp 7120 470
imp 7321 7322
all 7323
= 393 2791
imp 7325 83
imp 391 7326
imp 7327 83
imp 7328 83
all 7329
imp 7330 83
imp 387 7331
imp 7332 83
imp 383 7333
imp 7334 83
imp 7139 7123
imp 7335 7336
all 7337
all 7338
spec 512 111 1108
spec 7339 17 7340
spec 7324 1 7341
spec 7309 5 7342
mp 7256 7343 1108
mp 764 7344 1108
subst 7287 111 7282 7296 7345
+ 1749 5
= 1 7286
= 7286 42
refl 516
law 7350
subst 7349 70 1749 6690 7351
subst 7348 516 7347 7352 7351
+ 5 1749
spec 3764 1749 3765
= 298 25
refl 5679
law 7357
subst 7356 70 1749 6690 7358
subst 7285 7354 7347 7355 7359
subst 7285 7347 516 7353 7360
subst 7285 516 7282 7346 7361
mp 7283 7284 7362
intro 7363
mp 532 7281 7364
intro 7365
mp 7280 1108 7366
intro 7367
gen 7368
mp 7258 7273 7369
intro 7370
dne 7371
intro 7372
gen 7373
gen 7374
gen 7375
mp 539 7245 7376
intro 7377
imp 4576 381
= 1853 433
imp 7380 83
imp 468 7381
imp 7382 83
imp 7383 83
all 7384
imp 7385 83
imp 4581 7386
imp 7387 83
imp 7379 7388
imp 7389 83
imp 7103 397
imp 7390 7391
imp 4581 7392
imp 7120 473
imp 7321 7394
imp 698 7395
all 7396
imp 7139 7126
imp 7335 7398
imp 387 7399
all 7400
all 7401
spec 506 111 1108
spec 7402 17 7403
spec 7397 5 7404
spec 7393 1 7405
mp 387 7406 5170
mp 404 7407 1108
mp 500 7408 1108
mp 370 7409 7228
intro 7410
dne 7411
mp 368 1108 7412
intro 7413
+ 392 5
= 7415 1
spec 3 1 1108
= 7415 13
= 392 1749
refl 69
law 7420
subst 7419 17 0 1108 7421
subst 1947 675 0 5631 7422
refl 367
law 7424
subst 7418 69 0 7423 7425
subst 7416 2 1 7417 7426
subst 7416 1 111 5181 7427
mp 368 1108 7428
intro 7429
mp 1741 7414 7430
intro 7431
dne 7432
intro 7433
intro 7434
gen 7435
gen 7436
gen 7437
gen 7438
mp 513 7378 7439
intro 7440
mp 401 1108 1108
intro 7442
intro 7443
mp 403 1108 7444
intro 7445
dne 7446
mp 387 7447 1108
= 7415 126
imp 7449 83
imp 4317 7450
imp 7451 83
* 433 126
+ 7453 1
= 7454 728
imp 7455 83
imp 4708 7456
imp 7457 83
imp 1789 83
imp 6495 7459
+ 459 5
= 7461 433
imp 7462 83
imp 702 7463
imp 7464 83
+ 7453 17
= 7466 728
imp 7467 83
imp 5217 7468
imp 7469 83
imp 4967 5017
imp 7470 7471
= 432 2791
imp 7473 83
all 7474
imp 7475 83
* 728 433
+ 7477 111
= 7478 2791
imp 7479 83
imp 7476 7480
imp 7481 83
= 433 5
imp 7483 6496
imp 7484 83
imp 4988 7485
imp 7482 7486
all 7487
* 2791 728
+ 7489 17
= 7490 4721
imp 7491 83
imp 4999 7492
imp 7493 83
= 728 5
imp 7495 476
imp 7496 83
imp 5014 7497
imp 7494 7498
all 7499
all 7500
spec 5046 111 5063
spec 7501 5 7502
spec 7488 1 7503
spec 7472 17 7504
mp 7465 7505 1108
mp 4942 7506 1108
mp 1789 1108 1108
intro 7508
intro 7509
mp 7460 7507 7510
intro 7511
dne 7512
subst 7458 5 17 7513 1108
intro 7514
mp 4942 7515 5079
mp 464 1108 7516
intro 7517
gen 7518
mp 4935 1108 7519
intro 7520
dne 7521
intro 7522
mp 4936 7523 5093
intro 7524
mp 4317 7525 5101
intro 7526
mp 4581 5114 1108
mp 4939 7527 7528
intro 7529
mp 394 1108 1108
intro 7531
intro 7532
mp 396 1108 7533
intro 7534
dne 7535
mp 394 7530 7536
intro 7537
mp 391 1108 1108
intro 7539
intro 7540
mp 396 1108 7541
intro 7542
dne 7543
mp 391 7538 7544
intro 7545
mp 397 7546 1108
mp 7452 1108 7547
intro 7548
gen 7549
mp 399 7448 7550
intro 7551
dne 7552
intro 7553
intro 7554
intro 7555
gen 7556
gen 7557
gen 7558
gen 7559
mp 507 7441 7560
intro 7561
= 433 192
imp 7563 83
all 7564
spec 342 126 1108
spec 4448 126 4449
mp 4442 7567 4459
intro 5077
intro 7569
mp 463 1108 7570
intro 7571
dne 7572
mp 458 7568 7573
mp 698 7566 7574
= 126 17
imp 474 83
imp 7576 7577
imp 7578 83
= 432 6
imp 7580 83
all 7581
imp 7582 83
* 192 126
+ 7584 111
= 7585 728
imp 7586 83
imp 7583 7587
imp 7588 83
* 192 17
+ 7590 5
= 7591 728
imp 7592 83
imp 172 7593
imp 7594 83
= 112 433
imp 7596 83
all 7597
imp 7598 83
= 2027 5
imp 7600 83
all 7601
imp 7602 83
= 8 728
imp 7604 83
all 7605
imp 7606 83
imp 7607 4989
imp 7603 7608
spec 213 126 1108
spec 7609 17 7610
* 6 111
+ 7612 17
= 7613 2791
+ 58 126
= 7615 2791
imp 7616 1937
imp 7614 7617
imp 1672 7618
= 432 344
imp 7620 83
all 7621
imp 7622 83
* 167 5
+ 7624 111
= 7625 4721
* 167 1
+ 7627 433
= 7628 4721
imp 7629 203
imp 7626 7630
imp 7623 7631
all 7632
= 1463 431
imp 7634 83
all 7635
imp 7636 83
+ 2636 126
= 7638 5022
+ 349 17
= 7640 5022
imp 7641 203
imp 7639 7642
imp 7637 7643
all 7644
all 7645
= 440 5047
= 443 5047
imp 7648 203
imp 7647 7649
imp 438 7650
all 7651
all 7652
all 7653
v n11
= 440 7655
= 443 7655
imp 7657 203
imp 7656 7658
imp 438 7659
all 7660
all 7661
all 7662
all 7663
spec 452 728 1108
spec 7664 1 7665
spec 7654 5 7666
spec 7646 111 7667
spec 7633 17 7668
spec 7619 126 7669
mp 172 7670 1108
mp 7592 7671 1108
mp 7586 7672 1108
mp 1913 7611 7673
= 1463 167
imp 7675 83
all 7676
imp 7677 83
* 6 433
+ 7679 126
= 7680 2791
+ 58 17
= 7682 2791
imp 7683 7607
imp 7681 7684
imp 7678 7685
= 1481 344
imp 7687 83
all 7688
imp 7689 83
+ 7624 433
= 7691 4721
+ 7627 111
= 7693 4721
imp 7694 203
imp 7692 7695
imp 7690 7696
all 7697
= 2917 431
imp 7699 83
all 7700
imp 7701 83
+ 2636 728
= 7703 5022
imp 7704 7642
imp 7702 7705
all 7706
all 7707
spec 7654 111 7666
spec 7708 5 7709
spec 7698 126 7710
spec 7686 17 7711
mp 7583 7712 1108
mp 7586 7713 1108
mp 7592 7714 1108
mp 7599 7674 7715
mp 7576 1108 7716
+ 7584 5
= 7585 7718
= 2854 42
imp 7720 7576
= 5777 13
imp 7722 7483
all 7723
spec 46 111 1108
spec 7724 5 7725
spec 7721 7584 7726
= 7680 1
= 2791 1
= 7613 7682
refl 126
law 7731
subst 3491 126 17 7716 7732
refl 7591
law 7734
subst 7730 17 126 7733 7735
= 1 7613
subst 7737 7591 728 1108 7735
subst 7729 7591 7718 7736 7738
subst 7728 728 7718 7739 1108
mp 7719 7727 7740
mp 474 7717 7741
intro 7742
intro 7743
mp 7592 1108 1108
intro 7745
intro 7746
mp 7594 1108 7747
intro 7748
dne 7749
mp 7592 7744 7750
intro 7751
mp 172 1108 1108
intro 7753
intro 7754
mp 7594 1108 7755
intro 7756
dne 7757
mp 172 7752 7758
intro 7759
+ 6687 17
= 7761 2791
imp 7762 83
imp 1440 7763
imp 7764 83
subst 7765 433 192 1108 1108
mp 7595 7760 7766
intro 7767
mp 7586 1108 1108
intro 7769
intro 7770
mp 7588 1108 7771
intro 7772
dne 7773
mp 7586 7768 7774
intro 7775
mp 7583 1108 1108
intro 7777
intro 7778
mp 7588 1108 7779
intro 7780
dne 7781
mp 7583 7776 7782
intro 7783
+ 6760 126
= 7785 2791
imp 7786 83
imp 1477 7787
imp 7788 83
subst 7789 433 192 1108 1108
mp 7589 7784 7790
mp 7579 1108 7791
intro 7792
gen 7793
mp 7565 7575 7794
intro 7795
dne 7796
intro 7797
intro 7798
gen 7799
gen 7800
gen 7801
gen 7802
gen 7803
gen 7804
mp 486 7562 7805
intro 7806
+ 1547 126
s 7808
+ 7809 1
= 7810 7808
imp 7811 83
all 7812
imp 7813 83
spec 180 440 1108
* 434 5
+ 7816 111
+ 7817 1
= 7818 7808
imp 7819 83
all 7820
imp 7821 83
= 7810 7817
imp 7823 83
all 7824
imp 7825 83
* 1480 111
+ 7827 433
s 7828
+ 7829 1
+ 1560 126
= 7830 7831
imp 7832 83
all 7833
imp 7834 83
+ 7831 1
= 7836 5
imp 7837 83
all 7838
imp 7839 83
= 7830 5
imp 7841 83
all 7842
imp 7843 83
imp 7840 7844
imp 7835 7845
* 2916 126
+ 7847 728
s 7848
+ 7849 1
= 7850 17
imp 7851 83
all 7852
imp 7853 83
= 7850 5
imp 7855 83
all 7856
imp 7857 83
imp 107 7858
imp 7854 7859
all 7860
s 440
spec 124 7862 1108
spec 7861 443 7863
spec 7846 440 7864
+ 1547 434
+ 7866 1
= 7867 7817
imp 7868 83
all 7869
imp 7870 83
= 7810 7866
imp 7872 83
all 7873
imp 7874 83
+ 7827 1480
= 7830 7876
imp 7877 83
all 7878
imp 7879 83
+ 7876 1
= 7881 5
imp 7882 83
all 7883
imp 7884 83
imp 7885 7844
imp 7880 7886
+ 439 431
spec 7861 7888 7863
spec 7887 443 7889
+ 1547 431
+ 7891 1
= 7892 7866
imp 7893 83
all 7894
imp 7895 83
= 7810 7891
imp 7897 83
all 7898
imp 7899 83
+ 7827 434
= 7830 7901
imp 7902 83
all 7903
imp 7904 83
+ 7901 1
= 7906 5
imp 7907 83
all 7908
imp 7909 83
imp 7910 7844
imp 7905 7911
+ 439 344
spec 7861 7913 7863
spec 7912 7888 7914
= 7862 7913
= 7809 1
imp 7917 7844
spec 109 7862 1108
spec 7918 7913 7919
= 1 7891
addS 439 111
law 7922
refl 7913
law 7924
subst 7921 7913 7862 7923 7925
mp 7916 7920 7926
mp 7900 7915 7927
= 1548 1547
imp 7929 83
all 7930
imp 7931 83
+ 7827 1
= 7933 7827
imp 7934 83
all 7935
imp 7936 83
+ 7827 5
= 7906 7938
imp 7939 83
all 7940
imp 7941 83
imp 1477 7942
imp 7937 7943
+ 7847 1
= 7945 7847
imp 7946 83
all 7947
imp 7948 83
+ 7847 17
+ 7950 1
+ 7847 5
= 7951 7952
imp 7953 83
all 7954
imp 7955 83
imp 107 7956
imp 7949 7957
all 7958
s 4721
* 7960 433
+ 7961 1
= 7962 111
imp 7963 83
all 7964
imp 7965 83
+ 7961 17
+ 7967 1
= 7968 134
imp 7969 83
all 7970
imp 7971 83
imp 107 7972
imp 7966 7973
all 7974
all 7975
spec 143 439 1108
spec 7976 439 7977
spec 7959 344 7978
spec 7944 431 7979
spec 91 439 1108
mp 7932 7980 7981
mp 438 7982 1108
mp 7896 7928 7983
mp 7875 7890 7984
+ 7816 1
= 7986 7817
imp 7987 83
all 7988
imp 7989 83
= 7867 7816
imp 7991 83
all 7992
imp 7993 83
= 7881 1560
imp 7995 83
all 7996
imp 7997 83
= 1561 5
imp 7999 83
all 8000
imp 8001 83
imp 8002 7885
imp 7998 8003
+ 7847 2916
+ 8005 1
= 8006 17
imp 8007 83
all 8008
imp 8009 83
= 8006 5
imp 8011 83
all 8012
imp 8013 83
imp 107 8014
imp 8010 8015
all 8016
spec 124 7888 1108
spec 8017 442 8018
spec 8004 443 8019
* 434 167
+ 8021 1
= 8022 7816
imp 8023 83
all 8024
imp 8025 83
= 7867 8021
imp 8027 83
all 8028
imp 8029 83
* 1480 344
= 7881 8031
imp 8032 83
all 8033
imp 8034 83
+ 8031 1
= 8036 5
imp 8037 83
all 8038
imp 8039 83
imp 8040 7885
imp 8035 8041
* 431 6
spec 8017 8043 8018
spec 8042 442 8044
= 7888 8043
= 7866 1
imp 8047 7885
spec 109 7888 1108
spec 8048 8043 8049
= 1 8021
mulS 431 5
law 8052
refl 8043
law 8054
subst 8051 8043 7888 8053 8055
mp 8046 8050 8056
mp 8030 8045 8057
= 1463 434
imp 8059 83
all 8060
imp 8061 83
= 1481 1480
imp 8063 83
all 8064
imp 8065 83
* 1480 5
= 8036 8067
imp 8068 83
all 8069
imp 8070 83
imp 1440 8071
imp 8066 8072
= 2917 2916
imp 8074 83
all 8075
imp 8076 83
* 2916 5
= 2923 8078
imp 8079 83
all 8080
imp 8081 83
imp 107 8082
imp 8077 8083
all 8084
+ 7960 1
= 8086 111
imp 8087 83
all 8088
imp 8089 83
* 7960 17
+ 8091 1
= 8092 147
imp 8093 83
all 8094
imp 8095 83
imp 107 8096
imp 8090 8097
all 8098
all 8099
spec 156 431 1108
spec 8100 431 8101
spec 8085 6 8102
spec 8073 1 8103
spec 91 431 1108
mp 8062 8104 8105
mp 185 8106 1108
mp 8026 8058 8107
mp 7994 8020 8108
= 443 443
spec 7988 17 1108
refl 443
law 8112
mp 8110 8111 8113
intro 8114
mp 7990 8109 8115
mp 7871 7985 8116
mp 7826 7865 8117
= 443 440
= 7817 1
imp 8120 7840
spec 109 443 1108
spec 8121 440 8122
= 1 7808
refl 440
law 8125
subst 8124 440 433 1108 8126
subst 8120 433 440 8127 1108
mp 8119 8123 8128
mp 7822 8118 8129
mp 7814 7815 8130
intro 8131
mp 185 8132 3321
intro 8133
dne 8134
intro 8135
intro 8136
intro 8137
gen 8138
gen 8139
gen 8140
gen 8141
gen 8142
gen 8143
mp 453 7807 8144
intro 8145
imp 2396 1427
spec 205 5 1108
spec 8147 1 8148
mp 199 8149 1108
mp 203 2269 8150
spec 7042 1 7043
subst 226 1 5 1108 1796
mp 103 8152 8153
mp 107 1108 8154
intro 8155
mp 1002 8151 8156
intro 8157
gen 8158
gen 8159
mp 430 8146 8160
intro 8161
imp 7258 83
imp 473 83
all 8164
imp 8165 83
imp 4581 8166
imp 8167 83
imp 4577 8168
imp 8169 83
imp 8170 83
all 8171
imp 8172 83
spec 8171 5 1108
imp 397 7390
imp 473 7321
all 8176
imp 7126 7335
all 8178
all 8179
spec 408 111 1108
spec 8180 17 8181
spec 8177 5 8182
spec 8175 1 8183
mp 371 8184 1108
mp 404 8174 8185
intro 8186
mp 8173 1108 8187
intro 8188
gen 8189
mp 373 1108 8190
intro 8191
dne 8192
mp 8163 1108 8193
intro 8194
gen 8195
mp 376 7088 8196
intro 8197
dne 8198
mp 421 1108 8199
intro 8200
imp 190 4851
+ 4904 1
= 8203 17
imp 8204 83
imp 427 8205
imp 8206 83
imp 8207 83
all 8208
imp 8209 83
imp 341 8210
imp 8211 83
imp 8202 8212
imp 8213 83
spec 419 0 1108
mp 8202 1108 4901
mp 8211 8216 7186
intro 8217
mp 8214 8215 8218
intro 8219
mp 421 1108 8220
intro 8221
mp 191 8201 8222
intro 8223
dne 8224
gen 8225
gen 8226
mp 423 8162 8227
intro 8228
mp 383 1108 7222
spec 398 1 1108
mp 371 8231 1108
intro 8232
intro 8233
mp 401 8230 8234
intro 8235
intro 8236
gen 8237
gen 8238
gen 8239
gen 8240
mp 409 8229 8241
intro 8242
spec 342 1 1108
mp 341 8244 1108
imp 7252 83
all 8246
imp 8247 83
imp 7264 83
all 8249
imp 8250 83
subst 514 5 192 1108 2255
= 7 167
imp 8253 83
all 8254
imp 8255 83
+ 7627 5
= 8257 126
imp 8258 83
all 8259
imp 8260 83
imp 8261 83
imp 8256 8262
imp 8263 83
imp 8264 83
all 8265
spec 361 1 1108
spec 360 17 8267
= 7 431
imp 8269 83
all 8270
imp 8271 83
+ 2636 1
= 8273 433
imp 8274 83
imp 8272 8275
imp 8276 83
imp 8277 83
all 8278
imp 8279 83
imp 8280 83
all 8281
imp 8282 83
= 7 434
imp 8284 83
all 8285
imp 8286 83
+ 439 1
= 8288 728
imp 8289 83
imp 8287 8290
imp 8291 83
imp 8292 83
all 8293
imp 8294 83
imp 8295 83
all 8296
imp 8297 83
spec 8296 1 1108
= 168 344
imp 8300 83
all 8301
imp 8302 83
imp 8303 8259
imp 8304 83
spec 8278 5 1108
mp 8303 1108 1108
mp 8258 8307 1108
intro 8308
mp 8305 8306 8309
intro 8310
mp 8280 8299 8311
intro 8312
mp 8298 1108 8313
intro 8314
gen 8315
mp 8260 1108 8316
intro 8317
dne 8318
intro 8319
mp 8261 1108 1108
intro 8321
intro 8322
mp 8263 1108 8323
intro 8324
dne 8325
mp 8261 8320 8326
intro 8327
mp 8256 1108 1108
intro 8329
intro 8330
mp 8263 1108 8331
intro 8332
dne 8333
mp 8256 8328 8334
intro 8335
mp 8264 8336 1108
mp 8283 1108 8337
intro 8338
gen 8339
mp 8266 8268 8340
intro 8341
dne 8342
subst 8251 192 5 8252 8343
mp 8248 1108 8344
intro 8345
gen 8346
mp 195 8245 8347
intro 8348
dne 8349
intro 8350
gen 8351
gen 8352
mp 380 8243 8353
intro 8354
= 350 167
imp 8356 83
all 8357
imp 8358 83
imp 8359 83
imp 348 8360
imp 8361 83
imp 8362 83
all 8363
imp 8364 83
imp 360 8365
all 8366
= 8257 0
imp 8368 83
all 8369
imp 8370 83
imp 8371 83
imp 8256 8372
imp 8373 83
imp 8374 83
all 8375
imp 8376 83
ind 360
+ 58 0
= 8379 0
imp 8380 83
all 8381
imp 8382 83
imp 8383 83
imp 222 8384
imp 8385 83
spec 8375 0 1108
spec 222 1 1108
mp 222 1108 8388
* 192 0
+ 8390 0
= 8391 0
spec 8381 0 1108
* 6 0
+ 8394 0
= 8395 1
mul0 192
law 8397
add0 8390
law 8399
subst 8396 8390 0 8398 8400
mp 8392 8393 8401
intro 8402
mp 8383 8389 8403
intro 8404
mp 8386 8387 8405
intro 8406
mp 8377 8378 8407
+ 442 5
= 8409 344
imp 8410 83
all 8411
imp 8412 83
imp 8413 83
imp 8272 8414
imp 8415 83
imp 8416 83
all 8417
imp 8418 83
mp 354 1108 1108
intro 8420
intro 8421
mp 356 1108 8422
intro 8423
dne 8424
* 434 1
+ 8426 5
= 8427 431
imp 8428 83
all 8429
imp 8430 83
imp 8431 83
imp 8287 8432
imp 8433 83
imp 8434 83
all 8435
imp 8436 83
= 6 344
imp 8438 83
= 2990 431
imp 8440 83
all 8441
imp 8442 83
+ 442 167
= 8444 344
imp 8445 83
all 8446
imp 8447 83
imp 8448 83
imp 8443 8449
imp 8450 83
spec 8435 6 1108
= 168 431
imp 8453 83
all 8454
imp 8455 83
imp 3763 83
imp 8457 3087
imp 1440 8458
spec 209 6 1108
spec 8459 344 8460
mp 8456 8461 1108
mp 8439 8462 1108
mp 8443 1108 8463
+ 349 6
= 8465 167
spec 8446 1 1108
+ 439 167
= 8468 1
s 350
+ 439 17
s 8471
= 8472 192
refl 8470
law 8474
subst 8473 350 17 1108 8475
addS 349 5
law 8477
subst 8469 8470 167 8476 8478
mp 8466 8467 8479
intro 8480
mp 8448 8464 8481
intro 8482
mp 8451 8452 8483
intro 8484
mp 8437 1108 8485
intro 8486
+ 442 0
= 8488 344
imp 8489 83
all 8490
imp 8491 83
imp 8492 83
imp 4446 8493
imp 8494 83
spec 8435 0 1108
spec 222 111 1108
mp 4446 1108 8497
* 344 192
+ 8499 0
= 8500 167
spec 8490 192 1108
+ 8043 0
= 8503 1
+ 349 344
= 7888 1
+ 64 1
+ 64 167
= 8507 8508
= 1 431
= 1 167
refl 6
law 8512
subst 8511 6 344 1108 8513
refl 344
law 8515
subst 8510 344 6 8514 8516
+ 58 6
refl 8518
law 8519
subst 8509 6 344 8517 8520
subst 8506 8465 167 8479 8521
mulS 344 1
law 8523
add0 8499
law 8525
subst 8504 8499 8505 8524 8526
subst 8504 8505 167 8522 8527
mp 8501 8502 8528
intro 8529
mp 8492 8498 8530
intro 8531
mp 8495 8496 8532
intro 8533
mp 8437 1108 8534
intro 8535
mp 8439 8487 8536
intro 8537
dne 8538
mp 8437 1108 8539
intro 8540
gen 8541
mp 353 8425 8542
intro 8543
dne 8544
intro 8545
mp 348 1108 1108
intro 8547
intro 8548
mp 356 1108 8549
intro 8550
dne 8551
mp 348 8546 8552
mp 8419 1108 8553
intro 8554
gen 8555
mp 359 1108 8556
intro 8557
dne 8558
intro 8559
gen 8560
mp 8367 8408 8561
gen 8562
mp 362 8355 8563
intro 8564
spec 197 1 1108
mp 191 8566 7184
intro 8567
gen 8568
mp 343 8565 8569
intro 8570
= 643 6222
imp 8572 83
all 8573
imp 8574 83
imp 8575 83
all 8576
imp 8577 83
= 4351 5244
imp 8579 83
all 8580
imp 8581 83
imp 8582 83
all 8583
imp 8584 83
spec 8583 1 1108
= 317 315
spec 8573 5 1108
+ 126 1914
= 1 8589
refl 315
law 8591
subst 8590 315 317 1108 8592
mp 8587 8588 8593
intro 8594
mp 8575 8586 8595
intro 8596
mp 8585 1108 8597
intro 8598
gen 8599
mp 320 1108 8600
intro 8601
dne 8602
mp 8578 1108 8603
intro 8604
gen 8605
mp 323 1108 8606
intro 8607
dne 8608
intro 8609
gen 8610
gen 8611
gen 8612
mp 337 8571 8613
intro 8614
= 316 111
imp 8616 83
all 8617
imp 8618 83
+ 111 145
= 316 8620
imp 8621 83
all 8622
imp 8623 83
= 316 145
imp 8625 83
all 8626
imp 8627 83
= 565 6386
imp 8629 83
all 8630
imp 8631 83
= 565 126
imp 8633 83
all 8634
imp 8635 83
imp 8632 8636
imp 6421 8637
= 731 18
imp 8639 83
all 8640
imp 8641 83
= 731 17
imp 8643 83
all 8644
imp 8645 83
imp 8642 8646
imp 6462 8647
all 8648
spec 296 111 1108
spec 8649 17 8650
spec 8638 147 8651
= 147 147
spec 8626 5 1108
refl 147
law 8655
mp 8653 8654 8656
intro 8657
mp 8628 8652 8658
= 275 298
spec 8622 1 1108
= 314 1
= 1 8620
refl 298
law 8664
subst 8663 298 299 1108 8665
+ 0 314
= 1 8667
= 8667 1
+ 0 6687
spec 3 6687 1108
= 8667 2
spec 2684 1 2685
refl 299
law 8674
subst 8672 275 6687 8673 8675
subst 8669 8670 6687 8671 8676
subst 8668 299 6687 8677 8675
subst 8662 6687 299 8678 8673
subst 8662 299 298 8666 8679
mp 8660 8661 8680
intro 8681
mp 8624 8659 8682
mp 8619 1108 8683
intro 8684
gen 8685
mp 302 1108 8686
intro 8687
dne 8688
mp 279 1108 8689
intro 8690
gen 8691
mp 305 1108 8692
intro 8693
dne 8694
intro 8695
gen 8696
gen 8697
mp 313 8615 8698
intro 8699
= 275 6251
imp 8701 83
all 8702
imp 8703 83
= 316 17
imp 8705 83
all 8706
imp 8707 83
= 316 18
imp 8709 83
all 8710
imp 8711 83
imp 8712 4822
imp 8708 8713
= 565 17
imp 8715 83
all 8716
imp 8717 83
= 565 18
imp 8719 83
all 8720
imp 8721 83
imp 8722 6421
imp 8718 8723
all 8724
spec 291 17 1108
spec 8725 1 8726
spec 8714 5 8727
mp 287 8728 1108
spec 3764 1 3765
subst 4822 8 13 8730 1108
mp 8704 8729 8731
intro 8732
intro 8733
gen 8734
gen 8735
gen 8736
mp 297 8700 8737
intro 8738
= 316 596
imp 8740 83
all 8741
= 565 111
imp 8743 83
all 8744
imp 8745 83
+ 6590 1
= 8747 126
imp 8748 83
all 8749
imp 8750 83
spec 86 126 1108
subst 6462 0 17 1778 8752
intro 8753
= 112 0
imp 8755 83
all 8756
imp 8757 83
spec 273 17 1108
+ 0 126
= 6337 8760
imp 8761 83
all 8762
imp 8763 83
+ 0 5
= 6793 8765
imp 8766 83
all 8767
imp 8768 83
= 127 0
imp 8770 83
all 8771
imp 8772 83
imp 8769 8773
+ 6395 1
= 8775 18
imp 8776 83
all 8777
imp 8778 83
imp 8779 6973
all 8780
spec 165 17 1108
spec 8781 0 8782
spec 8774 111 8783
= 8747 8760
imp 8785 83
all 8786
imp 8787 83
= 6337 6590
imp 8789 83
all 8790
imp 8791 83
+ 433 126
= 6351 8793
imp 8794 83
all 8795
imp 8796 83
+ 8793 1
= 8798 5
imp 8799 83
all 8800
imp 8801 83
imp 8802 6363
imp 8797 8803
+ 0 111
spec 6378 596 6379
spec 8804 8805 8806
= 564 596
= 6336 1
imp 8809 6363
spec 109 564 1108
spec 8810 596 8811
= 1 6590
spec 2855 17 2856
refl 596
law 8815
subst 8813 596 564 8814 8816
mp 8808 8812 8817
mp 8792 8807 8818
= 127 8760
imp 8820 83
all 8821
imp 8822 83
= 8798 433
imp 8824 83
all 8825
imp 8826 83
imp 6385 8802
imp 8827 8828
+ 728 433
+ 8830 1
= 8831 17
imp 8832 83
all 8833
imp 8834 83
= 8831 5
imp 8836 83
all 8837
imp 8838 83
imp 107 8839
imp 8835 8840
all 8841
spec 124 596 1108
spec 8842 111 8843
spec 8829 8805 8844
mp 8751 8845 1108
= 111 8805
imp 4968 6385
spec 109 111 1108
spec 8848 8805 8849
= 1 8760
spec 3 111 1108
refl 8805
law 8853
subst 8851 8805 111 8852 8854
mp 8847 8850 8855
mp 8823 8846 8856
mp 8788 8819 8857
mp 8764 8784 8858
mp 8758 8759 8859
mp 381 8754 8860
intro 8861
= 4963 126
imp 8863 83
all 8864
imp 8865 83
= 8747 562
imp 8867 83
all 8868
imp 8869 83
= 8798 2032
imp 8871 83
all 8872
imp 8873 83
= 2033 5
imp 8875 83
all 8876
imp 8877 83
imp 8878 8802
imp 8874 8879
spec 8842 316 8843
spec 8880 111 8881
= 596 316
= 6590 1
imp 8884 8802
spec 109 596 1108
spec 8885 316 8886
= 1 562
refl 316
law 8889
subst 8888 316 596 1108 8890
mp 8883 8887 8891
mp 8870 8882 8892
= 1915 126
imp 8894 83
all 8895
imp 8896 83
= 4963 1914
imp 8898 83
all 8899
imp 8900 83
= 2033 4978
imp 8902 83
all 8903
imp 8904 83
+ 4978 1
= 8906 5
imp 8907 83
all 8908
imp 8909 83
imp 8910 8878
imp 8905 8911
+ 5735 1
= 8913 17
imp 8914 83
all 8915
imp 8916 83
= 8913 5
imp 8918 83
all 8919
imp 8920 83
imp 107 8921
imp 8917 8922
all 8923
spec 124 316 1108
spec 8924 314 8925
spec 8912 111 8926
= 2027 728
imp 8928 83
all 8929
imp 8930 83
= 2033 729
imp 8932 83
all 8933
imp 8934 83
imp 107 8935
imp 8931 8936
= 6035 2791
imp 8938 83
all 8939
imp 8940 83
+ 5743 1
= 8942 4722
imp 8943 83
all 8944
imp 8945 83
imp 107 8946
imp 8941 8947
all 8948
= 6090 111
imp 8950 83
all 8951
imp 8952 83
+ 5740 1
= 8954 147
imp 8955 83
all 8956
imp 8957 83
imp 107 8958
imp 8953 8959
all 8960
all 8961
spec 156 126 1108
spec 8962 126 8963
spec 8949 1 8964
spec 8937 5 8965
spec 91 126 1108
mp 2019 8966 8967
mp 203 8968 8150
mp 8901 8927 8969
= 314 111
= 1914 1
imp 8972 8910
spec 109 314 1108
spec 8973 111 8974
mp 8971 8975 1108
mp 8897 8970 8976
mp 8866 8893 8977
mp 8751 8862 8978
mp 8746 1108 8979
intro 8980
= 731 126
imp 8982 83
all 8983
imp 8984 83
spec 8983 1 1108
= 6222 6590
+ 1 729
= 8988 2854
= 729 126
imp 8989 8990
+ 1 5743
= 8992 13
= 5743 5
imp 8993 8994
all 8995
spec 46 565 1108
spec 8996 111 8997
spec 8991 126 8998
= 730 1
+ 1914 565
+ 4978 729
= 9002 1
* 433 25
* 728 134
= 9005 1
= 9005 731
refl 9004
law 9008
subst 9007 25 5 1108 9009
subst 9006 562 6590 1108 9010
= 1 9005
* 728 112
+ 4978 731
= 9013 9014
* 2791 8
+ 4722 4724
= 9016 9017
all 9018
spec 74 433 1108
spec 9019 17 9020
spec 9015 1 9021
subst 9012 9004 9001 9022 9009
subst 9003 9004 6590 9011 9023
= 730 8988
= 1 4978
refl 1914
law 9027
subst 9026 1914 126 1108 9028
refl 6222
law 9030
subst 9025 126 1914 9029 9031
subst 9000 9001 6590 9024 9032
mp 8987 8999 9033
mp 8743 8986 9034
intro 9035
mp 8985 1108 9036
intro 9037
gen 9038
mp 106 1108 9039
intro 9040
dne 9041
mp 8746 1108 9042
intro 9043
mp 199 8981 9044
intro 9045
dne 9046
mp 8746 1108 9047
intro 9048
gen 9049
mp 8742 1108 9050
intro 9051
dne 9052
mp 8708 1108 9053
intro 9054
gen 9055
mp 278 1108 9056
intro 9057
dne 9058
intro 9059
intro 9060
gen 9061
gen 9062
gen 9063
mp 292 8739 9064
intro 9065
spec 213 1 1108
spec 212 0 9067
mp 272 9068 1108
mp 96 9069 1739
intro 9070
gen 9071
mp 274 9066 9072
intro 9073
spec 4085 1 1108
subst 514 5 254 1108 2255
= 3853 1
= 3856 1
+ 1 55
= 3859 8
refl 9079
law 9081
subst 9080 55 1 2523 9082
= 3856 3211
refl 1302
law 9085
subst 9084 55 1 2523 9086
subst 9078 9079 254 9083 9087
spec 1303 1 1309
subst 9077 1302 254 9088 9089
= 843 64
subst 9091 224 1207 1223 4030
subst 3950 1301 254 9090 9092
subst 3950 254 5 9076 9093
mp 259 9075 9094
intro 9095
mp 4087 1108 9096
intro 9097
gen 9098
mp 257 1108 9099
intro 9100
dne 9101
intro 9102
mp 263 1108 9103
spec 3560 1 1108
subst 4028 236 5 1108 4030
subst 475 236 254 9093 9106
mp 255 9105 9107
intro 9108
mp 3562 1108 9109
intro 9110
gen 9111
mp 261 1108 9112
intro 9113
dne 9114
intro 9115
mp 264 9104 9116
intro 9117
gen 9118
mp 268 9074 9119
intro 9120
spec 212 51 9067
spec 216 1 1108
spec 215 51 9123
mp 245 1108 1108
intro 9125
intro 9126
mp 247 1108 9127
intro 9128
dne 9129
spec 222 51 1108
mp 231 9130 9131
mp 235 1108 1108
intro 9133
intro 9134
mp 243 9132 9135
intro 9136
dne 9137
mp 235 9124 9138
mp 1179 9122 9139
mp 341 9140 6989
intro 9141
intro 9142
gen 9143
gen 9144
mp 253 9121 9145
intro 9146
gen 7209
mp 223 9147 9148
intro 9149
+ 3767 1
= 9151 2504
imp 9152 83
all 9153
imp 9154 83
= 6793 18
imp 9156 83
all 9157
imp 9158 83
imp 9159 6327
all 9160
spec 165 5 1108
spec 9161 1 9162
spec 163 51 9163
= 168 2504
imp 9165 83
all 9166
imp 9167 83
= 9151 167
imp 9169 83
all 9170
imp 9171 83
+ 2853 1
= 9173 344
imp 9174 83
all 9175
imp 9176 83
= 9173 5
imp 9178 83
all 9179
imp 9180 83
imp 1440 9181
imp 9177 9182
+ 2858 1
= 9184 17
imp 9185 83
all 9186
imp 9187 83
= 9184 5
imp 9189 83
all 9190
imp 9191 83
imp 107 9192
imp 9188 9193
all 9194
spec 124 2504 1108
spec 9195 6 9196
spec 9183 1341 9197
= 2504 6
imp 3769 9181
spec 109 2504 1108
spec 9200 6 9201
subst 8511 6 1252 3784 8513
subst 3769 1252 6 9203 3766
mp 9199 9202 9204
mp 9172 9198 9205
= 7 2504
imp 9207 83
all 9208
imp 9209 83
spec 1674 1341 1679
mp 172 9211 1108
= 192 1341
spec 2497 1341 2498
subst 2505 1341 218 2503 2520
subst 2496 218 1341 9215 2530
mp 9213 9214 9216
mp 9210 9212 9217
mp 9168 9206 9218
mp 9155 9164 9219
intro 9220
gen 9221
gen 9222
mp 217 9150 9223
intro 9224
spec 1677 1 1678
spec 2489 5 9226
imp 476 1440
imp 120 9228
spec 209 5 1108
spec 9229 1 9230
mp 107 9231 1108
mp 186 9232 1108
mp 185 9227 9233
mp 203 9234 1108
mp 2403 2404 9235
intro 9236
dne 9237
intro 9238
intro 9239
gen 9240
gen 9241
mp 214 9225 9242
intro 9243
mp 191 8566 1108
spec 973 1 1108
+ 431 5
= 9247 1
= 1 132
refl 134
law 9250
subst 9249 134 17 1108 9251
subst 487 17 134 9252 1777
= 9247 127
+ 51 5832
+ 111 192
+ 126 6
= 1 9257
= 9257 1
+ 111 218
+ 126 1252
= 9261 1
+ 51 112
+ 51 6386
= 9264 218
spec 2855 1 2856
refl 9263
law 9267
subst 9265 112 5832 9266 9268
+ 126 218
+ 51 127
= 9270 9271
+ 433 8
+ 5 1909
= 9273 9274
all 9275
spec 34 111 1108
spec 9276 51 9277
spec 9272 1 9278
subst 9262 9263 9255 9269 9279
= 9257 127
refl 9256
law 9282
subst 9281 192 218 2530 9283
subst 9259 9260 9255 9280 9284
subst 9258 9256 9255 9285 9283
+ 2824 1
+ 2826 5
= 9288 1
+ 2826 1
= 9290 9271
spec 1256 111 1257
spec 9291 1 9292
subst 9289 9263 9255 9269 9293
= 9247 13
refl 454
law 9296
subst 9295 344 2824 2877 9297
subst 9248 9287 9255 9294 9298
subst 9248 9255 9256 9286 9299
subst 9254 192 5 8252 9300
subst 9248 134 17 9253 9301
mp 1574 9246 9302
intro 9303
mp 975 1108 9304
intro 9305
gen 9306
mp 195 9245 9307
intro 9308
dne 9309
mp 1577 1108 9310
intro 9311
= 111 112
subst 9313 0 1 6503 6509
subst 6495 25 5 1108 9314
mp 37 1108 9315
intro 9316
dne 9317
mp 1577 1108 9318
intro 9319
mp 191 9312 9320
intro 9321
dne 9322
mp 1577 1108 9323
intro 9324
gen 9325
mp 106 1108 9326
intro 9327
dne 9328
intro 9329
intro 9330
gen 9331
gen 9332
mp 210 9244 9333
intro 9334
= 8 167
imp 9336 83
all 9337
imp 9338 83
imp 883 9339
all 9340
imp 205 9341
all 9342
imp 96 83
imp 9344 272
all 9345
ind 205
mp 96 1108 1739
intro 9348
dne 9349
intro 9350
gen 9351
mp 9346 9347 9352
= 25 344
imp 9354 83
all 9355
imp 9356 83
= 8 431
imp 9358 83
all 9359
imp 9360 83
spec 174 1 1108
spec 173 17 9362
spec 1938 1 1108
imp 1932 7583
spec 174 17 1108
spec 9365 1 9366
mp 120 9367 1108
subst 1536 192 5 8252 9368
mp 1577 1108 9369
intro 9370
mp 2396 9364 9371
mp 1427 9363 9372
subst 9361 192 5 8252 9373
mp 9357 1108 9374
intro 9375
gen 9376
mp 195 9245 9377
intro 9378
dne 9379
mp 9339 1108 9380
intro 9381
spec 96 6 1108
subst 3092 0 1 6503 9383
mp 9339 1108 9384
intro 9385
mp 191 9382 9386
intro 9387
dne 9388
intro 9389
gen 9390
intro 9391
gen 9392
mp 9343 9353 9393
mp 206 9335 9394
intro 9395
= 192 0
imp 9397 83
= 6 192
imp 9399 83
all 9400
imp 9401 83
imp 9398 9402
imp 197 9403
all 9404
imp 4851 83
= 0 192
imp 9407 83
all 9408
imp 9409 83
imp 9406 9410
ind 197
mp 4851 1108 1783
intro 9413
dne 9414
intro 9415
mp 9411 9412 9416
= 192 192
spec 9400 1 1108
refl 192
law 9420
mp 9418 9419 9421
intro 9422
intro 9423
intro 9424
gen 9425
mp 9405 9417 9426
mp 198 9396 9427
intro 9428
mp 185 9227 1108
spec 109 1 1108
spec 108 5 9431
mp 226 9432 5602
mp 203 9430 9433
mp 2403 2404 9434
intro 9435
intro 9436
gen 9437
gen 9438
mp 189 9429 9439
intro 9440
nz 1
law 9442
+ 5 192
= 9444 2508
+ 1 6
= 9446 1228
= 6 0
imp 9447 9448
+ 1 167
= 9450 13
= 167 5
imp 9451 9452
all 9453
spec 46 192 1108
spec 9454 0 9455
spec 9449 5 9456
+ 17 6
= 9458 1
+ 167 5
= 9460 1
subst 9461 5 2508 6602 1108
+ 51 13
= 1 9460
+ 3696 5
= 9465 1
+ 51 18
= 9467 218
refl 1254
law 9469
subst 9468 8 13 8730 9470
spec 3721 1 3722
subst 9466 1254 9463 9471 9472
= 9460 13
refl 7
law 9475
subst 9474 6 1252 3784 9476
subst 9461 1253 9463 9473 9477
subst 9464 7 9463 9478 9476
+ 5 218
+ 17 1252
= 9481 1
spec 3709 1 3715
subst 9482 1254 9463 9471 9483
= 9458 25
refl 9444
law 9486
subst 9485 192 218 2530 9487
subst 9459 9480 9463 9484 9488
subst 9459 9463 7 9479 9489
subst 9459 7 2508 9462 9490
mp 9445 9457 9491
mp 9397 9443 9492
mp 83 1108 9493
intro 9494
gen 9495
mp 178 1108 9496
intro 9497
dne 9498
intro 9499
gen 9500
mp 181 9441 9501
intro 9502
spec 1670 1 1108
+ 344 5
= 9505 192
subst 514 5 25 6481 2255
= 9505 1
+ 51 42
s 25
s 134
= 1 9511
= 9511 1
+ 42 51
+ 623 51
= 9515 1
+ 1 3696
= 9480 1254
spec 34 1 1108
spec 33 51 9519
spec 9518 17 9520
+ 1 3767
+ 5 2853
= 9523 8
spec 5833 51 5834
refl 9522
law 9526
subst 9524 3767 3696 9525 9527
= 6271 3711
spec 23 1 1108
spec 22 17 9530
spec 9529 51 9531
subst 9516 9522 9517 9528 9532
subst 9516 9517 9509 9521 9533
s 42
= 1 9515
+ 42 0
s 9537
+ 623 0
s 9539
= 9540 192
add0 42
law 9542
refl 9538
law 9544
subst 9541 9537 42 9543 9545
addS 42 0
law 9547
subst 9516 9538 9535 9546 9548
refl 9514
law 9550
subst 9536 9514 9535 9549 9551
= 9511 192
refl 9510
law 9554
subst 9553 25 42 5835 9555
subst 9513 9535 9514 9552 9556
subst 9513 9514 9509 9534 9557
subst 9512 9510 9509 9558 9555
+ 2824 5
= 9560 1
+ 51 134
= 9562 218
refl 3708
law 9564
subst 9563 25 42 5835 9565
= 9287 9263
spec 1256 17 1257
spec 9567 1 9568
subst 9561 3708 9509 9566 9569
= 9505 13
= 344 1
= 1 2853
= 2853 1
= 2862 192
refl 3771
law 9576
subst 9575 3770 17 5622 9577
addS 17 0
law 9579
subst 9574 3771 167 9578 9580
refl 3767
law 9582
subst 9573 3767 167 9581 9583
subst 9572 3767 3696 9525 9584
refl 168
law 9586
subst 9571 167 3696 9585 9587
subst 9508 3720 9509 9570 9588
subst 9508 9509 9510 9559 9589
subst 9506 25 5 9507 9590
mp 169 9504 9591
intro 9592
mp 1672 1108 9593
intro 9594
gen 9595
mp 106 1108 9596
intro 9597
dne 9598
intro 9599
gen 9600
gen 9601
mp 175 9503 9602
intro 9603
spec 129 1 1108
+ 112 5
= 9606 18
= 6793 112
= 6386 111
imp 9608 9609
= 6394 8
= 6393 5
imp 9611 9612
all 9613
spec 40 112 1108
spec 9614 17 9615
spec 9610 5 9616
+ 6386 17
= 9618 1
+ 1 623
+ 132 5
= 1 9621
= 9621 1
+ 561 5
= 9624 1
+ 5 5832
spec 3713 1 3714
spec 32 111 9627
+ 17 6386
= 9629 25
refl 3711
law 9631
subst 9630 112 5832 9266 9632
+ 17 127
= 6280 9634
spec 3817 111 3818
spec 9635 1 9636
subst 9625 3711 9626 9633 9637
subst 9625 9626 9620 9628 9638
= 9621 13
refl 158
law 9641
subst 9640 134 623 6125 9642
subst 9623 6271 9620 9639 9643
subst 9622 158 9620 9644 9642
+ 5832 5
+ 6176 17
= 9647 1
+ 1 134
+ 5 132
= 9650 8
refl 9649
law 9652
subst 9651 134 623 6125 9653
+ 6176 1
= 9655 6776
spec 22 111 9530
spec 9656 5 9657
subst 9648 9649 9620 9654 9658
= 9618 42
refl 9606
law 9661
subst 9660 112 5832 9266 9662
subst 9619 9646 9620 9659 9663
subst 9619 9620 158 9645 9664
subst 9619 158 18 1108 9665
mp 9607 9617 9666
mp 113 9605 9667
intro 9668
mp 131 1108 9669
intro 9670
gen 9671
mp 161 1108 9672
intro 9673
dne 9674
intro 9675
gen 9676
gen 9677
gen 9678
mp 166 9604 9679
intro 9680
= 2764 145
imp 9682 83
all 9683
imp 9684 83
= 2776 2603
imp 9686 83
all 9687
imp 9688 83
+ 2671 316
+ 2603 9690
= 9691 145
spec 9687 9690 1108
+ 2676 64
+ 2622 9694
= 9695 6687
= 1 6403
refl 6395
law 9698
subst 9697 6395 126 1108 9699
subst 3491 126 6395 9700 7732
* 6403 5
+ 2676 9702
+ 2622 9703
* 6403 1
= 9704 9705
= 1 6386
refl 112
law 9708
subst 9707 112 17 1108 9709
subst 487 17 112 9710 1777
= 9704 1
* 111 433
+ 2671 9713
+ 6760 9714
+ 64 9715
* 6395 112
* 6403 6386
= 1 9718
= 9718 1
* 6183 5832
+ 17 728
* 9722 6176
= 9723 1
+ 64 2671
+ 6760 9713
+ 9725 9726
+ 1746 2676
* 126 728
+ 6766 9729
+ 9728 9730
= 9731 1
+ 2671 9726
+ 64 9733
+ 2676 9730
+ 1746 9735
+ 1746 1
= 9736 9737
+ 2676 6771
+ 6766 2677
= 9739 9740
+ 9713 8
+ 9713 1
+ 5 9743
= 9742 9744
all 9745
spec 34 2671 1108
spec 9746 6760 9747
spec 9741 9713 9748
refl 9734
law 9750
subst 9738 9733 9715 9749 9751
+ 9728 1
+ 1746 2677
= 9753 9754
* 17 111
+ 9756 5
+ 9757 1
+ 9756 8
= 9758 9759
all 9760
spec 23 64 1108
spec 9761 2671 9762
spec 9755 9726 9763
subst 9732 9734 9716 9752 9764
* 5 5832
* 433 5832
+ 9766 9767
* 17 6176
* 728 6176
+ 9769 9770
= 9771 1
+ 9725 9767
+ 9728 9770
= 9774 9753
= 9770 1
+ 565 2603
+ 729 2622
= 9778 1
+ 6760 2603
+ 6766 2622
= 9781 6771
spec 6803 111 6804
refl 9780
law 9784
subst 9782 2603 9713 9783 9785
+ 1 2622
= 9778 9787
refl 9777
law 9789
subst 9788 565 6760 6805 9790
subst 9779 9780 9726 9786 9791
* 728 8
+ 729 731
= 9793 9794
spec 9019 1 9020
spec 9795 111 9796
subst 9776 9777 9726 9792 9797
refl 9773
law 9799
subst 9775 9767 9726 9798 9800
+ 1 9770
= 9771 9802
= 9769 1
+ 59 2671
+ 69 2676
= 9806 2678
refl 9805
law 9808
subst 9807 59 64 1752 9809
* 111 8
+ 147 275
= 9811 9812
all 9813
spec 74 5 1108
spec 9814 1 9815
spec 72 111 9816
subst 9804 9805 9725 9810 9817
refl 9768
law 9819
subst 9803 9766 9725 9818 9820
subst 9772 9773 9727 9801 9821
* 9722 1
+ 70 731
= 9823 9824
* 134 1
+ 275 59
= 9826 9827
all 9828
spec 80 5 1108
spec 9829 433 9830
spec 9825 5832 9831
subst 9724 9768 9727 9822 9832
subst 9724 9727 9716 9765 9833
* 6183 112
* 9722 6386
= 9836 9823
refl 9835
law 9838
subst 9837 112 5832 9266 9839
* 1 6386
= 9718 9841
spec 5905 5 5906
refl 9717
law 9844
subst 9842 6395 6183 9843 9845
subst 9720 9835 9721 9840 9846
subst 9720 9721 9716 9834 9847
subst 9719 9717 9716 9848 9845
+ 6760 2671
+ 64 9850
+ 9713 9851
+ 6766 2676
+ 1746 9853
+ 9729 9854
= 9855 1
+ 9713 9850
+ 64 9857
+ 9729 9853
+ 1746 9859
= 9860 9737
= 9859 1
+ 9713 2671
+ 6760 9863
+ 9729 2676
+ 6766 9865
= 9866 6771
+ 9729 1
+ 1 9729
= 9868 9869
spec 15 9713 1108
spec 9870 2671 9871
refl 9864
law 9873
subst 9867 9863 9714 9872 9874
+ 9729 6771
+ 6766 9868
= 9876 9877
* 433 2791
+ 9879 8
+ 9879 1
+ 5 9881
= 9880 9882
all 9883
spec 34 9713 1108
spec 9884 6760 9885
spec 9878 2671 9886
subst 9862 9864 9715 9875 9887
refl 9858
law 9889
subst 9861 9857 9715 9888 9890
+ 9729 9737
+ 1746 9868
= 9892 9893
spec 9884 64 9885
spec 9894 9850 9895
subst 9856 9858 9716 9891 9896
* 6395 1
+ 2671 9898
+ 9713 9899
+ 9729 9703
= 9901 9868
= 9703 1
+ 64 6760
+ 2671 9904
+ 1746 6766
+ 2676 9906
= 9907 1
+ 2671 6760
+ 64 9909
+ 2676 6766
+ 1746 9911
= 9912 9737
spec 2679 6760 2680
refl 9910
law 9915
subst 9913 9909 9850 9914 9916
+ 2676 9737
= 9918 9754
spec 9746 64 9747
spec 9919 6760 9920
subst 9908 9910 9851 9917 9921
= 9703 2677
= 9702 1
* 6183 1
* 9722 5
= 9926 1
+ 59 565
+ 69 729
= 9929 1
+ 64 565
+ 1746 729
= 9932 9737
refl 9931
law 9934
subst 9933 565 6760 6805 9935
= 9929 8988
refl 9928
law 9938
subst 9937 59 64 1752 9939
subst 9930 9931 9904 9936 9940
spec 9825 1 9831
subst 9927 9928 9904 9941 9942
= 9702 64
refl 9898
law 9945
subst 9944 6395 6183 9843 9946
subst 9924 9925 9904 9943 9947
refl 9899
law 9949
subst 9923 9898 9904 9948 9950
subst 9903 9905 9851 9922 9951
refl 9900
law 9953
subst 9902 9899 9851 9952 9954
+ 1 9703
= 9704 9956
+ 2603 9899
refl 9958
law 9959
subst 9957 2603 9713 9783 9960
subst 9712 9900 9852 9955 9961
subst 9712 9852 9716 9897 9962
subst 9712 9716 9717 9849 9963
subst 9706 112 17 9711 9964
subst 9696 6395 126 9701 9965
mp 9692 9693 9966
intro 9967
mp 9689 1108 9968
intro 9969
gen 9970
mp 115 1108 9971
intro 9972
dne 9973
mp 9685 1108 9974
intro 9975
gen 9976
mp 130 1108 9977
intro 9978
dne 9979
intro 9980
intro 9981
gen 9982
gen 9983
gen 9984
gen 9985
mp 157 9681 9986
intro 9987
+ 433 111
+ 9989 1
= 9990 132
imp 9991 83
all 9992
imp 9993 83
+ 728 126
+ 9995 1
= 9996 9989
imp 9997 83
all 9998
imp 9999 83
+ 9989 8
= 10001 132
spec 9998 8 1108
+ 9995 18
= 10004 5832
= 10004 6404
= 10004 1
+ 5 6725
+ 1 10008
+ 6395 112
+ 6403 6386
= 1 10011
= 10011 1
+ 6183 5832
+ 9722 6176
= 10015 1
+ 1 6725
+ 5 10017
spec 32 6725 9627
+ 433 5832
+ 5 10020
+ 728 6176
+ 17 10022
= 10023 25
= 10022 1
+ 1 9989
+ 5 9995
= 10027 8
spec 5905 111 5906
refl 10026
law 10030
subst 10028 9989 6725 10029 10031
+ 2791 8
+ 5 6035
= 10033 10034
all 10035
spec 34 433 1108
spec 10036 1 10037
spec 5789 111 10038
subst 10025 10026 10017 10032 10039
refl 10021
law 10041
subst 10024 10020 10017 10040 10042
+ 9722 1
+ 17 2027
= 10044 10045
spec 3817 433 3818
spec 10046 5832 10047
subst 10016 10021 10018 10043 10048
subst 10016 10018 10009 10019 10049
+ 6183 112
+ 9722 6386
= 10052 10044
refl 10051
law 10054
subst 10053 112 5832 9266 10055
+ 1 6386
= 10011 10057
refl 10010
law 10059
subst 10058 6395 6183 9843 10060
subst 10013 10051 10014 10056 10061
subst 10013 10014 10009 10050 10062
subst 10012 10010 10009 10063 10060
+ 6725 13
+ 6735 6251
= 10066 1
+ 1 6183
+ 111 10068
+ 5 9722
+ 126 10070
= 10071 1
+ 111 6183
+ 1 10073
+ 126 9722
+ 5 10075
= 10076 8
+ 126 25
= 10078 9634
spec 9276 5 9277
spec 10079 433 10080
refl 10074
law 10082
subst 10077 10073 10008 10081 10083
spec 9276 1 9277
spec 6777 6183 10085
subst 10072 10074 10009 10084 10086
+ 433 13
+ 111 10088
+ 728 6251
+ 126 10090
= 10091 127
= 10090 1
+ 1 6395
+ 5 6403
= 10095 8
refl 10094
law 10097
subst 10096 6395 6183 9843 10098
spec 5789 5 10038
subst 10093 10094 10068 10099 10100
refl 10089
law 10102
subst 10092 10088 10068 10101 10103
+ 6735 1
+ 126 2027
= 10105 10106
= 8775 9273
all 10108
spec 23 111 1108
spec 10109 433 10110
spec 10107 13 10111
subst 10067 10089 10069 10104 10112
subst 10067 10069 10009 10087 10113
+ 6725 8
+ 6735 18
= 10116 10105
refl 10115
law 10118
subst 10117 8 13 8730 10119
+ 1 18
= 10004 10121
refl 10001
law 10123
subst 10122 9989 6725 10029 10124
subst 10007 10115 10065 10120 10125
subst 10007 10065 10009 10114 10126
subst 10007 10009 10010 10064 10127
subst 10006 112 17 9711 10128
subst 10005 6395 126 9701 10129
mp 10002 10003 10130
intro 10131
mp 10000 1108 10132
intro 10133
gen 10134
mp 115 1108 10135
intro 10136
dne 10137
mp 9994 1108 10138
intro 10139
gen 10140
mp 130 1108 10141
intro 10142
dne 10143
intro 10144
intro 10145
gen 10146
gen 10147
gen 10148
gen 10149
mp 144 9988 10150
intro 10151
= 6775 17
spec 1911 8 1108
+ 433 18
= 10155 1
= 10155 13
= 1 6393
refl 6386
law 10159
subst 10158 6386 111 1108 10160
refl 111
law 10162
subst 3463 111 6386 10161 10163
+ 1 6176
+ 6393 5
= 1 10166
= 10166 1
+ 6292 5
= 10169 1
+ 5 2854
spec 32 126 9627
+ 17 6395
= 10173 25
spec 5778 1 5779
refl 6776
law 10176
subst 10174 127 2854 10175 10177
+ 17 1909
= 6293 10179
spec 3817 126 3818
spec 10180 1 10181
subst 10170 6776 10171 10178 10182
subst 10170 10171 10165 10172 10183
= 10166 13
spec 5778 5 5779
refl 6793
law 10187
subst 10185 6386 6176 10186 10188
subst 10168 9655 10165 10184 10189
subst 10167 6793 10165 10190 10188
+ 126 13
+ 433 6251
= 10193 1
+ 5 6393
= 10195 8
refl 10057
law 10197
subst 10196 6386 6176 10186 10198
spec 5790 1 5791
spec 9275 5 10200
subst 10194 10057 10165 10199 10201
= 10155 1909
refl 6775
law 10204
subst 10203 8 13 8730 10205
subst 10156 10192 10165 10202 10206
subst 10156 10165 6793 10191 10207
subst 10157 6386 111 10164 10208
subst 10156 112 17 9711 10209
mp 10153 10154 10210
intro 10211
mp 1913 1108 10212
intro 10213
gen 10214
mp 115 1108 10215
intro 10216
dne 10217
mp 6327 1108 10218
intro 10219
gen 10220
mp 115 1108 10221
intro 10222
dne 10223
intro 10224
intro 10225
gen 10226
gen 10227
gen 10228
mp 125 10152 10229
intro 10230
= 2508 1
spec 105 0 1108
= 3770 1
subst 10234 5 1 1108 3774
mp 10232 10233 10235
intro 10236
intro 10237
gen 10238
gen 10239
mp 110 10231 10240
intro 10241
= 1341 192
spec 99 51 1108
= 1 6
subst 10245 192 218 2530 9421
subst 2506 218 192 10246 2503
mp 10243 10244 10247
intro 10248
gen 10249
mp 102 10242 10250
intro 10251
spec 94 1 1108
mp 3 10253 7417
intro 10254
gen 10255
mp 97 10252 10256
intro 10257
= 1228 1
spec 89 0 1108
mp 10259 10260 2512
intro 10261
gen 10262
mp 92 10258 10263
intro 10264
* 1 0
= 10266 0
spec 84 0 1108
mul0 1
law 10269
mp 10267 10268 10270
intro 10271
gen 10272
mp 87 10265 10273
intro 10274
* 596 5
= 10276 1
* 1 18
* 5 596
= 10279 1
+ 1749 64
+ 2671 1746
= 10282 1
+ 70 64
+ 147 1746
= 10285 6951
spec 66 1 1108
spec 65 5 10287
refl 10284
law 10289
subst 10286 64 59 10288 10290
+ 1 1746
= 10282 10292
spec 65 17 10287
refl 10281
law 10295
subst 10293 1749 70 10294 10296
subst 10283 10284 77 10291 10297
* 5 112
+ 2671 59
= 10299 10300
spec 73 17 3193
spec 10301 5 10302
subst 10280 10281 77 10298 10303
* 596 1
* 1 596
= 10305 10306
spec 66 18 1108
spec 10307 1 10308
subst 10277 10278 77 10304 10309
gen 10310
gen 10311
gen 10312
mp 81 10275 10313
intro 10314
* 17 9444
* 17 192
+ 69 10317
= 10316 10318
imp 72 10319
all 10320
* 5 1228
+ 59 4904
= 10322 10323
ind 72
* 17 2508
= 10326 1
= 69 1
+ 59 0
+ 69 0
= 10330 367
= 1 4908
refl 4904
law 10333
subst 10332 4904 0 4913 10334
refl 10329
law 10336
subst 10331 0 4904 10335 10337
= 1 10330
add0 59
law 10340
subst 10339 10329 59 10341 10337
subst 10328 10329 10323 10338 10342
= 10326 70
refl 10322
law 10345
subst 10344 1228 1 2512 10346
subst 10327 59 10323 10343 10347
mp 10324 10325 10348
* 111 9458
= 10350 1
* 17 9
s 18
* 111 10353
= 10354 1
+ 68 17
* 111 18
+ 10357 111
= 10358 1
+ 71 17
+ 392 147
+ 10361 111
= 10362 1
+ 70 17
+ 69 10364
+ 147 111
+ 392 10366
= 10367 393
* 111 6
= 1 10369
mulS 17 1
law 10371
refl 10317
law 10373
subst 10370 10317 10364 10372 10374
refl 10365
law 10376
subst 10368 10364 10317 10375 10377
+ 10361 1
+ 392 6951
= 10379 10380
+ 7461 1
+ 459 8
= 10382 10383
all 10384
spec 23 69 1108
spec 10385 70 10386
spec 10381 17 10387
subst 10363 10365 10318 10378 10388
= 10358 5832
refl 10356
law 10391
subst 10390 68 71 1108 10392
subst 10359 10360 10318 10389 10393
mulS 17 8
law 10395
subst 10355 10356 10318 10394 10396
= 10350 275
addS 5 1
law 10399
refl 10316
law 10401
subst 10398 9444 9 10400 10402
subst 10351 10352 10318 10397 10403
intro 10404
gen 10405
mp 10321 10349 10406
gen 10407
gen 10408
mp 75 10315 10409
intro 10410
* 5 192
* 192 5
= 10412 10413
imp 65 10414
all 10415
= 10266 48
ind 65
= 4904 1
subst 2336 48 0 2335 2338
subst 10419 0 48 10420 10270
mp 10417 10418 10421
* 17 6
= 10423 1
+ 59 5
+ 69 17
= 10426 1
+ 64 5
* 6 17
= 1 10429
spec 62 1 1108
spec 61 5 10431
refl 10413
law 10433
subst 10430 10413 10428 10432 10434
= 10426 42
refl 10425
law 10437
subst 10436 59 64 1108 10438
subst 10427 10428 10413 10435 10439
mulS 5 1
law 10441
subst 10424 10425 10413 10440 10442
intro 10443
gen 10444
mp 10416 10422 10445
gen 10446
mp 67 10411 10447
intro 10448
* 6 192
+ 10412 192
= 10450 10451
imp 61 10452
all 10453
+ 10266 0
= 8390 10455
ind 61
= 8394 1
= 1 4905
add0 10266
law 10460
refl 10455
law 10462
subst 10459 10455 10266 10461 10463
= 1 4904
refl 10266
law 10466
subst 10465 10266 0 10270 10467
subst 1733 10266 10455 10464 10468
subst 10458 0 10455 10469 8398
mp 10456 10457 10470
* 167 6
= 10472 1
+ 7624 167
= 10474 1
+ 60 6
+ 69 5
+ 10477 167
= 10478 1
+ 60 5
s 10480
+ 10477 17
s 10482
= 10483 1
+ 10425 1
s 10485
+ 10426 5
s 10487
= 10488 1
+ 10425 192
+ 10426 6
= 10491 9446
= 1 10423
refl 10412
law 10494
subst 10493 10412 10425 10442 10495
refl 10490
law 10497
subst 10492 10425 10412 10496 10498
= 1 10491
addS 10425 1
law 10501
subst 10500 10490 10486 10502 10498
subst 10489 10490 10451 10499 10503
= 10483 192
+ 10477 1
+ 367 5
= 10506 10507
+ 7415 1
+ 393 5
= 10509 10510
all 10511
spec 29 59 1108
spec 10512 1 10513
spec 10508 5 10514
refl 10481
law 10516
subst 10505 10480 10485 10515 10517
subst 10484 10486 10451 10504 10518
addS 60 5
law 10520
subst 10479 10481 10451 10519 10521
= 10474 9450
subst 10523 58 60 1108 8520
subst 10475 10476 10451 10522 10524
mulS 6 1
law 10526
subst 10473 8518 10451 10525 10527
intro 10528
gen 10529
mp 10454 10471 10530
gen 10531
mp 63 10449 10532
intro 10533
* 51 192
= 10535 192
imp 56 10536
all 10537
* 51 0
= 10539 0
ind 56
mul0 51
law 10542
mp 10540 10541 10543
* 51 6
= 10545 1
+ 55 51
+ 1284 51
= 10548 1
+ 55 0
s 10550
+ 1284 0
s 10552
= 10553 1
subst 2522 55 1 1108 2525
= 10553 192
add0 55
law 10557
refl 10551
law 10559
subst 10556 10550 55 10558 10560
subst 10554 2491 192 10555 10561
addS 55 0
law 10563
subst 10549 10551 192 10562 10564
mulS 51 1
law 10566
subst 10546 10547 192 10565 10567
intro 10568
gen 10569
mp 10538 10544 10570
mp 57 10534 10571
intro 10572
= 3182 1
+ 10266 1
+ 4904 5
= 10576 1
= 10576 13
refl 10575
law 10579
subst 10578 10266 0 10270 10580
subst 10577 2 1 7417 10581
mulS 1 0
law 10583
subst 10574 10575 1 10582 10584
gen 10585
mp 54 10573 10586
intro 10587
* 0 192
= 10589 0
imp 49 10590
all 10591
= 869 0
ind 49
mp 10593 10594 3339
* 0 6
= 10596 1
+ 48 0
+ 675 0
= 10599 1
add0 48
law 10601
subst 10600 48 0 1108 10602
mulS 0 1
law 10604
subst 10597 10598 0 10603 10605
intro 10606
gen 10607
mp 10592 10595 10608
mp 50 10588 10609
intro 10610
= 112 25
imp 10612 4940
= 127 8
imp 10614 5015
all 10615
spec 40 17 1108
spec 10616 5 10617
spec 10613 1 10618
= 623 1
spec 14 5 2502
subst 10620 13 8 10621 1108
subst 6488 42 8 10622 5835
mp 36 10619 10623
intro 10624
gen 10625
gen 10626
gen 10627
mp 47 10611 10628
intro 10629
+ 17 192
= 10631 9444
imp 10632 37
imp 38 10633
all 10634
= 2508 1228
imp 10636 103
ind 38
subst 10234 1228 1 2512 1108
subst 475 2508 1 10639 6602
intro 10640
mp 10637 10638 10641
= 9510 9
inj 25 8
law 10644
+ 111 6
= 10646 1
subst 10647 9444 9 10400 1108
= 1 10646
addS 17 1
law 10650
refl 10631
law 10652
subst 10649 10631 9510 10651 10653
subst 9513 10631 9 10648 10654
mp 10643 10645 10655
mp 36 1108 10656
intro 10657
intro 10658
gen 10659
mp 10635 10642 10660
gen 10661
gen 10662
mp 41 10630 10663
intro 10664
+ 111 18
= 10666 1
+ 596 5
= 10668 1
+ 6251 1
+ 17 112
= 613 10671
spec 3817 17 3818
spec 10672 1 10673
= 10668 13
refl 19
law 10676
subst 10675 18 6251 6257 10677
subst 10669 10670 31 10674 10678
= 1 10668
+ 596 1
+ 111 25
= 10681 10682
spec 6795 5 6796
spec 10683 1 10684
subst 10680 19 20 10685 10677
subst 10667 19 31 10679 10686
gen 10687
gen 10688
gen 10689
mp 35 10665 10690
intro 10691
+ 17 13
+ 134 17
= 1 10694
spec 6795 1 6796
spec 3816 5 10696
refl 26
law 10698
subst 10695 26 10693 10697 10699
= 10666 112
refl 20
law 10702
subst 10701 8 13 8730 10703
subst 10667 10693 26 10700 10704
subst 10669 20 26 10705 10685
gen 10706
gen 10707
gen 10708
mp 30 10692 10709
intro 10710
+ 18 192
+ 17 9444
= 10712 10713
imp 21 10714
all 10715
+ 8 0
+ 5 1228
= 10717 10718
ind 21
+ 18 0
= 10721 1
= 18 25
= 1 2508
refl 1228
law 10725
subst 10724 1228 1 2512 10726
subst 10723 1 1228 10727 6604
add0 8
law 10729
subst 10722 8 10718 10728 10730
mp 10719 10720 10731
+ 596 6
= 10733 1
s 19
s 10668
= 10736 1
s 20
s 10666
= 10739 1
+ 17 9
+ 111 10353
= 10742 112
= 1 9458
subst 10744 9444 9 10400 9487
refl 10741
law 10746
subst 10743 9 9444 10745 10747
= 1 10742
addS 17 8
law 10750
subst 10749 10741 10738 10751 10747
subst 10740 10741 10713 10748 10752
= 10736 192
refl 10735
law 10755
subst 10754 19 20 1108 10756
subst 10737 10738 10713 10753 10757
addS 18 1
law 10759
subst 10734 10735 10713 10758 10760
intro 10761
gen 10762
mp 10716 10732 10763
gen 10764
gen 10765
mp 24 10711 10766
intro 10767
+ 192 5
= 9444 10769
imp 14 10770
all 10771
= 1228 2
ind 14
= 1 8765
refl 2
law 10776
subst 10775 2 1 7417 10777
subst 10232 1 2 10778 2512
mp 10773 10774 10779
= 10353 1
s 13
+ 6 17
= 1 10783
spec 11 1 1108
spec 10 5 10785
refl 10769
law 10787
subst 10784 10769 10782 10786 10788
= 10353 192
refl 9
law 10791
subst 10790 8 13 1108 10792
subst 10781 10782 10769 10789 10793
subst 9459 9 10769 10794 10400
intro 10795
gen 10796
mp 10772 10780 10797
gen 10798
mp 16 10768 10799
intro 10800
+ 6 192
s 9444
= 10802 10803
imp 10 10804
all 10805
+ 192 0
= 10807 2507
ind 10
+ 6 0
= 10810 1
subst 9399 1 1228 10727 9421
add0 192
law 10813
subst 10811 192 2507 10812 10814
mp 10808 10809 10815
+ 167 6
= 10817 1
s 7
s 9460
= 10820 1
s 9
s 10353
= 10823 192
refl 10822
law 10825
subst 10824 9 9444 10745 10826
= 10820 192
refl 10819
law 10829
subst 10828 7 9 1108 10830
subst 10821 10822 10803 10827 10831
addS 6 1
law 10833
subst 10818 10819 10803 10832 10834
intro 10835
gen 10836
mp 10806 10816 10837
gen 10838
mp 12 10801 10839
intro 10840
+ 0 192
= 10842 192
imp 3 10843
all 10844
= 3334 0
ind 3
mp 10846 10847 3336
+ 0 6
= 10849 1
s 2
s 8765
= 10852 192
refl 10851
law 10854
subst 10853 2 1 1108 10855
addS 0 1
law 10857
subst 10850 10851 192 10856 10858
intro 10859
gen 10860
mp 10845 10848 10861
mp 4 10841 10862"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 7
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 12
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 9
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 7 result5
    (link Peanis.Theory.pa target part5.rest 12 result6
    (link Peanis.Theory.pa target part6.rest 9 result7
    (link Peanis.Theory.pa target part7.rest 3 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (n1 = (Nat.succ 0))))))) :=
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
