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
+ 1 3
= 28 12
imp 29 7
all 30
imp 31 7
= 28 5
imp 32 33
+ 12 3
= 35 1
imp 36 7
all 37
imp 38 7
= 3 0
imp 39 40
imp 41 7
imp 34 42
imp 43 7
+ 3 3
= 5 45
imp 46 7
all 47
imp 48 7
imp 44 49
all 50
imp 27 51
imp 25 52
all 53"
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
+ 51 1
= 215 5
imp 216 83
all 217
imp 218 83
imp 219 196
all 220
= 215 6
imp 222 83
all 223
imp 224 83
all 225
s 111
= 7 227
imp 228 83
all 229
imp 230 83
* 227 1
+ 232 5
= 233 17
imp 234 83
all 235
imp 236 83
imp 237 83
imp 231 238
imp 239 83
imp 240 83
all 241
imp 242 83
all 243
all 244
= 7 111
imp 246 83
all 247
imp 248 83
+ 69 1
= 250 111
imp 251 83
imp 249 252
imp 253 83
imp 254 83
all 255
imp 256 83
imp 257 83
all 258
imp 259 83
imp 219 260
all 261
all 262
= 17 0
= 5 0
imp 264 265
= 215 111
imp 267 83
all 268
imp 269 83
= 7 126
imp 271 83
all 272
imp 273 83
* 111 17
+ 275 1
= 276 126
imp 277 83
imp 274 278
imp 279 83
imp 280 83
all 281
imp 282 83
imp 270 283
imp 284 83
imp 266 285
imp 286 83
imp 254 287
all 288
all 289
all 290
all 291
imp 265 190
= 215 17
imp 294 83
all 295
imp 296 83
imp 297 257
imp 298 83
imp 293 299
imp 300 83
imp 301 83
all 302
imp 303 83
all 304
all 305
= 1 111
imp 264 307
* 111 1
+ 309 5
= 310 126
imp 311 83
all 312
imp 313 83
imp 314 83
imp 249 315
imp 316 83
imp 270 317
imp 318 83
imp 308 319
imp 320 83
imp 254 321
all 322
all 323
all 324
all 325
= 1 17
imp 265 327
= 7 17
imp 329 83
all 330
imp 331 83
+ 70 5
= 333 111
imp 334 83
all 335
imp 336 83
imp 337 83
imp 332 338
imp 339 83
imp 297 340
imp 341 83
imp 328 342
imp 343 83
imp 344 83
all 345
imp 346 83
all 347
all 348
imp 172 107
all 350
all 351
s 51
= 353 0
= 1 5
imp 354 355
= 215 353
imp 357 83
all 358
imp 359 83
= 7 353
imp 361 83
all 362
imp 363 83
* 353 1
+ 365 5
= 366 17
imp 367 83
all 368
imp 369 83
imp 370 83
imp 364 371
imp 372 83
imp 360 373
imp 374 83
imp 356 375
imp 376 83
= 1 51
imp 191 378
imp 377 379
all 380
all 381
+ 1 1
= 5 383
imp 384 83
all 385
imp 386 83
= 365 5
imp 388 83
all 389
imp 390 83
imp 387 391
imp 391 387
imp 393 83
imp 392 394
imp 395 83
all 396
= 8 0
imp 398 83
all 399
imp 400 83
imp 401 190
all 402
= 309 17
imp 404 83
all 405
imp 406 83
= 309 18
imp 408 83
all 409
imp 410 83
= 309 5
imp 412 83
all 413
imp 414 83
imp 411 415
imp 407 416
all 417
all 418
all 419
imp 411 407
imp 415 421
all 422
all 423
all 424
+ 17 147
+ 0 309
= 426 427
imp 428 83
all 429
imp 430 83
imp 431 83
all 432
imp 433 83
= 70 5
imp 435 83
all 436
imp 437 83
imp 434 438
all 439
all 440
* 126 5
+ 111 442
* 126 1
+ 17 444
= 443 445
imp 446 83
all 447
imp 448 83
imp 449 83
all 450
imp 451 83
+ 17 442
+ 111 444
= 453 454
imp 455 83
all 456
imp 457 83
imp 458 83
all 459
imp 460 83
imp 452 461
all 462
all 463
all 464
imp 199 332
all 466
all 467
s 126
+ 469 1
v n5
s 471
= 470 472
imp 473 83
all 474
imp 475 83
* 469 5
+ 477 111
= 478 471
* 469 1
+ 480 17
= 481 471
imp 482 203
imp 479 483
imp 476 484
all 485
all 486
all 487
all 488
all 489
all 490
+ 227 1
= 492 471
imp 493 83
all 494
imp 495 83
* 126 111
+ 497 17
= 498 471
imp 499 83
imp 496 500
imp 501 83
= 7 471
imp 503 83
all 504
imp 505 83
+ 442 1
= 507 471
imp 508 83
imp 506 509
imp 510 83
= 111 5
= 17 1
imp 513 83
imp 512 514
imp 515 83
imp 511 516
imp 502 517
all 518
all 519
all 520
all 521
all 522
all 523
imp 321 254
imp 287 525
imp 270 526
all 527
all 528
all 529
all 530
imp 321 251
imp 287 532
all 533
all 534
all 535
all 536
+ 126 309
= 426 538
imp 539 83
all 540
imp 541 83
imp 542 83
all 543
imp 544 83
imp 344 545
all 546
all 547
all 548
= 25 69
imp 550 83
all 551
imp 552 83
imp 219 553
all 554
all 555
imp 191 107
imp 438 557
all 558
all 559
+ 17 126
* 471 5
+ 561 562
+ 17 111
* 471 1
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
imp 438 434
all 593
all 594
+ 111 17
+ 596 444
= 443 597
imp 598 83
all 599
imp 600 83
imp 601 83
all 602
imp 603 83
imp 604 415
imp 415 604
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
imp 452 618
all 619
all 620
all 621
+ 5 111
= 168 623
imp 624 83
all 625
imp 626 83
imp 627 107
imp 452 628
all 629
all 630
all 631
= 168 111
imp 633 83
all 634
imp 635 83
imp 249 103
imp 636 637
imp 452 638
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
+ 17 309
= 426 665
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
= 215 471
imp 695 83
all 696
imp 697 83
= 168 471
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
imp 692 327
+ 565 5
= 716 111
imp 717 83
all 718
imp 719 83
imp 720 83
imp 506 721
imp 722 83
imp 698 723
imp 724 83
imp 715 725
imp 726 83
v n6
* 728 5
+ 471 729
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
imp 264 693
+ 309 17
= 753 126
imp 754 83
all 755
imp 756 83
imp 757 83
imp 636 758
imp 759 83
imp 270 760
imp 761 83
imp 752 762
imp 763 83
imp 321 103
imp 764 765
all 766
all 767
all 768
all 769
= 333 0
imp 771 83
all 772
imp 773 83
imp 774 83
imp 332 775
imp 776 83
imp 297 777
imp 778 83
imp 293 779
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
imp 344 793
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
imp 265 307
= 333 126
imp 808 83
all 809
imp 810 83
imp 811 83
imp 332 812
imp 813 83
imp 297 814
imp 815 83
imp 807 816
imp 817 83
imp 818 327
all 819
imp 185 820
imp 806 821
all 822
all 823
all 824
imp 377 190
all 826
imp 387 827
imp 827 387
imp 829 83
imp 828 830
imp 831 83
all 832
imp 387 83
imp 377 378
all 835
imp 834 836
imp 836 834
imp 838 83
imp 837 839
imp 840 83
all 841
* 353 5
+ 843 51
= 365 844
imp 845 83
all 846
all 847
imp 847 83
imp 849 83
all 850
= 844 383
imp 852 83
all 853
imp 854 83
imp 855 83
all 856
+ 365 51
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
= 25 111
imp 869 83
all 870
imp 871 83
imp 872 200
imp 116 190
imp 874 83
imp 873 875
imp 876 83
imp 877 83
all 878
imp 879 83
all 880
all 881
+ 111 843
+ 17 365
= 883 884
imp 885 83
all 886
imp 887 83
imp 888 83
all 889
imp 890 83
= 17 383
imp 892 83
all 893
imp 894 83
imp 895 387
imp 387 895
imp 897 83
imp 896 898
imp 899 83
imp 891 900
imp 900 891
imp 902 83
imp 901 903
imp 904 83
all 905
all 906
= 444 5
imp 908 83
all 909
imp 910 83
imp 582 911
imp 911 582
imp 913 83
imp 912 914
imp 915 83
imp 104 916
all 917
all 918
all 919
all 920
imp 877 387
all 922
imp 923 900
imp 900 923
imp 925 83
imp 924 926
imp 927 83
imp 203 928
all 929
all 930
imp 862 83
imp 932 387
imp 387 932
imp 934 83
imp 933 935
imp 936 83
all 937
= 17 858
imp 939 83
all 940
imp 941 83
imp 942 862
imp 862 942
imp 944 83
imp 943 945
imp 946 83
imp 923 947
imp 947 923
imp 949 83
imp 948 950
imp 951 83
imp 203 952
all 953
all 954
imp 862 923
imp 942 956
all 957
all 958
* 0 0
+ 960 1
= 961 0
imp 962 83
all 963
imp 964 83
* 51 51
= 215 966
imp 967 83
all 968
imp 969 83
imp 970 83
imp 965 971
imp 972 83
imp 185 83
imp 974 203
all 975
all 976
* 5 5
s 978
+ 979 1
* 6 6
= 980 981
imp 982 83
all 983
imp 984 83
all 985
+ 978 1
= 987 978
imp 988 83
all 989
imp 990 83
imp 985 83
imp 991 992
imp 993 83
all 994
= 987 17
imp 996 83
all 997
imp 998 83
= 168 981
imp 1000 83
all 1001
imp 1002 83
imp 1003 83
imp 999 1004
imp 1005 83
= 987 227
imp 1007 83
all 1008
imp 1009 83
s 227
+ 1011 1
= 1012 981
imp 1013 83
all 1014
imp 1015 83
imp 1016 83
imp 1010 1017
imp 1018 83
imp 1019 83
all 1020
imp 1021 83
imp 1006 1022
all 1023
all 1024
imp 1006 83
all 1026
imp 1027 83
all 1028
= 5 51
imp 1030 83
+ 353 1
= 1032 5
imp 1033 83
all 1034
imp 1035 83
= 59 17
imp 1037 83
all 1038
imp 1039 83
imp 378 83
imp 1041 355
imp 1040 1042
all 1043
imp 1044 83
imp 1036 1045
imp 1046 83
imp 1047 83
imp 186 1048
imp 1031 1049
imp 438 1050
all 1051
all 1052
= 1032 17
imp 1054 83
all 1055
imp 1056 83
imp 185 1048
imp 1057 1058
imp 438 1059
all 1060
all 1061
= 470 111
imp 1063 83
all 1064
imp 1065 83
s 145
+ 1067 1
= 1068 147
imp 1069 83
all 1070
imp 1071 83
imp 107 1072
imp 297 1073
imp 1066 1074
all 1075
all 1076
all 1077
all 1078
= 7 978
imp 1080 83
all 1081
imp 1082 83
imp 1036 1083
all 1084
imp 1006 332
imp 1057 1086
all 1087
all 1088
all 1086
imp 1036 1090
all 1091
imp 355 83
imp 1093 83
imp 1041 1094
imp 1095 83
imp 1096 83
imp 1040 1097
imp 1098 83
imp 1099 83
all 1100
imp 1101 83
imp 1048 1102
imp 1036 1103
all 1104
= 48 5
imp 1106 83
all 1107
imp 1108 83
imp 1109 190
all 1110
imp 265 83
imp 191 1112
imp 438 1113
all 1114
all 1115
imp 332 83
imp 1036 1117
imp 1118 83
imp 1119 83
imp 1040 1120
imp 1121 83
imp 1122 83
all 1123
imp 1124 83
imp 1048 1125
imp 1036 1126
all 1127
* 17 17
+ 1129 1
= 1130 111
imp 1131 83
all 1132
imp 1133 83
= 987 111
imp 1135 83
all 1136
imp 1137 83
= 492 981
imp 1139 83
all 1140
imp 1141 83
imp 1142 83
imp 1138 1143
imp 1144 83
imp 1145 107
imp 1134 1146
all 1147
all 1148
all 1149
all 1146
imp 1040 83
imp 1151 1152
imp 1036 1153
all 1154
imp 1155 83
imp 1036 1156
imp 1157 83
imp 1047 1158
imp 1158 1047
imp 1160 83
imp 1159 1161
imp 1162 83
all 1163
= 59 111
imp 1165 83
all 1166
imp 1167 83
imp 1168 83
imp 203 1169
imp 1036 1170
all 1171
imp 1041 327
imp 1168 1173
all 1174
imp 1175 83
imp 1057 1176
imp 1177 83
imp 1172 1178
imp 1003 1179
imp 1057 1180
all 1181
all 1182
= 1032 353
imp 1184 83
all 1185
imp 1186 83
= 59 353
imp 1188 83
all 1189
imp 1190 83
= 1 353
imp 1041 1192
imp 1191 1193
all 1194
imp 1195 83
imp 1187 1196
imp 1197 83
= 51 858
imp 1199 83
all 1200
imp 1201 83
hyp
spec 958 1 1203
spec 957 51 1204
spec 867 1 1203
mp 863 1203 1203
intro 1207
intro 1208
mp 866 1206 1209
intro 1210
dne 1211
= 353 51
imp 1213 83
mp 1044 1203 1203
intro 1215
intro 1216
mp 1046 1203 1217
intro 1218
dne 1219
spec 1043 353 1220
spec 396 1 1203
mp 392 1203 1203
intro 1223
intro 1224
mp 395 1222 1225
intro 1226
dne 1227
mp 387 1228 1203
mp 391 1221 1229
= 51 353
= 51 1
imp 1232 83
imp 1036 1233
spec 188 51 1203
spec 1234 353 1235
mp 1187 1203 1203
intro 1237
intro 1238
mp 1197 1203 1239
intro 1240
dne 1241
mp 1187 1236 1242
refl 353
law 1244
subst 1192 353 51 1203 1245
mp 1231 1243 1246
intro 1247
mp 1214 1230 1248
subst 1192 353 1 1249 1245
mp 1192 1203 1250
intro 1251
mp 834 1212 1252
mp 862 1205 1253
* 353 0
+ 1255 51
= 51 1256
spec 1200 0 1203
= 1 1256
= 1256 1
+ 0 51
spec 3 51 1203
+ 1 51
= 1256 1263
= 1255 1
+ 51 51
* 1266 0
mul0 1266
law 1268
* 1 0
= 1255 1270
= 1 1266
= 1266 1
+ 51 0
s 1274
= 1275 192
add0 51
law 1277
refl 1275
law 1279
subst 1276 1274 51 1278 1280
addS 51 0
law 1282
subst 1273 1275 353 1281 1283
refl 1266
law 1285
subst 1272 1266 353 1284 1286
refl 1255
law 1288
subst 1271 353 1266 1287 1289
subst 1265 1267 0 1269 1290
refl 1256
law 1292
subst 1264 1255 0 1291 1293
subst 1260 1261 51 1262 1294
subst 1259 1256 51 1295 1293
mp 1257 1258 1296
intro 1297
mp 1202 1254 1298
intro 1299
intro 1300
gen 1301
intro 1302
= 8 51
imp 1304 83
all 1305
imp 1306 83
imp 1191 83
imp 1307 1308
imp 1036 1309
all 1310
s 353
+ 1312 1
* 353 353
= 1313 1314
imp 1315 83
all 1316
imp 1317 83
= 1313 981
imp 1319 83
all 1320
imp 1321 83
imp 203 1308
imp 1036 1323
all 1324
imp 1325 1198
imp 1322 1326
imp 1187 1327
spec 1182 353 1203
spec 1328 51 1329
+ 353 0
= 1331 353
spec 1185 0 1203
= 1331 1
subst 1192 353 1266 1287 1245
+ 1266 0
add0 1266
law 1337
+ 1 0
= 1331 1339
refl 1331
law 1341
subst 1340 353 1266 1287 1342
subst 1334 1336 1266 1338 1343
subst 1334 1266 353 1335 1344
mp 1332 1333 1345
intro 1346
mp 1187 1330 1347
+ 1312 51
= 1349 1314
spec 1316 51 1203
= 1349 1
+ 51 1266
+ 51 1353
= 1 1314
= 1314 1
* 1266 1266
= 1357 1
+ 1266 1266
+ 1266 1
+ 51 215
= 1360 1361
+ 51 5
+ 1363 1
+ 51 8
= 1364 1365
all 1366
spec 23 51 1203
spec 1367 51 1368
spec 1362 1266 1369
* 51 1266
+ 1371 1371
= 1372 1
+ 1266 1371
= 1374 1360
= 1371 1
+ 966 966
= 1377 1
+ 51 966
= 1379 215
spec 56 51 1203
refl 1379
law 1382
subst 1380 966 51 1381 1383
+ 1 966
= 1377 1385
refl 1377
law 1387
subst 1386 966 51 1381 1388
subst 1378 1379 1266 1384 1389
* 51 215
+ 966 55
= 1391 1392
* 51 8
* 51 5
+ 1395 55
= 1394 1396
all 1397
spec 74 51 1203
spec 1398 51 1399
spec 1393 51 1400
subst 1376 1377 1266 1390 1401
refl 1374
law 1403
subst 1375 1371 1266 1402 1404
+ 1 1371
= 1372 1406
refl 1372
law 1408
subst 1407 1371 1266 1402 1409
subst 1373 1374 1359 1405 1410
* 1266 1
+ 55 55
= 1412 1413
* 1363 1
+ 55 59
= 1415 1416
all 1417
spec 80 51 1203
spec 1418 51 1419
spec 1414 1266 1420
subst 1358 1372 1359 1411 1421
subst 1358 1359 1354 1370 1422
* 1266 353
= 1424 1412
refl 1424
law 1426
subst 1425 353 1266 1287 1427
* 1 353
= 1314 1429
refl 1314
law 1431
subst 1430 353 1266 1287 1432
subst 1356 1424 1357 1428 1433
subst 1356 1357 1354 1423 1434
subst 1355 1314 1354 1435 1432
+ 1353 51
= 1437 1
+ 1266 51
+ 51 1439
= 1440 215
spec 1362 51 1369
refl 1440
law 1443
subst 1441 1439 1353 1442 1444
+ 1353 1
+ 51 1360
= 1446 1447
spec 1367 1266 1368
spec 1448 51 1449
subst 1438 1440 1354 1445 1450
= 1349 1263
= 1312 1
s 1266
= 1 1439
= 1439 1
s 1336
= 1457 192
refl 1457
law 1459
subst 1458 1336 1266 1338 1460
addS 1266 0
law 1462
subst 1456 1457 1454 1461 1463
refl 1439
law 1465
subst 1455 1439 1454 1464 1466
= 1312 192
refl 1312
law 1469
subst 1468 353 1266 1287 1470
subst 1453 1454 1439 1467 1471
subst 1453 1439 1353 1442 1472
refl 1349
law 1474
subst 1452 1312 1353 1473 1475
subst 1352 1437 1354 1451 1476
subst 1352 1354 1314 1436 1477
mp 1350 1351 1478
intro 1479
mp 1318 1348 1480
= 1032 51
imp 1482 83
all 1483
imp 1484 83
spec 180 51 1203
imp 107 1036
imp 1057 1487
all 1488
spec 124 353 1203
spec 1489 1 1490
spec 1488 51 1491
mp 1036 1492 1203
mp 1307 1493 1203
mp 1485 1486 1494
intro 1495
intro 1496
intro 1497
gen 1498
mp 1311 1481 1499
mp 1198 1303 1500
intro 1501
= 987 126
imp 1503 83
all 1504
imp 1505 83
= 470 981
imp 1507 83
all 1508
imp 1509 83
imp 1510 83
imp 1506 1511
imp 1512 83
imp 1513 107
all 1514
imp 1515 1169
imp 1036 1516
all 1517
imp 1518 83
imp 1057 1519
imp 1520 83
imp 1178 1521
imp 1521 1178
imp 1523 83
imp 1522 1524
spec 1163 5 1203
mp 1523 1203 1203
intro 1527
intro 1528
mp 1525 1526 1529
intro 1530
dne 1531
mp 1057 1203 1203
= 8 111
imp 1534 83
all 1535
imp 1536 83
= 59 126
imp 1538 83
all 1539
imp 1540 83
imp 1541 83
imp 1537 1542
imp 1036 1543
spec 1544 1 1203
mp 1036 1545 1203
= 492 5
imp 1547 83
all 1548
imp 1549 83
imp 1550 83
imp 1551 1537
spec 976 5 1203
spec 1552 1 1553
imp 1513 83
all 1555
spec 1028 17 1203
= 470 126
imp 1558 83
all 1559
imp 1560 83
spec 180 111 1203
* 227 227
+ 1563 1
= 1564 126
imp 1565 83
all 1566
imp 1567 83
= 470 1563
imp 1569 83
all 1570
imp 1571 83
+ 472 1
* 469 469
= 1573 1574
imp 1575 83
all 1576
imp 1577 83
+ 1574 1
= 1579 5
imp 1580 83
all 1581
imp 1582 83
= 1573 5
imp 1584 83
all 1585
imp 1586 83
imp 1583 1587
imp 1578 1588
s 728
+ 1590 1
= 1591 17
imp 1592 83
all 1593
imp 1594 83
= 1591 5
imp 1596 83
all 1597
imp 1598 83
imp 107 1599
imp 1595 1600
all 1601
* 167 167
spec 124 227 1203
spec 1602 1603 1604
spec 1589 111 1605
mp 1572 1606 1203
= 1564 978
imp 1608 83
all 1609
imp 1610 83
= 1579 1129
imp 1612 83
all 1613
imp 1614 83
= 1130 5
imp 1616 83
all 1617
imp 1618 83
imp 1619 1583
imp 1615 1620
* 472 472
+ 1622 1
= 1623 17
imp 1624 83
all 1625
imp 1626 83
= 1623 5
imp 1628 83
all 1629
imp 1630 83
imp 107 1631
imp 1627 1632
all 1633
* 1 1
spec 124 1603 1203
spec 1634 1635 1636
spec 1621 111 1637
= 470 17
imp 1639 83
all 1640
imp 1641 83
= 470 5
imp 1643 83
all 1644
imp 1645 83
= 1579 69
imp 1647 83
all 1648
imp 1649 83
imp 1646 1650
imp 1642 1651
= 1573 111
imp 1653 83
all 1654
imp 1655 83
* 472 17
+ 1657 1
= 1658 147
imp 1659 83
all 1660
imp 1661 83
imp 107 1662
imp 1656 1663
all 1664
= 1591 111
imp 1666 83
all 1667
imp 1668 83
* 1590 17
+ 1670 1
= 1671 147
imp 1672 83
all 1673
imp 1674 83
imp 107 1675
imp 1669 1676
all 1677
all 1678
spec 156 167 1203
spec 1679 1 1680
spec 1665 167 1681
spec 1652 1 1682
= 492 17
imp 1684 83
all 1685
imp 1686 83
imp 120 1646
imp 1066 1688
= 1573 17
imp 1690 83
all 1691
imp 1692 83
imp 107 1587
imp 1693 1694
all 1695
spec 124 167 1203
spec 1696 5 1697
spec 1689 1 1698
mp 1687 1699 1203
= 987 471
imp 1701 83
all 1702
imp 1703 83
= 1573 981
imp 1705 83
all 1706
imp 1707 83
imp 1708 83
imp 1704 1709
imp 1710 83
imp 1711 120
spec 1712 1 1203
mp 1513 1713 1203
mp 107 1700 1714
mp 1550 1683 1715
mp 1550 1716 1715
mp 1611 1638 1717
mp 1506 1203 1203
intro 1719
intro 1720
mp 1512 1203 1721
intro 1722
dne 1723
mp 1506 1718 1724
mp 1568 1607 1725
mp 1561 1562 1726
mp 83 1203 1727
intro 1728
gen 1729
mp 1556 1557 1730
intro 1731
dne 1732
intro 1733
mp 974 1554 1734
mp 203 1546 1735
mp 1168 1736 1203
intro 1737
intro 1738
intro 1739
gen 1740
mp 1518 1533 1741
intro 1742
mp 1521 1532 1743
intro 1744
intro 1745
intro 1746
gen 1747
gen 1748
mp 1183 1502 1749
intro 1750
mp 1036 1203 1203
intro 1752
intro 1753
mp 1046 1203 1754
intro 1755
dne 1756
mp 1036 1203 1757
imp 1145 83
all 1759
spec 1028 5 1203
= 1032 111
imp 1762 83
all 1763
imp 1764 83
imp 1041 307
imp 1541 1766
all 1767
imp 1768 83
imp 1765 1769
imp 1770 83
imp 1550 1048
imp 1765 1772
imp 415 1773
spec 1061 5 1203
spec 1774 17 1775
mp 788 1776 1203
mp 1057 1777 1203
= 492 167
imp 1779 83
all 1780
imp 1781 83
imp 185 1550
imp 1782 1783
imp 107 1646
imp 1642 1785
all 1786
spec 124 6 1203
spec 1787 192 1788
spec 1784 17 1789
= 492 6
imp 1791 83
all 1792
imp 1793 83
imp 120 1794
spec 174 5 1203
spec 1795 1 1796
imp 1513 120
spec 1798 1 1203
mp 1145 1799 1203
mp 107 1797 1800
mp 172 1790 1801
imp 1513 274
spec 1091 17 1203
mp 1765 1203 1203
intro 1805
intro 1806
mp 1770 1203 1807
intro 1808
dne 1809
mp 1765 1804 1810
spec 1803 1 1811
mp 1145 1812 1203
mp 249 1802 1813
mp 636 1778 1814
mp 1771 1815 1203
mp 83 1203 1816
intro 1817
gen 1818
mp 1760 1761 1819
intro 1820
dne 1821
intro 1822
intro 1823
intro 1824
gen 1825
mp 1155 1758 1826
intro 1827
intro 1828
mp 1159 1203 1829
spec 1127 1 1203
mp 1036 1831 1203
mp 1048 1832 1203
imp 1711 107
all 1834
imp 1835 1542
imp 1036 1836
spec 1837 1 1203
imp 1233 1036
imp 219 1839
spec 209 51 1203
spec 1840 1 1841
= 0 1
imp 1843 83
imp 1844 219
imp 96 1845
spec 209 0 1203
spec 1846 1 1847
spec 96 1 1203
mp 96 1848 1849
imp 264 83
spec 1115 1 1203
spec 1114 17 1852
= 64 17
spec 1166 5 1203
* 5 17
= 1856 1
= 1 69
* 1 17
= 70 1859
spec 66 5 1203
spec 1860 1 1861
refl 59
law 1863
subst 1858 59 64 1862 1864
subst 1857 59 17 1203 1865
mp 1854 1855 1866
intro 1867
mp 1168 1853 1868
= 0 17
imp 219 1844
spec 188 0 1203
spec 1871 17 1872
imp 1036 219
imp 360 1874
imp 107 219
imp 297 1876
all 1877
spec 124 51 1203
spec 1878 353 1879
spec 1875 17 1880
spec 101 51 1203
mp 360 1881 1882
mp 1765 1883 1203
mp 270 1873 1884
refl 17
law 1886
subst 307 17 0 1203 1887
mp 1870 1885 1888
intro 1889
mp 1851 1869 1890
refl 0
law 1892
subst 190 0 1 1203 1893
mp 190 1891 1894
intro 1895
mp 1844 1850 1896
mp 219 1842 1897
= 5 17
imp 1550 514
spec 188 5 1203
spec 1900 17 1901
mp 636 1902 1203
= 70 17
refl 1
law 1905
subst 355 1 51 1203 1906
spec 53 5 1203
subst 1904 51 1 1907 1908
subst 1858 59 5 1909 1864
subst 513 59 17 1203 1910
mp 1899 1903 1911
intro 1912
refl 51
law 1914
subst 378 51 1 1203 1915
mp 378 1913 1916
intro 1917
mp 1233 1898 1918
mp 1036 1838 1919
= 1130 126
imp 1921 83
all 1922
imp 1923 83
* 111 111
+ 1925 1
= 1926 471
imp 1927 83
all 1928
imp 1929 83
imp 1930 1712
= 1130 728
imp 1932 83
all 1933
imp 1934 83
= 987 728
imp 1936 83
all 1937
imp 1938 83
= 1591 981
imp 1940 83
all 1941
imp 1942 83
imp 1943 83
imp 1939 1944
imp 1945 83
imp 1946 107
imp 1935 1947
all 1948
spec 1149 111 1203
spec 1949 5 1950
spec 1931 1 1951
all 278
imp 1953 83
= 1130 275
imp 1955 83
all 1956
imp 1957 83
= 1926 497
imp 1959 83
all 1960
imp 1961 83
+ 497 1
= 1963 5
imp 1964 83
all 1965
imp 1966 83
= 1926 5
imp 1968 83
all 1969
imp 1970 83
imp 1967 1971
imp 1962 1972
* 126 126
+ 1974 1
= 1975 17
imp 1976 83
all 1977
imp 1978 83
= 1975 5
imp 1980 83
all 1981
imp 1982 83
imp 107 1983
imp 1979 1984
all 1985
spec 124 978 1203
spec 1986 69 1987
spec 1973 111 1988
= 25 17
imp 1990 83
all 1991
imp 1992 83
= 112 126
imp 1994 83
all 1995
imp 1996 83
= 1926 442
imp 1998 83
all 1999
imp 2000 83
imp 120 2001
imp 1997 2002
= 127 471
imp 2004 83
all 2005
imp 2006 83
= 146 562
imp 2008 83
all 2009
imp 2010 83
imp 107 2011
imp 2007 2012
all 2013
+ 471 1
= 2015 111
imp 2016 83
all 2017
imp 2018 83
* 471 17
+ 2020 1
= 2021 147
imp 2022 83
all 2023
imp 2024 83
imp 107 2025
imp 2019 2026
all 2027
all 2028
spec 156 5 1203
spec 2029 17 2030
spec 2014 5 2031
spec 2003 5 2032
imp 116 83
= 127 5
imp 2035 83
all 2036
imp 2037 83
imp 2038 83
= 8 126
imp 2040 83
all 2041
imp 2042 83
imp 2039 2043
spec 205 17 1203
spec 2044 5 2045
mp 2034 2046 1203
mp 872 2033 2047
spec 91 5 1203
mp 1993 2048 2049
mp 1958 1989 2050
= 69 111
= 275 1
imp 2053 1967
spec 109 69 1203
spec 2054 111 2055
mp 2052 2056 1203
mp 1954 2051 2057
mp 1924 1952 2058
mp 1513 2059 1203
intro 2060
gen 2061
mp 1515 1920 2062
mp 1168 2063 1868
mp 83 1203 2064
intro 2065
all 1798
spec 1837 5 1203
mp 1057 2068 1203
= 1926 126
imp 2070 83
all 2071
imp 2072 83
= 1975 471
imp 2074 83
all 2075
imp 2076 83
imp 1711 2038
imp 2077 2078
spec 1949 17 1950
spec 2079 1 2080
= 1926 275
imp 2082 83
all 2083
imp 2084 83
= 1975 497
imp 2086 83
all 2087
imp 2088 83
imp 1967 1983
imp 2089 2090
* 471 471
+ 2092 1
= 2093 17
imp 2094 83
all 2095
imp 2096 83
= 2093 5
imp 2098 83
all 2099
imp 2100 83
imp 107 2101
imp 2097 2102
all 2103
spec 124 1129 1203
spec 2104 69 2105
spec 2091 111 2106
= 112 111
imp 2108 83
all 2109
imp 2110 83
= 127 126
imp 2112 83
all 2113
imp 2114 83
= 1975 442
imp 2116 83
all 2117
imp 2118 83
imp 2038 2119
imp 2115 2120
= 2015 471
imp 2122 83
all 2123
imp 2124 83
= 2021 562
imp 2126 83
all 2127
imp 2128 83
imp 107 2129
imp 2125 2130
all 2131
+ 728 1
= 2133 111
imp 2134 83
all 2135
imp 2136 83
* 728 17
+ 2138 1
= 2139 147
imp 2140 83
all 2141
imp 2142 83
imp 107 2143
imp 2137 2144
all 2145
all 2146
spec 156 17 1203
spec 2147 17 2148
spec 2132 17 2149
spec 2121 5 2150
spec 91 17 1203
mp 2111 2151 2152
mp 116 2153 1203
mp 2085 2107 2154
mp 1954 2155 2057
mp 2073 2081 2156
mp 1513 2157 1203
intro 2158
gen 2159
mp 2067 2069 2160
mp 788 2161 1203
mp 83 1203 2162
intro 2163
mp 199 2066 2164
intro 2165
dne 2166
mp 83 1203 2167
intro 2168
gen 2169
mp 1039 1203 2170
intro 2171
dne 2172
intro 2173
mp 332 1203 1203
intro 2175
intro 2176
mp 1118 1203 2177
intro 2178
dne 2179
mp 332 2174 2180
intro 2181
mp 1118 1203 1754
intro 2183
dne 2184
mp 1036 2182 2185
intro 2186
mp 1119 1203 1203
intro 2188
intro 2189
mp 1121 1203 2190
intro 2191
dne 2192
mp 1119 2187 2193
intro 2194
mp 1040 1203 1203
intro 2196
intro 2197
mp 1121 1203 2198
intro 2199
dne 2200
mp 1040 2195 2201
intro 2202
mp 1122 2203 1203
mp 83 1203 2204
intro 2205
gen 2206
mp 1124 1833 2207
intro 2208
dne 2209
intro 2210
dne 2211
intro 2212
mp 1155 1203 1203
intro 2214
intro 2215
mp 1157 1203 2216
intro 2217
dne 2218
mp 1155 2213 2219
intro 2220
mp 1157 1203 1754
intro 2222
dne 2223
mp 1036 2221 2224
intro 2225
mp 1158 2226 1203
intro 2227
mp 1160 1830 2228
intro 2229
gen 2230
mp 1164 1751 2231
intro 2232
spec 976 1 1203
spec 975 5 2234
= 492 111
imp 2236 83
all 2237
imp 2238 83
spec 180 17 1203
+ 981 1
= 2241 111
imp 2242 83
all 2243
imp 2244 83
= 470 1603
imp 2246 83
all 2247
imp 2248 83
+ 1603 1
= 2250 5
imp 2251 83
all 2252
imp 2253 83
imp 2254 1646
imp 2249 2255
* 192 192
spec 1696 2257 1697
spec 2256 17 2258
mp 1142 1203 1203
intro 2260
intro 2261
mp 1144 1203 2262
intro 2263
dne 2264
mp 1142 2259 2265
= 2241 1129
imp 2267 83
all 2268
imp 2269 83
= 2250 1925
imp 2271 83
all 2272
imp 2273 83
imp 1971 2254
imp 2274 2275
= 1564 17
imp 2277 83
all 2278
imp 2279 83
= 1564 5
imp 2281 83
all 2282
imp 2283 83
imp 107 2284
imp 2280 2285
all 2286
spec 124 2257 1203
spec 2287 978 2288
spec 2276 17 2289
= 2250 147
imp 2291 83
all 2292
imp 2293 83
imp 185 2294
imp 636 2295
= 492 126
imp 2297 83
all 2298
imp 2299 83
* 227 17
+ 2301 1
= 2302 442
imp 2303 83
all 2304
imp 2305 83
imp 107 2306
imp 2300 2307
all 2308
* 469 17
+ 2310 1
= 2311 147
imp 2312 83
all 2313
imp 2314 83
imp 107 2315
imp 1066 2316
all 2317
all 2318
spec 156 192 1203
spec 2319 5 2320
spec 2309 192 2321
spec 2296 5 2322
mp 332 2323 1203
mp 332 2324 1203
mp 2270 2290 2325
mp 1134 2326 1203
mp 2245 2266 2327
mp 2239 2240 2328
intro 2329
mp 1117 2235 2330
intro 2331
intro 2332
gen 2333
gen 2334
gen 2335
mp 1150 2233 2336
intro 2337
spec 1104 1 1203
mp 1036 2339 1203
mp 1048 2340 1203
imp 249 83
imp 1036 2342
imp 2343 83
imp 2344 83
imp 1168 2345
imp 2346 83
imp 2347 83
all 2348
imp 2349 83
spec 2348 1 1203
spec 1114 5 1852
mp 1040 2352 1203
= 0 5
spec 1871 5 1872
spec 1875 5 1880
mp 360 2356 1882
mp 1057 2357 1203
mp 297 2355 2358
refl 5
law 2360
subst 327 5 0 1203 2361
mp 2354 2359 2362
intro 2363
mp 1112 2353 2364
mp 190 2365 1894
intro 2366
mp 1844 1850 2367
mp 219 1842 2368
mp 378 1203 1916
intro 2370
mp 1233 2369 2371
mp 1036 1203 2372
spec 209 1 1203
spec 208 5 2374
spec 559 1 1203
spec 558 5 2376
mp 1040 2377 1203
mp 1112 2378 2364
mp 203 2375 2379
mp 1093 2380 1203
mp 332 2373 2381
intro 2382
mp 1119 2196 2383
intro 2384
mp 1122 2351 2385
intro 2386
intro 2387
mp 1093 1203 1203
intro 2389
intro 2390
mp 1095 1203 2391
intro 2392
dne 2393
mp 1093 2388 2394
intro 2395
mp 1041 1203 1203
intro 2397
intro 2398
mp 1095 1203 2399
intro 2400
dne 2401
mp 1041 2396 2402
intro 2403
mp 1096 1203 1203
intro 2405
intro 2406
mp 1098 1203 2407
intro 2408
dne 2409
mp 1096 2404 2410
intro 2411
mp 1098 1203 2198
intro 2413
dne 2414
mp 1040 2412 2415
intro 2416
mp 1099 2417 1203
mp 2350 1203 2418
intro 2419
gen 2420
mp 1101 2341 2421
intro 2422
dne 2423
intro 2424
intro 2425
gen 2426
mp 1128 2338 2427
intro 2428
spec 1110 1 1203
subst 1040 5 0 1203 1203
mp 1109 2430 2431
mp 190 1203 2432
intro 2433
intro 2434
intro 2435
gen 2436
gen 2437
mp 1116 2429 2438
intro 2439
spec 49 1 1203
= 1 675
refl 48
law 2443
subst 2442 48 5 1203 2444
subst 513 48 0 2441 2445
mp 265 1203 2446
intro 2447
gen 2448
mp 1108 1203 2449
intro 2450
dne 2451
intro 2452
gen 2453
mp 1111 2440 2454
intro 2455
imp 327 83
imp 2457 83
imp 1041 2458
imp 2459 83
imp 2460 83
imp 1168 2461
imp 2462 83
imp 2463 83
all 2464
imp 2465 83
spec 2464 1 1203
mp 1093 2397 1203
intro 2468
mp 1096 2196 2469
intro 2470
mp 1099 2467 2471
intro 2472
mp 2466 1203 2473
intro 2474
dne 2475
intro 2476
intro 2477
gen 2478
mp 1044 1752 2479
intro 2480
mp 1047 1203 2481
intro 2482
dne 2483
intro 2484
intro 2485
gen 2486
mp 1105 2456 2487
intro 2488
imp 1145 249
imp 1765 2490
spec 1088 5 1203
spec 2491 1 2492
mp 1057 2493 1203
mp 1006 2494 1203
intro 2495
gen 2496
intro 2497
gen 2498
mp 1092 2489 2499
intro 2500
imp 120 83
imp 2502 249
spec 467 5 1203
spec 2503 1 2504
= 168 17
imp 2506 83
all 2507
imp 2508 83
spec 180 5 1203
= 1130 17
imp 2511 83
all 2512
imp 2513 83
= 168 1129
imp 2515 83
all 2516
imp 2517 83
= 492 1925
imp 2519 83
all 2520
imp 2521 83
imp 1971 1550
imp 2522 2523
spec 1787 978 1788
spec 2524 5 2525
spec 1084 5 1203
mp 1057 2527 1203
mp 2518 2526 2528
= 1130 978
imp 2530 83
all 2531
imp 2532 83
= 1926 1129
imp 2534 83
all 2535
imp 2536 83
imp 1619 1971
imp 2537 2538
spec 1986 1635 1987
spec 2539 5 2540
= 1926 69
imp 2542 83
all 2543
imp 2544 83
imp 120 2545
imp 116 2546
spec 2029 1 2030
spec 154 5 2548
spec 2547 1 2549
mp 107 2550 1203
mp 107 2551 1203
mp 2533 2541 2552
mp 999 1203 1203
intro 2554
intro 2555
mp 1005 1203 2556
intro 2557
dne 2558
mp 999 2553 2559
mp 2514 2529 2560
mp 2509 2510 2561
intro 2562
mp 199 2505 2563
intro 2564
intro 2565
gen 2566
gen 2567
mp 1089 2501 2568
intro 2569
s 1395
+ 2571 1
= 2572 978
imp 2573 83
all 2574
imp 2575 83
= 7 2571
imp 2577 83
all 2578
imp 2579 83
* 51 17
s 2581
= 168 2582
imp 2583 83
all 2584
imp 2585 83
+ 2582 1
= 2587 5
imp 2588 83
all 2589
imp 2590 83
imp 2591 185
imp 2586 2592
imp 107 1550
imp 1687 2594
all 2595
s 55
spec 124 192 1203
spec 2596 2597 2598
spec 2593 1635 2599
= 192 2597
= 6 1
imp 2602 185
spec 109 192 1203
spec 2603 2597 2604
= 1 2571
= 2571 1
spec 15 1 1203
spec 14 51 2608
+ 5 51
= 1 2610
= 2610 1
s 1339
+ 5 0
s 2614
= 2615 192
add0 1
law 2617
refl 2613
law 2619
subst 2616 1339 1 2618 2620
addS 1 0
law 2622
subst 2612 2613 192 2621 2623
refl 1263
law 2625
subst 2611 1263 192 2624 2626
= 2571 192
spec 56 1 1203
refl 2597
law 2630
subst 2628 55 1 2629 2631
subst 2607 192 1263 2627 2632
subst 2607 1263 215 2609 2633
subst 2606 2597 215 2634 2631
subst 2602 1263 215 2609 2627
subst 2602 215 2597 2635 2636
mp 2601 2605 2637
mp 2580 2600 2638
= 2587 1129
imp 2640 83
all 2641
imp 2642 83
imp 1619 2591
imp 2643 2644
* 51 111
s 2646
+ 2647 1
= 2648 17
imp 2649 83
all 2650
imp 2651 83
= 2648 5
imp 2653 83
all 2654
imp 2655 83
imp 107 2656
imp 2652 2657
all 2658
spec 124 2597 1203
spec 2659 1635 2660
spec 2645 1635 2661
= 2587 69
imp 2663 83
all 2664
imp 2665 83
imp 107 2666
imp 297 2667
imp 1057 2668
= 2587 147
imp 2670 83
all 2671
imp 2672 83
imp 107 2673
imp 297 2674
imp 1765 2675
all 2676
all 2677
spec 1078 51 1203
spec 2678 1 2679
spec 2677 1 2680
spec 2669 1 2681
mp 1036 2682 1203
spec 1875 1 1880
mp 360 2684 1882
mp 1036 2685 1203
mp 219 2683 2686
spec 91 1 1203
mp 91 2687 2688
mp 2576 2662 2689
= 1635 1635
= 978 1
imp 2692 1619
spec 109 1635 1203
spec 2693 1635 2694
refl 1635
law 2696
mp 2691 2695 2697
mp 991 2690 2698
mp 2576 2639 2699
intro 2700
gen 2701
mp 1085 2570 2702
intro 2703
= 1068 2310
imp 2705 83
all 2706
imp 2707 83
* 471 111
s 2709
+ 2710 1
* 472 111
= 2711 2712
imp 2713 83
all 2714
imp 2715 83
+ 2712 1
= 2717 5
imp 2718 83
all 2719
imp 2720 83
= 2711 5
imp 2722 83
all 2723
imp 2724 83
imp 2721 2725
imp 2716 2726
* 728 126
s 2728
+ 2729 1
= 2730 17
imp 2731 83
all 2732
imp 2733 83
= 2730 5
imp 2735 83
all 2736
imp 2737 83
imp 107 2738
imp 2734 2739
all 2740
* 227 5
s 147
spec 124 2743 1203
spec 2741 2742 2744
spec 2727 70 2745
+ 145 51
+ 2747 1
= 2748 2310
imp 2749 83
all 2750
imp 2751 83
= 1068 2747
imp 2753 83
all 2754
imp 2755 83
+ 2709 51
= 2711 2757
imp 2758 83
all 2759
imp 2760 83
+ 2757 1
= 2762 5
imp 2763 83
all 2764
imp 2765 83
imp 2766 2725
imp 2761 2767
+ 147 51
spec 2741 2769 2744
spec 2768 2742 2770
= 2743 2769
= 1067 1
imp 2773 2725
spec 109 2743 1203
spec 2774 2769 2775
* 5 111
+ 51 2777
= 1 2747
= 2747 1
+ 2777 51
* 17 126
+ 2782 1
+ 1 2782
= 2783 2784
spec 15 2777 1203
spec 2785 51 2786
= 2747 1263
* 1 126
= 444 2789
spec 66 111 1203
spec 2790 5 2791
refl 2769
law 2793
subst 2788 147 2777 2792 2794
subst 2780 2781 2778 2787 2795
subst 2779 2769 2778 2796 2794
s 2777
+ 2782 51
= 1 2799
= 2799 1
+ 2777 0
s 2802
+ 2782 0
s 2804
= 2805 192
add0 2777
law 2807
refl 2803
law 2809
subst 2806 2802 2777 2808 2810
addS 2777 0
law 2812
subst 2801 2803 2798 2811 2813
refl 2781
law 2815
subst 2800 2781 2798 2814 2816
= 1067 192
refl 2743
law 2819
subst 2818 147 2777 2792 2820
subst 2773 2798 2781 2817 2821
subst 2773 2781 2778 2787 2822
subst 2773 2778 2769 2797 2823
mp 2772 2776 2824
mp 2756 2771 2825
+ 145 17
+ 2827 1
= 2828 2310
imp 2829 83
all 2830
imp 2831 83
= 2748 2827
imp 2833 83
all 2834
imp 2835 83
+ 2709 111
= 2762 2837
imp 2838 83
all 2839
imp 2840 83
+ 2837 1
= 2842 5
imp 2843 83
all 2844
imp 2845 83
imp 2846 2766
imp 2841 2847
+ 2728 51
+ 2849 1
= 2850 17
imp 2851 83
all 2852
imp 2853 83
= 2850 5
imp 2855 83
all 2856
imp 2857 83
imp 107 2858
imp 2854 2859
all 2860
+ 147 5
spec 124 2769 1203
spec 2861 2862 2863
spec 2848 2742 2864
= 146 145
imp 2866 83
all 2867
imp 2868 83
+ 2709 1
= 2870 2709
imp 2871 83
all 2872
imp 2873 83
+ 2709 5
= 2762 2875
imp 2876 83
all 2877
imp 2878 83
imp 219 2879
imp 2874 2880
+ 2728 1
= 2882 2728
imp 2883 83
all 2884
imp 2885 83
+ 2728 17
+ 2887 1
+ 2728 5
= 2888 2889
imp 2890 83
all 2891
imp 2892 83
imp 107 2893
imp 2886 2894
all 2895
v n7
* 2897 471
+ 2898 1
= 2899 111
imp 2900 83
all 2901
imp 2902 83
+ 2898 17
+ 2904 1
= 2905 134
imp 2906 83
all 2907
imp 2908 83
imp 107 2909
imp 2903 2910
all 2911
all 2912
spec 143 147 1203
spec 2913 147 2914
spec 2896 51 2915
spec 2881 5 2916
spec 91 147 1203
mp 2869 2917 2918
mp 297 2919 1203
mp 2836 2865 2920
= 2862 2742
= 2827 1
imp 2923 2846
spec 109 2862 1203
spec 2924 2742 2925
+ 5 2777
= 1 2310
= 2310 1
+ 51 111
* 2930 5
+ 51 126
* 2932 17
= 2933 1
+ 1395 147
+ 2581 145
= 2936 1
+ 5 147
+ 17 145
= 2939 25
refl 2938
law 2941
subst 2940 147 2777 2792 2942
+ 1 145
= 2936 2944
spec 56 5 1203
refl 2935
law 2947
subst 2945 1395 5 2946 2948
subst 2937 2938 2927 2943 2949
* 2932 1
+ 55 444
= 2951 2952
spec 1418 111 1419
spec 2953 5 2954
subst 2934 2935 2927 2950 2955
= 2310 1859
= 469 1
+ 111 51
+ 1 126
= 127 2960
spec 15 111 1203
spec 2961 51 2962
+ 126 51
= 1 2964
= 2964 1
+ 111 0
s 2967
+ 126 0
s 2969
= 2970 192
add0 111
law 2972
refl 2968
law 2974
subst 2971 2967 111 2973 2975
addS 111 0
law 2977
subst 2966 2968 227 2976 2978
refl 2959
law 2980
subst 2965 2959 227 2979 2981
subst 2958 2959 2930 2963 2982
refl 2742
law 2984
subst 2957 227 2930 2983 2985
subst 2929 2931 2927 2956 2986
subst 2928 2742 2927 2987 2985
+ 2777 5
spec 2785 5 2786
= 2827 42
refl 2862
law 2992
subst 2991 147 2777 2792 2993
subst 2923 2989 2927 2990 2994
subst 2923 2927 2742 2988 2995
mp 2922 2926 2996
mp 2832 2921 2997
mp 2752 2826 2998
mp 2708 2746 2999
= 1573 126
imp 3001 83
all 3002
imp 3003 83
= 2717 442
imp 3005 83
all 3006
imp 3007 83
imp 120 3008
imp 3004 3009
= 1591 471
imp 3011 83
all 3012
imp 3013 83
= 1671 562
imp 3015 83
all 3016
imp 3017 83
imp 107 3018
imp 3014 3019
all 3020
s 2897
+ 3022 1
= 3023 111
imp 3024 83
all 3025
imp 3026 83
* 3022 17
+ 3028 1
= 3029 147
imp 3030 83
all 3031
imp 3032 83
imp 107 3033
imp 3027 3034
all 3035
all 3036
spec 156 227 1203
spec 3037 17 3038
spec 3021 5 3039
spec 3010 1 3040
mp 1066 3041 1203
mp 107 3042 1203
mp 2315 3000 3043
intro 3044
intro 3045
intro 3046
gen 3047
gen 3048
gen 3049
gen 3050
mp 1079 2704 3051
intro 3052
= 17 51
imp 3054 83
imp 514 1048
imp 3055 3056
imp 415 3057
spec 1052 5 1203
spec 3058 1 3059
mp 438 3060 1203
= 51 5
spec 1234 5 1235
mp 1057 3063 1203
subst 327 5 51 1203 2361
mp 3062 3064 3065
intro 3066
mp 1031 3061 3067
spec 1900 1 1901
mp 185 3069 1203
mp 186 3068 3070
intro 3071
intro 3072
intro 3073
gen 3074
gen 3075
mp 1062 3053 3076
intro 3077
spec 1043 5 1220
mp 438 3079 1203
mp 1031 3080 1203
mp 103 1203 3081
intro 3082
intro 3083
intro 3084
intro 3085
gen 3086
gen 3087
mp 1053 3078 3088
intro 3089
= 987 167
imp 3091 83
all 3092
imp 3093 83
s 167
+ 3095 1
= 3096 981
imp 3097 83
all 3098
imp 3099 83
imp 3100 83
imp 3094 3101
imp 3102 83
imp 3103 83
all 3104
imp 3105 83
imp 1028 3106
all 3107
= 987 0
imp 3109 83
all 3110
imp 3111 83
= 215 981
imp 3113 83
all 3114
imp 3115 83
imp 3116 83
imp 3112 3117
imp 3118 83
imp 3119 83
all 3120
imp 3121 83
ind 1028
spec 3120 0 1203
mp 973 3124 1203
intro 3125
mp 3122 3123 3126
= 987 469
imp 3128 83
all 3129
imp 3130 83
s 469
+ 3132 1
= 3133 981
imp 3134 83
all 3135
imp 3136 83
imp 3137 83
imp 3131 3138
imp 3139 83
imp 3140 83
all 3141
imp 3142 83
imp 1145 3143
spec 1024 5 1203
spec 3144 1 3145
mp 1006 3146 1203
mp 1022 1203 3147
intro 3148
gen 3149
mp 1027 1203 3150
intro 3151
dne 3152
intro 3153
gen 3154
mp 3108 3127 3155
mp 1029 3090 3156
intro 3157
= 2241 167
imp 3159 83
all 3160
imp 3161 83
s 6
* 3163 3163
= 3096 3164
imp 3165 83
all 3166
imp 3167 83
imp 3168 83
imp 3162 3169
imp 3170 83
spec 1020 192 1203
* 3095 3095
= 7 3173
imp 3174 83
all 3175
imp 3176 83
imp 3177 83
imp 2254 3178
imp 3179 83
= 8 1603
imp 3181 83
all 3182
imp 3183 83
= 981 1
imp 3184 3185
imp 2254 3186
spec 213 2257 1203
spec 3187 6 3188
= 1012 5
imp 3190 83
all 3191
imp 3192 83
imp 3193 83
= 8 227
imp 3195 83
all 3196
imp 3197 83
imp 3194 3198
spec 976 6 1203
spec 3199 2257 3200
mp 3101 3201 1203
mp 3162 3189 3202
mp 1003 1203 1203
intro 3204
intro 3205
mp 1005 1203 3206
intro 3207
dne 3208
mp 1003 3203 3209
spec 994 192 1203
subst 3180 2257 6 3210 3211
mp 3171 3172 3212
intro 3213
mp 1022 1203 3214
intro 3215
spec 1020 1 1203
= 25 167
imp 3218 83
all 3219
imp 3220 83
imp 120 1619
imp 1134 3222
= 1926 17
imp 3224 83
all 3225
imp 3226 83
imp 107 1971
imp 3227 3228
all 3229
spec 124 1635 1203
spec 3230 5 3231
spec 3223 6 3232
mp 999 3233 2559
spec 101 5 1203
mp 3221 3234 3235
mp 3094 1203 3236
mp 3100 3237 1203
intro 3238
mp 3103 3217 3239
intro 3240
mp 1022 1203 3241
intro 3242
mp 3101 3216 3243
intro 3244
dne 3245
intro 3246
gen 3247
gen 3248
mp 1025 3158 3249
intro 3250
spec 91 1635 1203
mp 991 1203 3252
spec 985 1 1203
mp 985 3253 3254
intro 3255
gen 3256
mp 995 3251 3257
intro 3258
s 1635
+ 3260 383
= 3261 2257
spec 983 383 1203
+ 5 5
+ 979 3264
= 3265 1
+ 1 1635
+ 1 3267
+ 51 3268
= 1 981
* 215 215
* 1363 1363
= 3272 1
+ 215 3267
spec 1367 1 1368
spec 1366 3267 3275
* 1 215
+ 1391 3277
* 51 1363
* 5 1363
+ 3279 3280
= 3281 1
+ 215 3277
+ 1363 3280
= 3284 1364
= 3280 1
+ 52 1635
* 5 51
+ 3288 978
+ 1 978
= 3289 3290
spec 53 1 1203
refl 3287
law 3293
subst 3291 52 1 3292 3294
* 5 215
+ 3288 59
= 3296 3297
spec 74 1 1203
spec 73 51 3299
spec 3298 1 3300
subst 3286 3287 3267 3295 3301
refl 3283
law 3303
subst 3285 3277 3267 3302 3304
+ 1 3280
= 3281 3306
= 3279 1
+ 966 1395
= 3309 1
+ 51 55
+ 51 1395
= 3312 215
refl 3311
law 3314
subst 3313 55 1 2629 3315
+ 1 1395
= 3309 3317
refl 1392
law 3319
subst 3318 966 51 1381 3320
subst 3310 3311 215 3316 3321
spec 1393 1 1400
subst 3308 1392 215 3322 3323
refl 3278
law 3325
subst 3307 1391 215 3324 3326
subst 3282 3283 3274 3305 3327
spec 1418 1 1419
spec 1417 215 3329
subst 3273 3278 3274 3328 3330
subst 3273 3274 3269 3276 3331
* 215 192
* 1363 6
= 3334 1415
refl 3333
law 3336
subst 3335 192 215 2636 3337
* 1 6
= 981 3339
refl 2257
law 3341
subst 3340 192 215 2636 3342
subst 3185 3333 3271 3338 3343
subst 3185 3271 3269 3332 3344
subst 3270 2257 3269 3345 3342
+ 51 1635
+ 3347 383
+ 51 978
+ 3349 3264
= 3350 1
+ 1635 383
+ 51 3352
+ 978 3264
+ 51 3354
= 3355 215
= 3354 1
+ 1635 1
+ 1 3358
+ 978 5
+ 5 3360
= 3361 8
= 987 3290
spec 15 1635 1203
spec 3363 1 3364
refl 3359
law 3366
subst 3362 3358 3267 3365 3367
+ 978 8
+ 5 987
= 3369 3370
+ 1129 8
+ 5 1130
= 3372 3373
all 3374
spec 34 1635 1203
spec 3375 1 3376
spec 3371 1 3377
subst 3357 3359 3268 3368 3378
refl 3353
law 3380
subst 3356 3352 3268 3379 3381
+ 3349 1
+ 51 987
= 3383 3384
spec 1367 1635 1368
spec 3385 383 3386
subst 3351 3353 3269 3382 3387
+ 1 3264
= 3265 3389
= 979 1
+ 1635 51
spec 3363 51 3364
+ 978 51
= 1 3394
= 3394 1
+ 1635 0
s 3397
+ 978 0
s 3399
= 3400 192
add0 1635
law 3402
refl 3398
law 3404
subst 3401 3397 1635 3403 3405
addS 1635 0
law 3407
subst 3396 3398 3260 3406 3408
refl 3392
law 3410
subst 3395 3392 3260 3409 3411
subst 3391 3392 3347 3393 3412
refl 3261
law 3414
subst 3390 3260 3347 3413 3415
subst 3266 3348 3269 3388 3416
subst 3266 3269 2257 3346 3417
mp 3262 3263 3418
intro 3419
gen 3420
mp 986 3259 3421
intro 3422
imp 203 83
spec 467 1 1203
spec 466 5 3425
mp 3424 3426 1203
mp 185 1203 3427
intro 3428
dne 3429
intro 3430
gen 3431
gen 3432
mp 977 3423 3433
intro 3434
+ 960 0
= 3436 0
spec 963 0 1203
= 3436 1
+ 0 0
add0 0
law 3441
= 3436 1339
mul0 0
law 3444
refl 3436
law 3446
subst 3443 960 0 3445 3447
subst 3439 3440 0 3442 3448
mp 3437 3438 3449
intro 3450
mp 965 1203 3451
= 1274 966
spec 968 0 1203
= 1274 1
= 1 966
refl 966
law 3457
subst 3456 966 51 1381 3458
subst 3455 51 966 3459 1278
mp 3453 3454 3460
intro 3461
mp 970 3452 3462
intro 3463
mp 973 3435 3464
intro 3465
imp 872 83
mp 874 1203 1203
intro 3468
intro 3469
mp 876 1203 3470
intro 3471
dne 3472
imp 2502 1537
spec 205 5 1203
spec 3474 17 3475
mp 3467 3476 1203
mp 116 3473 3477
subst 355 1 0 3478 1906
= 0 3440
= 0 383
imp 3481 83
spec 3482 0 1203
= 1 3440
refl 3440
law 3485
subst 3484 3440 0 3442 3486
mp 3480 3483 3487
intro 3488
subst 387 0 1 3479 3489
mp 387 1203 3490
intro 3491
imp 1997 869
imp 131 190
imp 3494 83
imp 3493 3495
imp 3496 83
imp 3497 387
= 111 858
imp 3499 83
all 3500
imp 3501 83
imp 3502 942
imp 942 3502
imp 3504 83
imp 3503 3505
imp 3506 83
all 3498
imp 3508 3507
imp 3507 3508
imp 3510 83
imp 3509 3511
= 25 471
imp 3513 83
all 3514
imp 3515 83
imp 3516 2040
= 2015 17
imp 3518 83
all 3519
imp 3520 83
imp 3521 190
imp 3522 83
imp 3517 3523
imp 3524 83
imp 3525 387
all 3526
= 126 858
imp 3528 83
all 3529
imp 3530 83
imp 3531 862
imp 862 3531
imp 3533 83
imp 3532 3534
imp 3535 83
imp 3527 3536
imp 3536 3527
imp 3538 83
imp 3537 3539
imp 3540 83
imp 2043 3541
spec 954 17 1203
spec 3542 5 3543
mp 872 3544 1203
mp 3510 1203 1203
intro 3546
intro 3547
mp 3512 3545 3548
intro 3549
dne 3550
intro 1203
mp 3503 1203 3552
mp 3504 3553 3552
intro 3554
mp 3507 3551 3555
spec 3498 1 3556
mp 877 3557 1203
mp 387 1203 3558
intro 3559
mp 3467 3492 3560
intro 3561
dne 3562
intro 3563
gen 3564
intro 3565
intro 3566
gen 3567
gen 3568
mp 959 3466 3569
intro 3570
imp 895 83
imp 3572 942
imp 942 3572
imp 3574 83
imp 3573 3575
spec 867 5 1203
mp 3574 1203 1203
intro 3578
intro 3579
mp 3576 3577 3580
intro 3581
dne 3582
mp 942 3583 1203
= 25 126
imp 3585 83
all 3586
imp 3587 83
imp 3588 1534
= 127 17
imp 3590 83
all 3591
imp 3592 83
imp 3593 190
imp 3594 83
imp 3589 3595
imp 3596 83
imp 3597 387
all 3598
= 111 383
imp 3600 83
all 3601
imp 3602 83
imp 3603 387
imp 387 3603
imp 3605 83
imp 3604 3606
imp 3607 83
imp 3599 3608
imp 3608 3599
imp 3610 83
imp 3609 3611
imp 3612 83
imp 1537 3613
spec 930 5 1203
spec 3614 1 3615
mp 203 3616 1203
mp 924 1203 1203
intro 3618
intro 3619
mp 927 3617 3620
intro 3621
dne 3622
mp 923 3623 1203
mp 897 1203 1203
intro 3625
intro 3626
mp 899 3624 3627
intro 3628
dne 3629
mp 387 3630 1203
mp 895 3584 3631
intro 3632
mp 834 1212 3633
intro 3634
mp 943 1203 3635
mp 3573 1203 1203
intro 3637
intro 3638
mp 3576 3577 3639
intro 3640
dne 3641
mp 864 1203 1203
intro 3643
intro 3644
mp 866 1206 3645
intro 3646
dne 3647
mp 862 3648 1203
mp 896 1203 1203
intro 3650
intro 3651
mp 899 3624 3652
intro 3653
dne 3654
mp 895 3655 1203
mp 387 3649 3656
intro 3657
mp 3572 3642 3658
intro 3659
mp 944 3636 3660
intro 3661
intro 3662
mp 948 1203 3663
mp 925 1203 1203
intro 3665
intro 3666
mp 927 3617 3667
intro 3668
dne 3669
spec 937 1 1203
mp 933 1203 1203
intro 3672
intro 3673
mp 936 3671 3674
intro 3675
dne 3676
mp 895 3584 1203
intro 3678
mp 944 1203 1203
intro 3680
intro 3681
mp 946 1203 3682
intro 3683
dne 3684
mp 862 3685 1203
mp 942 3679 3686
intro 3687
mp 932 3677 3688
intro 3689
mp 896 1203 3690
imp 942 83
imp 3692 895
imp 895 3692
imp 3694 83
imp 3693 3695
spec 937 5 1203
mp 3693 1203 1203
intro 3698
intro 3699
mp 3696 3697 3700
intro 3701
dne 3702
mp 387 3649 1203
intro 3704
mp 943 1203 1203
intro 3706
intro 3707
mp 946 1203 3708
intro 3709
dne 3710
mp 942 3711 1203
mp 862 3705 3712
intro 3713
mp 3692 3703 3714
intro 3715
mp 897 3691 3716
intro 3717
mp 900 3670 3718
intro 3719
mp 949 3664 3720
intro 3721
intro 3722
gen 3723
gen 3724
mp 955 3571 3725
intro 3726
mp 834 1212 1203
mp 862 1203 3728
intro 3729
dne 3730
intro 3731
mp 933 1203 3732
intro 3705
mp 934 3733 3734
intro 3735
gen 3736
mp 938 3727 3737
intro 3738
imp 3597 83
all 3740
imp 3741 83
spec 881 5 1203
spec 3742 1 3743
imp 3603 895
imp 895 3603
imp 3746 83
imp 3745 3747
imp 3748 83
+ 126 843
+ 111 365
= 3750 3751
imp 3752 83
all 3753
imp 3754 83
imp 3755 83
all 3756
imp 3757 83
imp 3758 3749
imp 3749 3758
imp 3760 83
imp 3759 3761
+ 471 843
= 3763 884
imp 3764 83
all 3765
imp 3766 83
imp 3767 83
all 3768
imp 3769 83
= 126 383
imp 3771 83
all 3772
imp 3773 83
imp 3774 387
imp 387 3774
imp 3776 83
imp 3775 3777
imp 3778 83
imp 3770 3779
imp 3779 3770
imp 3781 83
imp 3780 3782
imp 3783 83
spec 906 17 1203
spec 3784 5 3785
mp 3759 1203 1203
intro 3787
intro 3788
mp 3762 3786 3789
intro 3790
dne 3791
+ 126 365
= 883 3793
imp 3794 83
all 3795
imp 3796 83
imp 3797 83
all 3798
imp 3799 83
= 3750 884
imp 3801 83
all 3802
imp 3803 83
imp 3804 83
all 3805
imp 3806 83
+ 17 843
= 3808 3793
imp 3809 83
all 3810
imp 3811 83
imp 3812 83
all 3813
imp 3814 83
imp 3807 3815
= 3808 3751
imp 3817 83
all 3818
imp 3819 83
imp 3820 83
all 3821
imp 3822 83
imp 891 3823
all 3824
spec 464 353 1203
spec 3825 5 3826
spec 3816 17 3827
imp 3800 391
imp 391 3800
imp 3830 83
imp 3829 3831
+ 471 365
= 3750 3833
imp 3834 83
all 3835
imp 3836 83
imp 3837 83
all 3838
imp 3839 83
imp 3840 391
imp 391 3840
imp 3842 83
imp 3841 3843
imp 3844 83
imp 869 3845
= 3763 3751
imp 3847 83
all 3848
imp 3849 83
imp 3850 83
all 3851
imp 3852 83
imp 3853 391
imp 391 3853
imp 3855 83
imp 3854 3856
imp 3857 83
imp 117 3858
all 3859
imp 3758 391
imp 391 3758
imp 3862 83
imp 3861 3863
imp 3864 83
imp 104 3865
all 3866
all 3867
spec 920 353 1203
spec 3868 5 3869
spec 3860 17 3870
spec 3846 1 3871
mp 873 1203 1203
intro 3873
intro 3874
mp 876 1203 3875
intro 3876
dne 3877
mp 872 3878 1203
mp 200 3872 3879
mp 3830 1203 1203
intro 3881
intro 3882
mp 3832 3880 3883
intro 3884
dne 3885
spec 3498 1 1203
mp 877 3887 1203
mp 387 1228 3888
mp 391 3886 3889
mp 3800 3828 3890
mp 3758 3792 3891
mp 3749 1203 3892
intro 3893
gen 3894
mp 879 3744 3895
intro 3896
dne 3897
intro 3898
mp 924 1203 3899
mp 393 1203 1203
intro 3901
intro 3902
mp 395 1222 3903
intro 3904
dne 3905
mp 3829 1203 1203
intro 3907
intro 3908
mp 3832 3880 3909
intro 3910
dne 3911
= 3808 3833
imp 3913 83
all 3914
imp 3915 83
imp 3916 83
all 3917
imp 3918 83
imp 3770 3919
spec 3825 17 3826
spec 3920 5 3921
mp 3760 1203 1203
intro 3923
intro 3924
mp 3762 3786 3925
intro 3926
dne 3927
mp 3749 3928 1203
mp 3758 3922 3929
mp 3800 3912 3930
mp 391 3906 3931
intro 3932
gen 3933
intro 3934
mp 925 3900 3935
intro 3936
intro 3937
gen 3938
gen 3939
mp 931 3739 3940
intro 3941
+ 132 565
= 574 3943
imp 3944 83
all 3945
imp 3946 83
imp 3947 83
all 3948
imp 3949 83
imp 3950 911
imp 911 3950
imp 3952 83
imp 3951 3953
+ 471 17
+ 3955 731
= 730 3956
imp 3957 83
all 3958
imp 3959 83
imp 3960 83
all 3961
imp 3962 83
= 565 5
imp 3964 83
all 3965
imp 3966 83
imp 3963 3967
imp 3967 3963
imp 3969 83
imp 3968 3970
imp 3971 83
* 2897 5
+ 111 3973
* 2897 1
+ 596 3975
= 3974 3976
imp 3977 83
all 3978
imp 3979 83
imp 3980 83
all 3981
imp 3982 83
= 731 5
imp 3984 83
all 3985
imp 3986 83
imp 3983 3987
imp 3987 3983
imp 3989 83
imp 3988 3990
imp 3991 83
all 3992
spec 611 111 1203
spec 3993 17 3994
spec 3972 1 3995
mp 3951 1203 1203
intro 3997
intro 3998
mp 3954 3996 3999
intro 4000
dne 4001
+ 17 731
= 730 4003
imp 4004 83
all 4005
imp 4006 83
imp 4007 83
all 4008
imp 4009 83
= 1 134
refl 25
law 4012
subst 4011 25 5 1203 4013
subst 4010 5 25 4014 1203
mp 3950 4002 4015
intro 4016
mp 912 1203 4017
mp 3952 1203 1203
intro 4019
intro 4020
mp 3954 3996 4021
intro 4022
dne 4023
mp 911 4024 1203
subst 4010 25 5 1203 4025
intro 4026
mp 913 4018 4027
intro 4028
intro 4029
gen 4030
gen 4031
gen 4032
gen 4033
mp 921 3942 4034
intro 4035
+ 0 365
= 3808 4037
imp 4038 83
all 4039
imp 4040 83
imp 4041 83
all 4042
imp 4043 83
imp 4044 391
spec 440 353 1203
spec 4045 1 4046
= 883 4037
imp 4048 83
all 4049
imp 4050 83
imp 4051 83
all 4052
imp 4053 83
imp 3807 891
imp 3800 4055
imp 891 3807
imp 3758 4057
all 4058
all 4059
spec 663 353 1203
spec 4060 1 4061
spec 4059 5 4062
spec 4056 0 4063
spec 3816 1 3827
mp 891 4065 1203
mp 3823 4064 4066
= 365 17
imp 4068 83
all 4069
imp 4070 83
imp 391 4044
spec 594 353 1203
spec 4072 5 4073
imp 895 4071
imp 4071 895
imp 4076 83
imp 4075 4077
spec 396 5 1203
mp 4075 1203 1203
intro 4080
intro 4081
mp 4078 4079 4082
intro 4083
dne 4084
mp 895 4085 1203
mp 4071 4074 4086
mp 4054 4067 4087
mp 4044 4047 4088
mp 391 3906 4089
intro 4090
mp 896 1203 4091
mp 4076 1203 1203
intro 4093
intro 4094
mp 4078 4079 4095
intro 4096
dne 4097
spec 4045 5 4046
imp 891 3770
imp 3853 4100
all 4101
spec 4060 5 4061
spec 4102 1 4103
spec 4058 0 4104
spec 3825 1 3826
spec 3824 5 4106
mp 3823 4107 4066
mp 891 4105 4108
spec 4072 1 4073
mp 391 4110 1229
mp 4044 4109 4111
mp 4054 4099 4112
mp 4071 4098 4113
intro 4114
mp 897 4092 4115
intro 4116
intro 4117
mp 901 1203 4118
+ 51 843
= 4120 884
imp 4121 83
all 4122
imp 4123 83
imp 4124 83
all 4125
imp 4126 83
+ 51 365
= 883 4128
imp 4129 83
all 4130
imp 4131 83
imp 4132 83
all 4133
imp 4134 83
= 3750 4128
imp 4136 83
all 4137
imp 4138 83
imp 4139 83
all 4140
imp 4141 83
imp 4127 3807
imp 4142 4143
spec 4102 51 4103
spec 4144 1 4145
imp 354 327
= 366 111
imp 4148 83
all 4149
imp 4150 83
imp 4151 83
imp 364 4152
imp 4153 83
imp 360 4154
imp 4155 83
imp 4147 4156
imp 4157 83
imp 4158 83
all 4159
imp 818 83
all 4161
imp 4162 83
spec 348 5 1203
spec 4163 353 4164
imp 354 307
= 366 126
imp 4167 83
all 4168
imp 4169 83
imp 4170 83
imp 364 4171
imp 4172 83
imp 360 4173
imp 4174 83
imp 4166 4175
imp 4176 83
imp 4177 378
imp 3603 83
all 4178
imp 4179 4180
imp 4180 4179
imp 4182 83
imp 4181 4183
spec 841 17 1203
mp 4181 1203 1203
intro 4186
intro 4187
mp 4184 4185 4188
intro 4189
dne 4190
mp 4179 4191 1203
spec 4178 1 4192
mp 4158 4193 1203
spec 3824 17 4106
imp 4177 3919
= 1 126
imp 265 4197
= 333 471
imp 4199 83
all 4200
imp 4201 83
imp 4202 83
imp 332 4203
imp 4204 83
imp 297 4205
imp 4206 83
imp 4198 4207
imp 4208 83
+ 728 309
= 426 4210
imp 4211 83
all 4212
imp 4213 83
imp 4214 83
all 4215
imp 4216 83
imp 4209 4217
all 4218
spec 548 17 1203
spec 4219 353 4220
spec 4196 1 4221
mp 4158 4222 1203
mp 3815 4195 4223
subst 3770 1 51 4194 4224
mp 4142 1203 4225
intro 4226
gen 4227
mp 4160 4165 4228
intro 4229
dne 4230
mp 4135 4146 4231
= 3808 4128
imp 4233 83
all 4234
imp 4235 83
imp 4236 83
all 4237
imp 4238 83
spec 3824 51 4106
imp 377 83
all 4241
spec 348 1 1203
spec 347 353 4243
imp 4158 378
all 4245
imp 3572 4246
imp 4246 3572
imp 4248 83
imp 4247 4249
spec 841 5 1203
mp 4247 1203 1203
intro 4252
intro 4253
mp 4250 4251 4254
intro 4255
dne 4256
mp 3746 1203 1203
intro 4258
intro 4259
mp 3748 1203 4260
intro 4261
dne 4262
mp 895 4263 1203
mp 3603 1203 4264
intro 4265
mp 3572 4257 4266
spec 4245 1 4267
mp 377 4268 1203
imp 4158 3815
+ 471 309
= 426 4271
imp 4272 83
all 4273
imp 4274 83
imp 4275 83
all 4276
imp 4277 83
imp 818 4278
all 4279
spec 548 5 1203
spec 4280 353 4281
spec 4270 1 4282
mp 377 4283 1203
mp 3823 4107 4284
subst 3807 1 51 4269 4285
mp 4135 1203 4286
intro 4287
gen 4288
mp 4242 4244 4289
intro 4290
dne 4291
mp 4239 4240 4292
mp 4127 4232 4293
mp 891 1203 4294
intro 4295
+ 0 843
= 4297 884
imp 4298 83
all 4299
imp 4300 83
imp 4301 83
all 4302
imp 4303 83
= 3750 4037
imp 4305 83
all 4306
imp 4307 83
imp 4308 83
all 4309
imp 4310 83
imp 4304 3807
imp 4311 4312
spec 4102 0 4103
spec 4313 1 4314
mp 4054 4315 4087
spec 3824 0 4106
mp 899 1203 3652
intro 4318
dne 4319
mp 895 4320 1203
mp 387 1228 4321
mp 391 4110 4322
mp 4044 4317 4323
mp 4304 4316 4324
mp 891 1203 4325
intro 4326
mp 3572 4296 4327
intro 4328
dne 4329
intro 4330
mp 902 4119 4331
intro 4332
gen 4333
gen 4334
mp 907 4036 4335
intro 4336
spec 3474 1 3475
mp 199 4338 1203
imp 3497 83
all 4340
imp 4341 83
spec 4340 1 1203
mp 873 1203 3552
mp 116 1203 1203
intro 4345
dne 4346
intro 4347
mp 874 4344 4348
intro 4349
mp 877 4343 4350
intro 4351
mp 4342 1203 4352
intro 4353
gen 4354
mp 202 4339 4355
intro 4356
dne 4357
mp 880 1203 4358
intro 4359
= 1339 5
imp 203 4361
= 0 0
imp 107 4363
imp 4364 83
imp 4362 4365
imp 4366 83
spec 878 0 1203
= 2614 1
spec 213 1 1203
spec 212 5 4370
mp 203 4371 1203
mp 107 4372 1203
subst 4369 1 5 4373 2618
intro 4374
mp 4362 1203 4375
intro 1893
mp 4364 4376 4377
intro 4378
mp 4367 4368 4379
intro 4380
mp 880 1203 4381
intro 4382
mp 199 4360 4383
intro 4384
dne 4385
gen 4386
gen 4387
mp 882 4337 4388
intro 4389
imp 354 190
+ 843 1
= 4392 17
imp 4393 83
imp 364 4394
imp 4395 83
imp 4396 83
all 4397
imp 4398 83
imp 360 4399
imp 4400 83
imp 4391 4401
imp 4402 83
imp 4403 83
all 4404
spec 305 1 1203
spec 304 353 4406
= 17 844
spec 3500 5 1203
* 353 17
+ 4410 51
= 1 4411
= 4411 1
imp 354 265
+ 4410 1
= 4415 111
imp 4416 83
imp 364 4417
imp 4418 83
imp 4419 83
all 4420
imp 4421 83
imp 360 4422
imp 4423 83
imp 4414 4424
imp 4425 83
imp 354 264
* 353 111
+ 4428 1
= 4429 126
imp 4430 83
imp 364 4431
imp 4432 83
imp 4433 83
all 4434
imp 4435 83
imp 360 4436
imp 4437 83
imp 4427 4438
imp 4439 83
imp 4177 4416
imp 4440 4441
= 4415 471
imp 4443 83
imp 364 4444
imp 4445 83
imp 4446 83
all 4447
imp 4448 83
imp 360 4449
imp 4450 83
imp 4414 4451
imp 4452 83
imp 354 4197
= 366 471
imp 4455 83
all 4456
imp 4457 83
imp 4458 83
imp 364 4459
imp 4460 83
imp 360 4461
imp 4462 83
imp 4454 4463
imp 4464 83
= 4392 126
imp 4465 4466
imp 4453 4467
all 4468
= 276 728
imp 4470 83
imp 274 4471
imp 4472 83
imp 4473 83
all 4474
imp 4475 83
imp 270 4476
imp 4477 83
imp 266 4478
imp 4479 83
= 1 471
imp 264 4481
= 310 728
imp 4483 83
all 4484
imp 4485 83
imp 4486 83
imp 249 4487
imp 4488 83
imp 270 4489
imp 4490 83
imp 4482 4491
imp 4492 83
= 250 471
imp 4493 4494
imp 4480 4495
all 4496
all 4497
spec 536 17 1203
spec 4498 353 4499
spec 4469 5 4500
spec 4442 1 4501
mp 4426 4502 1203
mp 4158 4503 1203
= 4411 4415
subst 355 1 51 4194 1906
refl 844
law 4507
subst 4505 51 1 4506 4508
subst 4413 4392 17 4504 4509
subst 4412 844 17 4510 4508
mp 4408 4409 4511
intro 4512
mp 3502 1203 4513
intro 4514
gen 4515
mp 4160 4165 4516
intro 4517
dne 4518
mp 942 1203 4519
intro 4520
gen 4521
mp 4405 4407 4522
intro 4523
dne 4524
intro 4525
mp 863 1203 4526
subst 327 5 858 1203 2361
spec 856 1 1203
subst 834 858 5 4528 4529
mp 3572 1203 4530
intro 4531
gen 4532
mp 861 1203 4533
intro 4534
dne 4535
intro 4536
mp 864 4527 4537
intro 4538
gen 4539
mp 868 4390 4540
intro 4541
spec 850 1 1203
imp 855 849
imp 849 855
imp 4545 83
imp 4544 4546
spec 396 858 1203
mp 4544 1203 1203
intro 4549
intro 4550
mp 4547 4548 4551
intro 4552
dne 4553
mp 855 4554 1203
mp 849 4543 4555
intro 4556
gen 4557
mp 857 4542 4558
intro 4559
= 365 4411
imp 4561 83
spec 847 5 1203
spec 4562 1 4563
mp 845 4564 1203
mp 83 1203 4565
intro 4566
gen 4567
mp 847 1203 4568
intro 4569
dne 4570
intro 4571
gen 4572
mp 851 4560 4573
intro 4574
s 4411
+ 4576 1
= 4577 4411
imp 4578 83
all 4579
imp 4580 83
spec 180 844 1203
+ 4411 1
= 4583 4411
imp 4584 83
all 4585
imp 4586 83
+ 4428 51
s 4588
+ 4589 1
= 4590 4588
imp 4591 83
all 4592
imp 4593 83
+ 4588 1
= 4595 5
imp 4596 83
all 4597
imp 4598 83
= 4590 5
imp 4600 83
all 4601
imp 4602 83
imp 4599 4603
imp 4594 4604
* 353 126
+ 4606 51
s 4607
+ 4608 1
= 4609 17
imp 4610 83
all 4611
imp 4612 83
= 4609 5
imp 4614 83
all 4615
imp 4616 83
imp 107 4617
imp 4613 4618
all 4619
s 844
spec 124 4621 1203
spec 4620 844 4622
spec 4605 844 4623
* 353 167
+ 4625 1
= 4626 4411
imp 4627 83
all 4628
imp 4629 83
= 4577 4625
imp 4631 83
all 4632
imp 4633 83
* 353 227
= 4590 4635
imp 4636 83
all 4637
imp 4638 83
+ 4635 1
= 4640 5
imp 4641 83
all 4642
imp 4643 83
imp 4644 4603
imp 4639 4645
* 353 6
spec 4620 4647 4622
spec 4646 844 4648
= 4621 4647
= 4576 1
imp 4651 4603
spec 109 4621 1203
spec 4652 4647 4653
+ 51 3264
+ 51 4655
= 1 4625
= 4625 1
* 1266 1363
+ 51 17
* 1266 4660
= 4661 1
+ 1363 1363
+ 4660 4660
= 4664 1
+ 5 1363
+ 51 4666
+ 17 4660
+ 51 4668
= 4669 215
+ 17 215
+ 51 25
= 4671 4672
+ 111 8
+ 5 112
= 4674 4675
all 4676
spec 34 5 1203
spec 4677 51 4678
spec 4673 5 4679
refl 4667
law 4681
subst 4670 4666 4655 4680 4682
+ 4660 1
= 4684 4672
spec 1367 5 1368
spec 4685 1363 4686
subst 4665 4667 4656 4683 4687
+ 3279 3279
* 51 4660
+ 4690 4690
= 4691 1
+ 1363 3279
+ 4660 4690
= 4694 4684
= 4690 1
+ 966 2581
= 4697 1
+ 51 2581
= 4699 215
refl 3312
law 4701
subst 4700 1395 5 2946 4702
+ 1 2581
= 4697 4704
refl 3309
law 4706
subst 4705 966 51 1381 4707
subst 4698 3312 1363 4703 4708
spec 1393 5 1400
subst 4696 3309 1363 4709 4710
refl 4693
law 4712
subst 4695 3279 1363 4711 4713
+ 1 4690
= 4691 4715
refl 4689
law 4717
subst 4716 3279 1363 4711 4718
subst 4692 4693 4663 4714 4719
spec 1414 1363 1420
subst 4662 4689 4663 4720 4721
subst 4662 4663 4656 4688 4722
* 1266 6
* 1266 167
= 4725 1412
= 167 1
= 25 42
spec 15 5 1203
spec 4728 51 4729
+ 17 51
= 1 4731
= 4731 1
+ 17 0
s 4734
= 4735 192
add0 5
law 4737
refl 2615
law 4739
subst 4736 2614 5 4738 4740
addS 5 0
law 4742
subst 4733 2615 6 4741 4743
refl 2610
law 4745
subst 4732 2610 6 4744 4746
subst 4727 2610 1363 4730 4747
refl 4724
law 4749
subst 4726 6 1363 4748 4750
* 1 167
= 4625 4752
refl 4647
law 4754
subst 4753 353 1266 1287 4755
subst 4658 4724 4659 4751 4756
subst 4658 4659 4656 4723 4757
subst 4657 4647 4656 4758 4755
+ 4655 51
+ 17 17
+ 51 4761
+ 4762 51
= 4763 1
+ 3264 51
+ 51 4765
+ 4761 51
+ 51 4767
= 4768 215
= 4767 1
+ 5 2610
+ 17 4731
= 4772 25
refl 4771
law 4774
subst 4773 2610 1363 4730 4775
+ 4761 1
+ 17 25
= 4777 4778
= 158 4674
all 4780
spec 23 5 1203
spec 4781 5 4782
spec 4779 51 4783
subst 4770 4771 4666 4776 4784
subst 4770 4666 4655 4680 4785
refl 4766
law 4787
subst 4769 4765 4655 4786 4788
+ 4762 1
+ 51 4777
= 4790 4791
spec 1367 3264 1368
spec 4792 51 4793
subst 4764 4766 4656 4789 4794
s 4655
= 1 4763
+ 4655 0
s 4798
+ 4762 0
s 4800
= 4801 192
add0 4655
law 4803
refl 4799
law 4805
subst 4802 4798 4655 4804 4806
addS 4655 0
law 4808
subst 4764 4799 4796 4807 4809
refl 4760
law 4811
subst 4797 4760 4796 4810 4812
= 4576 192
= 4411 1263
= 4410 1
* 1266 5
* 1266 17
= 4818 1
+ 1395 1395
+ 2581 2581
= 4821 1
+ 5 1395
+ 17 2581
= 4824 25
refl 4823
law 4826
subst 4825 1395 5 2946 4827
= 4821 4704
refl 4820
law 4830
subst 4829 1395 5 2946 4831
subst 4822 4823 3264 4828 4832
spec 1414 5 1420
subst 4819 4820 3264 4833 4834
= 4410 1859
refl 843
law 4837
subst 4836 353 1266 1287 4838
subst 4816 4817 3264 4835 4839
subst 4815 843 3264 4840 4508
subst 4413 4765 4655 4786 4841
refl 4621
law 4843
subst 4814 844 4655 4842 4844
subst 4651 4796 4760 4813 4845
subst 4651 4760 4656 4795 4846
subst 4651 4656 4647 4759 4847
mp 4650 4654 4848
mp 4634 4649 4849
= 4392 4411
imp 4851 83
all 4852
imp 4853 83
= 4626 843
imp 4855 83
all 4856
imp 4857 83
= 4640 4410
imp 4859 83
all 4860
imp 4861 83
= 4415 5
imp 4863 83
all 4864
imp 4865 83
imp 4866 4644
imp 4862 4867
* 353 469
+ 4869 1
= 4870 17
imp 4871 83
all 4872
imp 4873 83
= 4870 5
imp 4875 83
all 4876
imp 4877 83
imp 107 4878
imp 4874 4879
all 4880
spec 124 4647 1203
spec 4881 365 4882
spec 4868 844 4883
= 4640 843
imp 4885 83
all 4886
imp 4887 83
imp 1550 4888
imp 1187 4889
= 4415 843
imp 4891 83
all 4892
imp 4893 83
imp 107 4894
imp 1187 4895
all 4896
= 4415 147
imp 4898 83
all 4899
imp 4900 83
imp 107 4901
imp 1765 4902
all 4903
all 4904
spec 156 353 1203
spec 4905 353 4906
spec 4897 6 4907
spec 4890 1 4908
spec 91 353 1203
mp 1187 4909 4910
mp 185 4911 3427
mp 4858 4884 4912
= 843 1
imp 4914 4866
spec 109 365 1203
spec 4915 844 4916
mp 845 4917 1203
mp 4854 4913 4918
mp 4630 4850 4919
mp 4581 4624 4920
spec 91 844 1203
mp 4587 4921 4922
mp 4581 4582 4923
mp 83 1203 4924
intro 4925
s 4410
+ 4927 1
= 4928 4410
imp 4929 83
all 4930
imp 4931 83
spec 180 843 1203
= 4415 4410
imp 4934 83
all 4935
imp 4936 83
s 4428
+ 4938 1
= 4939 4428
imp 4940 83
all 4941
imp 4942 83
= 4429 5
imp 4944 83
all 4945
imp 4946 83
= 4939 5
imp 4948 83
all 4949
imp 4950 83
imp 4947 4951
imp 4943 4952
s 4606
+ 4954 1
= 4955 17
imp 4956 83
all 4957
imp 4958 83
= 4955 5
imp 4960 83
all 4961
imp 4962 83
imp 107 4963
imp 4959 4964
all 4965
s 843
spec 124 4967 1203
spec 4966 843 4968
spec 4953 843 4969
= 4392 4410
imp 4971 83
all 4972
imp 4973 83
= 4928 843
imp 4975 83
all 4976
imp 4977 83
= 4939 4410
imp 4979 83
all 4980
imp 4981 83
imp 4866 4951
imp 4982 4983
spec 4966 365 4968
spec 4984 843 4985
= 4967 365
= 4927 1
imp 4988 4951
spec 109 4967 1203
spec 4989 365 4990
= 1 843
refl 365
law 4993
subst 4992 365 844 1203 4994
subst 4412 844 4655 4842 4508
s 3264
= 1 4767
+ 3264 0
s 4999
+ 4761 0
s 5001
= 5002 192
add0 3264
law 5004
refl 5000
law 5006
subst 5003 4999 3264 5005 5007
addS 3264 0
law 5009
subst 4770 5000 4997 5008 5010
refl 4765
law 5012
subst 4998 4765 4997 5011 5013
= 4927 192
refl 4967
law 5016
subst 5015 843 3264 4840 5017
subst 4988 4997 4765 5014 5018
subst 4988 4765 4655 4786 5019
subst 4988 4655 844 4996 5020
subst 4988 844 365 4995 5021
mp 4987 4991 5022
mp 4978 4986 5023
spec 4897 1 4907
spec 4896 5 5025
mp 1187 5026 4910
mp 203 5027 1203
mp 4974 5024 5028
mp 4932 4970 5029
spec 91 843 1203
mp 4937 5030 5031
mp 4932 4933 5032
mp 83 1203 5033
intro 5034
mp 3424 4926 5035
intro 5036
dne 5037
intro 5038
gen 5039
gen 5040
mp 848 4575 5041
intro 5042
imp 4158 379
spec 381 5 1203
spec 5044 1 5045
mp 377 5046 1203
imp 190 4071
imp 4071 190
imp 5049 83
imp 5048 5050
= 365 111
imp 5052 83
all 5053
imp 5054 83
imp 190 5055
imp 5055 190
imp 5057 83
imp 5056 5058
imp 5059 83
imp 4158 5060
= 70 126
imp 5062 83
all 5063
imp 5064 83
imp 190 5065
imp 5065 190
imp 5067 83
imp 5066 5068
imp 5069 83
imp 818 5070
all 5071
spec 796 5 1203
spec 5072 353 5073
spec 5061 1 5074
mp 377 5075 1203
mp 5048 1203 1203
intro 5077
intro 5078
mp 5051 5076 5079
intro 5080
dne 5081
mp 190 5082 1203
mp 4071 4098 5083
mp 895 1203 5084
intro 5085
mp 191 5047 5086
intro 5087
gen 5088
intro 5089
mp 837 1203 5090
= 0 51
= 215 51
imp 5093 83
all 5094
imp 5095 83
spec 1871 51 1872
spec 225 0 1203
mp 5096 5097 5098
spec 4245 1 1203
mp 377 5100 1203
imp 4158 190
all 5102
imp 895 5103
imp 5103 895
imp 5105 83
imp 5104 5106
spec 832 5 1203
mp 5104 1203 1203
intro 5109
intro 5110
mp 5107 5108 5111
intro 5112
dne 5113
mp 895 5114 1203
spec 5102 1 5115
mp 377 5116 1203
subst 355 1 0 5117 1906
subst 1843 1 51 5101 5118
mp 5092 5099 5119
mp 83 1203 5120
intro 5121
gen 5122
mp 4242 4244 5123
intro 5124
dne 5125
intro 5126
intro 5127
mp 838 5091 5128
intro 5129
gen 5130
mp 842 5043 5131
intro 5132
+ 111 69
+ 0 70
= 5134 5135
imp 5136 83
all 5137
imp 5138 83
imp 5139 83
all 5140
imp 5141 83
imp 344 190
all 5143
imp 219 5144
imp 5142 5145
spec 824 1 1203
spec 823 0 5147
spec 5146 353 5148
mp 4044 5149 4111
= 1266 353
spec 358 51 1203
mp 5151 5152 1335
intro 5153
mp 360 5150 5154
intro 5155
mp 828 1203 5156
spec 5102 1 1203
mp 377 5158 1203
subst 3807 1 0 5159 4285
mp 4054 1203 5160
intro 5161
gen 5162
mp 4242 4244 5163
intro 5164
dne 5165
mp 4044 4047 5166
mp 391 3906 5167
intro 5168
mp 829 5157 5169
intro 5170
gen 5171
mp 833 5133 5172
intro 5173
= 168 126
imp 5175 83
all 5176
imp 5177 83
imp 274 103
imp 5178 5179
imp 651 5180
all 5181
spec 641 5 1203
spec 5182 1 5183
spec 639 17 5184
+ 471 147
= 5186 538
imp 5187 83
all 5188
imp 5189 83
imp 5190 83
all 5191
imp 5192 83
+ 728 444
= 443 5194
imp 5195 83
all 5196
imp 5197 83
imp 5198 83
all 5199
imp 5200 83
+ 728 442
= 5202 445
imp 5203 83
all 5204
imp 5205 83
imp 5206 83
all 5207
imp 5208 83
imp 5209 452
imp 5201 5210
+ 126 729
+ 111 731
= 5212 5213
imp 5214 83
all 5215
imp 5216 83
imp 5217 83
all 5218
imp 5219 83
+ 111 729
= 5221 4003
imp 5222 83
all 5223
imp 5224 83
imp 5225 83
all 5226
imp 5227 83
= 5212 4003
imp 5229 83
all 5230
imp 5231 83
imp 5232 83
all 5233
imp 5234 83
imp 5228 5235
imp 5220 5236
all 5237
all 5238
spec 663 5 1203
spec 5239 1 5240
spec 661 111 5241
spec 5211 17 5242
imp 264 4197
= 310 471
imp 5245 83
all 5246
imp 5247 83
imp 5248 83
imp 249 5249
imp 5250 83
imp 270 5251
imp 5252 83
imp 5244 5253
imp 5254 83
= 453 5194
imp 5256 83
all 5257
imp 5258 83
imp 5259 83
all 5260
imp 5261 83
imp 5255 5262
imp 265 4481
= 333 728
imp 5265 83
all 5266
imp 5267 83
imp 5268 83
imp 332 5269
imp 5270 83
imp 297 5271
imp 5272 83
imp 5264 5273
imp 5274 83
+ 2897 309
= 426 5276
imp 5277 83
all 5278
imp 5279 83
imp 5280 83
all 5281
imp 5282 83
imp 5275 5283
all 5284
spec 548 111 1203
spec 5285 5 5286
spec 5263 1 5287
mp 818 5288 1203
mp 4278 5243 5289
mp 5193 5290 1203
mp 545 5185 5291
mp 815 1203 1203
intro 5293
intro 5294
mp 817 1203 5295
intro 5296
dne 5297
= 215 227
imp 5299 83
all 5300
imp 5301 83
= 215 469
imp 5303 83
all 5304
imp 5305 83
imp 1646 219
imp 5306 5307
spec 1878 167 1879
spec 5308 5 5309
= 2 111
imp 5311 83
all 5312
imp 5313 83
imp 96 225
spec 174 0 1203
spec 5315 17 5316
spec 96 17 1203
mp 5314 5317 5318
mp 5302 5310 5319
mp 1687 5320 1203
mp 297 5298 5321
mp 813 5322 2177
intro 5323
dne 5324
mp 332 5292 5325
mp 1687 5326 1203
intro 5327
gen 5328
intro 5329
intro 5330
gen 5331
gen 5332
gen 5333
mp 825 5174 5334
intro 5335
+ 126 147
= 5337 427
imp 5338 83
all 5339
imp 5340 83
imp 5341 83
all 5342
imp 5343 83
+ 0 444
= 453 5345
imp 5346 83
all 5347
imp 5348 83
imp 5349 83
all 5350
imp 5351 83
imp 5352 415
spec 440 5 1203
spec 5353 17 5354
+ 471 442
= 5356 445
imp 5357 83
all 5358
imp 5359 83
imp 5360 83
all 5361
imp 5362 83
+ 17 562
= 5364 575
imp 5365 83
all 5366
imp 5367 83
imp 5368 83
all 5369
imp 5370 83
imp 651 5371
all 5372
spec 464 5 1203
spec 5373 1 5374
spec 462 17 5375
+ 471 444
= 453 5377
imp 5378 83
all 5379
imp 5380 83
imp 5381 83
all 5382
imp 5383 83
imp 321 5384
spec 4219 5 4220
spec 5385 1 5386
mp 344 5387 1203
mp 545 5376 5388
subst 5363 1 0 1203 5389
mp 5344 5355 5390
intro 5391
mp 789 1203 5392
imp 264 190
= 310 0
imp 5395 83
all 5396
imp 5397 83
imp 5398 83
imp 249 5399
imp 5400 83
imp 270 5401
imp 5402 83
imp 5394 5403
imp 5404 83
imp 5405 83
all 5406
imp 781 83
all 5408
imp 5409 83
spec 348 0 1203
spec 5410 5 5411
= 111 0
imp 5413 190
= 215 126
imp 5415 83
all 5416
imp 5417 83
+ 444 5
= 5419 0
imp 5420 83
all 5421
imp 5422 83
imp 5423 83
imp 274 5424
imp 5425 83
imp 5418 5426
imp 5427 83
imp 5414 5428
imp 5429 83
imp 5430 190
spec 783 17 1203
spec 5431 1 5432
mp 5405 5433 1203
= 5356 5345
imp 5435 83
all 5436
imp 5437 83
imp 5438 83
all 5439
imp 5440 83
imp 5441 103
imp 103 5441
imp 5443 83
imp 5442 5444
= 17 126
imp 5413 5446
+ 444 111
= 5448 471
imp 5449 83
all 5450
imp 5451 83
imp 5452 83
imp 2300 5453
imp 5454 83
imp 5418 5455
imp 5456 83
imp 5447 5457
imp 5458 83
+ 728 562
+ 0 565
= 5460 5461
imp 5462 83
all 5463
imp 5464 83
imp 5465 83
all 5466
imp 5467 83
imp 5468 513
imp 513 5468
imp 5470 83
imp 5469 5471
imp 5472 83
imp 5430 5473
imp 5459 5474
= 5 471
imp 692 5476
= 703 728
imp 5478 83
all 5479
imp 5480 83
imp 5481 83
imp 702 5482
imp 5483 83
imp 698 5484
imp 5485 83
imp 5477 5486
imp 5487 83
imp 692 190
= 716 0
imp 5490 83
all 5491
imp 5492 83
imp 5493 83
imp 506 5494
imp 5495 83
imp 698 5496
imp 5497 83
imp 5489 5498
imp 5499 83
+ 2897 729
+ 0 731
= 5501 5502
imp 5503 83
all 5504
imp 5505 83
imp 5506 83
all 5507
imp 5508 83
imp 5509 103
imp 103 5509
imp 5511 83
imp 5510 5512
imp 5513 83
imp 5500 5514
imp 5488 5515
all 5516
= 471 0
= 5 728
imp 5518 5519
= 215 728
imp 5521 83
all 5522
imp 5523 83
= 168 728
imp 5525 83
all 5526
imp 5527 83
+ 731 17
= 5529 2897
imp 5530 83
all 5531
imp 5532 83
imp 5533 83
imp 5528 5534
imp 5535 83
imp 5524 5536
imp 5537 83
imp 5520 5538
imp 5539 83
imp 5518 327
= 7 728
imp 5542 83
all 5543
imp 5544 83
+ 731 5
= 5546 111
imp 5547 83
all 5548
imp 5549 83
imp 5550 83
imp 5545 5551
imp 5552 83
imp 5524 5553
imp 5554 83
imp 5541 5555
imp 5556 83
v n8
+ 5558 3973
+ 126 3975
= 5559 5560
imp 5561 83
all 5562
imp 5563 83
imp 5564 83
all 5565
imp 5566 83
imp 5567 103
imp 103 5567
imp 5569 83
imp 5568 5570
imp 5571 83
imp 5557 5572
imp 5540 5573
all 5574
all 5575
= 728 0
imp 5577 693
= 215 2897
imp 5579 83
all 5580
imp 5581 83
= 168 2897
imp 5583 83
all 5584
imp 5585 83
+ 3975 17
= 5587 126
imp 5588 83
all 5589
imp 5590 83
imp 5591 83
imp 5586 5592
imp 5593 83
imp 5582 5594
imp 5595 83
imp 5578 5596
imp 5597 83
imp 5577 327
= 7 2897
imp 5600 83
all 5601
imp 5602 83
+ 3975 5
= 5604 111
imp 5605 83
all 5606
imp 5607 83
imp 5608 83
imp 5603 5609
imp 5610 83
imp 5582 5611
imp 5612 83
imp 5599 5613
imp 5614 83
* 5558 5
+ 471 5616
* 5558 1
+ 126 5618
= 5617 5619
imp 5620 83
all 5621
imp 5622 83
imp 5623 83
all 5624
imp 5625 83
imp 5626 103
imp 103 5626
imp 5628 83
imp 5627 5629
imp 5630 83
imp 5615 5631
imp 5598 5632
all 5633
all 5634
all 5635
spec 750 17 1203
spec 5636 111 5637
spec 5576 0 5638
spec 5517 5 5639
spec 5475 1 5640
mp 764 5641 1203
mp 5405 5642 1203
mp 5442 1203 1203
intro 5644
intro 5645
mp 5445 5643 5646
intro 5647
dne 5648
= 309 126
imp 5650 83
all 5651
imp 5652 83
= 5364 5461
imp 5654 83
all 5655
imp 5656 83
imp 5657 83
all 5658
imp 5659 83
imp 911 5660
spec 594 17 1203
spec 5661 111 5662
mp 5653 5663 1203
mp 5441 5649 5664
subst 513 1 0 5434 5665
mp 265 1203 5666
intro 5667
gen 5668
mp 5407 5412 5669
intro 5670
dne 5671
intro 5672
mp 790 5393 5673
intro 5674
intro 5675
gen 5676
gen 5677
gen 5678
mp 797 5336 5679
intro 5680
imp 265 4363
+ 70 0
= 5683 0
imp 5684 83
all 5685
imp 5686 83
imp 5687 83
imp 297 5688
imp 5689 83
imp 297 5690
imp 5691 83
imp 5682 5692
imp 5693 83
= 753 0
imp 5695 83
all 5696
imp 5697 83
imp 5698 83
imp 636 5699
imp 5700 83
imp 270 5701
imp 5702 83
imp 266 5703
imp 5704 83
imp 5405 103
imp 5705 5706
imp 5413 265
+ 444 17
= 5709 0
imp 5710 83
all 5711
imp 5712 83
imp 5713 83
imp 5178 5714
imp 5715 83
imp 5418 5716
imp 5717 83
imp 5708 5718
imp 5719 83
imp 5430 103
imp 5720 5721
all 5722
all 5707
all 5724
spec 769 0 1203
spec 5725 5 5726
spec 5723 1 5727
spec 5707 0 5728
mp 781 5729 1203
mp 5682 1203 4377
mp 297 1203 1203
* 5 0
+ 5733 0
= 5734 0
spec 5685 0 1203
* 17 0
+ 5737 0
= 5738 1
= 5738 1339
mul0 5
law 5741
refl 5734
law 5743
subst 5740 5733 0 5742 5744
subst 5739 3440 0 3442 5745
mp 5735 5736 5746
intro 5747
mp 5687 5732 5748
intro 5749
intro 5750
mp 5691 5731 5751
intro 5752
mp 5694 5730 5753
intro 5754
gen 5755
gen 5756
mp 784 5681 5757
intro 5758
imp 2300 755
imp 5760 83
= 5709 471
imp 5762 83
all 5763
imp 5764 83
imp 5765 83
imp 5178 5766
imp 5767 83
= 111 17
imp 496 5763
imp 5770 83
imp 5769 83
imp 103 5772
= 470 471
imp 5774 83
all 5775
imp 5776 83
+ 442 111
= 5778 471
imp 5779 83
imp 5777 5780
imp 5781 83
= 1573 728
imp 5783 83
all 5784
imp 5785 83
+ 2020 126
= 5787 728
imp 5788 83
imp 5786 5789
imp 5790 83
+ 562 1
= 5792 728
imp 5793 83
imp 5545 5794
imp 5795 83
= 126 1
imp 5797 83
imp 37 5798
imp 5799 83
imp 5796 5800
imp 5791 5801
= 1591 2897
imp 5803 83
all 5804
imp 5805 83
* 728 111
+ 5807 471
= 5808 2897
imp 5809 83
imp 5806 5810
imp 5811 83
+ 729 1
= 5813 2897
imp 5814 83
imp 5603 5815
imp 5816 83
= 471 1
imp 5818 83
imp 512 5819
imp 5820 83
imp 5817 5821
imp 5812 5822
all 5823
= 492 5558
imp 5825 83
all 5826
imp 5827 83
* 2897 126
+ 5829 17
= 5830 5558
imp 5831 83
imp 5828 5832
imp 5833 83
= 7 5558
imp 5835 83
all 5836
imp 5837 83
+ 3973 1
= 5839 5558
imp 5840 83
imp 5838 5841
imp 5842 83
= 126 5
imp 5844 514
imp 5845 83
imp 5843 5846
imp 5834 5847
all 5848
all 5849
v n9
= 492 5851
imp 5852 83
all 5853
imp 5854 83
* 5558 111
+ 5856 17
= 5857 5851
imp 5858 83
imp 5855 5859
imp 5860 83
= 7 5851
imp 5862 83
all 5863
imp 5864 83
+ 5616 1
= 5866 5851
imp 5867 83
imp 5865 5868
imp 5869 83
imp 5870 516
imp 5861 5871
all 5872
all 5873
all 5874
v n10
= 498 5876
imp 5877 83
imp 496 5878
imp 5879 83
= 507 5876
imp 5881 83
imp 506 5882
imp 5883 83
imp 5884 516
imp 5880 5885
all 5886
all 5887
all 5888
all 5889
spec 523 471 1203
spec 5890 126 5891
spec 5875 5 5892
spec 5850 111 5893
spec 5824 1 5894
spec 5802 17 5895
mp 5782 5896 1203
mp 5771 5897 1203
mp 5769 1203 1203
intro 5899
intro 5900
mp 5773 5898 5901
intro 5902
dne 5903
intro 5904
mp 496 1203 1203
mp 5762 5906 1203
intro 5907
mp 5771 5905 5908
mp 5769 1203 5909
intro 5910
gen 5911
mp 5764 1203 5912
intro 5913
dne 5914
intro 5915
mp 5765 1203 1203
intro 5917
intro 5918
mp 5767 1203 5919
intro 5920
dne 5921
mp 5765 5916 5922
intro 5923
mp 5178 1203 1203
intro 5925
intro 5926
mp 5767 1203 5927
intro 5928
dne 5929
mp 5178 5924 5930
intro 5931
= 5 126
imp 5413 5933
imp 5418 5768
imp 5935 83
imp 5934 5936
mp 5935 1203 1203
intro 5938
intro 5939
mp 5937 1203 5940
intro 5941
dne 5942
= 0 111
imp 5944 83
= 2 126
imp 5946 83
all 5947
imp 5948 83
spec 1846 111 1847
spec 96 111 1203
mp 5949 5950 5951
subst 190 0 111 1203 1893
mp 5413 1203 5953
intro 5954
mp 5945 5952 5955
mp 5418 5943 5956
mp 5768 5932 5957
intro 5958
mp 2300 1203 1203
mp 754 5960 1203
intro 5961
mp 5761 5959 5962
mp 37 1203 5963
intro 5964
gen 5965
mp 756 1203 5966
intro 5967
dne 5968
intro 5969
mp 757 1203 1203
intro 5971
intro 5972
mp 759 1203 5973
intro 5974
dne 5975
mp 757 5970 5976
intro 5977
mp 636 1203 1203
intro 5979
intro 5980
mp 759 1203 5981
intro 5982
dne 5983
mp 636 5978 5984
intro 5985
mp 761 1203 1203
intro 5987
intro 5988
mp 763 1203 5989
intro 5990
dne 5991
imp 1870 83
spec 1846 17 1847
mp 5314 5994 5318
subst 190 0 17 1203 1893
mp 264 1203 5996
intro 5997
mp 5993 5995 5998
mp 270 5992 5999
mp 760 5986 6000
mp 103 1203 6001
intro 6002
mp 308 1203 1203
intro 6004
intro 6005
mp 320 1203 6006
intro 6007
dne 6008
mp 264 6009 1203
subst 355 1 111 6010 1906
mp 752 1203 1203
intro 6012
intro 6013
mp 763 1203 6014
intro 6015
dne 6016
mp 264 6017 1203
subst 513 111 1 6011 6018
mp 103 1203 6019
intro 6020
mp 1851 6003 6021
intro 6022
dne 6023
intro 6024
intro 6025
gen 6026
gen 6027
gen 6028
gen 6029
mp 770 5759 6030
intro 6031
imp 692 83
+ 126 3973
+ 17 3975
= 6034 6035
imp 6036 83
all 6037
imp 6038 83
imp 6039 83
all 6040
imp 6041 83
= 492 728
imp 6043 83
all 6044
imp 6045 83
imp 5545 513
imp 6046 6047
imp 6042 6048
+ 111 5616
+ 17 5618
= 6050 6051
imp 6052 83
all 6053
imp 6054 83
imp 6055 83
all 6056
imp 6057 83
imp 5603 103
imp 5586 6059
imp 6058 6060
all 6061
spec 641 126 1203
spec 6062 5 6063
spec 6049 1 6064
+ 471 731
= 5221 6066
imp 6067 83
all 6068
imp 6069 83
imp 6070 83
all 6071
imp 6072 83
+ 728 3975
= 6034 6074
imp 6075 83
all 6076
imp 6077 83
imp 6078 83
all 6079
imp 6080 83
+ 728 3973
= 6082 6035
imp 6083 83
all 6084
imp 6085 83
imp 6086 83
all 6087
imp 6088 83
imp 6089 6042
imp 6081 6090
+ 111 5618
= 5617 6092
imp 6093 83
all 6094
imp 6095 83
imp 6096 83
all 6097
imp 6098 83
= 5617 6051
imp 6100 83
all 6101
imp 6102 83
imp 6103 83
all 6104
imp 6105 83
imp 6058 6106
imp 6099 6107
all 6108
* 5851 5
+ 126 6110
* 5851 1
+ 111 6112
= 6111 6113
imp 6114 83
all 6115
imp 6116 83
imp 6117 83
all 6118
imp 6119 83
+ 111 6110
+ 17 6112
= 6121 6122
imp 6123 83
all 6124
imp 6125 83
imp 6126 83
all 6127
imp 6128 83
= 6111 6122
imp 6130 83
all 6131
imp 6132 83
imp 6133 83
all 6134
imp 6135 83
imp 6129 6136
imp 6120 6137
all 6138
all 6139
spec 663 126 1203
spec 6140 5 6141
spec 6109 111 6142
spec 6091 1 6143
imp 5518 4197
= 5546 471
imp 6146 83
all 6147
imp 6148 83
imp 6149 83
imp 5545 6150
imp 6151 83
imp 5524 6152
imp 6153 83
imp 6145 6154
imp 6155 83
+ 17 3973
= 6157 6074
imp 6158 83
all 6159
imp 6160 83
imp 6161 83
all 6162
imp 6163 83
imp 6156 6164
spec 5285 126 5286
spec 6165 5 6166
mp 714 6167 1203
mp 6073 6144 6168
+ 471 3975
= 6082 6170
imp 6171 83
all 6172
imp 6173 83
imp 6174 83
all 6175
imp 6176 83
+ 471 3973
= 6178 6035
imp 6179 83
all 6180
imp 6181 83
imp 6182 83
all 6183
imp 6184 83
imp 6185 6089
imp 6177 6186
+ 2897 5616
= 6188 6092
imp 6189 83
all 6190
imp 6191 83
imp 6192 83
all 6193
imp 6194 83
= 6188 6051
imp 6196 83
all 6197
imp 6198 83
imp 6199 83
all 6200
imp 6201 83
imp 6058 6202
imp 6195 6203
all 6204
spec 6140 111 6141
spec 6205 17 6206
spec 6187 1 6207
mp 739 6208 1203
+ 17 729
= 6210 732
imp 6211 83
all 6212
imp 6213 83
imp 6214 83
all 6215
imp 6216 83
= 3974 6035
imp 6218 83
all 6219
imp 6220 83
imp 6221 83
all 6222
imp 6223 83
+ 111 3975
= 6157 6225
imp 6226 83
all 6227
imp 6228 83
imp 6229 83
all 6230
imp 6231 83
imp 6224 6232
+ 17 5616
= 6234 6092
imp 6235 83
all 6236
imp 6237 83
imp 6238 83
all 6239
imp 6240 83
imp 6058 6241
all 6242
spec 464 126 1203
spec 6243 1 6244
spec 6233 17 6245
imp 5518 307
= 5546 126
imp 6248 83
all 6249
imp 6250 83
imp 6251 83
imp 5545 6252
imp 6253 83
imp 5524 6254
imp 6255 83
imp 6247 6256
imp 6257 83
= 6157 6170
imp 6259 83
all 6260
imp 6261 83
imp 6262 83
all 6263
imp 6264 83
imp 6258 6265
spec 4219 126 4220
spec 6266 1 6267
mp 727 6268 1203
mp 6217 6246 6269
mp 5235 6209 6270
mp 4010 6169 6271
mp 5228 6065 6272
mp 711 1203 1203
intro 6274
intro 6275
mp 713 1203 6276
intro 6277
dne 6278
= 0 126
imp 6280 83
= 2 471
imp 6282 83
all 6283
imp 6284 83
spec 1846 126 1847
spec 96 126 1203
mp 6285 6286 6287
subst 190 0 126 1203 1893
mp 692 1203 6289
intro 6290
mp 6281 6288 6291
mp 698 6279 6292
mp 702 1203 1203
intro 6294
intro 6295
mp 709 6293 6296
intro 6297
dne 6298
mp 702 6273 6299
mp 724 1203 1203
intro 6301
intro 6302
mp 726 1203 6303
intro 6304
dne 6305
mp 698 6306 6292
mp 506 1203 1203
intro 6308
intro 6309
mp 722 6307 6310
intro 6311
dne 6312
mp 506 6300 6313
mp 103 1203 6314
intro 6315
mp 715 1203 1203
intro 6317
intro 6318
mp 726 1203 6319
intro 6320
dne 6321
mp 692 6322 1203
subst 355 1 17 6323 1906
+ 471 675
+ 126 48
= 6325 6326
imp 6327 83
all 6328
imp 6329 83
imp 6330 83
all 6331
imp 6332 83
imp 6333 5769
imp 5769 6333
imp 6335 83
imp 6334 6336
+ 728 675
= 6338 677
imp 6339 83
all 6340
imp 6341 83
imp 6342 83
all 6343
imp 6344 83
imp 6345 5797
imp 5797 6345
imp 6347 83
imp 6346 6348
imp 6349 83
spec 690 111 1203
spec 6350 17 6351
mp 6334 1203 1203
intro 6353
intro 6354
mp 6337 6352 6355
intro 6356
dne 6357
+ 728 69
+ 471 70
= 6359 6360
imp 6361 83
all 6362
imp 6363 83
imp 6364 83
all 6365
imp 6366 83
subst 6367 126 0 1203 1203
mp 6333 6358 6368
subst 5797 17 1 6324 6369
mp 694 1203 1203
intro 6371
intro 6372
mp 713 1203 6373
intro 6374
dne 6375
mp 692 6376 1203
subst 513 111 1 6370 6377
mp 103 1203 6378
intro 6379
mp 6033 6316 6380
intro 6381
dne 6382
intro 6383
mp 740 1203 6384
= 5221 732
imp 6386 83
all 6387
imp 6388 83
imp 6389 83
all 6390
imp 6391 83
= 730 5213
imp 6393 83
all 6394
imp 6395 83
imp 6396 83
all 6397
imp 6398 83
= 6082 5560
imp 6400 83
all 6401
imp 6402 83
imp 6403 83
all 6404
imp 6405 83
imp 6042 6089
imp 6406 6407
spec 6205 5 6206
spec 6408 17 6409
= 6157 5560
imp 6411 83
all 6412
imp 6413 83
imp 6414 83
all 6415
imp 6416 83
imp 6042 6417
spec 6243 5 6244
spec 6418 111 6419
mp 6073 6420 6168
mp 6399 6410 6421
subst 327 5 1 1203 2361
subst 6265 1 5 6423 6269
mp 6392 6422 6424
intro 6425
mp 741 6385 6426
intro 6427
intro 6428
intro 6429
gen 6430
gen 6431
gen 6432
gen 6433
gen 6434
mp 751 6032 6435
intro 6436
* 0 17
+ 126 6438
= 6439 1
= 676 1
add0 17
law 6442
= 676 112
refl 677
law 6445
subst 6444 48 0 2441 6446
subst 6441 4734 17 6443 6447
subst 6440 677 17 6448 1203
= 1 6439
= 6439 127
spec 49 5 1203
refl 676
law 6453
subst 6451 675 0 6452 6454
subst 6440 2967 111 2973 6455
subst 6450 676 111 6456 6454
subst 5797 676 17 6449 6457
mp 5769 1203 6458
intro 6459
gen 6460
mp 680 1203 6461
intro 6462
dne 6463
mp 37 1203 6464
intro 6465
gen 6466
mp 683 1203 6467
intro 6468
dne 6469
intro 6470
mp 685 1203 6471
+ 126 675
= 6473 677
imp 6474 83
all 6475
imp 6476 83
imp 6477 83
all 6478
imp 6479 83
+ 17 675
= 6481 677
imp 6482 83
all 6483
imp 6484 83
imp 6485 83
all 6486
imp 6487 83
spec 673 0 1203
spec 6488 5 6489
subst 6480 5 1 1203 6490
intro 6491
mp 686 6472 6492
intro 6493
gen 6494
gen 6495
mp 691 6437 6496
intro 6497
+ 5 5737
+ 5 70
= 6499 6500
imp 6501 83
all 6502
imp 6503 83
spec 670 0 1203
+ 1 5733
= 6506 6506
spec 6502 0 1203
refl 6506
law 6509
mp 6507 6508 6510
intro 6511
mp 6504 6505 6512
intro 6513
gen 6514
gen 6515
mp 674 6498 6516
intro 6517
= 6178 5560
imp 6519 83
all 6520
imp 6521 83
imp 6522 83
all 6523
+ 471 5618
= 6188 6525
imp 6526 83
all 6527
imp 6528 83
imp 6529 83
all 6530
imp 6531 83
+ 5558 6110
+ 728 6112
= 6533 6534
imp 6535 83
all 6536
imp 6537 83
imp 6538 83
all 6539
imp 6540 83
* 5558 132
+ 2897 6542
= 6543 6525
imp 6544 83
all 6545
imp 6546 83
spec 6539 134 1203
* 2897 134
+ 728 6549
* 2897 25
+ 126 6551
= 6550 6552
spec 6545 25 1203
= 6543 1
* 2897 111
+ 728 6556
+ 6557 3973
* 5558 126
+ 2897 6559
* 5558 17
+ 6560 6561
= 6562 1
* 2897 17
+ 471 6564
+ 6565 3973
+ 728 5856
+ 6567 6561
= 6568 1
+ 6178 6564
+ 728 6561
+ 6571 5856
= 6572 1
+ 5560 6564
+ 5617 5856
= 6575 1
* 1 2897
* 17 2897
+ 6578 126
+ 6577 6579
* 5558 134
+ 471 6581
= 1 6582
= 6582 1
+ 6577 6578
+ 126 6585
* 5 5558
* 111 5558
+ 6587 6588
+ 471 6589
= 6590 1
+ 126 6578
+ 6577 6592
+ 471 6588
+ 6587 6594
+ 6587 1
= 6595 6596
+ 1 471
= 2015 6598
spec 15 126 1203
spec 6599 6578 6600
refl 6593
law 6602
subst 6597 6592 6579 6601 6603
+ 471 6596
+ 6587 2015
= 6605 6606
+ 728 8
+ 5 2133
= 6608 6609
all 6610
spec 34 126 1203
spec 6611 6577 6612
spec 6607 6578 6613
subst 6591 6593 6580 6604 6614
= 6582 2015
= 6581 1
* 2897 42
* 5558 623
= 6619 1
+ 3975 6564
+ 5616 5856
= 6622 1
+ 6577 6564
+ 6587 5856
= 6625 6596
* 1 5558
= 5618 6627
spec 66 2897 1203
spec 6628 17 6629
refl 6624
law 6631
subst 6626 6564 6578 6630 6632
+ 1 5856
= 6622 6634
spec 6628 1 6629
refl 6621
law 6637
subst 6635 3975 6577 6636 6638
subst 6623 6624 6585 6633 6639
* 5558 8
+ 5616 5618
= 6641 6642
* 5851 8
+ 6110 6112
= 6644 6645
all 6646
spec 74 2897 1203
spec 6647 1 6648
spec 6643 17 6649
subst 6620 6621 6585 6640 6650
= 6581 5618
+ 1 111
= 112 6653
spec 15 17 1203
spec 6654 1 6655
refl 6551
law 6657
subst 6652 25 42 6656 6658
subst 6617 6618 6585 6651 6659
refl 6552
law 6661
subst 6616 6551 6585 6660 6662
subst 6584 6586 6580 6615 6663
subst 6583 6552 6580 6664 6662
+ 6577 126
+ 6666 6578
+ 6587 471
+ 6668 6588
= 6669 1
+ 6668 1
= 6671 6606
* 17 5851
+ 6673 5
+ 6674 1
+ 6673 8
= 6675 6676
all 6677
spec 23 6577 1203
spec 6678 126 6679
spec 6672 6578 6680
subst 6670 6593 6580 6604 6681
+ 6666 6564
+ 6668 5856
= 6684 6671
refl 6683
law 6686
subst 6685 6564 6578 6630 6687
= 6575 6634
= 5617 1
+ 126 6577
spec 6599 6577 6600
= 5617 2015
refl 5560
law 6694
subst 6693 3975 6577 6636 6695
subst 6690 6691 6666 6692 6696
refl 6574
law 6698
subst 6689 5560 6666 6697 6699
subst 6576 6683 6667 6688 6700
subst 6576 6667 6580 6682 6701
subst 6576 6580 6552 6665 6702
= 6572 6634
refl 6570
law 6705
subst 6704 6178 5560 1203 6706
subst 6573 6574 6552 6703 6707
* 5 2897
+ 6578 471
+ 6709 6710
= 1 6572
+ 6709 471
+ 6713 6578
* 17 5558
+ 6715 728
+ 6716 6588
= 6717 1
+ 471 6578
+ 6709 6719
+ 728 6588
+ 6715 6721
+ 6715 1
= 6722 6723
+ 1 728
= 2133 6725
spec 15 471 1203
spec 6726 6578 6727
refl 6720
law 6729
subst 6724 6719 6710 6728 6730
+ 6716 1
+ 6715 2133
= 6732 6733
* 111 5851
+ 6735 5
+ 6736 1
+ 6735 8
= 6737 6738
all 6739
spec 23 6709 1203
spec 6740 471 6741
spec 6734 6578 6742
subst 6718 6720 6711 6731 6743
+ 6713 6564
+ 6716 5856
= 6746 6732
refl 6745
law 6748
subst 6747 6564 6578 6630 6749
= 6571 1
+ 471 6709
spec 6726 6709 6727
= 6571 2133
spec 6628 5 6629
refl 6178
law 6756
subst 6754 3973 6709 6755 6757
subst 6751 6752 6713 6753 6758
subst 6704 6178 6713 6759 6706
subst 6573 6745 6714 6750 6760
subst 6573 6714 6711 6744 6761
subst 6712 6570 6711 6762 6706
+ 6710 6709
+ 6588 728
+ 6765 6715
= 6766 1
+ 6578 6713
+ 6588 6723
+ 6588 1
+ 6715 6770
= 6769 6771
* 126 5851
+ 6773 8
+ 6773 1
+ 5 6775
= 6774 6776
all 6777
spec 34 6578 1203
spec 6778 6709 6779
spec 6772 471 6780
+ 6578 6752
+ 728 6715
+ 6588 6783
= 6784 6770
refl 6782
law 6786
subst 6785 6752 6713 6753 6787
+ 6765 1
+ 6588 2133
= 6789 6790
+ 6773 5
+ 6792 1
= 6793 6774
all 6794
spec 23 6578 1203
spec 6795 471 6796
spec 6791 6709 6797
subst 6767 6782 6768 6788 6798
subst 6767 6768 6711 6781 6799
+ 6710 3973
+ 6765 6561
= 6802 6789
refl 6801
law 6804
subst 6803 3973 6709 6755 6805
+ 1 6561
= 6568 6807
= 6567 1
= 6567 2133
refl 6565
law 6811
subst 6810 6564 6578 6630 6812
subst 6809 6719 6710 6728 6813
refl 6566
law 6815
subst 6808 6565 6710 6814 6816
subst 6569 6801 6764 6806 6817
subst 6569 6764 6711 6800 6818
subst 6569 6711 6570 6763 6819
subst 6569 6570 6552 6708 6820
= 6562 6807
refl 6558
law 6823
subst 6822 6557 6565 1203 6824
subst 6563 6566 6552 6821 6825
* 111 2897
+ 6827 728
+ 6709 6828
= 1 6562
+ 6828 6709
* 126 5558
+ 6832 2897
+ 6833 6715
= 6834 1
+ 6709 728
+ 6827 6836
+ 6832 6723
+ 6832 1
+ 6715 6839
= 6838 6840
* 471 5851
+ 6842 8
+ 6842 1
+ 5 6844
= 6843 6845
all 6846
spec 34 6827 1203
spec 6847 6709 6848
spec 6841 728 6849
+ 728 6709
+ 6827 6851
+ 2897 6715
+ 6832 6853
= 6854 6839
+ 2897 1
+ 1 2897
= 6856 6857
spec 15 728 1203
spec 6858 6709 6859
refl 6852
law 6861
subst 6855 6851 6836 6860 6862
+ 6833 1
+ 6832 6856
= 6864 6865
+ 6842 5
+ 6867 1
= 6868 6843
all 6869
spec 23 6827 1203
spec 6870 728 6871
spec 6866 6709 6872
subst 6835 6852 6837 6863 6873
subst 6835 6837 6829 6850 6874
+ 6828 3973
+ 6833 6561
= 6877 6864
refl 6876
law 6879
subst 6878 3973 6709 6755 6880
= 6560 1
+ 728 6827
spec 6858 6827 6859
= 6560 6856
spec 6628 111 6629
refl 6557
law 6887
subst 6885 6556 6827 6886 6888
subst 6882 6883 6828 6884 6889
subst 6822 6557 6828 6890 6824
subst 6563 6876 6831 6881 6891
subst 6563 6831 6829 6875 6892
subst 6830 6558 6829 6893 6824
+ 6709 6827
+ 728 6895
+ 6715 6832
+ 2897 6897
= 6898 1
+ 6709 6883
+ 2897 6832
+ 6715 6901
= 6902 6723
refl 6900
law 6904
subst 6903 6883 6828 6884 6905
+ 2897 6723
+ 6715 6856
= 6907 6908
+ 5558 8
+ 5558 1
+ 5 6911
= 6910 6912
all 6913
spec 34 728 1203
spec 6914 6709 6915
spec 6909 6827 6916
subst 6899 6900 6829 6906 6917
= 6543 6856
= 6542 1
* 2897 623
* 5558 561
= 6922 1
+ 3973 6556
+ 6561 6559
= 6925 1
+ 6709 6556
+ 6715 6559
= 6928 6723
refl 6927
law 6930
subst 6929 6556 6827 6886 6931
+ 1 6559
= 6925 6933
refl 6924
law 6935
subst 6934 3973 6709 6755 6936
subst 6926 6927 6895 6932 6937
* 5558 25
+ 6561 5618
= 6939 6940
spec 6647 5 6648
spec 6941 111 6942
subst 6923 6924 6895 6938 6943
= 6542 5618
spec 2961 5 2962
refl 6549
law 6947
subst 6945 134 623 6946 6948
subst 6920 6921 6895 6944 6949
refl 6550
law 6951
subst 6919 6549 6895 6950 6952
subst 6555 6896 6829 6918 6953
subst 6555 6829 6558 6894 6954
subst 6555 6558 6552 6826 6955
mp 6553 6554 6956
intro 6957
mp 6547 6548 6958
intro 6959
mp 6541 1203 6960
intro 6961
gen 6962
mp 6521 1203 6963
intro 6964
dne 6965
mp 6532 1203 6966
intro 6967
gen 6968
mp 6524 1203 6969
intro 6970
dne 6971
mp 6406 1203 6972
intro 6973
gen 6974
mp 578 1203 6975
intro 6976
dne 6977
mp 6399 1203 6978
intro 6979
gen 6980
mp 581 1203 6981
intro 6982
dne 6983
intro 6984
intro 6985
gen 6986
gen 6987
gen 6988
gen 6989
mp 664 6518 6990
intro 6991
imp 1537 513
imp 120 6993
spec 213 5 1203
spec 6994 1 6995
+ 5 126
= 492 6997
imp 6998 83
all 6999
imp 7000 83
imp 7001 120
imp 658 7002
+ 5 471
= 168 7004
imp 7005 83
all 7006
imp 7007 83
imp 7008 107
imp 5228 7009
all 7010
spec 631 17 1203
spec 7011 5 7012
spec 7003 1 7013
mp 452 7014 1203
= 112 623
imp 7016 83
all 7017
imp 7018 83
imp 2038 1550
imp 2300 7020
spec 1787 17 1788
spec 7021 42 7022
mp 636 7023 1203
spec 7017 1 1203
mp 4728 7025 6656
intro 7026
mp 7019 7024 7027
mp 627 7015 7028
mp 107 6996 7029
= 7 564
imp 7031 83
all 7032
imp 7033 83
= 168 6997
imp 7035 83
all 7036
imp 7037 83
imp 7038 107
imp 651 7039
spec 7011 1 7012
spec 7040 5 7041
+ 126 565
= 5364 7043
imp 7044 83
all 7045
imp 7046 83
imp 7047 83
all 7048
imp 7049 83
imp 658 7050
= 6210 5213
imp 7052 83
all 7053
imp 7054 83
imp 7055 83
all 7056
imp 7057 83
imp 5228 7058
all 7059
spec 464 17 1203
spec 7060 5 7061
spec 7051 1 7062
mp 452 7063 1203
mp 461 7042 7064
= 112 564
imp 7066 83
all 7067
imp 7068 83
imp 2038 185
imp 5178 7070
+ 5 17
spec 2596 17 2598
spec 7071 7072 7073
mp 249 7074 1203
= 18 7072
spec 7067 5 1203
spec 6654 5 6655
mp 7076 7077 7078
intro 7079
mp 7069 7075 7080
mp 7034 7065 7081
mp 203 7030 7082
intro 7083
intro 7084
intro 7085
gen 7086
gen 7087
gen 7088
mp 642 6992 7089
intro 7090
+ 623 1
= 7092 17
imp 7093 83
all 7094
imp 7095 83
= 492 561
imp 7097 83
all 7098
imp 7099 83
+ 561 1
= 7101 5
imp 7102 83
all 7103
imp 7104 83
imp 7105 1550
imp 7100 7106
spec 1787 42 1788
spec 7107 5 7108
mp 627 7109 1203
imp 185 7105
imp 651 7111
+ 17 471
+ 7113 1
= 7114 5
imp 7115 83
all 7116
imp 7117 83
imp 185 7118
imp 5228 7119
all 7120
spec 621 17 1203
spec 7121 1 7122
spec 7112 5 7123
mp 461 7124 7064
mp 199 2505 1203
mp 332 7125 7126
mp 7096 7110 7127
mp 2509 2510 7128
intro 7129
dne 7130
intro 7131
intro 7132
gen 7133
gen 7134
gen 7135
mp 632 7091 7136
intro 7137
= 112 227
imp 7139 83
all 7140
imp 7141 83
imp 1550 120
imp 7142 7143
imp 107 2038
imp 3593 7145
all 7146
spec 124 5 1203
spec 7147 6 7148
spec 7144 1 7149
mp 3221 7150 3235
mp 185 7151 1203
+ 111 126
+ 7153 1
= 7154 17
imp 7155 83
all 7156
imp 7157 83
= 158 17
imp 7159 83
all 7160
imp 7161 83
= 7154 134
imp 7163 83
all 7164
imp 7165 83
+ 126 471
+ 7167 1
= 7168 132
imp 7169 83
all 7170
imp 7171 83
= 133 5
imp 7173 83
all 7174
imp 7175 83
= 7168 5
imp 7177 83
all 7178
imp 7179 83
imp 7176 7180
imp 7172 7181
+ 471 728
+ 7183 1
= 7184 17
imp 7185 83
all 7186
imp 7187 83
= 7184 5
imp 7189 83
all 7190
imp 7191 83
imp 107 7192
imp 7188 7193
all 7194
spec 124 564 1203
spec 7195 25 7196
spec 7182 5 7197
= 2015 5
imp 7199 83
all 7200
imp 7201 83
+ 126 5
= 7168 7203
imp 7204 83
all 7205
imp 7206 83
imp 7202 7207
imp 2115 7208
+ 3955 1
+ 471 5
= 7210 7211
imp 7212 83
all 7213
imp 7214 83
imp 107 7215
imp 2125 7216
all 7217
+ 728 17
+ 7219 1
= 7220 134
imp 7221 83
all 7222
imp 7223 83
imp 107 7224
imp 2137 7225
all 7226
all 7227
spec 143 17 1203
spec 7228 17 7229
spec 7218 111 7230
spec 7209 1 7231
mp 2111 7232 2152
imp 191 7202
imp 3967 7234
spec 559 111 1203
spec 7235 1 7236
mp 911 7237 4016
mp 191 7238 1203
mp 2038 7233 7239
mp 7166 7198 7240
= 134 1
imp 7242 7176
spec 109 25 1203
spec 7243 5 7244
mp 104 7245 1203
mp 7162 7241 7246
intro 7247
= 111 1
imp 7249 83
imp 1646 7250
spec 188 17 1203
spec 7251 5 7252
mp 1687 7253 1203
= 2967 1
= 2967 112
subst 355 1 0 1203 1906
refl 4734
law 7258
subst 7256 0 1 7257 7259
subst 7255 25 5 1203 7260
= 1 2967
subst 7262 4734 17 6443 7259
subst 7249 4734 5 7261 7263
mp 37 7254 7264
intro 7265
mp 191 7248 7266
mp 7158 1203 7267
intro 7268
gen 7269
mp 106 7152 7270
intro 7271
dne 7272
intro 7273
intro 7274
gen 7275
gen 7276
gen 7277
mp 622 7138 7278
intro 7279
imp 5660 911
spec 440 17 1203
spec 7281 1 7282
+ 596 442
+ 2967 444
= 7284 7285
imp 7286 83
all 7287
imp 7288 83
imp 7289 83
all 7290
imp 7291 83
+ 564 562
+ 4734 565
= 7293 7294
imp 7295 83
all 7296
imp 7297 83
imp 7298 83
all 7299
imp 7300 83
= 643 5461
imp 7302 83
all 7303
imp 7304 83
imp 7305 83
all 7306
imp 7307 83
imp 7301 7308
+ 561 729
+ 564 731
= 7310 7311
imp 7312 83
all 7313
imp 7314 83
imp 7315 83
all 7316
imp 7317 83
imp 7318 5220
all 7319
+ 561 3973
+ 564 3975
= 7321 7322
imp 7323 83
all 7324
imp 7325 83
imp 7326 83
all 7327
imp 7328 83
= 6034 6225
imp 7330 83
all 7331
imp 7332 83
imp 7333 83
all 7334
imp 7335 83
imp 7329 7336
all 7337
all 7338
spec 586 17 1203
spec 7339 1 7340
spec 7320 0 7341
spec 7309 5 7342
+ 126 111
+ 7344 562
= 7345 644
imp 7346 83
all 7347
imp 7348 83
imp 7349 83
all 7350
imp 7351 83
= 1 4734
refl 2614
law 7354
subst 7353 2614 5 4738 7355
refl 8
law 7357
spec 7051 8 7062
mp 604 7359 1203
subst 7050 8 8 7358 7360
subst 7352 5 2614 7356 7361
mp 7292 7343 7362
mp 5352 7283 7363
intro 7364
mp 605 1203 7365
= 7284 454
imp 7367 83
all 7368
imp 7369 83
imp 7370 83
all 7371
imp 7372 83
+ 7344 565
= 5364 7374
imp 7375 83
all 7376
imp 7377 83
imp 7378 83
all 7379
imp 7380 83
imp 7352 7381
spec 7060 8 7061
spec 7382 5 7383
+ 2969 565
= 5364 7385
imp 7386 83
all 7387
imp 7388 83
imp 7389 83
all 7390
imp 7391 83
imp 7308 7301
imp 5220 7318
all 7394
imp 7336 7329
all 7396
all 7397
spec 591 17 1203
spec 7398 1 7399
spec 7395 0 7400
spec 7393 5 7401
spec 5661 1 5662
mp 415 7403 1203
mp 5352 7402 7404
subst 7392 8 8 7358 7405
subst 7352 2614 5 4738 7406
mp 7373 7384 7407
intro 7408
mp 606 7366 7409
intro 7410
gen 7411
gen 7412
gen 7413
mp 612 7280 7414
intro 7415
= 443 5345
imp 7417 83
all 7418
imp 7419 83
imp 7420 83
all 7421
imp 7422 83
* 111 0
+ 17 7424
= 7425 427
imp 7426 83
all 7427
imp 7428 83
spec 7421 0 1203
= 6499 5135
spec 7427 1 1203
= 7425 1
= 147 1
+ 0 147
= 1 7435
= 7435 1
+ 0 1859
spec 3 1859 1203
= 7435 2
* 1 111
= 309 7441
spec 66 17 1203
spec 7442 1 7443
refl 5135
law 7445
subst 7440 70 1859 7444 7446
subst 7437 7438 1859 7439 7447
subst 7436 5135 1859 7448 7446
subst 7434 1859 5135 7449 7444
= 1 147
refl 70
law 7452
subst 7451 70 5 1203 7453
subst 513 70 5135 7450 7454
= 7425 25
mul0 17
law 7457
refl 6499
law 7459
subst 7456 5737 0 7458 7460
subst 7433 2614 5 4738 7461
subst 7433 5 5135 7455 7462
mp 7431 7432 7463
intro 7464
mp 7429 7430 7465
intro 7466
mp 7423 1203 7467
intro 7468
gen 7469
mp 437 1203 7470
intro 7471
dne 7472
intro 7473
gen 7474
gen 7475
mp 595 7416 7476
intro 7477
+ 111 471
+ 7479 729
+ 7153 731
= 7480 7481
imp 7482 83
all 7483
imp 7484 83
imp 7485 83
all 7486
imp 7487 83
+ 126 728
+ 7489 3973
+ 7167 3975
= 7490 7491
imp 7492 83
all 7493
imp 7494 83
imp 7495 83
all 7496
imp 7497 83
+ 7479 2138
= 7499 7481
imp 7500 83
all 7501
imp 7502 83
spec 7496 5 1203
spec 7501 1 1203
= 7499 1
+ 17 574
+ 471 2138
+ 111 7508
= 7509 1
+ 17 575
+ 111 5212
= 7512 1
* 1 471
+ 7514 564
+ 7153 729
= 1 7516
= 7516 1
+ 564 7514
* 5 728
+ 7153 7520
= 7521 1
+ 7514 111
+ 17 7523
+ 7520 1
+ 111 7525
+ 7520 112
= 7526 7527
+ 126 8
+ 5 127
= 7529 7530
all 7531
spec 34 17 1203
spec 7532 7514 7533
spec 7528 111 7534
+ 111 7514
+ 17 7536
+ 126 7520
+ 111 7538
= 7539 112
spec 2961 7514 2962
refl 7537
law 7542
subst 7540 7536 7523 7541 7543
+ 111 127
= 7154 7545
+ 7203 1
= 7547 7529
all 7548
spec 23 17 1203
spec 7549 111 7550
spec 7546 7514 7551
subst 7522 7537 7524 7544 7552
subst 7522 7524 7515 7535 7553
= 7516 7154
* 1 728
= 731 7556
spec 66 471 1203
spec 7557 1 7558
refl 566
law 7560
subst 7555 565 7514 7559 7561
subst 7518 7519 7515 7554 7562
subst 7517 566 7515 7563 7561
= 7512 112
= 5212 1
= 5212 127
refl 575
law 7568
subst 7567 565 7514 7559 7569
subst 7566 7536 7523 7541 7570
refl 7511
law 7572
subst 7565 575 7523 7571 7573
subst 7513 7524 7515 7535 7574
subst 7513 7515 566 7564 7575
= 7509 112
refl 7507
law 7578
subst 7577 574 575 1203 7579
subst 7510 7511 566 7576 7580
* 5 471
+ 7582 561
= 1 7509
+ 7582 126
+ 17 7585
* 17 728
+ 7587 1
+ 111 7588
+ 7587 112
= 7589 7590
spec 7532 7582 7533
spec 7591 126 7592
= 7508 1
+ 126 7582
spec 6599 7582 6600
= 7508 2015
spec 7557 5 7558
refl 574
law 7599
subst 7597 562 7582 7598 7600
subst 7594 7595 7585 7596 7601
subst 7577 574 7585 7602 7579
subst 7510 7586 7583 7593 7603
subst 7584 7507 7583 7604 7579
+ 561 7582
+ 7479 7587
= 7607 1
+ 17 7595
+ 471 7587
+ 111 7610
= 7611 112
refl 7609
law 7613
subst 7612 7595 7585 7596 7614
+ 7479 1
+ 111 2015
= 7616 7617
spec 7549 126 7550
spec 7618 7582 7619
subst 7608 7609 7586 7615 7620
subst 7608 7586 7583 7593 7621
= 7499 7616
refl 563
law 7624
subst 7623 562 7582 7598 7625
subst 7506 7606 7583 7622 7626
subst 7506 7583 7507 7605 7627
subst 7506 7507 566 7581 7628
mp 567 7505 7629
intro 7630
mp 7503 7504 7631
intro 7632
mp 7498 1203 7633
intro 7634
gen 7635
mp 578 1203 7636
intro 7637
dne 7638
mp 7488 1203 7639
intro 7640
gen 7641
mp 581 1203 7642
intro 7643
dne 7644
intro 7645
gen 7646
gen 7647
gen 7648
gen 7649
mp 592 7478 7650
intro 7651
= 7508 732
imp 7653 83
all 7654
imp 7655 83
spec 6175 5 1203
spec 7654 1 1203
= 7507 7511
+ 1 7508
+ 1 5212
= 7660 7661
= 7508 5212
imp 7662 7663
+ 1 6557
= 7665 13
= 6557 5
imp 7666 7667
all 7668
spec 46 574 1203
spec 7669 575 7670
spec 7664 17 7671
= 1 7512
subst 7673 7511 7515 7575 7573
subst 7518 7515 7511 7674 7563
subst 7506 566 7511 7675 1203
= 1 7499
subst 7677 563 7583 7627 7625
subst 7510 7583 563 7678 7604
subst 7510 563 7511 7676 7679
mp 7659 7672 7680
mp 576 7658 7681
intro 7682
mp 7656 7657 7683
intro 7684
mp 6177 1203 7685
intro 7686
gen 7687
mp 569 1203 7688
intro 7689
dne 7690
mp 739 1203 7691
intro 7692
gen 7693
mp 572 1203 7694
intro 7695
dne 7696
intro 7697
gen 7698
gen 7699
gen 7700
gen 7701
mp 587 7652 7702
intro 7703
+ 147 1
= 7705 17
imp 7706 83
all 7707
imp 7708 83
= 112 147
imp 7710 83
all 7711
imp 7712 83
= 127 145
imp 7714 83
all 7715
imp 7716 83
= 146 5
imp 7718 83
all 7719
imp 7720 83
imp 7721 2038
imp 7717 7722
imp 107 7202
imp 3521 7724
all 7725
spec 124 17 1203
spec 7726 70 7727
spec 7723 5 7728
= 127 442
imp 7730 83
all 7731
imp 7732 83
imp 219 7733
spec 555 17 1203
spec 7734 1 7735
mp 190 1203 1894
intro 7737
mp 1844 1850 7738
mp 219 7736 7739
mp 7713 7729 7740
imp 7434 7721
spec 109 70 1203
spec 7742 5 7743
mp 435 7744 1203
mp 7709 7741 7745
intro 7746
= 147 309
subst 7748 1 0 1203 7453
subst 7434 5737 0 7458 7749
subst 513 70 0 7750 7454
mp 265 1203 7751
intro 7752
mp 191 7747 7753
mp 116 1203 7754
intro 7755
gen 7756
mp 437 1203 7757
intro 7758
dne 7759
intro 7760
intro 7761
gen 7762
gen 7763
mp 560 7704 7764
intro 7765
* 17 51
+ 7767 1
= 7768 69
imp 7769 83
all 7770
imp 7771 83
= 25 7767
imp 7773 83
all 7774
imp 7775 83
* 111 51
= 112 7777
imp 7778 83
all 7779
imp 7780 83
+ 7777 1
= 7782 5
imp 7783 83
all 7784
imp 7785 83
imp 7786 120
imp 7781 7787
spec 7147 3288 7148
spec 7788 59 7789
= 5 3288
imp 513 120
spec 109 5 1203
spec 7792 3288 7793
= 1 7767
refl 3288
law 7796
subst 7795 3288 5 1908 7797
mp 7791 7794 7798
mp 7776 7790 7799
= 7782 147
imp 7801 83
all 7802
imp 7803 83
imp 219 7804
imp 2111 7805
= 146 442
imp 7807 83
all 7808
imp 7809 83
imp 107 7810
imp 2115 7811
all 7812
spec 2029 5 2030
spec 7813 51 7814
spec 7806 1 7815
mp 1993 7816 2049
mp 219 7817 1203
mp 7772 7800 7818
intro 7819
gen 7820
gen 7821
mp 556 7766 7822
intro 7823
= 7705 126
imp 7825 83
imp 274 7826
imp 7827 83
imp 7828 83
all 7829
imp 7830 83
imp 270 7831
imp 7832 83
imp 5394 7833
imp 7834 83
imp 7835 83
all 7836
imp 4494 83
imp 249 7838
imp 7839 83
imp 7840 83
all 7841
imp 7842 83
imp 297 7843
imp 7844 83
imp 293 7845
imp 7846 83
imp 7847 83
all 7848
imp 7849 83
spec 305 17 1203
spec 7850 5 7851
= 443 5377
imp 7853 83
all 7854
imp 7855 83
imp 7856 83
all 7857
imp 7858 83
spec 7857 1 1203
+ 111 5737
= 6500 7861
spec 540 0 1203
= 426 1
+ 147 17
= 7865 1
+ 126 7424
= 1 7867
= 7867 1
= 7867 127
refl 7861
law 7871
subst 7870 5737 0 7458 7872
subst 7869 2967 111 2973 7873
subst 7868 7861 111 7874 7872
= 146 471
imp 7876 83
imp 506 7877
imp 7878 83
imp 7879 83
all 7880
imp 7881 83
imp 5418 7882
imp 7883 83
imp 5708 7884
imp 7885 83
imp 5413 4197
= 5419 471
imp 7888 83
all 7889
imp 7890 83
imp 7891 83
imp 274 7892
imp 7893 83
imp 5418 7894
imp 7895 83
imp 7887 7896
imp 7897 83
imp 7898 7825
imp 7886 7899
imp 692 265
= 2021 728
imp 7902 83
imp 5545 7903
imp 7904 83
imp 7905 83
all 7906
imp 7907 83
imp 698 7908
imp 7909 83
imp 7901 7910
imp 7911 83
imp 692 4481
= 716 728
imp 7914 83
all 7915
imp 7916 83
imp 7917 83
imp 506 7918
imp 7919 83
imp 698 7920
imp 7921 83
imp 7913 7922
imp 7923 83
imp 7924 508
imp 7912 7925
all 7926
= 276 2897
imp 7928 83
imp 274 7929
imp 7930 83
imp 7931 83
all 7932
imp 7933 83
imp 270 7934
imp 7935 83
imp 266 7936
imp 7937 83
= 1 728
imp 264 7939
= 310 2897
imp 7941 83
all 7942
imp 7943 83
imp 7944 83
imp 249 7945
imp 7946 83
imp 270 7947
imp 7948 83
imp 7940 7949
imp 7950 83
= 250 728
imp 7951 7952
imp 7938 7953
all 7954
all 7955
spec 536 111 1203
spec 7956 17 7957
spec 7927 1 7958
spec 7900 5 7959
mp 7835 7960 1203
mp 764 7961 1203
subst 7866 111 7861 7875 7962
+ 1859 5
= 1 7865
= 7865 42
refl 333
law 7967
subst 7966 70 1859 7444 7968
subst 7965 333 7964 7969 7968
+ 5 1859
spec 4728 1859 4729
= 426 25
refl 6500
law 7974
subst 7973 70 1859 7444 7975
subst 7864 7971 7964 7972 7976
subst 7864 7964 333 7970 7977
subst 7864 333 7861 7963 7978
mp 7862 7863 7979
intro 7980
mp 542 7860 7981
intro 7982
mp 7859 1203 7983
intro 7984
gen 7985
mp 7837 7852 7986
intro 7987
dne 7988
intro 7989
gen 7990
gen 7991
gen 7992
mp 549 7824 7993
intro 7994
imp 5413 264
= 1963 471
imp 7997 83
imp 506 7998
imp 7999 83
imp 8000 83
all 8001
imp 8002 83
imp 5418 8003
imp 8004 83
imp 7996 8005
imp 8006 83
imp 7898 280
imp 8007 8008
imp 5418 8009
imp 7924 511
imp 7912 8011
imp 698 8012
all 8013
imp 7952 83
imp 249 8015
imp 8016 83
imp 7951 8017
imp 7938 8018
imp 270 8019
all 8020
all 8021
spec 530 111 1203
spec 8022 17 8023
spec 8014 5 8024
spec 8010 1 8025
mp 270 8026 5999
mp 287 8027 1203
mp 321 8028 1203
mp 251 1203 1203
intro 8030
intro 8031
mp 253 8029 8032
intro 8033
dne 8034
mp 251 1203 8035
intro 8036
+ 275 5
= 8038 1
spec 3 1 1203
= 8038 13
= 275 1859
refl 69
law 8043
subst 8042 17 0 1203 8044
subst 2053 675 0 6452 8045
refl 250
law 8047
subst 8041 69 0 8046 8048
subst 8039 2 1 8040 8049
subst 8039 1 111 6010 8050
mp 251 1203 8051
intro 8052
mp 1851 8037 8053
intro 8054
dne 8055
intro 8056
intro 8057
gen 8058
gen 8059
gen 8060
gen 8061
mp 537 7995 8062
intro 8063
mp 284 1203 1203
intro 8065
intro 8066
mp 286 1203 8067
intro 8068
dne 8069
mp 270 8070 1203
= 8038 126
imp 8072 83
imp 5178 8073
imp 8074 83
* 471 126
+ 8076 1
= 8077 728
imp 8078 83
imp 5545 8079
imp 8080 83
imp 1899 83
imp 7249 8082
+ 497 5
= 8084 471
imp 8085 83
imp 702 8086
imp 8087 83
+ 8076 17
= 8089 728
imp 8090 83
imp 6046 8091
imp 8092 83
imp 5796 5846
imp 8093 8094
= 470 2897
imp 8096 83
all 8097
imp 8098 83
* 728 471
+ 8100 111
= 8101 2897
imp 8102 83
imp 8099 8103
imp 8104 83
= 471 5
imp 8106 7250
imp 8107 83
imp 5817 8108
imp 8105 8109
all 8110
* 2897 728
+ 8112 17
= 8113 5558
imp 8114 83
imp 5828 8115
imp 8116 83
= 728 5
imp 8118 514
imp 8119 83
imp 5843 8120
imp 8117 8121
all 8122
all 8123
spec 5875 111 5892
spec 8124 5 8125
spec 8111 1 8126
spec 8095 17 8127
mp 8088 8128 1203
mp 5771 8129 1203
mp 1899 1203 1203
intro 8131
intro 8132
mp 8083 8130 8133
intro 8134
dne 8135
subst 8081 5 17 8136 1203
intro 8137
mp 5771 8138 5908
mp 502 1203 8139
intro 8140
gen 8141
mp 5764 1203 8142
intro 8143
dne 8144
intro 8145
mp 5765 8146 5922
intro 8147
mp 5178 8148 5930
intro 8149
mp 5418 5943 1203
mp 5768 8150 8151
intro 8152
mp 277 1203 1203
intro 8154
intro 8155
mp 279 1203 8156
intro 8157
dne 8158
mp 277 8153 8159
intro 8160
mp 274 1203 1203
intro 8162
intro 8163
mp 279 1203 8164
intro 8165
dne 8166
mp 274 8161 8167
intro 8168
mp 280 8169 1203
mp 8075 1203 8170
intro 8171
gen 8172
mp 282 8071 8173
intro 8174
dne 8175
intro 8176
intro 8177
intro 8178
gen 8179
gen 8180
gen 8181
gen 8182
mp 531 8064 8183
intro 8184
= 471 192
imp 8186 83
all 8187
spec 220 126 1203
spec 5308 126 5309
mp 5302 8190 5319
intro 5906
intro 8192
mp 501 1203 8193
intro 8194
dne 8195
mp 496 8191 8196
mp 698 8189 8197
= 126 17
imp 512 83
imp 8199 8200
imp 8201 83
= 470 6
imp 8203 83
all 8204
imp 8205 83
* 192 126
+ 8207 111
= 8208 728
imp 8209 83
imp 8206 8210
imp 8211 83
* 192 17
+ 8213 5
= 8214 728
imp 8215 83
imp 172 8216
imp 8217 83
= 112 471
imp 8219 83
all 8220
imp 8221 83
= 2133 5
imp 8223 83
all 8224
imp 8225 83
= 8 728
imp 8227 83
all 8228
imp 8229 83
imp 8230 5818
imp 8226 8231
spec 213 126 1203
spec 8232 17 8233
* 6 111
+ 8235 17
= 8236 2897
+ 58 126
= 8238 2897
imp 8239 2043
imp 8237 8240
imp 1782 8241
= 470 227
imp 8243 83
all 8244
imp 8245 83
* 167 5
+ 8247 111
= 8248 5558
* 167 1
+ 8250 471
= 8251 5558
imp 8252 203
imp 8249 8253
imp 8246 8254
all 8255
= 1573 469
imp 8257 83
all 8258
imp 8259 83
+ 2742 126
= 8261 5851
+ 232 17
= 8263 5851
imp 8264 203
imp 8262 8265
imp 8260 8266
all 8267
all 8268
= 478 5876
= 481 5876
imp 8271 203
imp 8270 8272
imp 476 8273
all 8274
all 8275
all 8276
v n11
= 478 8278
= 481 8278
imp 8280 203
imp 8279 8281
imp 476 8282
all 8283
all 8284
all 8285
all 8286
spec 490 728 1203
spec 8287 1 8288
spec 8277 5 8289
spec 8269 111 8290
spec 8256 17 8291
spec 8242 126 8292
mp 172 8293 1203
mp 8215 8294 1203
mp 8209 8295 1203
mp 2019 8234 8296
= 1573 167
imp 8298 83
all 8299
imp 8300 83
* 6 471
+ 8302 126
= 8303 2897
+ 58 17
= 8305 2897
imp 8306 8230
imp 8304 8307
imp 8301 8308
= 1591 227
imp 8310 83
all 8311
imp 8312 83
+ 8247 471
= 8314 5558
+ 8250 111
= 8316 5558
imp 8317 203
imp 8315 8318
imp 8313 8319
all 8320
= 3023 469
imp 8322 83
all 8323
imp 8324 83
+ 2742 728
= 8326 5851
imp 8327 8265
imp 8325 8328
all 8329
all 8330
spec 8277 111 8289
spec 8331 5 8332
spec 8321 126 8333
spec 8309 17 8334
mp 8206 8335 1203
mp 8209 8336 1203
mp 8215 8337 1203
mp 8222 8297 8338
mp 8199 1203 8339
+ 8207 5
= 8208 8341
= 2960 42
imp 8343 8199
= 6598 13
imp 8345 8106
all 8346
spec 46 111 1203
spec 8347 5 8348
spec 8344 8207 8349
= 8303 1
= 2897 1
= 8236 8305
refl 126
law 8354
subst 4481 126 17 8339 8355
refl 8214
law 8357
subst 8353 17 126 8356 8358
= 1 8236
subst 8360 8214 728 1203 8358
subst 8352 8214 8341 8359 8361
subst 8351 728 8341 8362 1203
mp 8342 8350 8363
mp 512 8340 8364
intro 8365
intro 8366
mp 8215 1203 1203
intro 8368
intro 8369
mp 8217 1203 8370
intro 8371
dne 8372
mp 8215 8367 8373
intro 8374
mp 172 1203 1203
intro 8376
intro 8377
mp 8217 1203 8378
intro 8379
dne 8380
mp 172 8375 8381
intro 8382
+ 7441 17
= 8384 2897
imp 8385 83
imp 1550 8386
imp 8387 83
subst 8388 471 192 1203 1203
mp 8218 8383 8389
intro 8390
mp 8209 1203 1203
intro 8392
intro 8393
mp 8211 1203 8394
intro 8395
dne 8396
mp 8209 8391 8397
intro 8398
mp 8206 1203 1203
intro 8400
intro 8401
mp 8211 1203 8402
intro 8403
dne 8404
mp 8206 8399 8405
intro 8406
+ 7514 126
= 8408 2897
imp 8409 83
imp 1587 8410
imp 8411 83
subst 8412 471 192 1203 1203
mp 8212 8407 8413
mp 8202 1203 8414
intro 8415
gen 8416
mp 8188 8198 8417
intro 8418
dne 8419
intro 8420
intro 8421
gen 8422
gen 8423
gen 8424
gen 8425
gen 8426
gen 8427
mp 524 8185 8428
intro 8429
+ 1657 126
s 8431
+ 8432 1
= 8433 8431
imp 8434 83
all 8435
imp 8436 83
spec 180 478 1203
* 472 5
+ 8439 111
+ 8440 1
= 8441 8431
imp 8442 83
all 8443
imp 8444 83
= 8433 8440
imp 8446 83
all 8447
imp 8448 83
* 1590 111
+ 8450 471
s 8451
+ 8452 1
+ 1670 126
= 8453 8454
imp 8455 83
all 8456
imp 8457 83
+ 8454 1
= 8459 5
imp 8460 83
all 8461
imp 8462 83
= 8453 5
imp 8464 83
all 8465
imp 8466 83
imp 8463 8467
imp 8458 8468
* 3022 126
+ 8470 728
s 8471
+ 8472 1
= 8473 17
imp 8474 83
all 8475
imp 8476 83
= 8473 5
imp 8478 83
all 8479
imp 8480 83
imp 107 8481
imp 8477 8482
all 8483
s 478
spec 124 8485 1203
spec 8484 481 8486
spec 8469 478 8487
+ 1657 472
+ 8489 1
= 8490 8440
imp 8491 83
all 8492
imp 8493 83
= 8433 8489
imp 8495 83
all 8496
imp 8497 83
+ 8450 1590
= 8453 8499
imp 8500 83
all 8501
imp 8502 83
+ 8499 1
= 8504 5
imp 8505 83
all 8506
imp 8507 83
imp 8508 8467
imp 8503 8509
+ 477 469
spec 8484 8511 8486
spec 8510 481 8512
+ 1657 469
+ 8514 1
= 8515 8489
imp 8516 83
all 8517
imp 8518 83
= 8433 8514
imp 8520 83
all 8521
imp 8522 83
+ 8450 472
= 8453 8524
imp 8525 83
all 8526
imp 8527 83
+ 8524 1
= 8529 5
imp 8530 83
all 8531
imp 8532 83
imp 8533 8467
imp 8528 8534
+ 477 227
spec 8484 8536 8486
spec 8535 8511 8537
= 8485 8536
= 8432 1
imp 8540 8467
spec 109 8485 1203
spec 8541 8536 8542
= 1 8514
addS 477 111
law 8545
refl 8536
law 8547
subst 8544 8536 8485 8546 8548
mp 8539 8543 8549
mp 8523 8538 8550
= 1658 1657
imp 8552 83
all 8553
imp 8554 83
+ 8450 1
= 8556 8450
imp 8557 83
all 8558
imp 8559 83
+ 8450 5
= 8529 8561
imp 8562 83
all 8563
imp 8564 83
imp 1587 8565
imp 8560 8566
+ 8470 1
= 8568 8470
imp 8569 83
all 8570
imp 8571 83
+ 8470 17
+ 8573 1
+ 8470 5
= 8574 8575
imp 8576 83
all 8577
imp 8578 83
imp 107 8579
imp 8572 8580
all 8581
s 5558
* 8583 471
+ 8584 1
= 8585 111
imp 8586 83
all 8587
imp 8588 83
+ 8584 17
+ 8590 1
= 8591 134
imp 8592 83
all 8593
imp 8594 83
imp 107 8595
imp 8589 8596
all 8597
all 8598
spec 143 477 1203
spec 8599 477 8600
spec 8582 227 8601
spec 8567 469 8602
spec 91 477 1203
mp 8555 8603 8604
mp 476 8605 1203
mp 8519 8551 8606
mp 8498 8513 8607
+ 8439 1
= 8609 8440
imp 8610 83
all 8611
imp 8612 83
= 8490 8439
imp 8614 83
all 8615
imp 8616 83
= 8504 1670
imp 8618 83
all 8619
imp 8620 83
= 1671 5
imp 8622 83
all 8623
imp 8624 83
imp 8625 8508
imp 8621 8626
+ 8470 3022
+ 8628 1
= 8629 17
imp 8630 83
all 8631
imp 8632 83
= 8629 5
imp 8634 83
all 8635
imp 8636 83
imp 107 8637
imp 8633 8638
all 8639
spec 124 8511 1203
spec 8640 480 8641
spec 8627 481 8642
* 472 167
+ 8644 1
= 8645 8439
imp 8646 83
all 8647
imp 8648 83
= 8490 8644
imp 8650 83
all 8651
imp 8652 83
* 1590 227
= 8504 8654
imp 8655 83
all 8656
imp 8657 83
+ 8654 1
= 8659 5
imp 8660 83
all 8661
imp 8662 83
imp 8663 8508
imp 8658 8664
* 469 6
spec 8640 8666 8641
spec 8665 480 8667
= 8511 8666
= 8489 1
imp 8670 8508
spec 109 8511 1203
spec 8671 8666 8672
= 1 8644
mulS 469 5
law 8675
refl 8666
law 8677
subst 8674 8666 8511 8676 8678
mp 8669 8673 8679
mp 8653 8668 8680
= 1573 472
imp 8682 83
all 8683
imp 8684 83
= 1591 1590
imp 8686 83
all 8687
imp 8688 83
* 1590 5
= 8659 8690
imp 8691 83
all 8692
imp 8693 83
imp 1550 8694
imp 8689 8695
= 3023 3022
imp 8697 83
all 8698
imp 8699 83
* 3022 5
= 3029 8701
imp 8702 83
all 8703
imp 8704 83
imp 107 8705
imp 8700 8706
all 8707
+ 8583 1
= 8709 111
imp 8710 83
all 8711
imp 8712 83
* 8583 17
+ 8714 1
= 8715 147
imp 8716 83
all 8717
imp 8718 83
imp 107 8719
imp 8713 8720
all 8721
all 8722
spec 156 469 1203
spec 8723 469 8724
spec 8708 6 8725
spec 8696 1 8726
spec 91 469 1203
mp 8685 8727 8728
mp 185 8729 1203
mp 8649 8681 8730
mp 8617 8643 8731
= 481 481
spec 8611 17 1203
refl 481
law 8735
mp 8733 8734 8736
intro 8737
mp 8613 8732 8738
mp 8494 8608 8739
mp 8449 8488 8740
= 481 478
= 8440 1
imp 8743 8463
spec 109 481 1203
spec 8744 478 8745
= 1 8431
refl 478
law 8748
subst 8747 478 471 1203 8749
subst 8743 471 478 8750 1203
mp 8742 8746 8751
mp 8445 8741 8752
mp 8437 8438 8753
intro 8754
mp 185 8755 3427
intro 8756
dne 8757
intro 8758
intro 8759
intro 8760
gen 8761
gen 8762
gen 8763
gen 8764
gen 8765
gen 8766
mp 491 8430 8767
intro 8768
mp 203 2375 4339
spec 7792 1 7793
subst 355 1 5 1203 1906
mp 103 8771 8772
mp 107 1203 8773
intro 8774
mp 1093 8770 8775
intro 8776
gen 8777
gen 8778
mp 468 8769 8779
intro 8780
= 643 7043
imp 8782 83
all 8783
imp 8784 83
imp 8785 83
all 8786
imp 8787 83
= 5212 6066
imp 8789 83
all 8790
imp 8791 83
imp 8792 83
all 8793
imp 8794 83
spec 8793 1 1203
= 445 443
spec 8783 5 1203
+ 126 2020
= 1 8799
refl 443
law 8801
subst 8800 443 445 1203 8802
mp 8797 8798 8803
intro 8804
mp 8785 8796 8805
intro 8806
mp 8795 1203 8807
intro 8808
gen 8809
mp 448 1203 8810
intro 8811
dne 8812
mp 8788 1203 8813
intro 8814
gen 8815
mp 451 1203 8816
intro 8817
dne 8818
intro 8819
gen 8820
gen 8821
gen 8822
mp 465 8781 8823
intro 8824
= 444 111
imp 8826 83
all 8827
imp 8828 83
+ 111 145
= 444 8830
imp 8831 83
all 8832
imp 8833 83
= 444 145
imp 8835 83
all 8836
imp 8837 83
= 565 7203
imp 8839 83
all 8840
imp 8841 83
= 565 126
imp 8843 83
all 8844
imp 8845 83
imp 8842 8846
imp 3967 8847
= 731 18
imp 8849 83
all 8850
imp 8851 83
= 731 17
imp 8853 83
all 8854
imp 8855 83
imp 8852 8856
imp 3987 8857
all 8858
spec 424 111 1203
spec 8859 17 8860
spec 8848 147 8861
= 147 147
spec 8836 5 1203
refl 147
law 8865
mp 8863 8864 8866
intro 8867
mp 8838 8862 8868
= 309 426
spec 8832 1 1203
= 442 1
= 1 8830
refl 426
law 8874
subst 8873 426 427 1203 8875
+ 0 442
= 1 8877
= 8877 1
+ 0 7441
spec 3 7441 1203
= 8877 2
spec 2790 1 2791
refl 427
law 8884
subst 8882 309 7441 8883 8885
subst 8879 8880 7441 8881 8886
subst 8878 427 7441 8887 8885
subst 8872 7441 427 8888 8883
subst 8872 427 426 8876 8889
mp 8870 8871 8890
intro 8891
mp 8834 8869 8892
mp 8829 1203 8893
intro 8894
gen 8895
mp 430 1203 8896
intro 8897
dne 8898
mp 407 1203 8899
intro 8900
gen 8901
mp 433 1203 8902
intro 8903
dne 8904
intro 8905
gen 8906
gen 8907
mp 441 8825 8908
intro 8909
= 309 7072
imp 8911 83
all 8912
imp 8913 83
= 444 17
imp 8915 83
all 8916
imp 8917 83
= 444 18
imp 8919 83
all 8920
imp 8921 83
imp 8922 911
imp 8918 8923
= 565 17
imp 8925 83
all 8926
imp 8927 83
= 565 18
imp 8929 83
all 8930
imp 8931 83
imp 8932 3967
imp 8928 8933
all 8934
spec 419 17 1203
spec 8935 1 8936
spec 8924 5 8937
mp 415 8938 1203
spec 4728 1 4729
subst 911 8 13 8940 1203
mp 8914 8939 8941
intro 8942
intro 8943
gen 8944
gen 8945
gen 8946
mp 425 8910 8947
intro 8948
= 444 596
imp 8950 83
all 8951
= 565 111
imp 8953 83
all 8954
imp 8955 83
+ 7344 1
= 8957 126
imp 8958 83
all 8959
imp 8960 83
spec 86 126 1203
subst 3987 0 17 1888 8962
intro 8963
= 112 0
imp 8965 83
all 8966
imp 8967 83
spec 402 17 1203
+ 0 126
= 7154 8970
imp 8971 83
all 8972
imp 8973 83
+ 0 5
= 7547 8975
imp 8976 83
all 8977
imp 8978 83
= 127 0
imp 8980 83
all 8981
imp 8982 83
imp 8979 8983
+ 7211 1
= 8985 18
imp 8986 83
all 8987
imp 8988 83
imp 8989 3521
all 8990
spec 165 17 1203
spec 8991 0 8992
spec 8984 111 8993
= 8957 8970
imp 8995 83
all 8996
imp 8997 83
= 7154 7344
imp 8999 83
all 9000
imp 9001 83
+ 471 126
= 7168 9003
imp 9004 83
all 9005
imp 9006 83
+ 9003 1
= 9008 5
imp 9009 83
all 9010
imp 9011 83
imp 9012 7180
imp 9007 9013
+ 0 111
spec 7195 596 7196
spec 9014 9015 9016
= 564 596
= 7153 1
imp 9019 7180
spec 109 564 1203
spec 9020 596 9021
= 1 7344
spec 2961 17 2962
refl 596
law 9025
subst 9023 596 564 9024 9026
mp 9018 9022 9027
mp 9002 9017 9028
= 127 8970
imp 9030 83
all 9031
imp 9032 83
= 9008 471
imp 9034 83
all 9035
imp 9036 83
imp 7202 9012
imp 9037 9038
+ 728 471
+ 9040 1
= 9041 17
imp 9042 83
all 9043
imp 9044 83
= 9041 5
imp 9046 83
all 9047
imp 9048 83
imp 107 9049
imp 9045 9050
all 9051
spec 124 596 1203
spec 9052 111 9053
spec 9039 9015 9054
mp 8961 9055 1203
= 111 9015
imp 5797 7202
spec 109 111 1203
spec 9058 9015 9059
= 1 8970
spec 3 111 1203
refl 9015
law 9063
subst 9061 9015 111 9062 9064
mp 9057 9060 9065
mp 9033 9056 9066
mp 8998 9029 9067
mp 8974 8994 9068
mp 8968 8969 9069
mp 264 8964 9070
intro 9071
= 5792 126
imp 9073 83
all 9074
imp 9075 83
= 8957 562
imp 9077 83
all 9078
imp 9079 83
= 9008 2138
imp 9081 83
all 9082
imp 9083 83
= 2139 5
imp 9085 83
all 9086
imp 9087 83
imp 9088 9012
imp 9084 9089
spec 9052 444 9053
spec 9090 111 9091
= 596 444
= 7344 1
imp 9094 9012
spec 109 596 1203
spec 9095 444 9096
= 1 562
refl 444
law 9099
subst 9098 444 596 1203 9100
mp 9093 9097 9101
mp 9080 9092 9102
= 2021 126
imp 9104 83
all 9105
imp 9106 83
= 5792 2020
imp 9108 83
all 9109
imp 9110 83
= 2139 5807
imp 9112 83
all 9113
imp 9114 83
+ 5807 1
= 9116 5
imp 9117 83
all 9118
imp 9119 83
imp 9120 9088
imp 9115 9121
+ 6556 1
= 9123 17
imp 9124 83
all 9125
imp 9126 83
= 9123 5
imp 9128 83
all 9129
imp 9130 83
imp 107 9131
imp 9127 9132
all 9133
spec 124 444 1203
spec 9134 442 9135
spec 9122 111 9136
= 2133 728
imp 9138 83
all 9139
imp 9140 83
= 2139 729
imp 9142 83
all 9143
imp 9144 83
imp 107 9145
imp 9141 9146
= 6856 2897
imp 9148 83
all 9149
imp 9150 83
+ 6564 1
= 9152 3973
imp 9153 83
all 9154
imp 9155 83
imp 107 9156
imp 9151 9157
all 9158
= 6911 111
imp 9160 83
all 9161
imp 9162 83
+ 6561 1
= 9164 147
imp 9165 83
all 9166
imp 9167 83
imp 107 9168
imp 9163 9169
all 9170
all 9171
spec 156 126 1203
spec 9172 126 9173
spec 9159 1 9174
spec 9147 5 9175
spec 91 126 1203
mp 2125 9176 9177
mp 203 9178 4339
mp 9111 9137 9179
= 442 111
= 2020 1
imp 9182 9120
spec 109 442 1203
spec 9183 111 9184
mp 9181 9185 1203
mp 9107 9180 9186
mp 9076 9103 9187
mp 8961 9072 9188
mp 8956 1203 9189
intro 9190
= 731 126
imp 9192 83
all 9193
imp 9194 83
spec 9193 1 1203
= 7043 7344
+ 1 729
= 9198 2960
= 729 126
imp 9199 9200
+ 1 6564
= 9202 13
= 6564 5
imp 9203 9204
all 9205
spec 46 565 1203
spec 9206 111 9207
spec 9201 126 9208
= 730 1
+ 2020 565
+ 5807 729
= 9212 1
* 471 25
* 728 134
= 9215 1
= 9215 731
refl 9214
law 9218
subst 9217 25 5 1203 9219
subst 9216 562 7344 1203 9220
= 1 9215
* 728 112
+ 5807 731
= 9223 9224
* 2897 8
+ 3973 3975
= 9226 9227
all 9228
spec 74 471 1203
spec 9229 17 9230
spec 9225 1 9231
subst 9222 9214 9211 9232 9219
subst 9213 9214 7344 9221 9233
= 730 9198
= 1 5807
refl 2020
law 9237
subst 9236 2020 126 1203 9238
refl 7043
law 9240
subst 9235 126 2020 9239 9241
subst 9210 9211 7344 9234 9242
mp 9197 9209 9243
mp 8953 9196 9244
intro 9245
mp 9195 1203 9246
intro 9247
gen 9248
mp 106 1203 9249
intro 9250
dne 9251
mp 8956 1203 9252
intro 9253
mp 199 9191 9254
intro 9255
dne 9256
mp 8956 1203 9257
intro 9258
gen 9259
mp 8952 1203 9260
intro 9261
dne 9262
mp 8918 1203 9263
intro 9264
gen 9265
mp 406 1203 9266
intro 9267
dne 9268
intro 9269
intro 9270
gen 9271
gen 9272
gen 9273
mp 420 8949 9274
intro 9275
spec 212 0 4370
mp 401 9277 1203
mp 96 9278 1849
intro 9279
gen 9280
mp 403 9276 9281
intro 9282
spec 4069 1 1203
subst 327 5 383 1203 2361
= 4817 1
= 4820 1
+ 1 55
= 4823 8
refl 9288
law 9290
subst 9289 55 1 2629 9291
= 4820 3317
refl 1413
law 9294
subst 9293 55 1 2629 9295
subst 9287 9288 383 9292 9296
spec 1414 1 1420
subst 9286 1413 383 9297 9298
= 843 64
subst 9300 353 1266 1287 4994
subst 4914 1412 383 9299 9301
subst 4914 383 5 9285 9302
mp 388 9284 9303
intro 9304
mp 4071 1203 9305
intro 9306
gen 9307
mp 386 1203 9308
intro 9309
dne 9310
intro 9311
mp 392 1203 9312
spec 893 1 1203
subst 4992 365 5 1203 4994
subst 513 365 383 9302 9315
mp 384 9314 9316
intro 9317
mp 895 1203 9318
intro 9319
gen 9320
mp 390 1203 9321
intro 9322
dne 9323
intro 9324
mp 393 9313 9325
intro 9326
gen 9327
mp 397 9283 9328
intro 9329
spec 212 51 4370
spec 351 1 1203
spec 350 51 9332
mp 374 1203 1203
intro 9334
intro 9335
mp 376 1203 9336
intro 9337
dne 9338
spec 225 51 1203
mp 360 9339 9340
mp 364 1203 1203
intro 9342
intro 9343
mp 372 9341 9344
intro 9345
dne 9346
mp 364 9333 9347
mp 1307 9331 9348
mp 219 9349 7739
intro 9350
intro 9351
gen 9352
gen 9353
mp 382 9330 9354
intro 9355
+ 4731 1
= 9357 2610
imp 9358 83
all 9359
imp 9360 83
= 7547 18
imp 9362 83
all 9363
imp 9364 83
imp 9365 3593
all 9366
spec 165 5 1203
spec 9367 1 9368
spec 163 51 9369
= 168 2610
imp 9371 83
all 9372
imp 9373 83
= 9357 167
imp 9375 83
all 9376
imp 9377 83
+ 2959 1
= 9379 227
imp 9380 83
all 9381
imp 9382 83
= 9379 5
imp 9384 83
all 9385
imp 9386 83
imp 1550 9387
imp 9383 9388
+ 2964 1
= 9390 17
imp 9391 83
all 9392
imp 9393 83
= 9390 5
imp 9395 83
all 9396
imp 9397 83
imp 107 9398
imp 9394 9399
all 9400
spec 124 2610 1203
spec 9401 6 9402
spec 9389 1263 9403
= 2610 6
imp 4733 9387
spec 109 2610 1203
spec 9406 6 9407
= 1 167
refl 6
law 9410
subst 9409 6 1363 4748 9411
subst 4733 1363 6 9412 4730
mp 9405 9408 9413
mp 9378 9404 9414
= 7 2610
imp 9416 83
all 9417
imp 9418 83
spec 1784 1263 1789
mp 172 9420 1203
= 192 1263
spec 2603 1263 2604
subst 2611 1263 215 2609 2626
subst 2602 215 1263 9424 2636
mp 9422 9423 9425
mp 9419 9421 9426
mp 9374 9415 9427
mp 9361 9370 9428
intro 9429
gen 9430
gen 9431
mp 352 9356 9432
intro 9433
= 250 126
imp 9435 83
imp 249 9436
imp 9437 83
imp 9438 83
all 9439
imp 9440 83
imp 9441 83
all 9442
imp 9443 83
imp 219 9444
spec 262 5 1203
spec 9445 1 9446
mp 219 9447 7739
imp 321 83
all 9449
imp 9450 83
imp 7898 83
all 9452
imp 9453 83
spec 9452 1 1203
imp 280 7898
imp 511 7924
all 9457
imp 8017 7951
all 9459
all 9460
spec 325 111 1203
spec 9461 17 9462
spec 9458 5 9463
spec 9456 1 9464
mp 254 9465 1203
mp 321 9455 9466
intro 9467
mp 9454 1203 9468
intro 9469
gen 9470
mp 256 1203 9471
intro 9472
dne 9473
mp 9451 1203 9474
intro 9475
gen 9476
mp 259 9448 9477
intro 9478
dne 9479
mp 347 1203 9480
intro 9481
= 5 5
imp 190 9483
+ 59 17
= 9485 17
imp 9486 83
all 9487
imp 9488 83
imp 9489 83
imp 185 9490
imp 9491 83
imp 219 9492
imp 9493 83
imp 9484 9494
imp 9495 83
spec 345 5 1203
intro 2361
mp 9484 1203 9498
spec 1871 1 1872
mp 219 9500 1203
mp 1843 9501 7257
intro 9502
dne 9503
intro 9504
mp 9493 9499 9505
intro 9506
mp 9496 9497 9507
intro 9508
mp 347 1203 9509
intro 9510
mp 191 9482 9511
intro 9512
dne 9513
gen 9514
gen 9515
mp 349 9434 9516
intro 9517
= 215 167
imp 9519 83
all 9520
imp 9521 83
imp 185 219
imp 9522 9523
spec 1878 192 1879
spec 9524 17 9525
spec 5315 1 5316
mp 96 9527 1849
mp 225 9526 9528
mp 249 1203 1203
intro 9530
intro 9531
mp 253 1203 9532
intro 9533
dne 9534
mp 249 9529 9535
mp 270 1873 9536
mp 1870 9537 1888
intro 9538
dne 9539
intro 9540
mp 308 1203 9541
mp 249 1203 9535
spec 312 5 1203
mp 253 1203 8032
intro 9545
dne 9546
mp 251 9544 9547
intro 9548
mp 314 9543 9549
intro 9550
intro 9551
mp 318 9542 9552
intro 9553
intro 9554
gen 9555
gen 9556
gen 9557
gen 9558
mp 326 9518 9559
intro 9560
imp 7837 83
imp 511 83
all 9563
imp 9564 83
imp 5418 9565
imp 9566 83
imp 5414 9567
imp 9568 83
imp 9569 83
all 9570
imp 9571 83
spec 9570 5 1203
imp 280 8007
imp 511 7912
all 9575
imp 8017 7938
all 9577
all 9578
spec 291 111 1203
spec 9579 17 9580
spec 9576 5 9581
spec 9574 1 9582
mp 254 9583 1203
mp 287 9573 9584
intro 9585
mp 9572 1203 9586
intro 9587
gen 9588
mp 256 1203 9589
intro 9590
dne 9591
mp 9562 1203 9592
intro 9593
gen 9594
mp 259 9448 9595
intro 9596
dne 9597
mp 304 1203 9598
intro 9599
imp 190 4363
+ 5733 1
= 9602 17
imp 9603 83
imp 332 9604
imp 9605 83
imp 9606 83
all 9607
imp 9608 83
imp 219 9609
imp 9610 83
imp 9601 9611
imp 9612 83
spec 302 0 1203
mp 9601 1203 4377
mp 9610 9615 9505
intro 9616
mp 9613 9614 9617
intro 9618
mp 304 1203 9619
intro 9620
mp 191 9600 9621
intro 9622
dne 9623
gen 9624
gen 9625
mp 306 9561 9626
intro 9627
mp 266 1203 9541
spec 281 1 1203
mp 254 9630 1203
intro 9631
intro 9632
mp 284 9629 9633
intro 9634
intro 9635
gen 9636
gen 9637
gen 9638
gen 9639
mp 292 9628 9640
intro 9641
spec 220 1 1203
mp 219 9643 1203
imp 7831 83
all 9645
imp 9646 83
imp 7843 83
all 9648
imp 9649 83
subst 327 5 192 1203 2361
= 7 167
imp 9652 83
all 9653
imp 9654 83
+ 8250 5
= 9656 126
imp 9657 83
all 9658
imp 9659 83
imp 9660 83
imp 9655 9661
imp 9662 83
imp 9663 83
all 9664
spec 244 1 1203
spec 243 17 9666
= 7 469
imp 9668 83
all 9669
imp 9670 83
+ 2742 1
= 9672 471
imp 9673 83
imp 9671 9674
imp 9675 83
imp 9676 83
all 9677
imp 9678 83
imp 9679 83
all 9680
imp 9681 83
= 7 472
imp 9683 83
all 9684
imp 9685 83
+ 477 1
= 9687 728
imp 9688 83
imp 9686 9689
imp 9690 83
imp 9691 83
all 9692
imp 9693 83
imp 9694 83
all 9695
imp 9696 83
spec 9695 1 1203
= 168 227
imp 9699 83
all 9700
imp 9701 83
imp 9702 9658
imp 9703 83
spec 9677 5 1203
mp 9702 1203 1203
mp 9657 9706 1203
intro 9707
mp 9704 9705 9708
intro 9709
mp 9679 9698 9710
intro 9711
mp 9697 1203 9712
intro 9713
gen 9714
mp 9659 1203 9715
intro 9716
dne 9717
intro 9718
mp 9660 1203 1203
intro 9720
intro 9721
mp 9662 1203 9722
intro 9723
dne 9724
mp 9660 9719 9725
intro 9726
mp 9655 1203 1203
intro 9728
intro 9729
mp 9662 1203 9730
intro 9731
dne 9732
mp 9655 9727 9733
intro 9734
mp 9663 9735 1203
mp 9682 1203 9736
intro 9737
gen 9738
mp 9665 9667 9739
intro 9740
dne 9741
subst 9650 192 5 9651 9742
mp 9647 1203 9743
intro 9744
gen 9745
mp 195 9644 9746
intro 9747
dne 9748
intro 9749
gen 9750
gen 9751
mp 263 9642 9752
intro 9753
= 233 167
imp 9755 83
all 9756
imp 9757 83
imp 9758 83
imp 231 9759
imp 9760 83
imp 9761 83
all 9762
imp 9763 83
imp 243 9764
all 9765
= 9656 0
imp 9767 83
all 9768
imp 9769 83
imp 9770 83
imp 9655 9771
imp 9772 83
imp 9773 83
all 9774
imp 9775 83
ind 243
+ 58 0
= 9778 0
imp 9779 83
all 9780
imp 9781 83
imp 9782 83
imp 225 9783
imp 9784 83
spec 9774 0 1203
spec 225 1 1203
mp 225 1203 9787
* 192 0
+ 9789 0
= 9790 0
spec 9780 0 1203
* 6 0
+ 9793 0
= 9794 1
mul0 192
law 9796
add0 9789
law 9798
subst 9795 9789 0 9797 9799
mp 9791 9792 9800
intro 9801
mp 9782 9788 9802
intro 9803
mp 9785 9786 9804
intro 9805
mp 9776 9777 9806
+ 480 5
= 9808 227
imp 9809 83
all 9810
imp 9811 83
imp 9812 83
imp 9671 9813
imp 9814 83
imp 9815 83
all 9816
imp 9817 83
mp 237 1203 1203
intro 9819
intro 9820
mp 239 1203 9821
intro 9822
dne 9823
* 472 1
+ 9825 5
= 9826 469
imp 9827 83
all 9828
imp 9829 83
imp 9830 83
imp 9686 9831
imp 9832 83
imp 9833 83
all 9834
imp 9835 83
= 6 227
imp 9837 83
= 3096 469
imp 9839 83
all 9840
imp 9841 83
+ 480 167
= 9843 227
imp 9844 83
all 9845
imp 9846 83
imp 9847 83
imp 9842 9848
imp 9849 83
spec 9834 6 1203
= 168 469
imp 9852 83
all 9853
imp 9854 83
imp 4727 83
imp 9856 3193
imp 1550 9857
spec 209 6 1203
spec 9858 227 9859
mp 9855 9860 1203
mp 9838 9861 1203
mp 9842 1203 9862
+ 232 6
= 9864 167
spec 9845 1 1203
+ 477 167
= 9867 1
s 233
+ 477 17
s 9870
= 9871 192
refl 9869
law 9873
subst 9872 233 17 1203 9874
addS 232 5
law 9876
subst 9868 9869 167 9875 9877
mp 9865 9866 9878
intro 9879
mp 9847 9863 9880
intro 9881
mp 9850 9851 9882
intro 9883
mp 9836 1203 9884
intro 9885
+ 480 0
= 9887 227
imp 9888 83
all 9889
imp 9890 83
imp 9891 83
imp 5306 9892
imp 9893 83
spec 9834 0 1203
spec 225 111 1203
mp 5306 1203 9896
* 227 192
+ 9898 0
= 9899 167
spec 9889 192 1203
+ 8666 0
= 9902 1
+ 232 227
= 8511 1
+ 64 1
+ 64 167
= 9906 9907
= 1 469
subst 9409 6 227 1203 9411
refl 227
law 9911
subst 9909 227 6 9910 9912
+ 58 6
refl 9914
law 9915
subst 9908 6 227 9913 9916
subst 9905 9864 167 9878 9917
mulS 227 1
law 9919
add0 9898
law 9921
subst 9903 9898 9904 9920 9922
subst 9903 9904 167 9918 9923
mp 9900 9901 9924
intro 9925
mp 9891 9897 9926
intro 9927
mp 9894 9895 9928
intro 9929
mp 9836 1203 9930
intro 9931
mp 9838 9886 9932
intro 9933
dne 9934
mp 9836 1203 9935
intro 9936
gen 9937
mp 236 9824 9938
intro 9939
dne 9940
intro 9941
mp 231 1203 1203
intro 9943
intro 9944
mp 239 1203 9945
intro 9946
dne 9947
mp 231 9942 9948
mp 9818 1203 9949
intro 9950
gen 9951
mp 242 1203 9952
intro 9953
dne 9954
intro 9955
gen 9956
mp 9766 9807 9957
gen 9958
mp 245 9754 9959
intro 9960
gen 9528
mp 226 9961 9962
intro 9963
spec 197 1 1203
mp 191 9965 9503
intro 9966
gen 9967
mp 221 9964 9968
intro 9969
spec 1787 1 1788
spec 2595 5 9971
imp 514 1550
imp 120 9973
spec 209 5 1203
spec 9974 1 9975
mp 107 9976 1203
mp 186 9977 1203
mp 185 9972 9978
mp 203 9979 1203
mp 2509 2510 9980
intro 9981
dne 9982
intro 9983
intro 9984
gen 9985
gen 9986
mp 214 9970 9987
intro 9988
mp 191 9965 1203
spec 1064 1 1203
+ 469 5
= 9992 1
= 1 132
refl 134
law 9995
subst 9994 134 17 1203 9996
subst 307 17 134 9997 1887
= 9992 127
+ 51 6653
+ 111 192
+ 126 6
= 1 10002
= 10002 1
+ 111 215
+ 126 1363
= 10006 1
+ 51 112
+ 51 7203
= 10009 215
spec 2961 1 2962
refl 10008
law 10012
subst 10010 112 6653 10011 10013
+ 126 215
+ 51 127
= 10015 10016
+ 471 8
+ 5 2015
= 10018 10019
all 10020
spec 34 111 1203
spec 10021 51 10022
spec 10017 1 10023
subst 10007 10008 10000 10014 10024
= 10002 127
refl 10001
law 10027
subst 10026 192 215 2636 10028
subst 10004 10005 10000 10025 10029
subst 10003 10001 10000 10030 10028
+ 2930 1
+ 2932 5
= 10033 1
+ 2932 1
= 10035 10016
spec 1367 111 1368
spec 10036 1 10037
subst 10034 10008 10000 10014 10038
= 9992 13
refl 492
law 10041
subst 10040 227 2930 2983 10042
subst 9993 10032 10000 10039 10043
subst 9993 10000 10001 10031 10044
subst 9999 192 5 9651 10045
subst 9993 134 17 9998 10046
mp 1684 9991 10047
intro 10048
mp 1066 1203 10049
intro 10050
gen 10051
mp 195 9990 10052
intro 10053
dne 10054
mp 1687 1203 10055
intro 10056
= 111 112
subst 10058 0 1 7257 7263
subst 7249 25 5 1203 10059
mp 37 1203 10060
intro 10061
dne 10062
mp 1687 1203 10063
intro 10064
mp 191 10057 10065
intro 10066
dne 10067
mp 1687 1203 10068
intro 10069
gen 10070
mp 106 1203 10071
intro 10072
dne 10073
intro 10074
intro 10075
gen 10076
gen 10077
mp 210 9989 10078
intro 10079
= 8 167
imp 10081 83
all 10082
imp 10083 83
imp 974 10084
all 10085
imp 205 10086
all 10087
imp 96 83
imp 10089 401
all 10090
ind 205
mp 96 1203 1849
intro 10093
dne 10094
intro 10095
gen 10096
mp 10091 10092 10097
= 25 227
imp 10099 83
all 10100
imp 10101 83
= 8 469
imp 10103 83
all 10104
imp 10105 83
spec 174 1 1203
spec 173 17 10107
spec 2044 1 1203
imp 2038 8206
spec 174 17 1203
spec 10110 1 10111
mp 120 10112 1203
subst 1646 192 5 9651 10113
mp 1687 1203 10114
intro 10115
mp 2502 10109 10116
mp 1537 10108 10117
subst 10106 192 5 9651 10118
mp 10102 1203 10119
intro 10120
gen 10121
mp 195 9990 10122
intro 10123
dne 10124
mp 10084 1203 10125
intro 10126
spec 96 6 1203
subst 3198 0 1 7257 10128
mp 10084 1203 10129
intro 10130
mp 191 10127 10131
intro 10132
dne 10133
intro 10134
gen 10135
intro 10136
gen 10137
mp 10088 10098 10138
mp 206 10080 10139
intro 10140
= 192 0
imp 10142 83
= 6 192
imp 10144 83
all 10145
imp 10146 83
imp 10143 10147
imp 197 10148
all 10149
imp 4363 83
= 0 192
imp 10152 83
all 10153
imp 10154 83
imp 10151 10155
ind 197
mp 4363 1203 1893
intro 10158
dne 10159
intro 10160
mp 10156 10157 10161
= 192 192
spec 10145 1 1203
refl 192
law 10165
mp 10163 10164 10166
intro 10167
intro 10168
intro 10169
gen 10170
mp 10150 10162 10171
mp 198 10141 10172
intro 10173
mp 185 9972 1203
spec 109 1 1203
spec 108 5 10176
mp 355 10177 6423
mp 203 10175 10178
mp 2509 2510 10179
intro 10180
intro 10181
gen 10182
gen 10183
mp 189 10174 10184
intro 10185
nz 1
law 10187
+ 5 192
= 10189 2614
+ 1 6
= 10191 1339
= 6 0
imp 10192 10193
+ 1 167
= 10195 13
= 167 5
imp 10196 10197
all 10198
spec 46 192 1203
spec 10199 0 10200
spec 10194 5 10201
+ 17 6
= 10203 1
+ 167 5
= 10205 1
subst 10206 5 2614 7356 1203
+ 51 13
= 1 10205
+ 4660 5
= 10210 1
+ 51 18
= 10212 215
refl 1365
law 10214
subst 10213 8 13 8940 10215
spec 4685 1 4686
subst 10211 1365 10208 10216 10217
= 10205 13
refl 7
law 10220
subst 10219 6 1363 4748 10221
subst 10206 1364 10208 10218 10222
subst 10209 7 10208 10223 10221
+ 5 215
+ 17 1363
= 10226 1
spec 4673 1 4679
subst 10227 1365 10208 10216 10228
= 10203 25
refl 10189
law 10231
subst 10230 192 215 2636 10232
subst 10204 10225 10208 10229 10233
subst 10204 10208 7 10224 10234
subst 10204 7 2614 10207 10235
mp 10190 10202 10236
mp 10142 10188 10237
mp 83 1203 10238
intro 10239
gen 10240
mp 178 1203 10241
intro 10242
dne 10243
intro 10244
gen 10245
mp 181 10186 10246
intro 10247
spec 1780 1 1203
+ 227 5
= 10250 192
subst 327 5 25 4014 2361
= 10250 1
+ 51 42
s 25
s 134
= 1 10256
= 10256 1
+ 42 51
+ 623 51
= 10260 1
+ 1 4660
= 10225 1365
spec 34 1 1203
spec 33 51 10264
spec 10263 17 10265
+ 1 4731
+ 5 2959
= 10268 8
spec 6654 51 6655
refl 10267
law 10271
subst 10269 4731 4660 10270 10272
= 7092 4675
spec 23 1 1203
spec 22 17 10275
spec 10274 51 10276
subst 10261 10267 10262 10273 10277
subst 10261 10262 10254 10266 10278
s 42
= 1 10260
+ 42 0
s 10282
+ 623 0
s 10284
= 10285 192
add0 42
law 10287
refl 10283
law 10289
subst 10286 10282 42 10288 10290
addS 42 0
law 10292
subst 10261 10283 10280 10291 10293
refl 10259
law 10295
subst 10281 10259 10280 10294 10296
= 10256 192
refl 10255
law 10299
subst 10298 25 42 6656 10300
subst 10258 10280 10259 10297 10301
subst 10258 10259 10254 10279 10302
subst 10257 10255 10254 10303 10300
+ 2930 5
= 10305 1
+ 51 134
= 10307 215
refl 4672
law 10309
subst 10308 25 42 6656 10310
= 10032 10008
spec 1367 17 1368
spec 10312 1 10313
subst 10306 4672 10254 10311 10314
= 10250 13
= 227 1
= 1 2959
= 2959 1
= 2968 192
refl 4735
law 10321
subst 10320 4734 17 6443 10322
addS 17 0
law 10324
subst 10319 4735 167 10323 10325
refl 4731
law 10327
subst 10318 4731 167 10326 10328
subst 10317 4731 4660 10270 10329
refl 168
law 10331
subst 10316 167 4660 10330 10332
subst 10253 4684 10254 10315 10333
subst 10253 10254 10255 10304 10334
subst 10251 25 5 10252 10335
mp 169 10249 10336
intro 10337
mp 1782 1203 10338
intro 10339
gen 10340
mp 106 1203 10341
intro 10342
dne 10343
intro 10344
gen 10345
gen 10346
mp 175 10248 10347
intro 10348
spec 129 1 1203
+ 112 5
= 10351 18
= 7547 112
= 7203 111
imp 10353 10354
= 7210 8
= 3955 5
imp 10356 10357
all 10358
spec 40 112 1203
spec 10359 17 10360
spec 10355 5 10361
+ 7203 17
= 10363 1
+ 1 623
+ 132 5
= 1 10366
= 10366 1
+ 561 5
= 10369 1
+ 5 6653
spec 4677 1 4678
spec 32 111 10372
+ 17 7203
= 10374 25
refl 4675
law 10376
subst 10375 112 6653 10011 10377
+ 17 127
= 7101 10379
spec 4781 111 4782
spec 10380 1 10381
subst 10370 4675 10371 10378 10382
subst 10370 10371 10365 10373 10383
= 10366 13
refl 158
law 10386
subst 10385 134 623 6946 10387
subst 10368 7092 10365 10384 10388
subst 10367 158 10365 10389 10387
+ 6653 5
+ 6997 17
= 10392 1
+ 1 134
+ 5 132
= 10395 8
refl 10394
law 10397
subst 10396 134 623 6946 10398
+ 6997 1
= 10400 7530
spec 22 111 10275
spec 10401 5 10402
subst 10393 10394 10365 10399 10403
= 10363 42
refl 10351
law 10406
subst 10405 112 6653 10011 10407
subst 10364 10391 10365 10404 10408
subst 10364 10365 158 10390 10409
subst 10364 158 18 1203 10410
mp 10352 10362 10411
mp 113 10350 10412
intro 10413
mp 131 1203 10414
intro 10415
gen 10416
mp 161 1203 10417
intro 10418
dne 10419
intro 10420
gen 10421
gen 10422
gen 10423
mp 166 10349 10424
intro 10425
= 2870 145
imp 10427 83
all 10428
imp 10429 83
= 2882 2709
imp 10431 83
all 10432
imp 10433 83
+ 2777 444
+ 2709 10435
= 10436 145
spec 10432 10435 1203
+ 2782 64
+ 2728 10439
= 10440 7441
= 1 7219
refl 7211
law 10443
subst 10442 7211 126 1203 10444
subst 4481 126 7211 10445 8355
* 7219 5
+ 2782 10447
+ 2728 10448
* 7219 1
= 10449 10450
= 1 7203
refl 112
law 10453
subst 10452 112 17 1203 10454
subst 307 17 112 10455 1887
= 10449 1
* 111 471
+ 2777 10458
+ 7514 10459
+ 64 10460
* 7211 112
* 7219 7203
= 1 10463
= 10463 1
* 7004 6653
+ 17 728
* 10467 6997
= 10468 1
+ 64 2777
+ 7514 10458
+ 10470 10471
+ 1856 2782
* 126 728
+ 7520 10474
+ 10473 10475
= 10476 1
+ 2777 10471
+ 64 10478
+ 2782 10475
+ 1856 10480
+ 1856 1
= 10481 10482
+ 2782 7525
+ 7520 2783
= 10484 10485
+ 10458 8
+ 10458 1
+ 5 10488
= 10487 10489
all 10490
spec 34 2777 1203
spec 10491 7514 10492
spec 10486 10458 10493
refl 10479
law 10495
subst 10483 10478 10460 10494 10496
+ 10473 1
+ 1856 2783
= 10498 10499
* 17 111
+ 10501 5
+ 10502 1
+ 10501 8
= 10503 10504
all 10505
spec 23 64 1203
spec 10506 2777 10507
spec 10500 10471 10508
subst 10477 10479 10461 10497 10509
* 5 6653
* 471 6653
+ 10511 10512
* 17 6997
* 728 6997
+ 10514 10515
= 10516 1
+ 10470 10512
+ 10473 10515
= 10519 10498
= 10515 1
+ 565 2709
+ 729 2728
= 10523 1
+ 7514 2709
+ 7520 2728
= 10526 7525
spec 7557 111 7558
refl 10525
law 10529
subst 10527 2709 10458 10528 10530
+ 1 2728
= 10523 10532
refl 10522
law 10534
subst 10533 565 7514 7559 10535
subst 10524 10525 10471 10531 10536
* 728 8
+ 729 731
= 10538 10539
spec 9229 1 9230
spec 10540 111 10541
subst 10521 10522 10471 10537 10542
refl 10518
law 10544
subst 10520 10512 10471 10543 10545
+ 1 10515
= 10516 10547
= 10514 1
+ 59 2777
+ 69 2782
= 10551 2784
refl 10550
law 10553
subst 10552 59 64 1862 10554
* 111 8
+ 147 309
= 10556 10557
all 10558
spec 74 5 1203
spec 10559 1 10560
spec 72 111 10561
subst 10549 10550 10470 10555 10562
refl 10513
law 10564
subst 10548 10511 10470 10563 10565
subst 10517 10518 10472 10546 10566
* 10467 1
+ 70 731
= 10568 10569
* 134 1
+ 309 59
= 10571 10572
all 10573
spec 80 5 1203
spec 10574 471 10575
spec 10570 6653 10576
subst 10469 10513 10472 10567 10577
subst 10469 10472 10461 10510 10578
* 7004 112
* 10467 7203
= 10581 10568
refl 10580
law 10583
subst 10582 112 6653 10011 10584
* 1 7203
= 10463 10586
spec 6726 5 6727
refl 10462
law 10589
subst 10587 7211 7004 10588 10590
subst 10465 10580 10466 10585 10591
subst 10465 10466 10461 10579 10592
subst 10464 10462 10461 10593 10590
+ 7514 2777
+ 64 10595
+ 10458 10596
+ 7520 2782
+ 1856 10598
+ 10474 10599
= 10600 1
+ 10458 10595
+ 64 10602
+ 10474 10598
+ 1856 10604
= 10605 10482
= 10604 1
+ 10458 2777
+ 7514 10608
+ 10474 2782
+ 7520 10610
= 10611 7525
+ 10474 1
+ 1 10474
= 10613 10614
spec 15 10458 1203
spec 10615 2777 10616
refl 10609
law 10618
subst 10612 10608 10459 10617 10619
+ 10474 7525
+ 7520 10613
= 10621 10622
* 471 2897
+ 10624 8
+ 10624 1
+ 5 10626
= 10625 10627
all 10628
spec 34 10458 1203
spec 10629 7514 10630
spec 10623 2777 10631
subst 10607 10609 10460 10620 10632
refl 10603
law 10634
subst 10606 10602 10460 10633 10635
+ 10474 10482
+ 1856 10613
= 10637 10638
spec 10629 64 10630
spec 10639 10595 10640
subst 10601 10603 10461 10636 10641
* 7211 1
+ 2777 10643
+ 10458 10644
+ 10474 10448
= 10646 10613
= 10448 1
+ 64 7514
+ 2777 10649
+ 1856 7520
+ 2782 10651
= 10652 1
+ 2777 7514
+ 64 10654
+ 2782 7520
+ 1856 10656
= 10657 10482
spec 2785 7514 2786
refl 10655
law 10660
subst 10658 10654 10595 10659 10661
+ 2782 10482
= 10663 10499
spec 10491 64 10492
spec 10664 7514 10665
subst 10653 10655 10596 10662 10666
= 10448 2783
= 10447 1
* 7004 1
* 10467 5
= 10671 1
+ 59 565
+ 69 729
= 10674 1
+ 64 565
+ 1856 729
= 10677 10482
refl 10676
law 10679
subst 10678 565 7514 7559 10680
= 10674 9198
refl 10673
law 10683
subst 10682 59 64 1862 10684
subst 10675 10676 10649 10681 10685
spec 10570 1 10576
subst 10672 10673 10649 10686 10687
= 10447 64
refl 10643
law 10690
subst 10689 7211 7004 10588 10691
subst 10669 10670 10649 10688 10692
refl 10644
law 10694
subst 10668 10643 10649 10693 10695
subst 10648 10650 10596 10667 10696
refl 10645
law 10698
subst 10647 10644 10596 10697 10699
+ 1 10448
= 10449 10701
+ 2709 10644
refl 10703
law 10704
subst 10702 2709 10458 10528 10705
subst 10457 10645 10597 10700 10706
subst 10457 10597 10461 10642 10707
subst 10457 10461 10462 10594 10708
subst 10451 112 17 10456 10709
subst 10441 7211 126 10446 10710
mp 10437 10438 10711
intro 10712
mp 10434 1203 10713
intro 10714
gen 10715
mp 115 1203 10716
intro 10717
dne 10718
mp 10430 1203 10719
intro 10720
gen 10721
mp 130 1203 10722
intro 10723
dne 10724
intro 10725
intro 10726
gen 10727
gen 10728
gen 10729
gen 10730
mp 157 10426 10731
intro 10732
+ 471 111
+ 10734 1
= 10735 132
imp 10736 83
all 10737
imp 10738 83
+ 728 126
+ 10740 1
= 10741 10734
imp 10742 83
all 10743
imp 10744 83
+ 10734 8
= 10746 132
spec 10743 8 1203
+ 10740 18
= 10749 6653
= 10749 7220
= 10749 1
+ 5 7479
+ 1 10753
+ 7211 112
+ 7219 7203
= 1 10756
= 10756 1
+ 7004 6653
+ 10467 6997
= 10760 1
+ 1 7479
+ 5 10762
spec 32 7479 10372
+ 471 6653
+ 5 10765
+ 728 6997
+ 17 10767
= 10768 25
= 10767 1
+ 1 10734
+ 5 10740
= 10772 8
spec 6726 111 6727
refl 10771
law 10775
subst 10773 10734 7479 10774 10776
+ 2897 8
+ 5 6856
= 10778 10779
all 10780
spec 34 471 1203
spec 10781 1 10782
spec 6610 111 10783
subst 10770 10771 10762 10777 10784
refl 10766
law 10786
subst 10769 10765 10762 10785 10787
+ 10467 1
+ 17 2133
= 10789 10790
spec 4781 471 4782
spec 10791 6653 10792
subst 10761 10766 10763 10788 10793
subst 10761 10763 10754 10764 10794
+ 7004 112
+ 10467 7203
= 10797 10789
refl 10796
law 10799
subst 10798 112 6653 10011 10800
+ 1 7203
= 10756 10802
refl 10755
law 10804
subst 10803 7211 7004 10588 10805
subst 10758 10796 10759 10801 10806
subst 10758 10759 10754 10795 10807
subst 10757 10755 10754 10808 10805
+ 7479 13
+ 7489 7072
= 10811 1
+ 1 7004
+ 111 10813
+ 5 10467
+ 126 10815
= 10816 1
+ 111 7004
+ 1 10818
+ 126 10467
+ 5 10820
= 10821 8
+ 126 25
= 10823 10379
spec 10021 5 10022
spec 10824 471 10825
refl 10819
law 10827
subst 10822 10818 10753 10826 10828
spec 10021 1 10022
spec 7531 7004 10830
subst 10817 10819 10754 10829 10831
+ 471 13
+ 111 10833
+ 728 7072
+ 126 10835
= 10836 127
= 10835 1
+ 1 7211
+ 5 7219
= 10840 8
refl 10839
law 10842
subst 10841 7211 7004 10588 10843
spec 6610 5 10783
subst 10838 10839 10813 10844 10845
refl 10834
law 10847
subst 10837 10833 10813 10846 10848
+ 7489 1
+ 126 2133
= 10850 10851
= 8985 10018
all 10853
spec 23 111 1203
spec 10854 471 10855
spec 10852 13 10856
subst 10812 10834 10814 10849 10857
subst 10812 10814 10754 10832 10858
+ 7479 8
+ 7489 18
= 10861 10850
refl 10860
law 10863
subst 10862 8 13 8940 10864
+ 1 18
= 10749 10866
refl 10746
law 10868
subst 10867 10734 7479 10774 10869
subst 10752 10860 10810 10865 10870
subst 10752 10810 10754 10859 10871
subst 10752 10754 10755 10809 10872
subst 10751 112 17 10456 10873
subst 10750 7211 126 10446 10874
mp 10747 10748 10875
intro 10876
mp 10745 1203 10877
intro 10878
gen 10879
mp 115 1203 10880
intro 10881
dne 10882
mp 10739 1203 10883
intro 10884
gen 10885
mp 130 1203 10886
intro 10887
dne 10888
intro 10889
intro 10890
gen 10891
gen 10892
gen 10893
gen 10894
mp 144 10733 10895
intro 10896
= 7529 17
spec 2017 8 1203
+ 471 18
= 10900 1
= 10900 13
= 1 3955
refl 7203
law 10904
subst 10903 7203 111 1203 10905
refl 111
law 10907
subst 4197 111 7203 10906 10908
+ 1 6997
+ 3955 5
= 1 10911
= 10911 1
+ 7113 5
= 10914 1
+ 5 2960
spec 32 126 10372
+ 17 7211
= 10918 25
spec 6599 1 6600
refl 7530
law 10921
subst 10919 127 2960 10920 10922
+ 17 2015
= 7114 10924
spec 4781 126 4782
spec 10925 1 10926
subst 10915 7530 10916 10923 10927
subst 10915 10916 10910 10917 10928
= 10911 13
spec 6599 5 6600
refl 7547
law 10932
subst 10930 7203 6997 10931 10933
subst 10913 10400 10910 10929 10934
subst 10912 7547 10910 10935 10933
+ 126 13
+ 471 7072
= 10938 1
+ 5 3955
= 10940 8
refl 10802
law 10942
subst 10941 7203 6997 10931 10943
spec 6611 1 6612
spec 10020 5 10945
subst 10939 10802 10910 10944 10946
= 10900 2015
refl 7529
law 10949
subst 10948 8 13 8940 10950
subst 10901 10937 10910 10947 10951
subst 10901 10910 7547 10936 10952
subst 10902 7203 111 10909 10953
subst 10901 112 17 10456 10954
mp 10898 10899 10955
intro 10956
mp 2019 1203 10957
intro 10958
gen 10959
mp 115 1203 10960
intro 10961
dne 10962
mp 3593 1203 10963
intro 10964
gen 10965
mp 115 1203 10966
intro 10967
dne 10968
intro 10969
intro 10970
gen 10971
gen 10972
gen 10973
mp 125 10897 10974
intro 10975
spec 105 0 1203
= 4734 1
subst 10978 5 1 1203 4738
mp 4369 10977 10979
intro 10980
intro 10981
gen 10982
gen 10983
mp 110 10976 10984
intro 10985
= 1263 192
spec 99 51 1203
= 1 6
subst 10989 192 215 2636 10166
subst 2612 215 192 10990 2609
mp 10987 10988 10991
intro 10992
gen 10993
mp 102 10986 10994
intro 10995
spec 94 1 1203
mp 3 10997 8040
intro 10998
gen 10999
mp 97 10996 11000
intro 11001
= 1339 1
spec 89 0 1203
mp 11003 11004 2618
intro 11005
gen 11006
mp 92 11002 11007
intro 11008
= 1270 0
spec 84 0 1203
mul0 1
law 11012
mp 11010 11011 11013
intro 11014
gen 11015
mp 87 11009 11016
intro 11017
* 596 5
= 11019 1
* 1 18
* 5 596
= 11022 1
+ 1859 64
+ 2777 1856
= 11025 1
+ 70 64
+ 147 1856
= 11028 7705
spec 66 1 1203
spec 65 5 11030
refl 11027
law 11032
subst 11029 64 59 11031 11033
+ 1 1856
= 11025 11035
spec 65 17 11030
refl 11024
law 11038
subst 11036 1859 70 11037 11039
subst 11026 11027 77 11034 11040
* 5 112
+ 2777 59
= 11042 11043
spec 73 17 3299
spec 11044 5 11045
subst 11023 11024 77 11041 11046
* 596 1
* 1 596
= 11048 11049
spec 66 18 1203
spec 11050 1 11051
subst 11020 11021 77 11047 11052
gen 11053
gen 11054
gen 11055
mp 81 11018 11056
intro 11057
* 17 10189
* 17 192
+ 69 11060
= 11059 11061
imp 72 11062
all 11063
* 5 1339
+ 59 5733
= 11065 11066
ind 72
* 17 2614
= 11069 1
= 69 1
+ 59 0
+ 69 0
= 11073 250
= 1 5737
refl 5733
law 11076
subst 11075 5733 0 5742 11077
refl 11072
law 11079
subst 11074 0 5733 11078 11080
= 1 11073
add0 59
law 11083
subst 11082 11072 59 11084 11080
subst 11071 11072 11066 11081 11085
= 11069 70
refl 11065
law 11088
subst 11087 1339 1 2618 11089
subst 11070 59 11066 11086 11090
mp 11067 11068 11091
* 111 10203
= 11093 1
* 17 9
s 18
* 111 11096
= 11097 1
+ 68 17
* 111 18
+ 11100 111
= 11101 1
+ 71 17
+ 275 147
+ 11104 111
= 11105 1
+ 70 17
+ 69 11107
+ 147 111
+ 275 11109
= 11110 276
* 111 6
= 1 11112
mulS 17 1
law 11114
refl 11060
law 11116
subst 11113 11060 11107 11115 11117
refl 11108
law 11119
subst 11111 11107 11060 11118 11120
+ 11104 1
+ 275 7705
= 11122 11123
+ 8084 1
+ 497 8
= 11125 11126
all 11127
spec 23 69 1203
spec 11128 70 11129
spec 11124 17 11130
subst 11106 11108 11061 11121 11131
= 11101 6653
refl 11099
law 11134
subst 11133 68 71 1203 11135
subst 11102 11103 11061 11132 11136
mulS 17 8
law 11138
subst 11098 11099 11061 11137 11139
= 11093 309
addS 5 1
law 11142
refl 11059
law 11144
subst 11141 10189 9 11143 11145
subst 11094 11095 11061 11140 11146
intro 11147
gen 11148
mp 11064 11092 11149
gen 11150
gen 11151
mp 75 11058 11152
intro 11153
* 5 192
* 192 5
= 11155 11156
imp 65 11157
all 11158
= 1270 48
ind 65
= 5733 1
subst 2442 48 0 2441 2444
subst 11162 0 48 11163 11013
mp 11160 11161 11164
* 17 6
= 11166 1
+ 59 5
+ 69 17
= 11169 1
+ 64 5
* 6 17
= 1 11172
spec 62 1 1203
spec 61 5 11174
refl 11156
law 11176
subst 11173 11156 11171 11175 11177
= 11169 42
refl 11168
law 11180
subst 11179 59 64 1203 11181
subst 11170 11171 11156 11178 11182
mulS 5 1
law 11184
subst 11167 11168 11156 11183 11185
intro 11186
gen 11187
mp 11159 11165 11188
gen 11189
mp 67 11154 11190
intro 11191
* 6 192
+ 11155 192
= 11193 11194
imp 61 11195
all 11196
+ 1270 0
= 9789 11198
ind 61
= 9793 1
= 1 5734
add0 1270
law 11203
refl 11198
law 11205
subst 11202 11198 1270 11204 11206
= 1 5733
refl 1270
law 11209
subst 11208 1270 0 11013 11210
subst 1843 1270 11198 11207 11211
subst 11201 0 11198 11212 9797
mp 11199 11200 11213
* 167 6
= 11215 1
+ 8247 167
= 11217 1
+ 60 6
+ 69 5
+ 11220 167
= 11221 1
+ 60 5
s 11223
+ 11220 17
s 11225
= 11226 1
+ 11168 1
s 11228
+ 11169 5
s 11230
= 11231 1
+ 11168 192
+ 11169 6
= 11234 10191
= 1 11166
refl 11155
law 11237
subst 11236 11155 11168 11185 11238
refl 11233
law 11240
subst 11235 11168 11155 11239 11241
= 1 11234
addS 11168 1
law 11244
subst 11243 11233 11229 11245 11241
subst 11232 11233 11194 11242 11246
= 11226 192
+ 11220 1
+ 250 5
= 11249 11250
+ 8038 1
+ 276 5
= 11252 11253
all 11254
spec 29 59 1203
spec 11255 1 11256
spec 11251 5 11257
refl 11224
law 11259
subst 11248 11223 11228 11258 11260
subst 11227 11229 11194 11247 11261
addS 60 5
law 11263
subst 11222 11224 11194 11262 11264
= 11217 10195
subst 11266 58 60 1203 9916
subst 11218 11219 11194 11265 11267
mulS 6 1
law 11269
subst 11216 9914 11194 11268 11270
intro 11271
gen 11272
mp 11197 11214 11273
gen 11274
mp 63 11192 11275
intro 11276
* 51 192
= 11278 192
imp 56 11279
all 11280
* 51 0
= 11282 0
ind 56
mul0 51
law 11285
mp 11283 11284 11286
* 51 6
= 11288 1
+ 55 51
+ 1395 51
= 11291 1
+ 55 0
s 11293
+ 1395 0
s 11295
= 11296 1
subst 2628 55 1 1203 2631
= 11296 192
add0 55
law 11300
refl 11294
law 11302
subst 11299 11293 55 11301 11303
subst 11297 2597 192 11298 11304
addS 55 0
law 11306
subst 11292 11294 192 11305 11307
mulS 51 1
law 11309
subst 11289 11290 192 11308 11310
intro 11311
gen 11312
mp 11281 11287 11313
mp 57 11277 11314
intro 11315
= 3288 1
+ 1270 1
+ 5733 5
= 11319 1
= 11319 13
refl 11318
law 11322
subst 11321 1270 0 11013 11323
subst 11320 2 1 8040 11324
mulS 1 0
law 11326
subst 11317 11318 1 11325 11327
gen 11328
mp 54 11316 11329
intro 11330
* 0 192
= 11332 0
imp 49 11333
all 11334
= 960 0
ind 49
mp 11336 11337 3445
* 0 6
= 11339 1
+ 48 0
+ 675 0
= 11342 1
add0 48
law 11344
subst 11343 48 0 1203 11345
mulS 0 1
law 11347
subst 11340 11341 0 11346 11348
intro 11349
gen 11350
mp 11335 11338 11351
mp 50 11331 11352
intro 11353
= 112 25
imp 11355 5769
= 127 8
imp 11357 5844
all 11358
spec 40 17 1203
spec 11359 5 11360
spec 11356 1 11361
= 623 1
spec 14 5 2608
subst 11363 13 8 11364 1203
subst 7242 42 8 11365 6656
mp 36 11362 11366
intro 11367
gen 11368
gen 11369
gen 11370
mp 47 11354 11371
intro 11372
+ 17 192
= 11374 10189
imp 11375 37
imp 38 11376
all 11377
= 2614 1339
imp 11379 103
ind 38
subst 10978 1339 1 2618 1203
subst 513 2614 1 11382 7356
intro 11383
mp 11380 11381 11384
= 10255 9
inj 25 8
law 11387
+ 111 6
= 11389 1
subst 11390 10189 9 11143 1203
= 1 11389
addS 17 1
law 11393
refl 11374
law 11395
subst 11392 11374 10255 11394 11396
subst 10258 11374 9 11391 11397
mp 11386 11388 11398
mp 36 1203 11399
intro 11400
intro 11401
gen 11402
mp 11378 11385 11403
gen 11404
gen 11405
mp 41 11373 11406
intro 11407
+ 111 18
= 11409 1
+ 596 5
= 11411 1
+ 7072 1
+ 17 112
= 613 11414
spec 4781 17 4782
spec 11415 1 11416
= 11411 13
refl 19
law 11419
subst 11418 18 7072 7078 11420
subst 11412 11413 31 11417 11421
= 1 11411
+ 596 1
+ 111 25
= 11424 11425
spec 7549 5 7550
spec 11426 1 11427
subst 11423 19 20 11428 11420
subst 11410 19 31 11422 11429
gen 11430
gen 11431
gen 11432
mp 35 11408 11433
intro 11434
+ 17 13
+ 134 17
= 1 11437
spec 7549 1 7550
spec 4780 5 11439
refl 26
law 11441
subst 11438 26 11436 11440 11442
= 11409 112
refl 20
law 11445
subst 11444 8 13 8940 11446
subst 11410 11436 26 11443 11447
subst 11412 20 26 11448 11428
gen 11449
gen 11450
gen 11451
mp 30 11435 11452
intro 11453
+ 18 192
+ 17 10189
= 11455 11456
imp 21 11457
all 11458
+ 8 0
+ 5 1339
= 11460 11461
ind 21
+ 18 0
= 11464 1
= 18 25
= 1 2614
refl 1339
law 11468
subst 11467 1339 1 2618 11469
subst 11466 1 1339 11470 7358
add0 8
law 11472
subst 11465 8 11461 11471 11473
mp 11462 11463 11474
+ 596 6
= 11476 1
s 19
s 11411
= 11479 1
s 20
s 11409
= 11482 1
+ 17 9
+ 111 11096
= 11485 112
= 1 10203
subst 11487 10189 9 11143 10232
refl 11484
law 11489
subst 11486 9 10189 11488 11490
= 1 11485
addS 17 8
law 11493
subst 11492 11484 11481 11494 11490
subst 11483 11484 11456 11491 11495
= 11479 192
refl 11478
law 11498
subst 11497 19 20 1203 11499
subst 11480 11481 11456 11496 11500
addS 18 1
law 11502
subst 11477 11478 11456 11501 11503
intro 11504
gen 11505
mp 11459 11475 11506
gen 11507
gen 11508
mp 24 11454 11509
intro 11510
+ 192 5
= 10189 11512
imp 14 11513
all 11514
= 1339 2
ind 14
= 1 8975
refl 2
law 11519
subst 11518 2 1 8040 11520
subst 4369 1 2 11521 2618
mp 11516 11517 11522
= 11096 1
s 13
+ 6 17
= 1 11526
spec 11 1 1203
spec 10 5 11528
refl 11512
law 11530
subst 11527 11512 11525 11529 11531
= 11096 192
refl 9
law 11534
subst 11533 8 13 1203 11535
subst 11524 11525 11512 11532 11536
subst 10204 9 11512 11537 11143
intro 11538
gen 11539
mp 11515 11523 11540
gen 11541
mp 16 11511 11542
intro 11543
+ 6 192
s 10189
= 11545 11546
imp 10 11547
all 11548
+ 192 0
= 11550 2613
ind 10
+ 6 0
= 11553 1
subst 10144 1 1339 11470 10166
add0 192
law 11556
subst 11554 192 2613 11555 11557
mp 11551 11552 11558
+ 167 6
= 11560 1
s 7
s 10205
= 11563 1
s 9
s 11096
= 11566 192
refl 11565
law 11568
subst 11567 9 10189 11488 11569
= 11563 192
refl 11562
law 11572
subst 11571 7 9 1203 11573
subst 11564 11565 11546 11570 11574
addS 6 1
law 11576
subst 11561 11562 11546 11575 11577
intro 11578
gen 11579
mp 11549 11559 11580
gen 11581
mp 12 11544 11582
intro 11583
+ 0 192
= 11585 192
imp 3 11586
all 11587
= 3440 0
ind 3
mp 11589 11590 3442
+ 0 6
= 11592 1
s 2
s 8975
= 11595 192
refl 11594
law 11597
subst 11596 2 1 1203 11598
addS 0 1
law 11600
subst 11593 11594 192 11599 11601
intro 11602
gen 11603
mp 11588 11591 11604
mp 4 11584 11605"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 6
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 6
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 13
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 6 result5
    (link Peanis.Theory.pa target part5.rest 6 result6
    (link Peanis.Theory.pa target part6.rest 13 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 3 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((Nat.succ 0) + n1) = n0)) → ((((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → False)) → False) → ((∀ n2 : Nat, ((n1 = (n2 + n2)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (((Nat.succ 0) + n1) = n0)) ∧ ((∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0))) → (n1 = 0))) → (∃ n2 : Nat, (n1 = (n2 + n2)))))))) :=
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
