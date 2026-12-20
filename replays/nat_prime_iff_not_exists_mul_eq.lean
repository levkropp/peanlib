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
s 12
+ 26 3
v n3
= 27 28
imp 29 7
all 30
imp 31 7
s 5
+ 33 3
= 34 28
imp 35 7
all 36
imp 37 7
imp 38 14
imp 39 7
imp 40 7
imp 32 41
imp 42 7
imp 43 7
all 44
imp 45 7
imp 46 7
all 47
imp 48 7
imp 49 7
imp 50 7
imp 10 51
imp 52 7
imp 25 53
imp 53 25
imp 55 7
imp 54 56
imp 57 7
all 58"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
+ 121 17
+ 127 1
+ 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
* 121 17
+ 140 1
* 106 5
= 141 142
imp 143 83
all 144
imp 145 83
imp 102 146
imp 126 147
all 148
all 149
all 150
all 151
= 7 5
imp 153 83
all 154
imp 155 83
imp 156 83
all 157
s 17
+ 159 1
= 160 5
imp 161 83
all 162
imp 163 83
imp 98 83
imp 164 165
all 166
all 167
= 1 0
imp 169 83
s 1
= 5 171
imp 172 83
all 173
imp 174 83
imp 170 175
all 176
imp 165 164
imp 102 178
all 179
all 180
s 51
+ 182 1
= 183 5
imp 184 83
all 185
imp 186 83
= 59 17
imp 188 83
all 189
imp 190 83
= 1 51
imp 192 83
= 1 5
imp 193 194
imp 191 195
all 196
imp 197 83
imp 187 198
imp 199 83
imp 200 83
imp 194 83
imp 202 83
imp 193 203
imp 204 83
imp 205 83
imp 191 206
imp 207 83
imp 208 83
all 209
imp 210 83
imp 201 211
imp 187 212
all 213
= 48 5
imp 215 83
all 216
imp 217 83
imp 218 169
all 219
= 70 5
imp 221 83
all 222
imp 223 83
= 5 0
imp 225 83
imp 170 226
imp 224 227
all 228
all 229
+ 51 1
= 231 5
imp 232 83
all 233
imp 234 83
= 25 69
imp 236 83
all 237
imp 238 83
imp 235 239
all 240
all 241
imp 170 102
imp 224 243
all 244
all 245
= 7 17
imp 247 83
all 248
imp 249 83
imp 250 83
imp 187 251
imp 252 83
imp 253 83
imp 191 254
imp 255 83
imp 256 83
all 257
imp 258 83
imp 201 259
imp 187 260
all 261
s 121
+ 263 1
= 264 106
imp 265 83
all 266
imp 267 83
= 231 17
imp 269 83
all 270
imp 271 83
s 140
+ 273 1
= 274 142
imp 275 83
all 276
imp 277 83
imp 102 278
imp 272 279
imp 268 280
all 281
all 282
all 283
all 284
= 160 106
imp 286 83
all 287
imp 288 83
= 7 106
imp 290 83
all 291
imp 292 83
imp 293 189
imp 294 83
imp 295 83
imp 289 296
imp 297 83
imp 298 83
all 299
imp 300 83
imp 301 83
all 302
imp 303 83
imp 201 304
imp 304 201
imp 306 83
imp 305 307
imp 308 83
imp 187 309
all 310
imp 304 83
imp 312 83
imp 187 313
imp 314 83
imp 315 200
imp 200 315
hyp
mp 187 318 318
intro 319
intro 320
mp 199 318 321
intro 322
dne 323
mp 187 318 324
spec 310 1 318
mp 187 326 324
mp 306 318 318
intro 328
intro 329
mp 308 327 330
intro 331
dne 332
mp 304 333 318
mp 200 334 318
intro 335
mp 312 325 336
intro 337
intro 338
mp 317 318 339
mp 187 326 318
mp 305 318 318
intro 342
intro 343
mp 308 341 344
intro 345
dne 346
mp 201 347 318
mp 304 318 348
intro 349
dne 350
intro 351
mp 312 318 318
intro 353
intro 354
mp 314 318 355
intro 356
dne 357
mp 312 352 358
intro 359
mp 314 318 321
intro 361
dne 362
mp 187 360 363
intro 364
mp 315 365 318
intro 366
mp 316 340 367
intro 368
gen 369
intro 370
spec 261 1 318
mp 187 372 318
mp 201 373 318
= 160 121
imp 375 83
all 376
imp 377 83
= 7 121
imp 379 83
all 380
imp 381 83
= 59 106
imp 383 83
imp 382 384
imp 385 83
imp 386 83
imp 378 387
imp 388 83
imp 389 83
all 390
imp 391 83
imp 392 83
all 393
imp 394 83
v n5
= 160 396
imp 397 83
all 398
imp 399 83
= 7 396
imp 401 83
all 402
imp 403 83
= 59 121
imp 405 83
imp 404 406
imp 407 83
imp 408 83
imp 400 409
imp 410 83
imp 411 83
all 412
imp 413 83
imp 414 83
all 415
imp 416 83
s 106
+ 418 1
= 419 121
imp 420 83
all 421
imp 422 83
= 70 106
imp 424 83
imp 382 425
imp 426 83
imp 427 83
imp 423 428
imp 429 83
imp 430 83
all 431
imp 432 83
spec 415 5 318
spec 431 1 318
mp 289 318 318
* 51 5
s 437
+ 438 1
= 439 106
imp 440 83
all 441
imp 442 83
= 7 438
imp 444 83
all 445
imp 446 83
* 51 17
s 448
= 160 449
imp 450 83
all 451
imp 452 83
+ 449 1
= 454 5
imp 455 83
all 456
imp 457 83
imp 458 164
imp 453 459
= 419 17
imp 461 83
all 462
imp 463 83
= 419 5
imp 465 83
all 466
imp 467 83
imp 102 468
imp 464 469
all 470
s 55
spec 119 171 318
spec 471 472 473
spec 460 17 474
= 171 472
= 6 1
imp 477 164
spec 104 171 318
spec 478 472 479
= 1 438
= 438 1
+ 1 51
spec 15 1 318
spec 14 51 484
+ 5 51
= 1 486
= 486 1
+ 1 0
s 489
+ 5 0
s 491
= 492 171
add0 1
law 494
refl 490
law 496
subst 493 489 1 495 497
addS 1 0
law 499
subst 488 490 171 498 500
refl 483
law 502
subst 487 483 171 501 503
= 438 171
spec 56 1 318
refl 472
law 507
subst 505 55 1 506 508
subst 482 171 483 504 509
subst 482 483 231 485 510
subst 481 472 231 511 508
subst 477 483 231 485 504
subst 477 231 472 512 513
mp 476 480 514
mp 447 475 515
+ 69 1
= 517 106
imp 518 83
all 519
imp 520 83
= 439 69
imp 522 83
all 523
imp 524 83
* 106 17
= 454 526
imp 527 83
all 528
imp 529 83
+ 526 1
= 531 5
imp 532 83
all 533
imp 534 83
imp 535 458
imp 530 536
* 51 106
s 538
+ 539 1
= 540 17
imp 541 83
all 542
imp 543 83
= 540 5
imp 545 83
all 546
imp 547 83
imp 102 548
imp 544 549
all 550
spec 119 472 318
spec 551 59 552
spec 537 17 553
= 183 17
imp 555 83
all 556
imp 557 83
= 183 106
imp 559 83
all 560
imp 561 83
= 454 142
imp 563 83
all 564
imp 565 83
imp 102 566
imp 272 567
imp 562 568
= 183 121
imp 570 83
all 571
imp 572 83
* 121 5
= 454 574
imp 575 83
all 576
imp 577 83
imp 102 578
imp 272 579
imp 573 580
all 581
all 569
all 583
spec 284 51 318
spec 584 5 585
spec 582 1 586
spec 569 1 587
mp 558 588 318
= 0 1
imp 590 83
imp 591 235
imp 91 592
spec 180 0 318
spec 593 1 594
spec 91 1 318
mp 91 595 596
= 17 0
imp 598 83
all 384
imp 600 83
spec 229 1 318
spec 228 17 602
= 64 17
spec 384 5 318
* 5 17
= 606 1
= 1 69
* 1 17
= 70 609
spec 66 5 318
spec 610 1 611
refl 59
law 613
subst 608 59 64 612 614
subst 607 59 17 318 615
mp 604 605 616
intro 617
mp 601 603 618
= 0 17
= 231 106
imp 621 83
all 622
imp 623 83
imp 235 591
spec 167 0 318
spec 625 17 626
= 231 182
imp 628 83
all 629
imp 630 83
imp 187 235
imp 631 632
imp 102 235
imp 272 634
all 635
spec 119 51 318
spec 636 182 637
spec 633 17 638
spec 96 51 318
mp 631 639 640
mp 562 641 318
mp 624 627 642
= 1 106
refl 17
law 645
subst 644 17 0 318 646
mp 620 643 647
intro 648
mp 599 619 649
refl 0
law 651
subst 169 0 1 318 652
mp 169 650 653
intro 654
mp 591 597 655
mp 235 589 656
spec 86 1 318
mp 86 657 658
mp 525 554 659
= 69 1
imp 661 535
spec 104 59 318
spec 662 17 663
mp 188 664 318
mp 521 660 665
mp 443 516 666
mp 293 318 667
mp 188 668 318
intro 669
mp 295 436 670
intro 671
mp 298 435 672
intro 673
mp 433 434 674
intro 675
mp 417 318 676
intro 677
gen 678
mp 190 318 679
intro 680
dne 681
intro 682
mp 250 318 318
intro 684
intro 685
mp 252 318 686
intro 687
dne 688
mp 250 683 689
intro 690
mp 252 318 321
intro 692
dne 693
mp 187 691 694
intro 695
mp 253 318 318
intro 697
intro 698
mp 255 318 699
intro 700
dne 701
mp 253 696 702
intro 703
mp 191 318 318
intro 705
intro 706
mp 255 318 707
intro 708
dne 709
mp 191 704 710
intro 711
mp 256 712 318
mp 395 318 713
intro 714
gen 715
mp 258 374 716
intro 717
dne 718
intro 719
mp 305 318 720
= 1 17
imp 193 722
imp 601 723
all 724
imp 725 83
imp 558 726
imp 727 83
imp 728 83
all 406
imp 730 83
imp 193 644
imp 731 732
all 733
imp 734 83
imp 562 735
imp 736 83
imp 737 83
spec 167 1 318
spec 166 17 739
mp 293 740 318
= 64 5
= 5 17
= 17 1
imp 744 83
imp 468 745
spec 167 5 318
spec 746 17 747
mp 289 748 318
= 5 51
imp 750 83
all 425
imp 752 83
mp 734 318 318
intro 754
intro 755
mp 736 318 756
intro 757
dne 758
spec 733 5 759
spec 425 1 318
mp 188 761 318
intro 762
mp 753 760 763
mp 751 764 318
mp 743 749 765
intro 766
dne 767
refl 5
law 769
subst 722 5 51 768 770
subst 742 51 5 771 506
subst 608 59 1 772 614
subst 98 59 17 318 773
mp 722 741 774
intro 775
intro 776
mp 188 318 318
intro 778
intro 779
mp 294 318 780
intro 781
dne 782
mp 188 777 783
intro 784
mp 293 318 318
intro 786
intro 787
mp 294 318 788
intro 789
dne 790
mp 293 785 791
intro 792
mp 295 318 318
intro 794
intro 795
mp 297 318 796
intro 797
dne 798
mp 295 793 799
intro 800
intro 436
intro 802
mp 297 318 803
intro 804
dne 805
mp 289 801 806
intro 807
mp 298 808 318
mp 738 318 809
intro 810
gen 811
mp 300 318 812
intro 813
dne 814
mp 729 318 815
intro 816
gen 817
mp 303 318 818
intro 819
dne 820
intro 821
mp 306 721 822
intro 823
intro 824
gen 825
mp 311 371 826
intro 827
* 263 17
+ 829 1
= 830 142
imp 831 83
all 832
imp 833 83
= 274 829
imp 835 83
all 836
imp 837 83
* 396 106
s 839
+ 840 1
s 396
* 842 106
= 841 843
imp 844 83
all 845
imp 846 83
+ 843 1
= 848 5
imp 849 83
all 850
imp 851 83
= 841 5
imp 853 83
all 854
imp 855 83
imp 852 856
imp 847 857
v n6
* 859 121
s 860
+ 861 1
= 862 17
imp 863 83
all 864
imp 865 83
= 862 5
imp 867 83
all 868
imp 869 83
imp 102 870
imp 866 871
all 872
* 418 5
s 142
spec 119 875 318
spec 873 874 876
spec 858 70 877
+ 140 51
+ 879 1
= 880 829
imp 881 83
all 882
imp 883 83
= 274 879
imp 885 83
all 886
imp 887 83
+ 839 51
= 841 889
imp 890 83
all 891
imp 892 83
+ 889 1
= 894 5
imp 895 83
all 896
imp 897 83
imp 898 856
imp 893 899
+ 142 51
spec 873 901 876
spec 900 874 902
= 875 901
= 273 1
imp 905 856
spec 104 875 318
spec 906 901 907
* 5 106
+ 51 909
= 1 879
= 879 1
+ 909 51
* 17 121
+ 914 1
+ 1 914
= 915 916
spec 15 909 318
spec 917 51 918
= 879 483
* 121 1
* 1 121
= 921 922
spec 66 106 318
spec 923 5 924
refl 901
law 926
subst 920 142 909 925 927
subst 912 913 910 919 928
subst 911 901 910 929 927
s 909
+ 914 51
= 1 932
= 932 1
+ 909 0
s 935
+ 914 0
s 937
= 938 171
add0 909
law 940
refl 936
law 942
subst 939 935 909 941 943
addS 909 0
law 945
subst 934 936 931 944 946
refl 913
law 948
subst 933 913 931 947 949
= 273 171
refl 875
law 952
subst 951 142 909 925 953
subst 905 931 913 950 954
subst 905 913 910 919 955
subst 905 910 901 930 956
mp 904 908 957
mp 888 903 958
+ 140 17
+ 960 1
= 961 829
imp 962 83
all 963
imp 964 83
= 880 960
imp 966 83
all 967
imp 968 83
+ 839 106
= 894 970
imp 971 83
all 972
imp 973 83
+ 970 1
= 975 5
imp 976 83
all 977
imp 978 83
imp 979 898
imp 974 980
+ 860 51
+ 982 1
= 983 17
imp 984 83
all 985
imp 986 83
= 983 5
imp 988 83
all 989
imp 990 83
imp 102 991
imp 987 992
all 993
+ 142 5
spec 119 901 318
spec 994 995 996
spec 981 874 997
= 141 140
imp 999 83
all 1000
imp 1001 83
+ 839 1
= 1003 839
imp 1004 83
all 1005
imp 1006 83
+ 839 5
= 894 1008
imp 1009 83
all 1010
imp 1011 83
imp 235 1012
imp 1007 1013
+ 860 1
= 1015 860
imp 1016 83
all 1017
imp 1018 83
+ 860 17
+ 1020 1
+ 860 5
= 1021 1022
imp 1023 83
all 1024
imp 1025 83
imp 102 1026
imp 1019 1027
all 1028
v n7
* 1030 396
+ 1031 1
= 1032 106
imp 1033 83
all 1034
imp 1035 83
+ 1031 17
+ 1037 1
= 1038 129
imp 1039 83
all 1040
imp 1041 83
imp 102 1042
imp 1036 1043
all 1044
all 1045
spec 138 142 318
spec 1046 142 1047
spec 1029 51 1048
spec 1014 5 1049
spec 86 142 318
mp 1002 1050 1051
mp 272 1052 318
mp 969 998 1053
= 995 874
= 960 1
imp 1056 979
spec 104 995 318
spec 1057 874 1058
+ 5 909
= 1 829
= 829 1
+ 51 106
* 1063 5
+ 51 121
* 1065 17
= 1066 1
+ 437 142
+ 448 140
= 1069 1
+ 5 142
+ 17 140
= 1072 25
refl 1071
law 1074
subst 1073 142 909 925 1075
+ 1 140
= 1069 1077
spec 56 5 318
refl 1068
law 1080
subst 1078 437 5 1079 1081
subst 1070 1071 1060 1076 1082
* 1065 1
+ 55 921
= 1084 1085
+ 51 5
* 1087 1
+ 55 59
= 1088 1089
all 1090
spec 80 51 318
spec 1091 106 1092
spec 1086 5 1093
subst 1067 1068 1060 1083 1094
= 829 609
= 263 1
+ 106 51
+ 1 121
= 122 1099
spec 15 106 318
spec 1100 51 1101
+ 121 51
= 1 1103
= 1103 1
+ 106 0
s 1106
+ 121 0
s 1108
= 1109 171
add0 106
law 1111
refl 1107
law 1113
subst 1110 1106 106 1112 1114
addS 106 0
law 1116
subst 1105 1107 418 1115 1117
refl 1098
law 1119
subst 1104 1098 418 1118 1120
subst 1097 1098 1063 1102 1121
refl 874
law 1123
subst 1096 418 1063 1122 1124
subst 1062 1064 1060 1095 1125
subst 1061 874 1060 1126 1124
+ 909 5
spec 917 5 918
= 960 42
refl 995
law 1131
subst 1130 142 909 925 1132
subst 1056 1128 1060 1129 1133
subst 1056 1060 874 1127 1134
mp 1055 1059 1135
mp 965 1054 1136
mp 884 959 1137
mp 838 878 1138
+ 842 1
= 1140 121
imp 1141 83
all 1142
imp 1143 83
= 848 574
imp 1145 83
all 1146
imp 1147 83
imp 115 1148
imp 1144 1149
s 859
+ 1151 1
= 1152 396
imp 1153 83
all 1154
imp 1155 83
* 1151 17
+ 1157 1
* 396 5
= 1158 1159
imp 1160 83
all 1161
imp 1162 83
imp 102 1163
imp 1156 1164
all 1165
s 1030
+ 1167 1
= 1168 106
imp 1169 83
all 1170
imp 1171 83
* 1167 17
+ 1173 1
= 1174 142
imp 1175 83
all 1176
imp 1177 83
imp 102 1178
imp 1172 1179
all 1180
all 1181
spec 151 418 318
spec 1182 17 1183
spec 1166 5 1184
spec 1150 1 1185
mp 268 1186 318
mp 102 1187 318
mp 834 1139 1188
intro 1189
intro 1190
intro 1191
gen 1192
gen 1193
gen 1194
gen 1195
mp 285 828 1196
intro 1197
spec 213 1 318
mp 187 1199 318
mp 201 1200 318
imp 293 83
imp 187 1202
imp 1203 83
imp 1204 83
imp 601 1205
imp 1206 83
imp 1207 83
all 1208
imp 1209 83
spec 1208 1 318
= 51 1
imp 1212 83
imp 1213 187
imp 235 1214
spec 180 51 318
spec 1215 1 1216
spec 228 5 602
mp 191 1218 318
= 0 5
spec 625 5 626
spec 633 5 638
mp 631 1222 640
mp 558 1223 318
mp 272 1221 1224
subst 722 5 0 318 770
mp 1220 1225 1226
intro 1227
mp 226 1219 1228
mp 169 1229 653
intro 1230
mp 591 597 1231
mp 235 1217 1232
refl 51
law 1234
subst 192 51 1 318 1235
mp 192 318 1236
intro 1237
mp 1213 1233 1238
mp 187 318 1239
= 8 17
imp 1241 83
all 1242
imp 1243 83
spec 180 1 318
spec 179 5 1245
spec 245 1 318
spec 244 5 1247
mp 191 1248 318
mp 226 1249 1228
mp 1244 1246 1250
mp 202 1251 318
mp 250 1240 1252
intro 1253
mp 253 705 1254
intro 1255
mp 256 1211 1256
intro 1257
intro 1258
mp 202 318 318
intro 1260
intro 1261
mp 204 318 1262
intro 1263
dne 1264
mp 202 1259 1265
intro 1266
mp 193 318 318
intro 1268
intro 1269
mp 204 318 1270
intro 1271
dne 1272
mp 193 1267 1273
intro 1274
mp 205 318 318
intro 1276
intro 1277
mp 207 318 1278
intro 1279
dne 1280
mp 205 1275 1281
intro 1282
mp 207 318 707
intro 1284
dne 1285
mp 191 1283 1286
intro 1287
mp 208 1288 318
mp 1210 318 1289
intro 1290
gen 1291
mp 210 1201 1292
intro 1293
dne 1294
intro 1295
intro 1296
gen 1297
mp 262 1198 1298
intro 1299
+ 142 1
= 1301 17
imp 1302 83
all 1303
imp 1304 83
= 107 142
imp 1306 83
all 1307
imp 1308 83
= 122 140
imp 1310 83
all 1311
imp 1312 83
= 141 5
imp 1314 83
all 1315
imp 1316 83
= 122 5
imp 1318 83
all 1319
imp 1320 83
imp 1317 1321
imp 1313 1322
+ 396 1
= 1324 17
imp 1325 83
all 1326
imp 1327 83
= 1324 5
imp 1329 83
all 1330
imp 1331 83
imp 102 1332
imp 1328 1333
all 1334
spec 119 17 318
spec 1335 70 1336
spec 1323 5 1337
= 122 574
imp 1339 83
all 1340
imp 1341 83
imp 235 1342
spec 241 17 318
spec 1343 1 1344
mp 169 318 653
intro 1346
mp 591 597 1347
mp 235 1345 1348
mp 1309 1338 1349
= 142 1
imp 1351 1317
spec 104 70 318
spec 1352 5 1353
mp 221 1354 318
mp 1305 1350 1355
intro 1356
* 17 0
mul0 17
law 1359
* 106 1
= 142 1361
refl 70
law 1363
subst 1362 1 0 318 1364
subst 1351 1358 0 1360 1365
= 1 142
subst 1367 70 5 318 1364
subst 744 70 0 1366 1368
mp 225 318 1369
intro 1370
mp 170 1357 1371
mp 111 318 1372
intro 1373
gen 1374
mp 223 318 1375
intro 1376
dne 1377
intro 1378
intro 1379
gen 1380
gen 1381
mp 246 1300 1382
intro 1383
* 17 51
+ 1385 1
= 1386 69
imp 1387 83
all 1388
imp 1389 83
= 25 1385
imp 1391 83
all 1392
imp 1393 83
* 106 51
= 107 1395
imp 1396 83
all 1397
imp 1398 83
+ 1395 1
= 1400 5
imp 1401 83
all 1402
imp 1403 83
imp 1404 115
imp 1399 1405
= 122 17
imp 1407 83
all 1408
imp 1409 83
imp 102 1321
imp 1410 1411
all 1412
* 5 51
spec 119 5 318
spec 1413 1414 1415
spec 1406 59 1416
= 5 1414
imp 744 115
spec 104 5 318
spec 1419 1414 1420
= 1 1385
spec 53 5 318
refl 1414
law 1424
subst 1422 1414 5 1423 1425
mp 1418 1421 1426
mp 1394 1417 1427
= 25 17
imp 1429 83
all 1430
imp 1431 83
= 107 106
imp 1433 83
all 1434
imp 1435 83
= 1400 142
imp 1437 83
all 1438
imp 1439 83
imp 235 1440
imp 1436 1441
= 122 121
imp 1443 83
all 1444
imp 1445 83
= 141 574
imp 1447 83
all 1448
imp 1449 83
imp 102 1450
imp 1446 1451
all 1452
= 1324 106
imp 1454 83
all 1455
imp 1456 83
* 396 17
+ 1458 1
= 1459 142
imp 1460 83
all 1461
imp 1462 83
imp 102 1463
imp 1457 1464
all 1465
all 1466
spec 151 5 318
spec 1467 5 1468
spec 1453 51 1469
spec 1442 1 1470
spec 86 5 318
mp 1432 1471 1472
mp 235 1473 318
mp 1390 1428 1474
intro 1475
gen 1476
gen 1477
mp 242 1384 1478
intro 1479
spec 219 1 318
subst 191 5 0 318 318
mp 218 1481 1482
mp 169 318 1483
intro 1484
intro 1485
intro 1486
gen 1487
gen 1488
mp 230 1480 1489
intro 1490
spec 49 1 318
* 0 5
= 1 1493
refl 48
law 1495
subst 1494 48 5 318 1496
subst 744 48 0 1492 1497
mp 225 318 1498
intro 1499
gen 1500
mp 217 318 1501
intro 1502
dne 1503
intro 1504
gen 1505
mp 220 1491 1506
intro 1507
imp 722 83
imp 1509 83
imp 193 1510
imp 1511 83
imp 1512 83
imp 601 1513
imp 1514 83
imp 1515 83
all 1516
imp 1517 83
spec 1516 1 318
mp 202 1268 318
intro 1520
mp 205 705 1521
intro 1522
mp 208 1519 1523
intro 1524
mp 1518 318 1525
intro 1526
dne 1527
intro 1528
intro 1529
gen 1530
mp 197 319 1531
intro 1532
mp 200 318 1533
intro 1534
dne 1535
intro 1536
intro 1537
gen 1538
mp 214 1508 1539
intro 1540
spec 176 1 318
mp 170 1542 318
spec 266 1 318
+ 263 5
= 1545 1
= 1 127
refl 129
law 1548
subst 1547 129 17 318 1549
subst 644 17 129 1550 646
= 1545 122
subst 722 5 171 318 770
+ 1 106
+ 51 1554
+ 106 171
+ 121 6
= 1 1557
= 1557 1
+ 106 231
+ 121 1087
= 1561 1
+ 51 107
+ 121 5
+ 51 1564
= 1565 231
spec 1100 1 1101
refl 1563
law 1568
subst 1566 107 1554 1567 1569
+ 121 231
+ 51 122
= 1571 1572
+ 396 8
+ 5 1324
= 1574 1575
all 1576
spec 34 106 318
spec 1577 51 1578
spec 1573 1 1579
subst 1562 1563 1555 1570 1580
= 1557 122
refl 1556
law 1583
subst 1582 171 231 513 1584
subst 1559 1560 1555 1581 1585
subst 1558 1556 1555 1586 1584
+ 1063 1
+ 1065 5
= 1589 1
+ 1065 1
= 1591 1572
+ 1087 1
+ 51 8
= 1593 1594
all 1595
spec 23 51 318
spec 1596 106 1597
spec 1592 1 1598
subst 1590 1563 1555 1570 1599
= 1545 13
refl 419
law 1602
subst 1601 418 1063 1122 1603
subst 1546 1588 1555 1600 1604
subst 1546 1555 1556 1587 1605
subst 1552 171 5 1553 1606
subst 1546 129 17 1551 1607
mp 461 1544 1608
intro 1609
mp 268 318 1610
intro 1611
gen 1612
mp 174 1543 1613
intro 1614
dne 1615
mp 464 318 1616
intro 1617
= 106 1
= 106 107
refl 1
law 1621
subst 194 1 0 318 1622
= 1 1106
+ 17 0
add0 17
law 1626
refl 1625
law 1628
subst 1624 1625 17 1627 1629
subst 1620 0 1 1623 1630
subst 1619 25 5 318 1631
mp 37 318 1632
intro 1633
dne 1634
mp 464 318 1635
intro 1636
mp 170 1618 1637
intro 1638
dne 1639
mp 464 318 1640
intro 1641
gen 1642
mp 101 318 1643
intro 1644
dne 1645
intro 1646
intro 1647
gen 1648
gen 1649
mp 181 1541 1650
intro 1651
= 171 0
imp 1653 83
= 6 171
imp 1655 83
all 1656
imp 1657 83
imp 1654 1658
imp 176 1659
all 1660
= 0 0
imp 1662 83
= 0 171
imp 1664 83
all 1665
imp 1666 83
imp 1663 1667
ind 176
mp 1662 318 652
intro 1670
dne 1671
intro 1672
mp 1668 1669 1673
= 171 171
spec 1656 1 318
refl 171
law 1677
mp 1675 1676 1678
intro 1679
intro 1680
intro 1681
gen 1682
mp 1661 1674 1683
mp 177 1652 1684
intro 1685
= 160 17
imp 1687 83
all 1688
imp 1689 83
spec 157 5 318
= 264 17
imp 1692 83
all 1693
imp 1694 83
= 264 5
imp 1696 83
all 1697
imp 1698 83
imp 102 1699
imp 1695 1700
all 1701
spec 119 6 318
spec 1702 1 1703
spec 470 5 1704
mp 164 1705 318
spec 104 1 318
spec 103 5 1707
subst 722 5 1 318 770
mp 194 1708 1709
mp 1244 1706 1710
mp 1690 1691 1711
intro 1712
intro 1713
gen 1714
gen 1715
mp 168 1686 1716
intro 1717
nz 1
law 1719
+ 5 171
= 1721 491
+ 1 6
= 1723 489
= 6 0
imp 1724 1725
+ 1 159
= 1727 13
= 159 5
imp 1728 1729
all 1730
spec 46 171 318
spec 1731 0 1732
spec 1726 5 1733
+ 17 6
= 1735 1
+ 159 5
= 1737 1
= 1 1625
add0 5
law 1740
refl 491
law 1742
subst 1739 491 5 1741 1743
subst 1738 5 491 1744 318
+ 51 13
= 1 1737
+ 51 17
+ 1748 5
= 1749 1
+ 51 18
= 1751 231
= 25 42
spec 15 5 318
spec 1753 1 1754
refl 1594
law 1756
subst 1752 8 13 1755 1757
+ 1748 1
+ 51 25
= 1759 1760
spec 1596 5 1597
spec 1761 1 1762
subst 1750 1594 1746 1758 1763
= 1737 13
= 159 1
spec 1753 51 1754
+ 17 51
= 1 1768
= 1768 1
s 1625
= 1771 171
refl 492
law 1773
subst 1772 491 5 1741 1774
addS 5 0
law 1776
subst 1770 492 6 1775 1777
refl 486
law 1779
subst 1769 486 6 1778 1780
subst 1766 486 1087 1767 1781
refl 7
law 1783
subst 1765 6 1087 1782 1784
subst 1738 1593 1746 1764 1785
subst 1747 7 1746 1786 1784
+ 5 231
+ 17 1087
= 1789 1
+ 17 231
= 1791 1760
+ 106 8
+ 5 107
= 1793 1794
all 1795
spec 34 5 318
spec 1796 51 1797
spec 1792 1 1798
subst 1790 1594 1746 1758 1799
= 1735 25
refl 1721
law 1802
subst 1801 171 231 513 1803
subst 1736 1788 1746 1800 1804
subst 1736 1746 7 1787 1805
subst 1736 7 491 1745 1806
mp 1722 1734 1807
mp 1653 1720 1808
mp 83 318 1809
intro 1810
gen 1811
mp 155 318 1812
intro 1813
dne 1814
intro 1815
gen 1816
mp 158 1718 1817
intro 1818
= 1003 140
imp 1820 83
all 1821
imp 1822 83
= 1015 839
imp 1824 83
all 1825
imp 1826 83
+ 909 921
+ 839 1828
= 1829 140
spec 1825 1828 318
+ 914 64
+ 860 1832
* 1 106
= 1833 1834
+ 396 5
= 1 396
+ 859 17
= 1 1838
refl 1836
law 1840
subst 1839 1836 121 318 1841
refl 121
law 1843
subst 1837 121 1836 1842 1844
* 1838 5
+ 914 1846
+ 860 1847
* 1838 1
= 1848 1849
= 1 1564
refl 107
law 1852
subst 1851 107 17 318 1853
subst 644 17 107 1854 646
= 1848 1
* 1 396
* 106 396
+ 909 1858
+ 1857 1859
+ 64 1860
* 1836 107
* 1838 1564
= 1 1863
= 1863 1
+ 5 396
* 1866 1554
+ 17 859
+ 5 121
* 1868 1869
= 1870 1
+ 64 909
+ 1857 1858
+ 1872 1873
+ 606 914
* 5 859
* 121 859
+ 1876 1877
+ 1875 1878
= 1879 1
+ 909 1873
+ 64 1881
+ 914 1878
+ 606 1883
+ 606 1
= 1884 1885
+ 1876 1
+ 914 1887
+ 1876 915
= 1888 1889
+ 1858 8
+ 1858 1
+ 5 1892
= 1891 1893
all 1894
spec 34 909 318
spec 1895 1857 1896
spec 1890 1858 1897
refl 1882
law 1899
subst 1886 1881 1860 1898 1900
+ 1875 1
+ 606 915
= 1902 1903
* 17 106
+ 1905 5
+ 1906 1
+ 1905 8
= 1907 1908
all 1909
spec 23 64 318
spec 1910 909 1911
spec 1904 1873 1912
subst 1880 1882 1861 1901 1913
* 5 1554
* 396 1554
+ 1915 1916
* 17 1869
* 859 1869
+ 1918 1919
= 1920 1
+ 1872 1916
+ 1875 1919
= 1923 1902
= 1919 1
* 396 1
+ 1926 839
* 859 5
+ 1928 860
= 1929 1
+ 1857 839
+ 1876 860
= 1932 1887
* 859 1
* 1 859
= 1934 1935
spec 66 396 318
spec 1936 106 1937
refl 1931
law 1939
subst 1933 839 1858 1938 1940
+ 1 860
= 1929 1942
spec 1936 1 1937
refl 1927
law 1945
subst 1943 1926 1857 1944 1946
subst 1930 1931 1873 1941 1947
* 859 8
+ 1928 1934
= 1949 1950
* 1030 8
* 1030 5
* 1030 1
+ 1953 1954
= 1952 1955
all 1956
spec 74 396 318
spec 1957 1 1958
spec 1951 106 1959
subst 1925 1927 1873 1948 1960
refl 1922
law 1962
subst 1924 1916 1873 1961 1963
+ 1 1919
= 1920 1965
= 1918 1
+ 59 909
+ 69 914
= 1969 916
refl 1968
law 1971
subst 1970 59 64 612 1972
* 106 8
+ 142 1361
= 1974 1975
all 1976
spec 74 5 318
spec 1977 1 1978
spec 72 106 1979
subst 1967 1968 1872 1973 1980
refl 1917
law 1982
subst 1966 1915 1872 1981 1983
subst 1921 1922 1874 1964 1984
* 1868 1
+ 70 1934
= 1986 1987
* 129 1
+ 1361 59
= 1989 1990
all 1991
spec 80 5 318
spec 1992 396 1993
spec 1988 1554 1994
subst 1871 1917 1874 1985 1995
subst 1871 1874 1861 1914 1996
* 1866 107
* 1868 1564
= 1999 1986
refl 1998
law 2001
subst 2000 107 1554 1567 2002
* 1 1564
= 1863 2004
+ 859 1
+ 1 859
= 2006 2007
spec 15 396 318
spec 2008 5 2009
refl 1862
law 2011
subst 2005 1836 1866 2010 2012
subst 1865 1998 1867 2003 2013
subst 1865 1867 1861 1997 2014
subst 1864 1862 1861 2015 2012
+ 1857 909
+ 64 2017
+ 1858 2018
+ 1876 914
+ 606 2020
+ 1877 2021
= 2022 1
+ 1858 2017
+ 64 2024
+ 1877 2020
+ 606 2026
= 2027 1885
= 2026 1
+ 1858 909
+ 1857 2030
+ 1877 914
+ 1876 2032
= 2033 1887
+ 1877 1
+ 1 1877
= 2035 2036
spec 15 1858 318
spec 2037 909 2038
refl 2031
law 2040
subst 2034 2030 1859 2039 2041
+ 1877 1887
+ 1876 2035
= 2043 2044
* 396 1030
+ 2046 8
+ 2046 1
+ 5 2048
= 2047 2049
all 2050
spec 34 1858 318
spec 2051 1857 2052
spec 2045 909 2053
subst 2029 2031 1860 2042 2054
refl 2025
law 2056
subst 2028 2024 1860 2055 2057
+ 1877 1885
+ 606 2035
= 2059 2060
spec 2051 64 2052
spec 2061 2017 2062
subst 2023 2025 1861 2058 2063
* 1836 1
+ 909 2065
+ 1858 2066
+ 1877 1847
= 2068 2035
= 1847 1
+ 64 1857
+ 909 2071
+ 606 1876
+ 914 2073
= 2074 1
+ 909 1857
+ 64 2076
+ 914 1876
+ 606 2078
= 2079 1885
spec 917 1857 918
refl 2077
law 2082
subst 2080 2076 2017 2081 2083
+ 914 1885
= 2085 1903
spec 1895 64 1896
spec 2086 1857 2087
subst 2075 2077 2018 2084 2088
= 1847 915
= 1846 1
* 1866 1
* 1868 5
= 2093 1
+ 59 1926
+ 69 1928
= 2096 1
+ 64 1926
+ 606 1928
= 2099 1885
refl 2098
law 2101
subst 2100 1926 1857 1944 2102
+ 1 1928
= 2096 2104
refl 2095
law 2106
subst 2105 59 64 612 2107
subst 2097 2098 2071 2103 2108
spec 1988 1 1994
subst 2094 2095 2071 2109 2110
= 1846 64
refl 2065
law 2113
subst 2112 1836 1866 2010 2114
subst 2091 2092 2071 2111 2115
refl 2066
law 2117
subst 2090 2065 2071 2116 2118
subst 2070 2072 2018 2089 2119
refl 2067
law 2121
subst 2069 2066 2018 2120 2122
+ 1 1847
= 1848 2124
+ 839 2066
refl 2126
law 2127
subst 2125 839 1858 1938 2128
subst 1856 2067 2019 2123 2129
subst 1856 2019 1861 2064 2130
subst 1856 1861 1862 2016 2131
subst 1850 107 17 1855 2132
subst 1835 1836 121 1845 2133
mp 1830 1831 2134
intro 2135
mp 1827 318 2136
intro 2137
gen 2138
mp 110 318 2139
intro 2140
dne 2141
mp 1823 318 2142
intro 2143
gen 2144
mp 125 318 2145
intro 2146
dne 2147
intro 2148
intro 2149
gen 2150
gen 2151
gen 2152
gen 2153
mp 152 1819 2154
intro 2155
+ 396 106
+ 2157 1
= 2158 127
imp 2159 83
all 2160
imp 2161 83
+ 859 121
+ 2163 1
= 2164 2157
imp 2165 83
all 2166
imp 2167 83
+ 2157 8
= 2169 127
spec 2166 8 318
+ 2163 18
= 2172 1554
+ 1838 1
= 2172 2174
= 2172 1
+ 106 396
+ 5 2177
+ 1 2178
+ 1836 107
+ 1838 1564
= 1 2181
= 2181 1
+ 1866 1554
+ 1868 1869
= 2185 1
+ 1 2177
+ 5 2187
spec 1796 1 1797
spec 32 2177 2189
+ 396 1554
+ 5 2191
+ 859 1869
+ 17 2193
= 2194 25
= 2193 1
+ 1 2157
+ 5 2163
= 2198 8
spec 2008 106 2009
refl 2197
law 2201
subst 2199 2157 2177 2200 2202
+ 859 8
+ 5 2006
= 2204 2205
+ 1030 8
+ 1030 1
+ 5 2208
= 2207 2209
all 2210
spec 34 396 318
spec 2211 1 2212
spec 2206 106 2213
subst 2196 2197 2187 2203 2214
refl 2192
law 2216
subst 2195 2191 2187 2215 2217
+ 1868 1
+ 17 2006
= 2219 2220
+ 129 1
= 2222 1793
all 2223
spec 23 5 318
spec 2224 396 2225
spec 2221 1554 2226
subst 2186 2192 2188 2218 2227
subst 2186 2188 2179 2190 2228
+ 1866 107
+ 1868 1564
= 2231 2219
refl 2230
law 2233
subst 2232 107 1554 1567 2234
+ 1 1564
= 2181 2236
refl 2180
law 2238
subst 2237 1836 1866 2010 2239
subst 2183 2230 2184 2235 2240
subst 2183 2184 2179 2229 2241
subst 2182 2180 2179 2242 2239
+ 2177 13
+ 121 859
+ 5 17
+ 2245 2246
= 2247 1
+ 1 1866
+ 106 2249
+ 5 1868
+ 121 2251
= 2252 1
+ 106 1866
+ 1 2254
+ 121 1868
+ 5 2256
= 2257 8
+ 121 25
+ 17 122
= 2259 2260
spec 1577 5 1578
spec 2261 396 2262
refl 2255
law 2264
subst 2258 2254 2178 2263 2265
+ 121 8
+ 5 122
= 2267 2268
spec 1577 1 1578
spec 2269 1866 2270
subst 2253 2255 2179 2266 2271
+ 396 13
+ 106 2273
+ 859 2246
+ 121 2275
= 2276 122
= 2275 1
+ 1 1836
+ 5 1838
= 2280 8
refl 2279
law 2282
subst 2281 1836 1866 2010 2283
spec 2206 5 2213
subst 2278 2279 2249 2284 2285
refl 2274
law 2287
subst 2277 2273 2249 2286 2288
+ 2245 1
+ 121 2006
= 2290 2291
+ 1836 1
= 2293 1574
all 2294
spec 23 106 318
spec 2295 396 2296
spec 2292 13 2297
subst 2248 2274 2250 2289 2298
subst 2248 2250 2179 2272 2299
+ 2177 8
+ 2245 18
= 2302 2290
refl 2301
law 2304
subst 2303 8 13 1755 2305
+ 1 18
= 2172 2307
refl 2169
law 2309
subst 2308 2157 2177 2200 2310
subst 2176 2301 2244 2306 2311
subst 2176 2244 2179 2300 2312
subst 2176 2179 2180 2243 2313
subst 2175 107 17 1855 2314
subst 2173 1836 121 1845 2315
mp 2170 2171 2316
intro 2317
mp 2168 318 2318
intro 2319
gen 2320
mp 110 318 2321
intro 2322
dne 2323
mp 2162 318 2324
intro 2325
gen 2326
mp 125 318 2327
intro 2328
dne 2329
intro 2330
intro 2331
gen 2332
gen 2333
gen 2334
gen 2335
mp 139 2156 2336
intro 2337
= 2267 17
spec 1455 8 318
+ 396 18
= 2341 1
= 2341 13
= 1 121
+ 396 17
= 1 2345
refl 1564
law 2347
subst 2346 1564 106 318 2348
refl 106
law 2350
subst 2344 106 1564 2349 2351
+ 1 1869
+ 1564 1
+ 2345 5
= 1 2355
= 2355 1
+ 1869 1
+ 17 396
+ 2359 5
= 2360 1
+ 5 1099
spec 32 121 2189
+ 17 1836
= 2364 25
+ 1 396
= 1324 2366
spec 15 121 318
spec 2367 1 2368
refl 2268
law 2370
subst 2365 122 1099 2369 2371
+ 2359 1
+ 17 1324
= 2373 2374
spec 2224 121 2225
spec 2375 1 2376
subst 2361 2268 2362 2372 2377
subst 2361 2362 2353 2363 2378
= 2355 13
spec 2367 5 2368
refl 2354
law 2382
subst 2380 1564 1869 2381 2383
subst 2357 2358 2353 2379 2384
subst 2356 2354 2353 2385 2383
+ 121 13
+ 396 2246
= 2388 1
+ 5 2345
= 2390 8
refl 2236
law 2392
subst 2391 1564 1869 2381 2393
all 2206
spec 34 121 318
spec 2395 1 2396
spec 1576 5 2397
subst 2389 2236 2353 2394 2398
= 2341 1324
refl 2267
law 2401
subst 2400 8 13 1755 2402
subst 2342 2387 2353 2399 2403
subst 2342 2353 2354 2386 2404
subst 2343 1564 106 2352 2405
subst 2342 107 17 1855 2406
mp 2339 2340 2407
intro 2408
mp 1457 318 2409
intro 2410
gen 2411
mp 110 318 2412
intro 2413
dne 2414
mp 1410 318 2415
intro 2416
gen 2417
mp 110 318 2418
intro 2419
dne 2420
intro 2421
intro 2422
gen 2423
gen 2424
gen 2425
mp 120 2338 2426
intro 2427
= 491 1
spec 100 0 318
= 1625 1
subst 2431 5 1 318 1741
mp 2429 2430 2432
intro 2433
intro 2434
gen 2435
gen 2436
mp 105 2428 2437
intro 2438
= 483 171
spec 94 51 318
= 1 6
subst 2442 171 231 513 1678
subst 488 231 171 2443 485
mp 2440 2441 2444
intro 2445
gen 2446
mp 97 2439 2447
intro 2448
spec 89 1 318
spec 3 1 318
mp 3 2450 2451
intro 2452
gen 2453
mp 92 2449 2454
intro 2455
= 489 1
spec 84 0 318
mp 2457 2458 495
intro 2459
gen 2460
mp 87 2456 2461
intro 2462
+ 106 17
* 2464 5
= 2465 1
* 1 18
* 5 2464
= 2468 1
+ 609 64
+ 909 606
= 2471 1
+ 70 64
+ 142 606
= 2474 1301
spec 66 1 318
spec 65 5 2476
refl 2473
law 2478
subst 2475 64 59 2477 2479
+ 1 606
= 2471 2481
spec 65 17 2476
refl 2470
law 2484
subst 2482 609 70 2483 2485
subst 2472 2473 77 2480 2486
* 5 107
+ 909 59
= 2488 2489
spec 74 1 318
spec 73 17 2491
spec 2490 5 2492
subst 2469 2470 77 2487 2493
* 2464 1
* 1 2464
= 2495 2496
spec 66 18 318
spec 2497 1 2498
subst 2466 2467 77 2494 2499
gen 2500
gen 2501
gen 2502
mp 81 2463 2503
intro 2504
* 17 1721
* 17 171
+ 69 2507
= 2506 2508
imp 72 2509
all 2510
* 5 489
* 5 0
+ 59 2513
= 2512 2514
ind 72
* 17 491
= 2517 1
+ 59 0
+ 69 0
= 2520 517
= 1 1358
mul0 5
law 2523
refl 2513
law 2525
subst 2522 2513 0 2524 2526
refl 2519
law 2528
subst 2521 0 2513 2527 2529
= 1 2520
add0 59
law 2532
subst 2531 2519 59 2533 2529
subst 661 2519 2514 2530 2534
= 2517 70
refl 2512
law 2537
subst 2536 489 1 495 2538
subst 2518 59 2514 2535 2539
mp 2515 2516 2540
* 106 1735
= 2542 1
* 17 9
s 18
* 106 2545
= 2546 1
+ 68 17
* 106 18
+ 2549 106
= 2550 1
+ 71 17
+ 526 142
+ 2553 106
= 2554 1
+ 70 17
+ 69 2556
+ 142 106
+ 526 2558
= 2559 531
* 106 6
= 1 2561
mulS 17 1
law 2563
refl 2507
law 2565
subst 2562 2507 2556 2564 2566
refl 2557
law 2568
subst 2560 2556 2507 2567 2569
+ 2553 1
+ 526 1301
= 2571 2572
* 121 106
+ 2574 5
+ 2575 1
+ 2574 8
= 2576 2577
all 2578
spec 23 69 318
spec 2579 70 2580
spec 2573 17 2581
subst 2555 2557 2508 2570 2582
= 2550 1554
refl 2548
law 2585
subst 2584 68 71 318 2586
subst 2551 2552 2508 2583 2587
mulS 17 8
law 2589
subst 2547 2548 2508 2588 2590
= 2542 1361
addS 5 1
law 2593
refl 2506
law 2595
subst 2592 1721 9 2594 2596
subst 2543 2544 2508 2591 2597
intro 2598
gen 2599
mp 2511 2541 2600
gen 2601
gen 2602
mp 75 2505 2603
intro 2604
* 5 171
* 171 5
= 2606 2607
imp 65 2608
all 2609
* 1 0
= 2611 48
ind 65
= 2513 1
subst 1494 48 0 1492 1496
mul0 1
law 2616
subst 2614 0 48 2615 2617
mp 2612 2613 2618
* 17 6
= 2620 1
+ 59 5
+ 69 17
= 2623 1
+ 64 5
* 6 17
= 1 2626
spec 62 1 318
spec 61 5 2628
refl 2607
law 2630
subst 2627 2607 2625 2629 2631
= 2623 42
refl 2622
law 2634
subst 2633 59 64 318 2635
subst 2624 2625 2607 2632 2636
mulS 5 1
law 2638
subst 2621 2622 2607 2637 2639
intro 2640
gen 2641
mp 2610 2619 2642
gen 2643
mp 67 2605 2644
intro 2645
* 6 171
+ 2606 171
= 2647 2648
imp 61 2649
all 2650
* 171 0
+ 2611 0
= 2652 2653
ind 61
* 6 0
= 2656 1
+ 2513 0
= 1 2658
add0 2611
law 2660
refl 2653
law 2662
subst 2659 2653 2611 2661 2663
= 1 2513
refl 2611
law 2666
subst 2665 2611 0 2617 2667
subst 590 2611 2653 2664 2668
mul0 171
law 2670
subst 2657 0 2653 2669 2671
mp 2654 2655 2672
* 159 6
= 2674 1
+ 58 6
* 159 5
+ 2677 159
= 2678 1
+ 60 6
+ 69 5
+ 2681 159
= 2682 1
+ 60 5
s 2684
+ 2681 17
s 2686
= 2687 1
+ 2622 1
s 2689
+ 2623 5
s 2691
= 2692 1
+ 2622 171
+ 2623 6
= 2695 1723
= 1 2620
refl 2606
law 2698
subst 2697 2606 2622 2639 2699
refl 2694
law 2701
subst 2696 2622 2606 2700 2702
= 1 2695
addS 2622 1
law 2705
subst 2704 2694 2690 2706 2702
subst 2693 2694 2648 2703 2707
= 2687 171
+ 2681 1
+ 517 5
= 2710 2711
+ 526 5
+ 2713 1
+ 531 5
= 2714 2715
all 2716
spec 29 59 318
spec 2717 1 2718
spec 2712 5 2719
refl 2685
law 2721
subst 2709 2684 2689 2720 2722
subst 2688 2690 2648 2708 2723
addS 60 5
law 2725
subst 2683 2685 2648 2724 2726
= 2678 1727
refl 2676
law 2729
subst 2728 58 60 318 2730
subst 2679 2680 2648 2727 2731
mulS 6 1
law 2733
subst 2675 2676 2648 2732 2734
intro 2735
gen 2736
mp 2651 2673 2737
gen 2738
mp 63 2646 2739
intro 2740
* 51 171
= 2742 171
imp 56 2743
all 2744
* 51 0
= 2746 0
ind 56
mul0 51
law 2749
mp 2747 2748 2750
* 51 6
= 2752 1
+ 55 51
+ 437 51
= 2755 1
+ 55 0
s 2757
+ 437 0
s 2759
= 2760 1
subst 505 55 1 318 508
= 2760 171
add0 55
law 2764
refl 2758
law 2766
subst 2763 2757 55 2765 2767
subst 2761 472 171 2762 2768
addS 55 0
law 2770
subst 2756 2758 171 2769 2771
mulS 51 1
law 2773
subst 2753 2754 171 2772 2774
intro 2775
gen 2776
mp 2745 2751 2777
mp 57 2741 2778
intro 2779
= 1414 1
+ 2611 1
+ 2513 5
= 2783 1
= 2783 13
refl 2782
law 2786
subst 2785 2611 0 2617 2787
subst 2784 2 1 2451 2788
mulS 1 0
law 2790
subst 2781 2782 1 2789 2791
gen 2792
mp 54 2780 2793
intro 2794
* 0 171
= 2796 0
imp 49 2797
all 2798
* 0 0
= 2800 0
ind 49
mul0 0
law 2803
mp 2801 2802 2804
* 0 6
= 2806 1
+ 48 0
+ 1493 0
= 2809 1
add0 48
law 2811
subst 2810 48 0 318 2812
mulS 0 1
law 2814
subst 2807 2808 0 2813 2815
intro 2816
gen 2817
mp 2799 2805 2818
mp 50 2795 2819
intro 2820
= 107 25
= 106 17
imp 2822 2823
= 122 8
= 121 5
imp 2825 2826
all 2827
spec 40 17 318
spec 2828 5 2829
spec 2824 1 2830
= 129 1
+ 5 106
= 2833 1
spec 14 5 484
subst 2834 13 8 2835 318
= 107 1554
spec 15 17 318
spec 2837 1 2838
subst 2832 42 8 2836 2839
mp 36 2831 2840
intro 2841
gen 2842
gen 2843
gen 2844
mp 47 2821 2845
intro 2846
+ 17 171
= 2848 1721
imp 2849 37
imp 38 2850
all 2851
= 491 489
imp 2853 98
ind 38
subst 2431 489 1 495 318
subst 744 491 1 2856 1744
intro 2857
mp 2854 2855 2858
s 25
= 2860 9
inj 25 8
law 2862
s 129
= 2864 1
+ 106 6
= 2866 1
subst 2867 1721 9 2594 318
= 1 2866
addS 17 1
law 2870
refl 2848
law 2872
subst 2869 2848 2860 2871 2873
subst 2865 2848 9 2868 2874
mp 2861 2863 2875
mp 36 318 2876
intro 2877
intro 2878
gen 2879
mp 2852 2859 2880
gen 2881
gen 2882
mp 41 2847 2883
intro 2884
+ 106 18
= 2886 1
+ 2464 5
= 2888 1
+ 2246 1
+ 17 106
+ 2891 1
+ 17 107
= 2892 2893
spec 2224 17 2225
spec 2894 1 2895
= 2888 13
spec 2837 5 2838
refl 19
law 2899
subst 2897 18 2246 2898 2900
subst 2889 2890 31 2896 2901
= 1 2888
+ 2464 1
+ 106 25
= 2904 2905
= 2354 2267
all 2907
spec 23 17 318
spec 2908 5 2909
spec 2906 1 2910
subst 2903 19 20 2911 2900
subst 2887 19 31 2902 2912
gen 2913
gen 2914
gen 2915
mp 35 2885 2916
intro 2917
+ 17 13
+ 129 17
= 1 2920
spec 2908 1 2909
spec 2223 5 2922
refl 26
law 2924
subst 2921 26 2919 2923 2925
= 2886 107
refl 20
law 2928
subst 2927 8 13 1755 2929
subst 2887 2919 26 2926 2930
subst 2889 20 26 2931 2911
gen 2932
gen 2933
gen 2934
mp 30 2918 2935
intro 2936
+ 18 171
+ 17 1721
= 2938 2939
imp 21 2940
all 2941
+ 8 0
+ 5 489
= 2943 2944
ind 21
+ 18 0
= 2947 1
= 18 25
= 1 491
refl 489
law 2951
subst 2950 489 1 495 2952
refl 8
law 2954
subst 2949 1 489 2953 2955
add0 8
law 2957
subst 2948 8 2944 2956 2958
mp 2945 2946 2959
+ 2464 6
= 2961 1
s 19
s 2888
= 2964 1
s 20
s 2886
= 2967 1
+ 17 9
+ 106 2545
= 2970 107
= 1 1735
subst 2972 1721 9 2594 1803
refl 2969
law 2974
subst 2971 9 1721 2973 2975
= 1 2970
addS 17 8
law 2978
subst 2977 2969 2966 2979 2975
subst 2968 2969 2939 2976 2980
= 2964 171
refl 2963
law 2983
subst 2982 19 20 318 2984
subst 2965 2966 2939 2981 2985
addS 18 1
law 2987
subst 2962 2963 2939 2986 2988
intro 2989
gen 2990
mp 2942 2960 2991
gen 2992
gen 2993
mp 24 2937 2994
intro 2995
+ 171 5
= 1721 2997
imp 14 2998
all 2999
= 489 2
ind 14
+ 0 5
= 1 3003
refl 2
law 3005
subst 3004 2 1 2451 3006
subst 2429 1 2 3007 495
mp 3001 3002 3008
= 2545 1
s 13
+ 6 17
= 1 3012
spec 11 1 318
spec 10 5 3014
refl 2997
law 3016
subst 3013 2997 3011 3015 3017
= 2545 171
refl 9
law 3020
subst 3019 8 13 318 3021
subst 3010 3011 2997 3018 3022
subst 1736 9 2997 3023 2594
intro 3024
gen 3025
mp 3000 3009 3026
gen 3027
mp 16 2996 3028
intro 3029
+ 6 171
s 1721
= 3031 3032
imp 10 3033
all 3034
+ 171 0
= 3036 490
ind 10
+ 6 0
= 3039 1
subst 1655 1 489 2953 1678
add0 171
law 3042
subst 3040 171 490 3041 3043
mp 3037 3038 3044
+ 159 6
= 3046 1
s 7
s 1737
= 3049 1
s 9
s 2545
= 3052 171
refl 3051
law 3054
subst 3053 9 1721 2973 3055
= 3049 171
refl 3048
law 3058
subst 3057 7 9 318 3059
subst 3050 3051 3032 3056 3060
addS 6 1
law 3062
subst 3047 3048 3032 3061 3063
intro 3064
gen 3065
mp 3035 3045 3066
gen 3067
mp 12 3030 3068
intro 3069
+ 0 171
= 3071 171
imp 3 3072
all 3073
+ 0 0
= 3075 0
ind 3
add0 0
law 3078
mp 3076 3077 3079
+ 0 6
= 3081 1
s 2
s 3003
= 3084 171
refl 3083
law 3086
subst 3085 2 1 318 3087
addS 0 1
law 3089
subst 3082 3083 171 3088 3090
intro 3091
gen 3092
mp 3074 3080 3093
mp 4 3070 3094"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (((((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((((∀ n1 : Nat, (((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → False)) → False)) → ((((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((((∀ n1 : Nat, (((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((n1 * n2) = n0) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ ((∃ n1 : Nat, (∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ ((n1 * n2) = n0))))) → False))) ∧ (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ ((∃ n1 : Nat, (∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ ((n1 * n2) = n0))))) → False)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))))))) :=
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
