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
imp 25 18
all 26"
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
= 5 1
= 25 5
bot
imp 89 90
all 91
imp 92 90
imp 88 93
all 94
all 95
v n3
+ 97 1
= 98 17
imp 99 90
all 100
imp 101 90
= 98 5
imp 103 90
all 104
imp 105 90
imp 93 106
imp 102 107
all 108
all 109
all 110
= 7 5
imp 112 90
all 113
imp 114 90
imp 115 90
all 116
s 17
+ 118 1
= 119 5
imp 120 90
all 121
imp 122 90
imp 88 90
imp 123 124
all 125
all 126
= 51 1
s 51
+ 129 1
= 130 5
imp 131 90
all 132
imp 133 90
imp 128 90
imp 134 135
hyp
spec 126 51 137
spec 136 1 138
= 59 17
imp 140 90
all 141
imp 142 90
= 1 51
imp 144 90
= 1 5
imp 145 146
imp 143 147
all 148
imp 149 90
imp 134 150
mp 134 137 137
intro 152
intro 153
mp 151 137 154
intro 155
dne 156
mp 134 139 157
refl 1
law 159
subst 146 1 51 137 160
mp 128 158 161
intro 162
intro 163
gen 164
intro 165
= 119 17
imp 167 90
all 168
imp 169 90
spec 116 5 137
= 8 17
imp 172 90
all 173
imp 174 90
s 97
+ 176 1
= 177 17
imp 178 90
all 179
imp 180 90
= 177 5
imp 182 90
all 183
imp 184 90
imp 93 185
imp 181 186
v n4
s 188
+ 189 1
= 190 17
imp 191 90
all 192
imp 193 90
= 190 5
imp 195 90
all 196
imp 197 90
imp 93 198
imp 194 199
all 200
spec 110 6 137
spec 201 1 202
spec 187 5 203
mp 123 204 137
spec 95 1 137
spec 94 5 206
= 1 17
refl 5
law 209
subst 208 5 1 137 210
mp 146 207 211
mp 175 205 212
mp 170 171 213
intro 214
intro 215
gen 216
gen 217
mp 127 166 218
intro 219
s 1
= 221 0
nz 1
law 223
+ 5 221
+ 5 0
= 225 226
+ 1 6
+ 1 0
= 228 229
= 6 0
imp 230 231
+ 1 118
= 233 13
= 118 5
imp 234 235
all 236
spec 46 221 137
spec 237 0 238
spec 232 5 239
+ 17 6
= 241 1
+ 118 5
= 243 1
+ 17 0
= 1 245
add0 5
law 247
refl 226
law 249
subst 246 226 5 248 250
subst 244 5 226 251 137
+ 51 13
= 1 243
+ 51 5
+ 255 1
+ 51 17
+ 257 5
= 258 1
+ 51 8
+ 51 18
+ 51 1
= 261 262
= 25 42
spec 15 5 137
spec 264 1 265
refl 260
law 267
subst 263 8 13 266 268
+ 257 1
+ 51 25
= 270 271
= 256 260
all 273
spec 23 51 137
spec 274 5 275
spec 272 1 276
subst 259 260 253 269 277
= 243 13
= 118 1
+ 5 51
spec 264 51 265
+ 17 51
= 1 283
= 283 1
s 226
s 245
= 287 221
refl 286
law 289
subst 288 226 5 248 290
addS 5 0
law 292
subst 285 286 6 291 293
refl 281
law 295
subst 284 281 6 294 296
subst 280 281 255 282 297
refl 7
law 299
subst 279 6 255 298 300
subst 244 256 253 278 301
subst 254 7 253 302 300
+ 5 262
+ 17 255
= 305 1
+ 17 262
= 307 271
+ 97 8
+ 5 98
= 309 310
all 311
spec 34 5 137
spec 312 51 313
spec 308 1 314
subst 306 260 253 269 315
= 241 25
= 6 1
+ 1 51
spec 15 1 137
spec 14 51 320
= 1 281
= 281 1
s 229
= 286 221
add0 1
law 326
refl 324
law 328
subst 325 229 1 327 329
addS 1 0
law 331
subst 323 324 221 330 332
refl 319
law 334
subst 322 319 221 333 335
subst 318 319 262 321 336
refl 225
law 338
subst 317 221 262 337 339
subst 242 304 253 316 340
subst 242 253 7 303 341
subst 242 7 226 252 342
mp 227 240 343
mp 222 224 344
mp 90 137 345
intro 346
gen 347
mp 114 137 348
intro 349
dne 350
intro 351
gen 352
mp 117 220 353
intro 354
+ 188 1
= 356 17
imp 357 90
all 358
imp 359 90
v n5
+ 361 1
= 362 97
imp 363 90
all 364
imp 365 90
+ 188 8
= 367 17
spec 364 8 137
+ 361 18
= 370 1
= 1 97
+ 188 5
= 1 373
refl 98
law 375
subst 374 98 17 137 376
refl 17
law 378
subst 372 17 98 377 379
= 370 13
= 1 188
+ 361 17
= 1 383
refl 373
law 385
subst 384 373 97 137 386
refl 97
law 388
subst 382 97 373 387 389
+ 5 188
+ 1 391
+ 373 1
+ 383 5
= 1 394
= 394 1
+ 391 1
+ 17 361
+ 398 5
= 399 1
+ 1 188
+ 5 401
spec 312 1 313
spec 32 188 403
+ 5 356
+ 361 5
+ 17 406
= 407 25
+ 1 361
= 362 409
spec 15 188 137
spec 410 1 411
refl 405
law 413
subst 408 356 401 412 414
+ 398 1
+ 17 362
= 416 417
+ 97 5
+ 419 1
= 420 309
all 421
spec 23 5 137
spec 422 188 423
spec 418 1 424
subst 400 405 402 415 425
subst 400 402 392 404 426
= 394 13
spec 410 5 411
refl 393
law 430
subst 428 373 391 429 431
subst 396 397 392 427 432
subst 395 393 392 433 431
+ 188 13
+ 5 17
+ 361 436
= 437 1
+ 1 373
+ 5 383
= 440 8
refl 439
law 442
subst 441 373 391 429 443
+ 361 8
+ 5 362
= 445 446
v n6
+ 448 8
+ 448 1
+ 5 450
= 449 451
all 452
spec 34 188 137
spec 453 1 454
spec 447 5 455
subst 438 439 392 444 456
= 370 362
refl 367
law 459
subst 458 8 13 266 460
subst 371 435 392 457 461
subst 371 392 393 434 462
subst 381 373 97 390 463
subst 371 98 17 380 464
mp 368 369 465
intro 466
mp 366 137 467
intro 468
gen 469
mp 101 137 470
intro 471
dne 472
mp 360 137 473
intro 474
gen 475
mp 101 137 476
intro 477
dne 478
intro 479
intro 480
gen 481
gen 482
gen 483
mp 111 355 484
intro 485
= 226 1
spec 91 0 137
= 245 1
subst 489 5 1 137 248
mp 487 488 490
intro 491
intro 492
gen 493
gen 494
mp 96 486 495
intro 496
* 69 221
* 5 221
* 17 499
= 498 500
imp 84 501
all 502
* 59 0
* 1 0
* 5 505
= 504 506
ind 84
* 69 0
= 509 1
= 0 1
* 5 0
* 17 0
= 513 70
= 1 512
mul0 1
law 516
refl 505
law 518
subst 515 505 0 517 519
refl 512
law 521
subst 514 0 505 520 522
= 1 513
mul0 5
law 525
subst 524 512 0 526 522
subst 511 512 506 523 527
mul0 59
law 529
subst 510 0 506 528 530
mp 507 508 531
* 97 17
* 533 6
= 534 1
+ 82 69
* 533 5
+ 537 533
= 538 1
+ 83 69
* 97 69
+ 541 533
= 542 1
+ 59 5
* 17 544
+ 69 17
* 97 546
* 97 1
= 547 548
* 17 6
= 1 550
mulS 5 1
law 552
refl 499
law 554
subst 551 499 544 553 555
refl 545
law 557
subst 549 544 499 556 558
= 1 547
+ 69 1
* 97 561
+ 541 548
= 562 563
* 188 8
* 188 5
* 188 1
+ 566 567
= 565 568
all 569
spec 74 17 137
spec 570 59 571
spec 564 5 572
subst 560 545 540 573 558
subst 543 545 500 559 574
+ 1 533
= 538 576
refl 536
law 578
subst 577 82 83 137 579
subst 539 540 500 575 580
mulS 69 1
law 582
subst 535 536 500 581 583
intro 584
gen 585
mp 503 532 586
gen 587
gen 588
mp 87 497 589
intro 590
+ 97 17
* 592 5
= 593 1
* 1 18
* 5 592
= 596 1
* 1 17
+ 598 64
* 5 97
* 5 17
+ 600 601
= 602 1
+ 70 64
* 97 5
+ 605 601
+ 605 1
= 606 607
spec 66 1 137
spec 65 5 609
refl 604
law 611
subst 608 64 59 610 612
+ 1 601
= 602 614
spec 65 17 609
refl 599
law 617
subst 615 598 70 616 618
subst 603 604 77 613 619
* 5 98
+ 600 59
= 621 622
spec 74 1 137
spec 73 17 624
spec 623 5 625
subst 597 599 77 620 626
* 592 1
* 1 592
= 628 629
spec 66 18 137
spec 630 1 631
subst 594 595 77 627 632
gen 633
gen 634
gen 635
mp 81 591 636
intro 637
* 17 225
* 17 221
+ 69 640
= 639 641
imp 72 642
all 643
* 5 229
+ 59 512
= 645 646
ind 72
* 17 226
= 649 1
= 69 1
+ 59 0
+ 69 0
= 653 561
refl 652
law 655
subst 654 0 512 527 656
= 1 653
add0 59
law 659
subst 658 652 59 660 656
subst 651 652 646 657 661
= 649 70
refl 645
law 664
subst 663 229 1 327 665
subst 650 59 646 662 666
mp 647 648 667
* 97 241
= 669 1
* 17 9
s 18
* 97 672
= 673 1
+ 68 17
* 97 18
+ 676 97
= 677 1
+ 71 17
+ 533 605
+ 680 97
= 681 1
+ 70 17
+ 69 683
+ 605 97
+ 533 685
+ 533 1
= 686 687
* 97 6
= 1 689
mulS 17 1
law 691
refl 640
law 693
subst 690 640 683 692 694
refl 684
law 696
subst 688 683 640 695 697
+ 680 1
+ 533 607
= 699 700
* 188 97
+ 702 5
+ 703 1
+ 702 8
= 704 705
all 706
spec 23 69 137
spec 707 70 708
spec 701 17 709
subst 682 684 641 698 710
+ 1 97
= 677 712
refl 675
law 714
subst 713 68 71 137 715
subst 678 679 641 711 716
mulS 17 8
law 718
subst 674 675 641 717 719
= 669 548
addS 5 1
law 722
refl 639
law 724
subst 721 225 9 723 725
subst 670 671 641 720 726
intro 727
gen 728
mp 644 668 729
gen 730
gen 731
mp 75 638 732
intro 733
* 221 5
= 499 735
imp 65 736
all 737
= 505 48
ind 65
= 512 1
* 0 5
= 1 742
spec 49 1 137
refl 48
law 745
subst 743 48 0 744 746
subst 741 0 48 747 517
mp 739 740 748
= 550 1
= 546 1
+ 64 5
* 6 17
= 1 753
spec 62 1 137
spec 61 5 755
refl 735
law 757
subst 754 735 752 756 758
= 546 42
refl 544
law 761
subst 760 59 64 137 762
subst 751 752 735 759 763
subst 750 544 735 764 553
intro 765
gen 766
mp 738 749 767
gen 768
mp 67 734 769
intro 770
* 6 221
+ 499 221
= 772 773
imp 61 774
all 775
* 221 0
+ 505 0
= 777 778
ind 61
* 6 0
= 781 1
+ 512 0
= 1 783
add0 505
law 785
refl 778
law 787
subst 784 778 505 786 788
subst 511 505 778 789 520
mul0 221
law 791
subst 782 0 778 790 792
mp 779 780 793
* 118 6
= 795 1
+ 58 6
* 118 5
+ 798 118
= 799 1
+ 60 6
+ 69 5
+ 802 118
= 803 1
+ 60 5
s 805
+ 802 17
s 807
= 808 1
+ 544 1
s 810
+ 546 5
s 812
= 813 1
+ 544 221
+ 546 6
= 816 228
refl 815
law 818
subst 817 544 499 556 819
= 1 816
addS 544 1
law 822
subst 821 815 811 823 819
subst 814 815 773 820 824
= 808 221
+ 802 1
+ 561 5
= 827 828
+ 533 5
+ 830 1
+ 687 5
= 831 832
all 833
spec 29 59 137
spec 834 1 835
spec 829 5 836
refl 806
law 838
subst 826 805 810 837 839
subst 809 811 773 825 840
addS 60 5
law 842
subst 804 806 773 841 843
= 799 233
refl 797
law 846
subst 845 58 60 137 847
subst 800 801 773 844 848
mulS 6 1
law 850
subst 796 797 773 849 851
intro 852
gen 853
mp 776 794 854
gen 855
mp 63 771 856
intro 857
* 51 221
= 859 221
imp 56 860
all 861
* 51 0
= 863 0
ind 56
mul0 51
law 866
mp 864 865 867
* 51 6
= 869 1
+ 55 51
* 51 5
+ 872 51
= 873 1
+ 55 0
s 875
+ 872 0
s 877
= 878 1
s 55
s 872
= 881 221
refl 880
law 883
subst 882 55 1 137 884
= 878 221
add0 55
law 887
refl 876
law 889
subst 886 875 55 888 890
subst 879 880 221 885 891
addS 55 0
law 893
subst 874 876 221 892 894
mulS 51 1
law 896
subst 870 871 221 895 897
intro 898
gen 899
mp 862 868 900
mp 57 858 901
intro 902
* 5 51
= 904 1
+ 505 1
+ 512 5
= 907 1
spec 3 1 137
= 907 13
refl 906
law 911
subst 910 505 0 517 912
subst 908 2 1 909 913
mulS 1 0
law 915
subst 905 906 1 914 916
gen 917
mp 54 903 918
intro 919
* 0 221
= 921 0
imp 49 922
all 923
* 0 0
= 925 0
ind 49
mul0 0
law 928
mp 926 927 929
* 0 6
= 931 1
+ 48 0
+ 742 0
= 934 1
add0 48
law 936
subst 935 48 0 137 937
mulS 0 1
law 939
subst 932 933 0 938 940
intro 941
gen 942
mp 924 930 943
mp 50 920 944
intro 945
= 98 25
= 97 17
imp 947 948
= 356 8
= 188 5
imp 950 951
all 952
spec 40 17 137
spec 953 5 954
spec 949 1 955
= 419 1
+ 5 97
= 958 1
spec 14 5 320
subst 959 13 8 960 137
= 98 712
spec 15 17 137
spec 962 1 963
subst 957 42 8 961 964
mp 36 956 965
intro 966
gen 967
gen 968
gen 969
mp 47 946 970
intro 971
+ 17 221
= 973 225
imp 974 37
imp 38 975
all 976
= 226 229
imp 978 88
ind 38
= 17 1
subst 489 229 1 327 137
subst 981 226 1 982 251
intro 983
mp 979 980 984
s 25
= 986 9
inj 25 8
law 988
s 419
= 990 1
+ 97 6
= 992 1
subst 993 225 9 723 137
= 1 992
addS 17 1
law 996
refl 973
law 998
subst 995 973 986 997 999
subst 991 973 9 994 1000
mp 987 989 1001
mp 36 137 1002
intro 1003
intro 1004
gen 1005
mp 977 985 1006
gen 1007
gen 1008
mp 41 972 1009
intro 1010
+ 97 18
= 1012 1
+ 592 5
= 1014 1
+ 436 1
+ 17 97
+ 1017 1
+ 17 98
= 1018 1019
spec 422 17 423
spec 1020 1 1021
= 1014 13
spec 962 5 963
refl 19
law 1025
subst 1023 18 436 1024 1026
subst 1015 1016 31 1022 1027
= 1 1014
+ 592 1
+ 97 25
= 1030 1031
= 393 367
all 1033
spec 23 17 137
spec 1034 5 1035
spec 1032 1 1036
subst 1029 19 20 1037 1026
subst 1013 19 31 1028 1038
gen 1039
gen 1040
gen 1041
mp 35 1011 1042
intro 1043
+ 17 13
+ 419 17
= 1 1046
spec 1034 1 1035
spec 421 5 1048
refl 26
law 1050
subst 1047 26 1045 1049 1051
= 1012 98
refl 20
law 1054
subst 1053 8 13 266 1055
subst 1013 1045 26 1052 1056
subst 1015 20 26 1057 1037
gen 1058
gen 1059
gen 1060
mp 30 1044 1061
intro 1062
+ 18 221
+ 17 225
= 1064 1065
imp 21 1066
all 1067
+ 8 0
+ 5 229
= 1069 1070
ind 21
+ 18 0
= 1073 1
= 18 25
= 1 226
refl 229
law 1077
subst 1076 229 1 327 1078
refl 8
law 1080
subst 1075 1 229 1079 1081
add0 8
law 1083
subst 1074 8 1070 1082 1084
mp 1071 1072 1085
+ 592 6
= 1087 1
s 19
s 1014
= 1090 1
s 20
s 1012
= 1093 1
+ 17 9
+ 97 672
= 1096 98
= 1 241
subst 1098 225 9 723 339
refl 1095
law 1100
subst 1097 9 225 1099 1101
= 1 1096
addS 17 8
law 1104
subst 1103 1095 1092 1105 1101
subst 1094 1095 1065 1102 1106
= 1090 221
refl 1089
law 1109
subst 1108 19 20 137 1110
subst 1091 1092 1065 1107 1111
addS 18 1
law 1113
subst 1088 1089 1065 1112 1114
intro 1115
gen 1116
mp 1068 1086 1117
gen 1118
gen 1119
mp 24 1063 1120
intro 1121
+ 221 5
= 225 1123
imp 14 1124
all 1125
= 229 2
ind 14
+ 0 5
= 1 1129
refl 2
law 1131
subst 1130 2 1 909 1132
subst 487 1 2 1133 327
mp 1127 1128 1134
= 672 1
s 13
+ 6 17
= 1 1138
spec 11 1 137
spec 10 5 1140
refl 1123
law 1142
subst 1139 1123 1137 1141 1143
= 672 221
refl 9
law 1146
subst 1145 8 13 137 1147
subst 1136 1137 1123 1144 1148
subst 242 9 1123 1149 723
intro 1150
gen 1151
mp 1126 1135 1152
gen 1153
mp 16 1122 1154
intro 1155
+ 6 221
s 225
= 1157 1158
imp 10 1159
all 1160
+ 221 0
= 1162 324
ind 10
+ 6 0
= 1165 1
= 6 221
refl 221
law 1168
subst 1167 1 229 1079 1169
add0 221
law 1171
subst 1166 221 324 1170 1172
mp 1163 1164 1173
+ 118 6
= 1175 1
s 7
s 243
= 1178 1
s 9
s 672
= 1181 221
refl 1180
law 1183
subst 1182 9 225 1099 1184
= 1178 221
refl 1177
law 1187
subst 1186 7 9 137 1188
subst 1179 1180 1158 1185 1189
addS 6 1
law 1191
subst 1176 1177 1158 1190 1192
intro 1193
gen 1194
mp 1161 1174 1195
gen 1196
mp 12 1156 1197
intro 1198
+ 0 221
= 1200 221
imp 3 1201
all 1202
+ 0 0
= 1204 0
ind 3
add0 0
law 1207
mp 1205 1206 1208
+ 0 6
= 1210 1
s 2
s 1129
= 1213 221
refl 1212
law 1215
subst 1214 2 1 137 1216
addS 0 1
law 1218
subst 1211 1212 221 1217 1219
intro 1220
gen 1221
mp 1203 1209 1222
mp 4 1199 1223"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → ((n0 = (Nat.succ 0)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → ((n0 = (Nat.succ 0)) → False))) :=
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
