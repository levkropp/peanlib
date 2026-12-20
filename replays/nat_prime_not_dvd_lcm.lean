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
v n2
= 27 28
imp 29 7
all 30
imp 31 7
imp 32 7
= 27 11
imp 34 7
all 35
imp 36 7
imp 37 7
* 28 3
= 39 11
imp 40 7
all 41
imp 42 7
* 13 3
= 44 11
imp 45 7
all 46
imp 47 7
imp 37 43
imp 48 49
all 50
imp 51 7
imp 43 52
imp 53 7
imp 54 7
imp 37 55
imp 56 7
imp 57 48
all 58
imp 59 7
imp 38 60
imp 33 61
imp 26 62
all 63
all 64
all 65"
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
hyp
= 952 137
imp 974 89
all 975
imp 976 89
= 1 137
imp 957 978
imp 507 979
all 980
imp 981 89
imp 977 982
imp 983 89
imp 921 937
all 985
imp 986 89
imp 429 987
imp 988 89
imp 989 89
imp 917 990
imp 991 89
imp 992 921
all 993
imp 494 89
imp 995 917
imp 994 996
imp 984 997
= 952 433
imp 999 89
all 1000
imp 1001 89
= 1 433
imp 957 1003
imp 729 1004
all 1005
imp 1006 89
imp 1002 1007
imp 1008 89
* 725 1
= 1010 5
imp 1011 89
all 1012
imp 1013 89
imp 945 1014
all 1015
= 436 17
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
imp 1021 921
imp 1016 1022
imp 1009 1023
all 1024
spec 971 17 973
spec 1025 5 1026
spec 998 1 1027
mp 963 1028 973
mp 965 1029 973
mp 966 1030 973
mp 406 973 1031
intro 1032
intro 1033
intro 1034
intro 1035
gen 1036
gen 1037
gen 1038
intro 1039
imp 792 406
imp 406 792
imp 1042 89
imp 1041 1043
imp 372 797
all 1045
imp 507 765
imp 249 1047
all 1048
= 59 156
imp 1050 89
all 1051
imp 1052 89
imp 1053 249
imp 249 1053
imp 1055 89
imp 1054 1056
imp 1057 89
imp 1049 1058
all 1059
spec 823 5 973
spec 1060 1 1061
spec 821 17 1062
mp 981 973 973
intro 1064
intro 1065
mp 983 973 1066
intro 1067
dne 1068
spec 980 1 1069
mp 372 1070 973
mp 957 1071 973
subst 372 1 122 1072 973
mp 494 973 1073
intro 1074
dne 1075
intro 1076
intro 1077
gen 1078
mp 1046 1063 1079
mp 1041 973 973
intro 1081
intro 1082
mp 1044 1080 1083
intro 1084
dne 1085
imp 992 89
all 1087
imp 1088 89
spec 949 5 973
spec 1089 1 1090
= 469 536
imp 1092 89
all 1093
imp 1094 89
imp 429 921
imp 1020 1096
= 1010 17
imp 1098 89
all 1099
imp 1100 89
imp 429 1014
imp 1101 1102
all 1103
spec 700 122 973
spec 1104 1 1105
spec 1097 69 1106
imp 930 921
spec 1108 1 973
mp 945 1109 973
mp 917 1107 1110
= 70 536
imp 1112 89
all 1113
imp 1114 89
= 316 536
imp 1116 89
all 1117
imp 1118 89
mp 942 973 973
intro 1120
intro 1121
mp 944 973 1122
intro 1123
dne 1124
mp 939 973 973
intro 1126
intro 1127
mp 941 1125 1128
intro 1129
dne 1130
spec 938 69 1131
= 69 69
spec 1117 5 973
refl 69
law 1135
mp 1133 1134 1136
intro 1137
mp 1119 1132 1138
* 5 17
= 1140 69
spec 1113 17 973
= 1 536
* 1 122
= 316 1144
spec 66 17 973
spec 1145 5 1146
subst 1143 69 1140 1147 1136
mp 1141 1142 1148
intro 1149
mp 1115 1139 1150
mp 803 1111 1151
mp 1095 973 1152
intro 1153
gen 1154
mp 947 1091 1155
intro 1156
dne 1157
mp 792 1086 1158
intro 1159
intro 1160
intro 1161
gen 1162
gen 1163
gen 1164
mp 972 1040 1165
intro 1166
imp 507 373
all 1168
imp 1169 89
imp 249 1170
imp 1171 89
imp 1172 89
imp 372 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
spec 695 5 973
spec 1178 1 1179
imp 930 89
all 1181
imp 1182 89
imp 913 89
all 1184
* 433 137
= 295 1186
imp 1187 89
imp 294 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
imp 340 1193
imp 1194 89
imp 554 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
spec 562 69 973
spec 1200 1 1201
imp 921 429
imp 1014 1203
all 1204
imp 1205 89
imp 917 1206
imp 1207 89
imp 1208 89
imp 921 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
spec 1212 1 973
= 826 1186
imp 1216 89
imp 535 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
imp 315 1222
imp 1223 89
imp 825 1224
imp 1225 89
imp 1226 1211
imp 738 1227
= 70 725
imp 1229 89
all 1230
imp 1231 89
= 70 433
imp 1233 89
all 1234
imp 1235 89
v n7
= 59 1237
imp 1238 89
all 1239
imp 1240 89
imp 729 368
imp 1241 1242
all 1243
imp 1244 89
imp 1236 1245
imp 1246 89
imp 1247 89
imp 1232 1248
imp 1249 89
* 725 433
= 295 1251
imp 1252 89
imp 294 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 340 1258
imp 1259 89
imp 554 1260
imp 1261 89
* 1237 1
= 1263 5
imp 1264 89
all 1265
imp 1266 89
imp 1014 429
imp 1267 1268
all 1269
imp 1270 89
imp 921 1271
imp 1272 89
imp 1273 89
imp 1014 1274
imp 1275 89
imp 1262 1276
imp 1250 1277
all 1278
= 70 1237
imp 1280 89
all 1281
imp 1282 89
v n8
= 59 1284
imp 1285 89
all 1286
imp 1287 89
imp 1288 894
all 1289
imp 1290 89
imp 893 1291
imp 1292 89
imp 1293 89
imp 1283 1294
imp 1295 89
* 1237 122
= 295 1297
imp 1298 89
imp 294 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 340 1304
imp 1305 89
imp 554 1306
imp 1307 89
* 1284 1
= 1309 5
imp 1310 89
all 1311
imp 1312 89
imp 1313 922
all 1314
imp 1315 89
imp 406 1316
imp 1317 89
imp 1318 89
imp 1267 1319
imp 1320 89
imp 1308 1321
imp 1296 1322
all 1323
all 1324
spec 935 122 973
spec 1325 17 1326
spec 1279 5 1327
spec 1228 1 1328
mp 902 1329 973
mp 913 1330 973
mp 930 1215 1331
intro 1332
mp 1214 973 1333
intro 1334
gen 1335
mp 1185 1202 1336
intro 1337
dne 1338
mp 1183 973 1339
intro 1340
gen 1341
mp 689 1180 1342
intro 1343
dne 1344
gen 1345
gen 1346
mp 950 1167 1347
intro 1348
imp 334 89
mp 899 973 973
intro 1351
intro 1352
mp 901 973 1353
intro 1354
dne 1355
mp 893 973 973
intro 1357
intro 1358
mp 898 1356 1359
intro 1360
dne 1361
spec 1018 1 973
= 122 203
imp 1364 89
all 1365
spec 208 17 973
mp 711 1367 973
= 434 17
* 434 203
= 1370 230
* 725 17
* 1372 203
* 122 203
= 1373 1374
= 1372 122
imp 1375 1376
* 1297 203
= 1378 231
= 1297 5
imp 1379 1380
all 1381
spec 239 434 973
spec 1382 17 1383
spec 1377 1 1384
* 1372 1
= 1386 316
* 1372 137
= 1388 1
* 433 158
* 725 156
= 1391 1
= 1251 1
* 1 137
= 469 1394
spec 66 122 973
spec 1395 17 1396
= 1 594
imp 647 309
+ 594 1
= 1400 1251
imp 1401 89
imp 603 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
imp 653 1407
imp 1408 89
imp 1399 1409
imp 1410 89
= 469 1251
imp 1412 89
all 1413
imp 1414 89
* 1237 725
= 436 1416
imp 1417 89
all 1418
imp 1419 89
= 137 0
imp 1421 201
= 260 433
imp 1423 89
all 1424
imp 1425 89
= 7 725
imp 1427 89
all 1428
imp 1429 89
+ 434 1
= 1431 1416
imp 1432 89
imp 1430 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1426 1438
imp 1439 89
imp 1422 1440
imp 1441 89
imp 1442 1412
imp 1420 1443
= 433 0
imp 1445 201
= 260 725
imp 1447 89
all 1448
imp 1449 89
= 7 1237
imp 1451 89
all 1452
imp 1453 89
* 725 5
+ 1455 1
= 1456 17
imp 1457 89
imp 1454 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
imp 1450 1463
imp 1464 89
imp 1446 1465
imp 1466 89
imp 1467 918
imp 1101 1468
all 1469
spec 858 122 973
spec 1470 1186 1471
spec 1444 17 1472
= 469 725
imp 1474 89
all 1475
imp 1476 89
= 436 1237
imp 1478 89
all 1479
imp 1480 89
* 1237 5
= 436 1482
imp 1483 89
all 1484
imp 1485 89
imp 1481 1486
= 1010 69
imp 1488 89
all 1489
imp 1490 89
imp 1101 1491
all 1492
spec 795 122 973
spec 1493 433 1494
spec 1487 137 1495
= 469 433
imp 1497 89
all 1498
imp 1499 89
imp 729 507
imp 1241 1501
all 1502
imp 1503 89
imp 1500 1504
imp 1505 89
imp 1506 89
imp 1477 1507
mp 1477 973 973
intro 1509
intro 1510
mp 1508 973 1511
intro 1512
dne 1513
mp 1477 1496 1514
mp 1415 1473 1515
mp 1411 1516 973
refl 536
law 1518
subst 1398 536 1186 1517 1519
subst 1393 536 749 1397 1520
= 1391 1010
refl 1390
law 1523
subst 1522 158 137 973 1524
subst 1392 1186 749 1521 1525
* 122 433
* 5 1527
= 1 1391
* 5 122
* 433 1530
* 725 744
= 1532 1
* 433 122
* 5 1534
* 725 137
* 17 1536
= 1537 70
* 1 725
= 1010 1539
spec 66 433 973
spec 1540 122 1541
refl 1535
law 1543
subst 1538 1534 1527 1542 1544
* 5 433
* 1546 122
* 17 725
* 1548 1
* 17 1010
= 1549 1550
* 158 1
* 122 59
= 1552 1553
all 1554
spec 86 5 973
spec 1555 433 1556
spec 1551 122 1557
* 434 122
= 1388 1394
spec 1540 5 1541
refl 1559
law 1562
subst 1560 434 1546 1561 1563
= 1 1388
* 725 70
= 1386 1566
* 1482 1
* 1237 59
= 1568 1569
all 1570
spec 86 433 973
spec 1571 5 1572
spec 1567 122 1573
subst 1565 1559 1531 1574 1563
subst 1533 1559 1547 1564 1575
subst 1533 1547 1535 1558 1576
subst 1533 1535 1528 1545 1577
spec 1395 5 1396
subst 1522 158 1530 1579 1524
subst 1392 1531 1528 1578 1580
subst 1529 1390 1528 1581 1524
* 1548 137
= 1583 1
subst 1584 1535 1528 1545 1558
subst 1389 1547 1528 1585 1564
subst 1389 1528 1390 1582 1586
subst 1389 1390 749 1526 1587
subst 1387 122 203 973 1588
mp 1371 1385 1589
mp 1369 973 1590
intro 1591
gen 1592
mp 1366 1368 1593
intro 1594
dne 1595
mp 914 1363 1596
intro 1597
mp 1020 973 1598
intro 1599
gen 1600
mp 892 1362 1601
intro 1602
dne 1603
mp 917 973 1604
mp 889 973 973
intro 1606
intro 1607
mp 901 973 1608
intro 1609
dne 1610
= 469 17
imp 1612 89
all 1613
imp 1614 89
spec 1613 1 973
= 467 17
* 467 203
= 1618 230
* 433 17
* 1620 203
= 1621 1374
= 1620 122
imp 1622 1623
* 725 122
* 1625 203
= 1626 231
= 1625 5
imp 1627 1628
all 1629
spec 239 467 973
spec 1630 17 1631
spec 1624 1 1632
* 1620 1
= 1634 316
* 1620 137
= 1636 1
* 158 137
* 156 433
= 1639 1
* 1 433
= 1639 1641
refl 1638
law 1643
subst 1642 158 433 973 1644
subst 1640 1186 749 1521 1645
* 122 137
* 5 1647
= 1 1639
* 1530 137
* 744 1
* 17 469
= 1651 1652
spec 1555 122 1556
spec 1653 137 1654
subst 1642 158 1530 1579 1644
subst 1640 1650 1648 1655 1656
subst 1649 1638 1648 1657 1644
* 5 137
* 1659 122
* 739 137
= 1661 1
* 5 594
* 17 1186
= 1664 70
= 436 1641
spec 66 137 973
spec 1666 122 1667
refl 1663
law 1669
subst 1665 594 1647 1668 1670
* 739 1
* 17 436
= 1672 1673
spec 1555 137 1556
spec 1674 122 1675
subst 1662 1663 1648 1671 1676
= 1636 1394
spec 1666 5 1667
* 467 122
refl 1680
law 1681
subst 1678 467 1659 1679 1682
subst 1637 1660 1648 1677 1683
subst 1637 1648 1638 1658 1684
subst 1637 1638 749 1646 1685
subst 1635 122 203 973 1686
mp 1619 1633 1687
mp 1617 973 1688
intro 1689
gen 1690
mp 1366 1368 1691
intro 1692
dne 1693
mp 403 1616 1694
intro 1695
mp 1615 973 1696
intro 1697
gen 1698
mp 888 1611 1699
intro 1700
dne 1701
mp 406 973 1702
= 436 1659
imp 1704 89
all 1705
= 436 1546
imp 1707 89
all 1708
imp 1709 89
* 5 725
= 436 1711
imp 1712 89
all 1713
imp 1714 89
imp 1508 89
= 436 725
imp 1717 89
all 1718
imp 1719 89
imp 1241 729
imp 1288 1721
all 1722
imp 1723 89
imp 1720 1724
imp 1725 89
imp 1726 89
imp 1481 1727
imp 1728 89
* 17 1237
= 59 1730
imp 1731 89
all 1732
imp 1733 89
= 59 1548
imp 1735 89
all 1736
imp 1737 89
imp 1738 743
imp 1734 1739
imp 1729 1740
= 1010 1284
imp 1742 89
all 1743
imp 1744 89
= 1010 1237
imp 1746 89
all 1747
imp 1748 89
v n9
= 59 1750
imp 1751 89
all 1752
imp 1753 89
imp 1288 1241
imp 1754 1755
all 1756
imp 1757 89
imp 1749 1758
imp 1759 89
imp 1760 89
imp 1745 1761
imp 1762 89
* 17 1284
= 59 1764
imp 1765 89
all 1766
imp 1767 89
imp 1734 1738
imp 1768 1769
imp 1763 1770
all 1771
= 316 1750
imp 1773 89
all 1774
imp 1775 89
= 316 1284
imp 1777 89
all 1778
imp 1779 89
v n10
= 59 1781
imp 1782 89
all 1783
imp 1784 89
imp 1754 372
imp 1785 1786
all 1787
imp 1788 89
imp 1780 1789
imp 1790 89
imp 1791 89
imp 1776 1792
imp 1793 89
* 17 1750
= 59 1795
imp 1796 89
all 1797
imp 1798 89
imp 1768 753
imp 1799 1800
imp 1794 1801
all 1802
all 1803
= 316 1781
imp 1805 89
all 1806
imp 1807 89
v n11
= 59 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 730
all 1814
imp 1815 89
imp 724 1816
imp 1817 89
imp 1818 89
imp 1808 1819
imp 1820 89
* 17 1781
= 59 1822
imp 1823 89
all 1824
imp 1825 89
imp 1826 754
imp 1821 1827
all 1828
all 1829
all 1830
spec 760 433 973
spec 1831 137 1832
spec 1804 122 1833
spec 1772 1 1834
spec 1741 137 1835
mp 1716 1836 973
spec 1540 1 1541
= 1 1455
refl 436
law 1840
subst 1839 436 5 973 1841
subst 610 436 1641 1838 1842
subst 1014 5 1641 1843 973
mp 1715 1837 1844
spec 1708 1 973
spec 1666 1 1667
mp 1395 1846 1847
intro 1848
mp 1710 1845 1849
spec 492 1 973
= 433 203
imp 1852 89
all 1853
imp 1421 89
spec 208 137 973
mp 1855 1856 973
= 467 122
= 1618 1374
* 137 203
= 1621 1860
= 1620 137
imp 1861 1862
spec 1630 122 1631
spec 1863 1 1864
= 1634 469
* 1620 725
= 1867 1
* 1186 5
* 1251 17
= 1870 1
* 1416 5
* 1284 1237
* 1873 17
= 1874 1
* 1237 1455
* 1237 17
* 1284 1877
= 1878 1
* 1237 739
* 122 725
* 1284 1881
= 1882 1
* 1877 433
* 1284 122
* 1885 725
= 1886 1539
refl 1884
law 1888
subst 1887 1877 122 973 1889
* 433 1237
* 17 1891
= 1 1886
= 1886 1
* 1730 433
* 122 1284
* 1896 725
= 1897 1
* 1237 433
* 17 1899
* 1284 725
* 122 1901
= 1902 316
* 1 1284
= 1309 1904
spec 66 1237 973
spec 1905 433 1906
refl 1900
law 1908
subst 1903 1899 1891 1907 1909
* 1896 1
* 122 1309
= 1911 1912
* 467 1
* 137 59
= 1914 1915
all 1916
spec 86 17 973
spec 1917 1237 1918
spec 1913 433 1919
subst 1898 1900 1892 1910 1920
spec 1905 17 1906
subst 1887 1877 1730 1922 1889
subst 1894 1895 1892 1921 1923
subst 1893 1884 1892 1924 1889
* 1885 1
* 1284 316
= 1926 1927
* 1750 5
* 1929 1
* 1750 59
= 1930 1931
all 1932
spec 86 1237 973
spec 1933 17 1934
spec 1928 433 1935
subst 1893 1884 1880 1936 1889
subst 1883 1884 1895 1923 1937
subst 1883 1895 1900 1920 1938
subst 1883 1900 1892 1910 1939
subst 1883 1892 1884 1925 1940
subst 1883 1884 1527 1890 1941
= 1878 1309
refl 1876
law 1944
subst 1943 1455 739 973 1945
subst 1879 1880 1527 1942 1946
* 725 1237
* 5 1948
= 1 1878
* 1237 1711
* 1284 1730
= 1952 1
* 5 1416
* 17 1873
= 1955 70
spec 1905 725 1906
refl 1954
law 1958
subst 1956 1416 1948 1957 1959
* 5 1237
* 1961 725
* 1764 1
* 17 1309
= 1963 1964
spec 1555 1237 1556
spec 1965 725 1966
* 1482 725
* 1284 17
* 1969 1237
* 1 1237
= 1970 1971
spec 1905 5 1906
refl 1968
law 1974
subst 1972 1482 1961 1973 1975
= 1 1970
* 1969 1
* 1284 70
= 1978 1979
spec 1933 5 1934
spec 1980 725 1981
subst 1977 1968 1951 1982 1975
subst 1953 1968 1962 1976 1983
subst 1953 1962 1954 1967 1984
subst 1953 1954 1949 1960 1985
= 1263 1971
spec 66 725 973
spec 1987 5 1988
subst 1943 1455 1711 1989 1945
subst 1879 1951 1949 1986 1990
subst 1950 1876 1949 1991 1945
* 1948 5
* 1237 1284
* 1994 17
= 1995 1
* 725 1961
* 1237 1764
= 1998 1
* 1711 1237
* 1730 1
* 17 1263
= 2001 2002
spec 1555 725 1556
spec 2003 1237 2004
* 1455 1237
* 1877 1284
= 2007 1904
refl 2006
law 2009
subst 2008 1455 1711 1989 2010
= 1 2007
* 1877 1
* 1237 70
= 2013 2014
* 1284 5
* 2016 1
* 1284 59
= 2017 2018
all 2019
spec 86 725 973
spec 2020 5 2021
spec 2015 1237 2022
subst 2012 2006 1997 2023 2010
subst 1999 2006 2000 2011 2024
subst 1999 2000 1949 2005 2025
* 725 1482
* 1237 1969
= 2028 1263
refl 2027
law 2030
subst 2029 1482 1961 1973 2031
* 1994 1
* 1237 1309
= 2033 2034
spec 2020 1237 2021
spec 2035 5 2036
subst 1996 2027 1997 2032 2037
subst 1996 1997 1949 2026 2038
* 1 17
= 1874 2040
refl 1872
law 2042
subst 2041 1416 1948 1957 2043
subst 1875 1993 1949 2039 2044
subst 1875 1949 1876 1992 2045
subst 1875 1876 1527 1947 2046
= 1870 2040
imp 1445 1421
+ 1251 1
= 2050 1873
imp 2051 89
imp 1454 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 1450 2057
imp 2058 89
imp 2049 2059
imp 2060 89
= 1010 1873
imp 2062 89
all 2063
imp 2064 89
* 1750 1284
= 1263 2066
imp 2067 89
all 2068
imp 2069 89
= 725 0
imp 2071 201
= 260 1237
imp 2073 89
all 2074
imp 2075 89
= 7 1284
imp 2077 89
all 2078
imp 2079 89
+ 1482 1
= 2081 2066
imp 2082 89
imp 2080 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2076 2088
imp 2089 89
imp 2072 2090
imp 2091 89
imp 2092 2062
imp 2070 2093
= 1309 17
imp 2095 89
all 2096
imp 2097 89
= 1237 0
imp 2099 201
= 260 1284
imp 2101 89
all 2102
imp 2103 89
= 7 1750
imp 2105 89
all 2106
imp 2107 89
+ 2016 1
= 2109 17
imp 2110 89
imp 2108 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2104 2116
imp 2117 89
imp 2100 2118
imp 2119 89
imp 2120 1264
imp 2098 2121
all 2122
spec 858 433 973
spec 2123 1416 2124
spec 2094 137 2125
= 1263 1750
imp 2127 89
all 2128
imp 2129 89
= 1263 1929
imp 2131 89
all 2132
imp 2133 89
imp 2130 2134
= 1309 69
imp 2136 89
all 2137
imp 2138 89
imp 2098 2139
all 2140
spec 795 433 973
spec 2141 1237 2142
spec 2135 725 2143
mp 1745 973 973
intro 2145
intro 2146
mp 1762 973 2147
intro 2148
dne 2149
mp 1745 2144 2150
mp 2065 2126 2151
mp 2061 2152 973
refl 1869
law 2154
subst 2048 1186 1416 2153 2155
subst 1871 1872 1527 2047 2156
* 137 433
* 5 2158
= 1 1870
* 2158 5
* 433 725
* 2162 17
= 2163 1
* 137 1546
* 433 1548
= 2166 1
* 1659 433
spec 1674 433 1675
* 467 433
= 1867 1539
refl 2170
law 2172
subst 2171 467 1659 1679 2173
= 1 1867
* 433 70
= 1634 2176
* 1455 1
* 725 59
= 2178 2179
all 2180
spec 86 137 973
spec 2181 5 2182
spec 2177 433 2183
subst 2175 2170 2165 2184 2173
subst 2167 2170 2168 2174 2185
subst 2167 2168 2159 2169 2186
* 137 434
* 433 1372
= 2189 436
refl 2188
law 2191
subst 2190 434 1546 1561 2192
* 2162 1
* 433 1010
= 2194 2195
spec 2181 433 2182
spec 2196 5 2197
subst 2164 2188 2165 2193 2198
subst 2164 2165 2159 2187 2199
spec 1540 137 1541
subst 2048 1186 2158 2201 2155
subst 1871 2161 2159 2200 2202
subst 2160 1869 2159 2203 2155
subst 1868 2168 2159 2169 2174
subst 1868 2159 1869 2204 2205
subst 1868 1869 1527 2157 2206
subst 1866 433 203 973 2207
mp 1859 1865 2208
mp 1858 973 2209
intro 2210
gen 2211
mp 1854 1857 2212
intro 2213
dne 2214
mp 395 1851 2215
intro 2216
mp 494 973 2217
intro 2218
gen 2219
mp 1706 1850 2220
intro 2221
dne 2222
mp 398 973 2223
intro 2224
gen 2225
mp 920 973 2226
intro 2227
dne 2228
intro 2229
intro 2230
gen 2231
mp 924 1703 2232
intro 2233
mp 927 1605 2234
intro 2235
mp 930 973 2236
intro 2237
= 1 5
= 871 594
imp 2240 89
imp 869 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 865 2246
imp 2247 89
imp 861 2248
imp 2249 89
= 871 1186
imp 2251 89
imp 869 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 865 2257
imp 2258 89
imp 861 2259
imp 2260 89
imp 2261 201
spec 884 536 973
spec 2262 1 2263
imp 201 334
+ 1140 1
= 2266 1186
imp 2267 89
imp 344 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
imp 264 2273
imp 2274 89
imp 2265 2275
imp 2276 89
subst 2277 5 0 973 973
mp 2250 2264 2278
refl 1
law 2280
subst 2239 1 0 2279 2281
= 316 0
imp 2283 89
all 2284
imp 2285 89
= 48 5
imp 2287 89
all 2288
imp 2289 89
imp 917 2290
imp 921 2291
all 2292
imp 2293 89
imp 2286 2294
imp 2295 89
= 469 0
imp 2297 89
all 2298
imp 2299 89
spec 102 122 973
mp 2300 973 2301
spec 102 17 973
mp 2286 973 2303
imp 1014 917
imp 1477 2305
all 1097
spec 700 17 973
spec 2307 137 2308
spec 2306 1 2309
mp 720 973 973
intro 2311
intro 2312
mp 737 973 2313
intro 2314
dne 2315
mp 720 2310 2316
mp 921 2317 973
subst 249 17 0 973 2318
intro 2319
intro 2320
gen 2321
mp 2293 2304 2322
intro 2323
mp 2296 2302 2324
intro 2325
subst 1211 0 1 2282 2326
mp 930 973 2327
intro 2328
mp 1350 2238 2329
intro 2330
dne 2331
intro 2332
intro 2333
gen 2334
gen 2335
gen 2336
gen 2337
mp 936 1349 2338
intro 2339
mp 861 973 973
intro 2341
intro 2342
mp 881 973 2343
intro 2344
dne 2345
refl 0
law 2347
mp 860 2346 2348
intro 2349
gen 2350
gen 2351
mp 885 2340 2352
intro 2353
= 158 17
imp 647 89
= 156 1
= 156 469
imp 647 201
= 604 122
imp 2360 89
imp 603 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 653 2366
imp 2367 89
imp 2359 2368
imp 2369 89
imp 647 334
= 157 122
imp 2372 89
imp 603 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 653 2378
imp 2379 89
imp 2371 2380
imp 2381 89
imp 1421 309
+ 1534 1
= 2384 137
imp 2385 89
imp 1430 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 1426 2391
imp 2392 89
imp 2383 2393
imp 2394 89
= 1431 137
imp 2396 89
imp 1430 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 1426 2402
imp 2403 89
imp 1422 2404
imp 2405 89
imp 2406 610
imp 2395 2407
imp 1445 334
+ 1372 1
= 2410 433
imp 2411 89
imp 1454 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
imp 1450 2417
imp 2418 89
imp 2409 2419
imp 2420 89
= 1456 433
imp 2422 89
imp 1454 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 1450 2428
imp 2429 89
imp 1446 2430
imp 2431 89
imp 2432 114
imp 2421 2433
all 2434
= 537 725
imp 2436 89
imp 535 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 315 2442
imp 2443 89
imp 531 2444
imp 2445 89
= 826 725
imp 2447 89
imp 535 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 315 2453
imp 2454 89
imp 825 2455
imp 2456 89
imp 2457 114
imp 2446 2458
all 2459
all 2460
spec 842 17 973
spec 2461 122 2462
spec 2435 5 2463
spec 2408 1 2464
mp 2382 2465 973
+ 316 0
= 2467 17
imp 2468 89
imp 653 2469
imp 2470 89
imp 1421 334
+ 1620 1
= 2473 137
imp 2474 89
imp 1430 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 1426 2480
imp 2481 89
imp 2472 2482
imp 2483 89
imp 2363 2484
imp 2399 2421
all 2486
= 295 433
imp 2488 89
imp 294 2489
imp 2490 89
imp 2491 2446
all 2492
all 2493
spec 552 17 973
spec 2494 122 2495
spec 2487 1 2496
spec 2485 0 2497
= 0 122
imp 2499 89
= 2 137
imp 2501 89
all 2502
imp 2503 89
= 0 1
imp 2505 89
imp 2506 264
imp 112 2507
spec 220 0 973
spec 2508 122 2509
spec 112 122 973
mp 2504 2510 2511
subst 201 0 122 973 2348
mp 647 973 2513
intro 2514
mp 2500 2512 2515
mp 653 973 2516
+ 467 0
= 2518 1
= 1 467
spec 1395 1 1396
refl 316
law 2522
subst 2520 316 1144 2521 2523
+ 1144 0
add0 1144
law 2526
+ 1 0
= 2518 2528
refl 2467
law 2530
subst 2529 316 1144 2521 2531
subst 2519 2525 1144 2527 2532
subst 2519 1144 316 2524 2533
subst 2519 316 17 973 2534
mp 2468 2517 2535
intro 2536
mp 2471 2498 2537
mp 2370 2466 2538
refl 158
law 2540
subst 2358 5 1 2539 2541
subst 2357 316 17 973 2542
mp 2355 973 2543
intro 2544
* 0 17
= 2546 1
= 870 1
= 870 64
refl 122
law 2550
subst 978 122 0 973 2551
refl 48
law 2553
subst 2549 0 122 2552 2554
subst 2548 316 17 973 2555
= 1 870
spec 49 1 973
subst 2557 48 0 2558 2554
spec 49 5 973
subst 2547 0 48 2559 2560
subst 2547 48 17 2556 2561
= 156 2040
subst 2563 122 0 973 2541
subst 2357 870 17 2562 2564
mp 2355 973 2565
intro 2566
mp 2356 2545 2567
intro 2568
dne 2569
mp 2355 973 2570
intro 2571
gen 2572
mp 397 973 2573
intro 2574
dne 2575
intro 2576
intro 2577
gen 2578
gen 2579
gen 2580
mp 859 2354 2581
intro 2582
mp 545 973 973
intro 2584
intro 2585
mp 547 973 2586
intro 2587
dne 2588
= 0 17
imp 2590 89
= 2 122
imp 2592 89
all 2593
imp 2594 89
spec 2508 17 2509
spec 112 17 973
mp 2595 2596 2597
subst 201 0 17 973 2348
mp 309 973 2599
intro 2600
mp 2591 2598 2601
mp 315 2589 2602
= 157 433
imp 2604 89
imp 603 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 653 2610
imp 2611 89
imp 2371 2612
mp 2611 973 973
intro 2614
intro 2615
mp 2613 973 2616
intro 2617
dne 2618
mp 653 2619 2516
= 122 17
imp 2621 197
= 179 433
imp 2623 89
all 2624
imp 2625 89
+ 594 5
= 2627 433
imp 2628 89
imp 2626 2629
imp 2630 89
= 589 725
imp 2632 89
all 2633
imp 2634 89
+ 1186 17
= 2636 725
imp 2637 89
imp 2635 2638
imp 2639 89
= 2384 725
imp 2641 89
imp 1430 2642
imp 2643 89
= 137 122
imp 2645 611
imp 2646 89
imp 2644 2647
imp 2640 2648
= 568 1237
imp 2650 89
all 2651
imp 2652 89
+ 1251 122
= 2654 1237
imp 2655 89
imp 2653 2656
imp 2657 89
= 1456 1237
imp 2659 89
imp 1454 2660
imp 2661 89
= 433 5
= 122 1
imp 2664 89
imp 2663 2665
imp 2666 89
imp 2662 2667
imp 2658 2668
all 2669
= 589 1284
imp 2671 89
all 2672
imp 2673 89
+ 1416 17
= 2675 1284
imp 2676 89
imp 2674 2677
imp 2678 89
= 2081 1284
imp 2680 89
imp 2080 2681
imp 2682 89
= 725 5
imp 2684 611
imp 2685 89
imp 2683 2686
imp 2679 2687
all 2688
all 2689
= 589 1750
imp 2691 89
all 2692
imp 2693 89
+ 1885 17
= 2695 1750
imp 2696 89
imp 2694 2697
imp 2698 89
= 2109 1750
imp 2700 89
imp 2108 2701
imp 2702 89
imp 2703 613
imp 2699 2704
all 2705
all 2706
all 2707
= 595 1781
imp 2709 89
imp 593 2710
imp 2711 89
= 604 1781
imp 2713 89
imp 603 2714
imp 2715 89
imp 2716 613
imp 2712 2717
all 2718
all 2719
all 2720
all 2721
spec 620 433 973
spec 2722 137 2723
spec 2708 122 2724
spec 2690 5 2725
spec 2670 17 2726
spec 2649 1 2727
mp 2631 2728 973
mp 2607 2729 973
mp 2621 973 973
intro 2731
intro 2732
mp 2622 2730 2733
intro 2734
dne 2735
intro 2736
mp 2604 973 973
intro 2738
intro 2739
mp 2606 973 2740
intro 2741
dne 2742
mp 2604 2737 2743
intro 2744
mp 603 973 973
intro 2746
intro 2747
mp 2606 973 2748
intro 2749
dne 2750
mp 603 2745 2751
intro 2752
mp 2607 2753 973
mp 2621 973 2754
intro 2755
gen 2756
mp 2609 2620 2757
intro 2758
dne 2759
intro 2760
mp 538 973 973
intro 2762
intro 2763
mp 540 973 2764
intro 2765
dne 2766
mp 538 2761 2767
intro 2768
mp 535 973 973
intro 2770
intro 2771
mp 540 973 2772
intro 2773
dne 2774
mp 535 2769 2775
intro 2776
mp 541 2777 973
mp 37 973 2778
intro 2779
gen 2780
mp 543 2603 2781
intro 2782
dne 2783
mp 114 973 2784
intro 2785
mp 825 973 973
intro 2787
intro 2788
mp 836 973 2789
intro 2790
dne 2791
mp 309 2792 973
subst 2239 1 0 2793 2281
mp 531 973 973
intro 2795
intro 2796
mp 547 973 2797
intro 2798
dne 2799
mp 309 2800 973
subst 610 0 1 2794 2801
mp 114 973 2802
intro 2803
mp 711 2786 2804
intro 2805
dne 2806
intro 2807
intro 2808
gen 2809
gen 2810
gen 2811
gen 2812
mp 843 2583 2813
intro 2814
imp 753 249
imp 249 753
imp 2817 89
imp 2816 2818
= 59 1647
imp 2820 89
all 2821
imp 2822 89
imp 2823 368
imp 368 2823
imp 2825 89
imp 2824 2826
imp 2827 89
imp 1049 2828
imp 1053 372
imp 372 1053
imp 2831 89
imp 2830 2832
imp 2833 89
imp 799 2834
all 2835
spec 811 5 973
spec 2836 17 2837
spec 2829 1 2838
mp 815 2839 973
mp 2816 973 973
intro 2841
intro 2842
mp 2819 2840 2843
intro 2844
dne 2845
subst 429 69 1140 1147 973
mp 753 2846 2847
intro 2848
mp 816 973 2849
= 70 158
imp 2851 89
all 2852
imp 2853 89
imp 893 2854
spec 795 1 973
spec 794 5 2856
spec 2855 17 2857
mp 249 2858 973
subst 429 1140 69 1148 2859
intro 2860
mp 817 2850 2861
intro 2862
intro 2863
gen 2864
gen 2865
gen 2866
mp 824 2815 2867
intro 2868
* 17 51
spec 53 17 973
= 59 158
imp 2872 89
all 2873
imp 2874 89
imp 368 776
imp 249 2876
all 2877
imp 2878 89
imp 772 2879
imp 2880 89
imp 2881 89
imp 97 2882
imp 2883 89
= 55 122
imp 2885 89
all 2886
imp 2887 89
imp 372 776
imp 368 2889
all 2890
imp 2891 89
imp 2888 2892
imp 2893 89
imp 2894 89
imp 772 2895
imp 2896 89
= 59 594
imp 2898 89
all 2899
imp 2900 89
* 137 51
= 59 2902
imp 2903 89
all 2904
imp 2905 89
imp 2901 2906
imp 1053 2907
imp 2897 2908
= 55 137
imp 2910 89
all 2911
imp 2912 89
imp 507 776
imp 372 2914
all 2915
imp 2916 89
imp 2913 2917
imp 2918 89
imp 2919 89
imp 2888 2920
imp 2921 89
= 59 2870
imp 2923 89
all 2924
imp 2925 89
imp 748 2926
imp 753 2927
imp 2922 2928
all 2929
imp 729 372
imp 507 2931
all 2932
imp 2933 89
imp 720 2934
imp 2935 89
imp 2936 89
imp 724 2937
imp 2938 89
imp 743 753
imp 748 2940
imp 2939 2941
all 2942
all 2943
spec 760 1 973
spec 759 5 2945
spec 2944 51 2946
spec 2930 17 2947
spec 2909 1 2948
spec 787 1 973
spec 786 5 2950
mp 799 2951 973
mp 2884 2949 2952
= 2040 70
spec 2873 17 973
= 1 158
spec 1145 1 1146
refl 70
law 2958
subst 2956 70 2040 2957 2959
mp 2954 2955 2960
intro 2961
mp 2875 2953 2962
mp 803 2963 973
subst 429 2870 17 2871 2964
intro 2965
mp 804 973 2966
= 70 467
imp 2968 89
all 2969
imp 2970 89
imp 889 2971
spec 794 17 2856
spec 2972 5 2973
mp 368 2974 973
intro 2975
mp 805 2967 2976
intro 2977
intro 2978
gen 2979
gen 2980
gen 2981
mp 812 2869 2982
intro 2983
* 122 64
= 2985 69
spec 1093 64 973
* 137 1140
= 2988 1
* 316 5
* 467 17
= 2991 2040
refl 2990
law 2993
subst 2992 316 17 973 2994
= 1 2991
* 434 1
* 433 59
= 2997 2998
all 2999
spec 86 122 973
spec 3000 1 3001
spec 1916 5 3002
subst 2996 2990 2985 3003 2994
subst 2989 2990 69 2995 3004
mp 2986 2987 3005
intro 3006
mp 1095 973 3007
intro 3008
gen 3009
mp 397 973 3010
intro 3011
dne 3012
intro 3013
gen 3014
gen 3015
gen 3016
mp 796 2984 3017
intro 3018
spec 97 5 973
mp 772 973 3020
spec 97 1 973
mp 97 973 3022
spec 763 1 973
spec 762 51 3024
spec 1045 1 973
mp 368 3026 973
mp 249 3027 973
mp 765 3025 3028
intro 3029
intro 3030
gen 3031
mp 779 3023 3032
intro 3033
mp 782 3021 3034
intro 3035
intro 3036
gen 3037
gen 3038
mp 788 3019 3039
intro 3040
spec 92 5 973
subst 406 5 1 973 3042
intro 3043
gen 3044
gen 3045
mp 764 3041 3046
intro 3047
= 59 1881
imp 3049 89
all 3050
imp 3051 89
= 59 1527
imp 3053 89
all 3054
imp 3055 89
* 137 1237
= 59 3057
imp 3058 89
all 3059
imp 3060 89
* 137 725
= 59 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 249
imp 3061 3067
all 3068
imp 3069 89
imp 3056 3070
imp 3071 89
imp 3072 89
imp 3052 3073
imp 3074 89
imp 3075 89
all 3076
* 433 1284
= 59 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 373
all 3083
imp 3084 89
imp 249 3085
imp 3086 89
imp 3087 89
imp 3061 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
spec 695 1659 973
spec 3093 1530 3094
= 70 1647
imp 3096 89
all 3097
imp 3098 89
= 316 1527
imp 3100 89
all 3101
imp 3102 89
= 316 1881
imp 3104 89
all 3105
imp 3106 89
mp 3072 973 973
intro 3108
intro 3109
mp 3074 973 3110
intro 3111
dne 3112
mp 3069 973 973
intro 3114
intro 3115
mp 3071 3113 3116
intro 3117
dne 3118
spec 3068 17 3119
= 739 739
spec 3105 433 973
refl 739
law 3123
mp 3121 3122 3124
intro 3125
mp 3107 3120 3126
= 744 744
spec 3101 137 973
refl 744
law 3130
mp 3128 3129 3131
intro 3132
mp 3103 3127 3133
= 316 2158
imp 3135 89
all 3136
imp 3137 89
= 70 2158
imp 3139 89
all 3140
imp 3141 89
imp 406 917
imp 494 3143
spec 2307 5 2308
spec 3144 1647 3145
= 316 3062
imp 3147 89
all 3148
imp 3149 89
= 316 3057
imp 3151 89
all 3152
imp 3153 89
= 59 1891
imp 3155 89
all 3156
imp 3157 89
imp 3158 368
imp 3082 3159
= 70 3062
imp 3161 89
all 3162
imp 3163 89
all 3160
imp 3165 89
imp 3164 3166
= 70 3057
imp 3168 89
all 3169
imp 3170 89
imp 3167 89
imp 3172 89
imp 3171 3173
mp 3172 973 973
intro 3175
intro 3176
mp 3174 973 3177
intro 3178
dne 3179
mp 3165 973 973
intro 3181
intro 3182
mp 3167 3180 3183
intro 3184
dne 3185
spec 3160 17 3186
mp 3154 3187 973
mp 3150 3188 973
mp 398 3146 3189
= 59 2162
imp 3191 89
all 3192
imp 3193 89
= 1634 434
imp 3195 89
all 3196
imp 3197 89
imp 429 3198
= 1386 1455
imp 3200 89
all 3201
imp 3202 89
imp 429 3203
all 3204
spec 709 122 973
spec 3205 1 3206
spec 3199 137 3207
mp 1726 973 973
intro 3209
intro 3210
mp 1728 973 3211
intro 3212
dne 3213
mp 1723 973 973
intro 3215
intro 3216
mp 1725 3214 3217
intro 3218
dne 3219
spec 1722 1 3220
= 1914 3057
imp 3222 89
all 3223
imp 3224 89
imp 3198 429
imp 1855 3226
imp 1445 89
imp 3203 429
imp 3228 3229
all 3230
spec 715 122 973
spec 3231 1 3232
spec 3227 725 3233
mp 2356 3234 973
subst 2520 316 5 973 2523
mp 3171 973 973
intro 3237
intro 3238
mp 3174 973 3239
intro 3240
dne 3241
subst 3082 5 316 3236 3242
mp 3225 3235 3243
mp 1241 3221 3244
= 1914 3062
imp 3246 89
all 3247
imp 3248 89
spec 3227 433 3233
mp 2356 3250 973
mp 3164 973 973
intro 3252
intro 3253
mp 3167 3180 3254
intro 3255
dne 3256
subst 3158 5 316 3236 3257
mp 3249 3251 3258
mp 729 3245 3259
mp 507 3208 3260
subst 3194 316 5 973 3261
mp 3142 3190 3262
mp 3138 973 3263
intro 3264
gen 3265
mp 405 3134 3266
intro 3267
dne 3268
mp 3099 973 3269
intro 3270
gen 3271
mp 3077 3095 3272
intro 3273
dne 3274
mp 753 973 3275
intro 3276
= 1 749
= 1144 0
refl 5
law 3280
subst 335 5 0 973 3281
spec 49 17 973
subst 3279 0 5 3282 3283
refl 1140
law 3285
subst 3278 1140 0 3284 3286
spec 102 1 973
subst 429 0 1140 3287 3288
mp 753 973 3289
intro 3290
mp 1350 3277 3291
intro 3292
dne 3293
intro 3294
intro 3295
intro 3296
gen 3297
gen 3298
gen 3299
gen 3300
gen 3301
mp 761 3048 3302
intro 3303
spec 396 1 973
= 137 203
imp 3306 89
all 3307
spec 208 122 973
mp 2356 3309 973
* 158 203
= 3311 230
* 156 203
= 3313 1374
= 156 122
imp 3314 3315
* 1534 203
= 3317 231
= 1534 5
imp 3318 3319
all 3320
spec 239 158 973
spec 3321 17 3322
spec 3316 1 3323
* 156 1
= 3325 316
* 594 5
* 1186 17
= 3328 1
spec 1666 17 1667
subst 3329 156 744 3330 973
= 1 3328
* 1647 5
* 2158 17
= 3334 1
* 122 1659
* 137 739
= 3337 1
* 137 70
= 3325 3339
spec 3000 5 3001
spec 3340 137 3341
subst 1649 1638 3336 3342 1644
subst 3338 1638 1650 1656 3343
subst 3338 1650 1648 1655 3344
* 122 467
* 137 1620
= 3347 469
refl 3346
law 3349
subst 3348 467 1659 1679 3350
* 2158 1
* 137 436
= 3352 3353
spec 3000 137 3001
spec 3354 5 3355
subst 3335 3346 3336 3351 3356
subst 3335 3336 1648 3345 3357
= 3328 2040
refl 3327
law 3360
subst 3359 594 1647 1668 3361
subst 3329 3333 1648 3358 3362
subst 3332 3327 1648 3363 3361
subst 1640 1648 3327 3364 1657
subst 1640 3327 744 3331 3365
subst 3326 137 203 973 3366
mp 3312 3324 3367
mp 2355 973 3368
intro 3369
gen 3370
mp 3308 3310 3371
intro 3372
dne 3373
mp 426 3305 3374
intro 3375
mp 398 973 3376
intro 3377
gen 3378
mp 705 973 3379
intro 3380
dne 3381
intro 3382
intro 3383
gen 3384
gen 3385
gen 3386
mp 716 3304 3387
intro 3388
* 594 1
= 3390 156
imp 3391 89
all 3392
imp 3393 89
spec 3392 1 973
= 3327 1
* 122 70
* 137 158
= 3398 469
refl 3397
law 3400
subst 3399 70 5 973 3401
* 1 749
= 1 3398
= 3398 1
* 122 2040
* 137 1530
= 3407 1
* 1 536
= 1663 59
refl 3409
law 3411
subst 3410 536 749 1397 3412
* 1144 17
* 1659 1
* 5 469
= 3415 3416
spec 86 1 973
spec 85 122 3418
spec 3417 17 3419
* 316 17
= 1680 1144
refl 3421
law 3423
subst 3422 316 1144 2521 3424
= 1 1680
spec 1916 17 3002
subst 3426 3421 3406 3427 3424
subst 3408 3421 3414 3425 3428
subst 3408 3414 3409 3420 3429
subst 3408 3409 3403 3413 3430
subst 3399 70 2040 2957 3401
subst 3405 3406 3403 3431 3432
subst 3404 3397 3403 3433 3401
* 749 1
= 3333 1
* 17 1144
= 3336 1
* 2040 122
* 1530 1
* 5 316
= 3440 3441
spec 85 17 3418
spec 3442 122 3443
* 70 122
= 1638 1394
refl 3445
law 3447
subst 3446 70 2040 2957 3448
= 1 1638
spec 1917 1 1918
spec 1554 122 3451
subst 3450 3445 3437 3452 3448
subst 3438 3445 3439 3449 3453
subst 3438 3439 3403 3444 3454
* 17 316
= 3346 316
refl 3456
law 3458
subst 3457 316 1144 2521 3459
* 1647 1
* 122 469
= 3461 3462
spec 1917 122 1918
spec 3463 1 3464
subst 3436 3456 3437 3460 3465
subst 3436 3437 3403 3455 3466
= 3327 64
refl 702
law 3469
subst 3468 536 749 1397 3470
subst 3396 3435 3403 3467 3471
subst 3396 3403 3397 3434 3472
subst 3396 3397 158 3402 3473
mp 703 3395 3474
intro 3475
mp 3394 973 3476
intro 3477
gen 3478
mp 428 973 3479
intro 3480
dne 3481
intro 3482
gen 3483
gen 3484
gen 3485
mp 710 3389 3486
intro 3487
= 436 122
imp 3489 89
all 3490
imp 3491 89
= 1915 17
spec 3490 59 973
* 433 69
= 3495 1
* 1620 5
= 3497 1
= 3497 64
refl 1914
law 3500
subst 3499 467 122 973 3501
subst 3498 316 17 973 3502
= 1 3497
spec 2177 1 2183
subst 3504 1914 1915 3505 3501
subst 3496 1914 17 3503 3506
mp 3493 3494 3507
intro 3508
mp 3492 973 3509
intro 3510
gen 3511
mp 397 973 3512
intro 3513
dne 3514
mp 1615 973 3515
intro 3516
gen 3517
mp 397 973 3518
intro 3519
dne 3520
intro 3521
intro 3522
gen 3523
gen 3524
gen 3525
mp 701 3488 3526
intro 3527
= 25 17
imp 3529 89
all 3530
imp 3531 89
= 123 122
imp 3533 89
all 3534
imp 3535 89
imp 3536 1178
= 25 137
imp 3538 89
all 3539
imp 3540 89
imp 3541 690
all 3542
spec 693 5 973
spec 3543 5 3544
spec 3537 1 3545
spec 107 5 973
mp 3532 3546 3547
gen 3548
gen 3549
mp 696 3528 3550
intro 3551
= 25 272
imp 3553 89
all 3554
imp 3555 89
imp 3556 690
all 3557
all 3558
imp 693 3559
all 3560
= 25 0
imp 3562 89
all 3563
imp 3564 89
imp 3565 690
all 3566
all 3567
ind 693
imp 368 250
all 3570
imp 3571 89
imp 92 3572
imp 3573 89
imp 3574 89
imp 249 3575
imp 3576 89
spec 688 1 973
= 70 17
imp 3579 89
all 3580
imp 3581 89
imp 368 368
imp 249 3583
all 3584
imp 3585 89
imp 3582 3586
imp 3587 89
imp 3588 89
imp 429 3589
imp 3590 89
spec 244 5 973
mp 3565 3592 973
subst 335 5 0 3593 3281
spec 258 1 973
subst 3591 0 5 3594 3595
mp 3577 3578 3596
intro 3597
intro 3598
gen 3599
gen 3600
mp 3568 3569 3601
imp 309 2239
= 317 17
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
imp 294 3608
imp 3609 89
imp 315 3610
imp 3611 89
imp 3603 3612
imp 3613 89
imp 3614 89
all 3615
spec 360 1 973
spec 359 5 3617
imp 677 89
all 3619
imp 3620 89
imp 524 89
all 3622
= 8 137
imp 3624 89
all 3625
imp 3626 89
= 25 433
imp 3628 89
all 3629
imp 3630 89
imp 3631 690
= 25 725
imp 3633 89
all 3634
imp 3635 89
imp 3636 690
all 3637
spec 3638 1 973
spec 3632 17 3639
= 7 567
imp 3641 89
all 3642
imp 3643 89
spec 363 1 973
spec 362 122 3645
= 123 567
imp 3647 89
all 3648
imp 3649 89
= 138 5
imp 3651 89
all 3652
imp 3653 89
imp 3654 196
imp 657 3655
= 589 17
imp 3657 89
all 3658
imp 3659 89
= 589 5
imp 3661 89
all 3662
imp 3663 89
imp 118 3664
imp 3660 3665
all 3666
spec 135 203 973
spec 3667 17 3668
spec 3656 272 3669
mp 3611 973 973
intro 3671
intro 3672
mp 3613 973 3673
intro 3674
dne 3675
mp 315 3676 2602
mp 294 973 973
intro 3678
intro 3679
mp 3609 3677 3680
intro 3681
dne 3682
mp 294 3670 3683
mp 3650 3684 973
mp 3644 3646 3685
mp 3627 3640 3686
imp 729 508
all 3688
imp 3689 89
imp 372 3690
imp 3691 89
imp 3692 89
imp 507 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
spec 3696 1 973
= 17 122
imp 1421 3700
+ 436 122
= 3702 137
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 593 3707
imp 3708 89
imp 1426 3709
imp 3710 89
imp 3701 3711
imp 3712 89
imp 729 249
imp 372 3714
all 3715
imp 3716 89
imp 507 3717
imp 3718 89
imp 3719 89
imp 368 3720
imp 3721 89
imp 3722 3695
imp 3713 3723
= 5 137
imp 1445 3725
= 179 725
imp 3727 89
all 3728
imp 3729 89
+ 1010 17
= 3731 433
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
imp 3730 3736
imp 3737 89
imp 1450 3738
imp 3739 89
imp 3726 3740
imp 3741 89
imp 1241 249
imp 368 3743
all 3744
imp 3745 89
imp 729 3746
imp 3747 89
imp 3748 89
imp 249 3749
imp 3750 89
imp 1241 3714
all 3752
imp 3753 89
imp 507 3754
imp 3755 89
imp 3756 89
imp 729 3757
imp 3758 89
imp 3751 3759
imp 3742 3760
all 3761
imp 2071 648
= 179 1237
imp 3764 89
all 3765
imp 3766 89
+ 1263 17
= 3768 122
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
imp 3767 3773
imp 3774 89
imp 2076 3775
imp 3776 89
imp 3763 3777
imp 3778 89
imp 1288 249
imp 368 3780
all 3781
imp 3782 89
imp 1241 3783
imp 3784 89
imp 3785 89
imp 249 3786
imp 3787 89
imp 1288 382
all 3789
imp 3790 89
imp 368 3791
imp 3792 89
imp 3793 89
imp 1241 3794
imp 3795 89
imp 3788 3796
imp 3779 3797
all 3798
all 3799
spec 682 122 973
spec 3800 17 3801
spec 3762 5 3802
spec 3724 1 3803
mp 669 3804 973
mp 524 3805 973
mp 677 3699 3806
intro 3807
mp 3698 973 3808
intro 3809
gen 3810
mp 3623 3687 3811
intro 3812
dne 3813
mp 3621 973 3814
intro 3815
gen 3816
mp 3616 3618 3817
intro 3818
dne 3819
mp 690 973 3820
intro 3821
subst 3591 0 5 3282 3595
mp 3577 3578 3823
intro 3824
mp 690 973 3825
intro 3826
mp 1350 3822 3827
intro 3828
dne 3829
intro 3830
gen 3831
gen 3832
intro 3833
gen 3834
mp 3561 3602 3835
mp 694 3552 3836
intro 3837
imp 507 3714
all 3839
imp 3840 89
imp 507 3841
imp 3842 89
imp 3843 89
imp 372 3844
imp 3845 89
imp 3846 3695
imp 729 373
all 3848
imp 3849 89
imp 249 3850
imp 3851 89
imp 3852 89
imp 507 3853
imp 3854 89
imp 368 3714
all 3856
imp 3857 89
imp 507 3858
imp 3859 89
imp 3860 89
imp 249 3861
imp 3862 89
imp 3855 3863
all 3864
spec 393 17 973
spec 3865 122 3866
spec 3847 1 3867
+ 137 436
= 445 3869
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
+ 137 1455
+ 433 1010
= 3877 3878
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3722 3846
imp 3885 3886
+ 433 1482
+ 122 1263
= 3888 3889
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 507 3743
all 3897
imp 3898 89
imp 729 3899
imp 3900 89
imp 3901 89
imp 372 3902
imp 3903 89
imp 3904 3751
imp 3896 3905
all 3906
+ 137 2016
+ 122 1309
= 3908 3909
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 372 3780
all 3917
imp 3918 89
imp 1241 3919
imp 3920 89
imp 3921 89
imp 368 3922
imp 3923 89
imp 3924 3788
imp 3916 3925
all 3926
all 3927
spec 529 122 973
spec 3928 5 3929
spec 3907 17 3930
spec 3887 1 3931
imp 1421 310
+ 436 5
= 3934 137
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
imp 603 3939
imp 3940 89
imp 1426 3941
imp 3942 89
imp 3933 3943
imp 3944 89
+ 17 1455
= 3946 3878
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3945 3953
imp 334 978
= 345 433
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
imp 344 3960
imp 3961 89
imp 340 3962
imp 3963 89
imp 3955 3964
imp 3965 89
+ 725 316
= 417 3967
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3966 3974
all 3975
spec 645 17 973
spec 3976 122 3977
spec 3954 5 3978
mp 669 3979 973
mp 3876 3932 3980
mp 524 3981 973
mp 516 3868 3982
intro 3983
intro 3984
gen 3985
gen 3986
gen 3987
gen 3988
mp 683 3838 3989
intro 3990
imp 837 89
all 3992
imp 2491 89
all 3994
imp 3995 89
imp 340 3996
imp 3997 89
imp 554 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
spec 562 17 973
spec 4003 5 4004
+ 433 469
= 468 4006
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
spec 4011 1 973
+ 5 70
* 17 0
+ 122 4016
= 4015 4017
spec 637 0 973
= 417 1
+ 158 17
= 4021 1
* 122 0
+ 137 4023
= 1 4024
= 4024 1
+ 122 0
add0 122
law 4028
= 4024 138
mul0 17
law 4031
refl 4017
law 4033
subst 4030 4016 0 4032 4034
subst 4026 4027 122 4029 4035
subst 4025 4017 122 4036 4034
= 5 122
imp 309 4038
= 179 122
imp 4040 89
all 4041
imp 4042 89
+ 316 17
= 4044 137
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
imp 4043 4049
imp 4050 89
imp 315 4051
imp 4052 89
imp 4039 4053
imp 4054 89
imp 2613 89
imp 647 978
+ 469 5
= 4058 433
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
imp 535 4063
imp 4064 89
imp 653 4065
imp 4066 89
imp 4057 4067
imp 4068 89
imp 4069 827
imp 4056 4070
= 2473 725
imp 4072 89
imp 1430 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 1426 4078
imp 4079 89
imp 2472 4080
imp 4081 89
imp 1421 1003
= 3934 725
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
imp 603 4088
imp 4089 89
imp 1426 4090
imp 4091 89
imp 4083 4092
imp 4093 89
imp 4094 605
imp 4082 4095
all 4096
= 537 1237
imp 4098 89
imp 535 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 315 4104
imp 4105 89
imp 531 4106
imp 4107 89
= 1 725
imp 309 4109
= 317 1237
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
imp 294 4115
imp 4116 89
imp 315 4117
imp 4118 89
imp 4110 4119
imp 4120 89
= 295 725
imp 4121 4122
imp 4108 4123
all 4124
all 4125
spec 633 122 973
spec 4126 17 4127
spec 4097 1 4128
spec 4071 5 4129
mp 837 4130 973
mp 4055 4131 973
subst 4022 122 4017 4037 4132
+ 2040 5
= 1 4021
= 4021 42
refl 345
law 4137
subst 4136 70 2040 2957 4138
subst 4135 345 4134 4139 4138
+ 5 2040
= 25 42
spec 15 5 973
spec 4142 2040 4143
= 417 25
refl 4015
law 4146
subst 4145 70 2040 2957 4147
subst 4020 4141 4134 4144 4148
subst 4020 4134 345 4140 4149
subst 4020 345 4017 4133 4150
mp 4018 4019 4151
intro 4152
mp 639 4014 4153
intro 4154
mp 4013 973 4155
intro 4156
gen 4157
mp 3993 4005 4158
intro 4159
dne 4160
intro 4161
gen 4162
gen 4163
gen 4164
mp 646 3991 4165
intro 4166
= 1400 433
imp 4168 89
imp 603 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 653 4174
imp 4175 89
imp 1399 4176
imp 4177 89
imp 4069 541
imp 4178 4179
imp 653 4180
imp 4094 608
imp 4082 4182
imp 1426 4183
all 4184
imp 4122 89
imp 294 4186
imp 4187 89
imp 4121 4188
imp 4108 4189
imp 315 4190
all 4191
all 4192
spec 627 122 973
spec 4193 17 4194
spec 4185 5 4195
spec 4181 1 4196
mp 315 4197 2602
mp 548 4198 973
mp 328 4199 973
mp 296 973 973
intro 4201
intro 4202
mp 298 4200 4203
intro 4204
dne 4205
mp 296 973 4206
intro 4207
+ 536 5
= 4209 1
mp 311 973 973
intro 4211
intro 4212
mp 327 973 4213
intro 4214
dne 4215
mp 309 4216 973
spec 3 1 973
= 4209 13
= 536 1
= 536 2040
subst 4221 17 0 973 1136
subst 4220 870 0 2560 4222
refl 295
law 4224
subst 4219 69 0 4223 4225
subst 4210 2 1 4218 4226
subst 4210 1 122 4217 4227
mp 296 973 4228
intro 4229
mp 711 4208 4230
intro 4231
dne 4232
intro 4233
intro 4234
gen 4235
gen 4236
gen 4237
gen 4238
mp 634 4167 4239
intro 4240
mp 315 2589 973
= 4209 137
imp 4243 89
imp 657 4244
imp 4245 89
= 658 433
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
imp 657 4251
imp 4252 89
imp 593 4248
imp 4254 89
+ 1186 1
= 4256 725
imp 4257 89
imp 1430 4258
imp 4259 89
imp 648 89
imp 2664 4261
= 1431 725
imp 4263 89
imp 1430 4264
imp 4265 89
= 137 5
imp 4267 611
imp 4268 89
imp 4266 4269
imp 2640 4270
spec 2670 1 2726
spec 4271 17 4272
mp 2631 4273 973
mp 4255 4274 973
mp 648 973 973
intro 4276
intro 4277
mp 4262 4275 4278
intro 4279
dne 4280
subst 4260 5 17 4281 973
intro 4282
mp 593 973 973
mp 4247 4284 973
intro 4285
mp 4255 4283 4286
mp 599 973 4287
intro 4288
gen 4289
mp 4249 973 4290
intro 4291
dne 4292
intro 4293
mp 4250 973 973
intro 4295
intro 4296
mp 4252 973 4297
intro 4298
dne 4299
mp 4250 4294 4300
intro 4301
mp 657 973 973
intro 4303
intro 4304
mp 4252 973 4305
intro 4306
dne 4307
mp 657 4302 4308
intro 4309
imp 647 3725
imp 653 4253
imp 4312 89
imp 4311 4313
mp 4312 973 973
intro 4315
intro 4316
mp 4314 973 4317
intro 4318
dne 4319
mp 653 4320 973
mp 4253 4310 4321
intro 4322
mp 538 4323 2767
intro 4324
mp 535 4325 2775
intro 4326
mp 541 4327 973
mp 4246 973 4328
intro 4329
gen 4330
mp 543 4242 4331
intro 4332
dne 4333
intro 4334
intro 4335
intro 4336
gen 4337
gen 4338
gen 4339
gen 4340
mp 628 4241 4341
intro 4342
spec 265 137 973
= 260 272
imp 4345 89
all 4346
imp 4347 89
= 260 567
imp 4349 89
all 4350
imp 4351 89
= 568 5
imp 4353 89
all 4354
imp 4355 89
imp 4356 264
imp 4352 4357
imp 118 264
imp 340 4359
all 4360
spec 135 51 973
spec 4361 178 4362
spec 4358 137 4363
imp 112 270
spec 185 0 973
spec 4365 17 4366
mp 2595 4367 2597
mp 4348 4364 4368
intro 4284
intro 4370
mp 598 973 4371
intro 4372
dne 4373
mp 593 4369 4374
mp 1426 4344 4375
= 137 17
imp 609 89
imp 4377 4378
imp 4379 89
= 568 6
imp 4381 89
all 4382
imp 4383 89
* 203 137
+ 4385 122
= 4386 725
imp 4387 89
imp 4384 4388
imp 4389 89
* 203 17
+ 4391 5
= 4392 725
imp 4393 89
imp 183 4394
imp 4395 89
= 123 433
imp 4397 89
all 4398
imp 4399 89
+ 433 1
= 4401 122
imp 4402 89
all 4403
imp 4404 89
+ 725 1
= 4406 5
imp 4407 89
all 4408
imp 4409 89
= 8 725
imp 4411 89
all 4412
imp 4413 89
= 433 1
imp 4414 4415
imp 4410 4416
spec 224 137 973
spec 4417 17 4418
= 589 178
imp 4420 89
all 4421
imp 4422 89
* 6 122
+ 4424 17
= 4425 1237
+ 58 137
= 4427 1237
imp 4428 3627
imp 4426 4429
imp 4423 4430
= 568 272
imp 4432 89
all 4433
imp 4434 89
* 178 5
+ 4436 122
= 4437 1284
* 178 1
+ 4439 433
= 4440 1284
imp 4441 214
imp 4438 4442
imp 4435 4443
all 4444
+ 569 1
= 4446 567
imp 4447 89
all 4448
imp 4449 89
* 272 5
+ 4451 137
= 4452 1750
+ 277 17
= 4454 1750
imp 4455 214
imp 4453 4456
imp 4450 4457
all 4458
all 4459
= 575 1781
= 578 1781
imp 4462 214
imp 4461 4463
imp 573 4464
all 4465
all 4466
all 4467
= 575 1809
= 578 1809
imp 4470 214
imp 4469 4471
imp 573 4472
all 4473
all 4474
all 4475
all 4476
spec 587 725 973
spec 4477 1 4478
spec 4468 5 4479
spec 4460 122 4480
spec 4445 17 4481
spec 4431 137 4482
mp 183 4483 973
mp 4393 4484 973
mp 4387 4485 973
mp 4405 4419 4486
= 4446 178
imp 4488 89
all 4489
imp 4490 89
* 6 433
+ 4492 137
= 4493 1237
+ 58 17
= 4495 1237
imp 4496 4414
imp 4494 4497
imp 4491 4498
s 725
+ 4500 1
= 4501 272
imp 4502 89
all 4503
imp 4504 89
+ 4436 433
= 4506 1284
+ 4439 122
= 4508 1284
imp 4509 214
imp 4507 4510
imp 4505 4511
all 4512
s 1237
+ 4514 1
= 4515 567
imp 4516 89
all 4517
imp 4518 89
+ 4451 725
= 4520 1750
imp 4521 4456
imp 4519 4522
all 4523
all 4524
spec 4468 122 4479
spec 4525 5 4526
spec 4513 137 4527
spec 4499 17 4528
mp 4384 4529 973
mp 4387 4530 973
mp 4393 4531 973
mp 4400 4487 4532
mp 4377 973 4533
+ 4385 5
= 4386 4535
+ 1 137
= 4537 42
imp 4538 4377
+ 1 433
= 4540 13
imp 4541 2663
all 4542
spec 46 122 973
spec 4543 5 4544
spec 4539 4385 4545
= 4493 1
= 1237 1
= 4425 4495
refl 137
law 4550
subst 1003 137 17 4533 4551
refl 4392
law 4553
subst 4549 17 137 4552 4554
= 1 4425
subst 4556 4392 725 973 4554
subst 4548 4392 4535 4555 4557
subst 4547 725 4535 4558 973
mp 4536 4546 4559
mp 609 4534 4560
intro 4561
intro 4562
mp 4393 973 973
intro 4564
intro 4565
mp 4395 973 4566
intro 4567
dne 4568
mp 4393 4563 4569
intro 4570
mp 183 973 973
intro 4572
intro 4573
mp 4395 973 4574
intro 4575
dne 4576
mp 183 4571 4577
intro 4578
+ 1144 17
= 4580 1237
imp 4581 89
imp 3664 4582
imp 4583 89
subst 4584 433 203 973 973
mp 4396 4579 4585
intro 4586
mp 4387 973 973
intro 4588
intro 4589
mp 4389 973 4590
intro 4591
dne 4592
mp 4387 4587 4593
intro 4594
mp 4384 973 973
intro 4596
intro 4597
mp 4389 973 4598
intro 4599
dne 4600
mp 4384 4595 4601
intro 4602
= 4446 5
imp 4604 89
all 4605
imp 4606 89
+ 1641 137
= 4608 1237
imp 4609 89
imp 4607 4610
imp 4611 89
subst 4612 433 203 973 973
mp 4390 4603 4613
mp 4380 973 4614
intro 4615
gen 4616
mp 1854 4376 4617
intro 4618
dne 4619
intro 4620
intro 4621
gen 4622
gen 4623
gen 4624
gen 4625
gen 4626
gen 4627
mp 621 4343 4628
intro 4629
* 569 17
+ 4631 137
s 4632
+ 4633 1
= 4634 4632
imp 4635 89
all 4636
imp 4637 89
spec 191 575 973
* 569 5
+ 4640 122
+ 4641 1
= 4642 4632
imp 4643 89
all 4644
imp 4645 89
= 4634 4641
imp 4647 89
all 4648
imp 4649 89
* 4500 122
+ 4651 433
s 4652
+ 4653 1
* 4500 17
+ 4655 137
= 4654 4656
imp 4657 89
all 4658
imp 4659 89
+ 4656 1
= 4661 5
imp 4662 89
all 4663
imp 4664 89
= 4654 5
imp 4666 89
all 4667
imp 4668 89
imp 4665 4669
imp 4660 4670
* 4514 137
+ 4672 725
s 4673
+ 4674 1
= 4675 17
imp 4676 89
all 4677
imp 4678 89
= 4675 5
imp 4680 89
all 4681
imp 4682 89
imp 118 4683
imp 4679 4684
all 4685
s 575
spec 135 4687 973
spec 4686 578 4688
spec 4671 575 4689
+ 4631 569
+ 4691 1
= 4692 4641
imp 4693 89
all 4694
imp 4695 89
= 4634 4691
imp 4697 89
all 4698
imp 4699 89
+ 4651 4500
= 4654 4701
imp 4702 89
all 4703
imp 4704 89
+ 4701 1
= 4706 5
imp 4707 89
all 4708
imp 4709 89
imp 4710 4669
imp 4705 4711
+ 574 567
spec 4686 4713 4688
spec 4712 578 4714
+ 4631 567
+ 4716 1
= 4717 4691
imp 4718 89
all 4719
imp 4720 89
= 4634 4716
imp 4722 89
all 4723
imp 4724 89
+ 4651 569
= 4654 4726
imp 4727 89
all 4728
imp 4729 89
+ 4726 1
= 4731 5
imp 4732 89
all 4733
imp 4734 89
imp 4735 4669
imp 4730 4736
+ 574 272
spec 4686 4738 4688
spec 4737 4713 4739
= 4687 4738
= 4633 1
imp 4742 4669
spec 120 4687 973
spec 4743 4738 4744
= 1 4716
addS 574 122
law 4747
refl 4738
law 4749
subst 4746 4738 4687 4748 4750
mp 4741 4745 4751
mp 4725 4740 4752
+ 4631 1
= 4754 4631
imp 4755 89
all 4756
imp 4757 89
+ 4651 1
= 4759 4651
imp 4760 89
all 4761
imp 4762 89
+ 4651 5
= 4731 4764
imp 4765 89
all 4766
imp 4767 89
imp 4607 4768
imp 4763 4769
+ 4672 1
= 4771 4672
imp 4772 89
all 4773
imp 4774 89
+ 4672 17
+ 4776 1
+ 4672 5
= 4777 4778
imp 4779 89
all 4780
imp 4781 89
imp 118 4782
imp 4775 4783
all 4784
s 1284
* 4786 433
+ 4787 1
= 4788 122
imp 4789 89
all 4790
imp 4791 89
+ 4787 17
+ 4793 1
= 4794 145
imp 4795 89
all 4796
imp 4797 89
imp 118 4798
imp 4792 4799
all 4800
all 4801
spec 154 574 973
spec 4802 574 4803
spec 4785 272 4804
spec 4770 567 4805
spec 107 574 973
mp 4758 4806 4807
mp 573 4808 973
mp 4721 4753 4809
mp 4700 4715 4810
+ 4640 1
= 4812 4641
imp 4813 89
all 4814
imp 4815 89
= 4692 4640
imp 4817 89
all 4818
imp 4819 89
= 4706 4655
imp 4821 89
all 4822
imp 4823 89
+ 4655 1
= 4825 5
imp 4826 89
all 4827
imp 4828 89
imp 4829 4710
imp 4824 4830
+ 4672 4514
+ 4832 1
= 4833 17
imp 4834 89
all 4835
imp 4836 89
= 4833 5
imp 4838 89
all 4839
imp 4840 89
imp 118 4841
imp 4837 4842
all 4843
spec 135 4713 973
spec 4844 577 4845
spec 4831 578 4846
* 569 178
+ 4848 1
= 4849 4640
imp 4850 89
all 4851
imp 4852 89
= 4692 4848
imp 4854 89
all 4855
imp 4856 89
* 4500 272
= 4706 4858
imp 4859 89
all 4860
imp 4861 89
+ 4858 1
= 4863 5
imp 4864 89
all 4865
imp 4866 89
imp 4867 4710
imp 4862 4868
* 567 6
spec 4844 4870 4845
spec 4869 577 4871
= 4713 4870
= 4691 1
imp 4874 4710
spec 120 4713 973
spec 4875 4870 4876
= 1 4848
mulS 567 5
law 4879
refl 4870
law 4881
subst 4878 4870 4713 4880 4882
mp 4873 4877 4883
mp 4857 4872 4884
= 4446 569
imp 4886 89
all 4887
imp 4888 89
= 4501 4500
imp 4890 89
all 4891
imp 4892 89
* 4500 5
= 4863 4894
imp 4895 89
all 4896
imp 4897 89
imp 3664 4898
imp 4893 4899
= 4515 4514
imp 4901 89
all 4902
imp 4903 89
* 4514 17
+ 4905 1
* 4514 5
= 4906 4907
imp 4908 89
all 4909
imp 4910 89
imp 118 4911
imp 4904 4912
all 4913
+ 4786 1
= 4915 122
imp 4916 89
all 4917
imp 4918 89
* 4786 17
+ 4920 1
= 4921 158
imp 4922 89
all 4923
imp 4924 89
imp 118 4925
imp 4919 4926
all 4927
all 4928
spec 167 567 973
spec 4929 567 4930
spec 4914 6 4931
spec 4900 1 4932
spec 107 567 973
mp 4889 4933 4934
mp 196 4935 973
mp 4853 4885 4936
mp 4820 4847 4937
= 578 578
spec 4814 17 973
refl 578
law 4941
mp 4939 4940 4942
intro 4943
mp 4816 4938 4944
mp 4696 4811 4945
mp 4650 4690 4946
= 578 575
= 4641 1
imp 4949 4665
spec 120 578 973
spec 4950 575 4951
= 1 4632
refl 575
law 4954
subst 4953 575 433 973 4955
subst 4949 433 575 4956 973
mp 4948 4952 4957
mp 4646 4947 4958
mp 4638 4639 4959
intro 4960
imp 214 89
spec 565 1 973
spec 564 5 4963
mp 4962 4964 973
mp 196 4961 4965
intro 4966
dne 4967
intro 4968
intro 4969
intro 4970
gen 4971
gen 4972
gen 4973
gen 4974
gen 4975
gen 4976
mp 588 4630 4977
intro 4978
imp 2239 89
spec 220 1 973
spec 219 5 4981
imp 131 89
= 8 122
imp 4984 89
all 4985
imp 4986 89
imp 4983 4987
spec 216 5 973
spec 4988 1 4989
mp 210 4990 973
mp 214 4982 4991
imp 610 131
spec 120 5 973
spec 4993 1 4994
subst 2239 1 5 973 2281
mp 114 4995 4996
mp 118 973 4997
intro 4998
mp 4980 4992 4999
intro 5000
gen 5001
gen 5002
mp 566 4979 5003
intro 5004
= 295 137
imp 5006 89
imp 294 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 264 5015
spec 307 5 973
spec 5016 1 5017
spec 2508 1 2509
spec 112 1 973
mp 112 5019 5020
subst 201 0 1 973 2348
mp 201 973 5022
intro 5023
mp 2506 5021 5024
mp 264 5018 5025
imp 3993 89
imp 608 89
all 5028
imp 5029 89
imp 653 5030
imp 5031 89
imp 2359 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
spec 5035 5 973
imp 541 4178
imp 608 4082
all 5040
imp 4188 4108
all 5042
all 5043
spec 552 122 973
spec 5044 17 5045
spec 5041 5 5046
spec 5039 1 5047
mp 299 5048 973
mp 548 5038 5049
intro 5050
mp 5037 973 5051
intro 5052
gen 5053
mp 301 973 5054
intro 5055
dne 5056
mp 5027 973 5057
intro 5058
gen 5059
mp 304 5026 5060
intro 5061
dne 5062
mp 561 973 5063
intro 5064
imp 201 860
* 5 0
+ 5067 1
= 5068 17
imp 5069 89
imp 344 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 264 5075
imp 5076 89
imp 5066 5077
imp 5078 89
spec 559 0 973
intro 2348
mp 5066 973 5081
imp 264 2506
spec 199 0 973
spec 5083 1 5084
mp 264 5085 973
subst 2239 1 0 973 2281
mp 2505 5086 5087
intro 5088
dne 5089
intro 5090
mp 5076 5082 5091
intro 5092
mp 5079 5080 5093
intro 5094
mp 561 973 5095
intro 5096
mp 202 5065 5097
intro 5098
dne 5099
gen 5100
gen 5101
mp 563 5005 5102
intro 5103
spec 5083 17 5084
= 260 178
imp 5106 89
all 5107
imp 5108 89
imp 196 264
imp 5109 5110
spec 4361 203 4362
spec 5111 17 5112
spec 4365 1 4366
mp 112 5114 5020
mp 270 5113 5115
mp 298 973 3680
intro 5117
dne 5118
mp 294 5116 5119
mp 315 5105 5120
refl 17
law 5122
subst 310 17 0 973 5123
mp 2590 5121 5124
intro 5125
dne 5126
intro 5127
mp 531 973 5128
spec 542 1 973
mp 299 5130 973
intro 5131
intro 5132
mp 545 5129 5133
intro 5134
intro 5135
gen 5136
gen 5137
gen 5138
gen 5139
mp 553 5104 5140
intro 5141
+ 122 69
+ 0 70
= 5143 5144
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
spec 431 1 973
spec 430 5 5152
+ 137 69
= 5154 5144
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
+ 137 70
= 5143 5162
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
+ 137 158
+ 433 316
= 5170 5171
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
+ 433 158
+ 17 316
= 5179 5180
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
= 5170 5180
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 5187 5194
imp 5178 5195
+ 433 467
= 5197 479
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
= 5197 470
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 477 5211
imp 5204 5212
all 5213
spec 465 1 973
spec 464 5 5215
spec 5214 17 5216
spec 5196 0 5217
+ 122 70
= 5154 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
= 417 5171
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5187 5233
spec 489 1 973
spec 488 17 5235
spec 5234 5 5236
+ 433 1455
+ 17 1010
= 5238 5239
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 5187
imp 1236 5247
= 316 725
imp 5249 89
all 5250
imp 5251 89
+ 122 1482
+ 17 1263
= 5253 5254
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5261 477
imp 5252 5262
all 5263
spec 499 1 973
spec 498 122 5265
spec 5264 17 5266
spec 5248 5 5267
mp 513 973 973
intro 5269
intro 5270
mp 515 973 5271
intro 5272
dne 5273
mp 372 973 973
intro 5275
intro 5276
mp 512 5274 5277
intro 5278
dne 5279
mp 372 5268 5280
mp 444 5281 973
mp 5226 5237 5282
mp 5169 5218 5283
spec 502 1 973
spec 501 17 5285
mp 368 973 973
intro 5287
intro 5288
mp 515 973 5289
intro 5290
dne 5291
mp 368 5286 5292
mp 5161 5284 5293
mp 5151 5153 5294
mp 249 973 5295
mp 372 973 5280
imp 507 1242
all 5298
imp 5299 89
imp 1236 5300
imp 5301 89
imp 5302 89
imp 889 5303
mp 5302 973 973
intro 5305
intro 5306
mp 5304 973 5307
intro 5308
dne 5309
mp 5299 973 973
intro 5311
intro 5312
mp 5301 5310 5313
intro 5314
dne 5315
spec 5298 1 5316
+ 433 69
= 5318 5144
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
spec 430 122 5152
= 5318 5162
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
+ 725 158
= 5334 5171
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
= 5334 5180
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 5187 5348
imp 5341 5349
+ 1237 467
= 5351 479
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
= 5351 470
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 477 5365
imp 5358 5366
all 5367
spec 464 122 5215
spec 5368 17 5369
spec 5350 0 5370
+ 433 70
= 5154 5372
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
spec 5234 122 5236
= 3888 5254
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5387 5187
imp 1232 5388
= 316 1237
imp 5390 89
all 5391
imp 5392 89
+ 122 2016
+ 17 1309
= 5394 5395
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 5402 477
imp 5393 5403
all 5404
spec 498 137 5265
spec 5405 17 5406
spec 5389 122 5407
mp 507 5408 973
+ 137 1010
= 5238 5410
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
+ 725 1482
= 5418 5254
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
+ 17 1482
+ 725 1263
= 5426 5427
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
imp 5425 5434
+ 17 2016
= 5436 3909
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5402 5443
all 5444
spec 489 137 973
spec 5445 122 5446
spec 5435 17 5447
mp 5417 5448 973
mp 3885 5409 5449
mp 5379 5380 5450
mp 5333 5371 5451
mp 368 5286 973
mp 5161 5452 5453
mp 5325 5326 5454
mp 372 5317 5455
mp 507 5456 973
intro 5457
intro 5458
gen 5459
mp 518 5297 5460
intro 5461
mp 521 5296 5462
intro 5463
intro 5464
intro 5465
gen 5466
gen 5467
gen 5468
gen 5469
mp 530 5142 5470
intro 5471
+ 0 469
= 468 5473
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
+ 17 4023
= 5481 418
imp 5482 89
all 5483
imp 5484 89
spec 5478 0 973
+ 5 4016
= 5487 5144
spec 5483 1 973
= 5481 1
= 158 1
+ 0 158
= 1 5492
= 5492 1
+ 0 2040
spec 3 2040 973
= 5492 2
refl 5144
law 5498
subst 5497 70 2040 2957 5499
subst 5494 5495 2040 5496 5500
subst 5493 5144 2040 5501 5499
subst 5491 2040 5144 5502 2957
subst 2956 70 5 973 2959
subst 610 70 5144 5503 5504
+ 5 0
add0 5
law 5507
= 5481 25
refl 5487
law 5510
subst 5509 4016 0 4032 5511
subst 5490 5506 5 5508 5512
subst 5490 5 5144 5505 5513
mp 5488 5489 5514
intro 5515
mp 5485 5486 5516
intro 5517
mp 5480 973 5518
intro 5519
gen 5520
mp 428 973 5521
intro 5522
dne 5523
intro 5524
gen 5525
gen 5526
mp 503 5472 5527
intro 5528
+ 122 1010
= 3877 5530
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
+ 137 1263
= 3888 5538
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
+ 725 2016
+ 433 1309
= 5546 5547
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
* 1237 536
+ 433 5555
= 5556 5538
imp 5557 89
all 5558
imp 5559 89
spec 5552 69 973
* 725 69
+ 137 5562
+ 122 1566
= 5563 5564
spec 5558 70 973
= 5556 1
* 1372 5
+ 137 5568
* 1297 17
+ 433 5570
= 5571 1
+ 433 1372
= 5573 1
= 3877 1
+ 122 1386
* 1297 5
+ 137 5577
= 5578 1
* 1 1548
+ 5580 122
* 1237 158
+ 137 5582
= 1 5583
= 5583 1
+ 122 5580
= 138 4537
spec 15 122 973
spec 5587 5580 5588
= 5583 138
= 5582 1
* 725 2040
* 1237 1530
= 5593 1
* 1 1372
* 5 1297
= 5596 59
spec 1987 17 1988
refl 5595
law 5599
subst 5597 1372 1548 5598 5600
* 1539 17
* 1961 1
* 5 1263
= 5603 5604
spec 85 725 3418
spec 5605 17 5606
* 1010 17
* 1482 122
= 5609 1144
spec 1987 1 1988
refl 5608
law 5612
subst 5610 1010 1539 5611 5613
= 1 5609
spec 2020 1 2021
spec 1570 17 5616
subst 5615 5608 5592 5617 5613
subst 5594 5608 5602 5614 5618
subst 5594 5602 5595 5607 5619
subst 5594 5595 5580 5601 5620
= 5582 1263
refl 1566
law 5623
subst 5622 70 2040 2957 5624
subst 5591 5592 5580 5621 5625
refl 5564
law 5627
subst 5590 1566 5580 5626 5628
subst 5585 5586 5581 5589 5629
subst 5584 5564 5581 5630 5628
= 5578 138
= 5577 1
* 122 1237
* 5634 5
= 5635 1
* 17 1539
* 122 1961
= 5638 1
* 2040 725
spec 3442 725 3443
* 70 725
* 158 1237
= 5643 1971
refl 5642
law 5645
subst 5644 70 2040 2957 5646
= 1 5643
spec 1554 725 3451
subst 5648 5642 5637 5649 5646
subst 5639 5642 5640 5647 5650
subst 5639 5640 5580 5641 5651
* 122 1482
= 5653 316
refl 1550
law 5655
subst 5654 1010 1539 5611 5656
* 5634 1
* 122 1263
= 5658 5659
spec 1917 725 1918
spec 5660 1 5661
subst 5636 1550 5637 5657 5662
subst 5636 5637 5580 5652 5663
= 5577 64
refl 1386
law 5666
subst 5665 1372 1548 5598 5667
subst 5633 1549 5580 5664 5668
refl 5576
law 5670
subst 5632 1386 5580 5669 5671
subst 5579 5586 5581 5589 5672
subst 5579 5581 5564 5631 5673
+ 137 64
= 3877 5675
= 1 1297
refl 1372
law 5678
subst 5677 1372 433 973 5679
refl 437
law 5681
subst 5676 433 1372 5680 5682
subst 5575 5576 5564 5674 5683
subst 5574 437 5564 5684 973
+ 433 2040
= 5571 5686
refl 5569
law 5688
subst 5687 1372 433 973 5689
subst 5572 435 5564 5685 5690
* 5 1548
+ 5692 137
= 1 5571
+ 137 5692
= 4401 4540
spec 15 137 973
spec 5696 5692 5697
= 5571 4401
= 5570 1
* 1548 5
* 5634 17
= 5702 1
* 17 1711
* 122 1730
= 5705 1
* 1140 725
= 3435 3456
spec 1555 17 1556
spec 5708 725 5709
* 69 725
* 536 1237
= 5712 1971
refl 5711
law 5714
subst 5713 69 1140 1147 5715
= 1 5712
= 702 3397
spec 1917 5 1918
spec 5718 725 5719
subst 5717 5711 5704 5720 5715
subst 5706 5711 5707 5716 5721
subst 5706 5707 5692 5710 5722
* 17 1455
* 122 1877
= 5725 316
refl 5724
law 5727
subst 5726 1455 1711 1989 5728
spec 5660 5 5661
subst 5703 5724 5704 5729 5730
subst 5703 5704 5692 5723 5731
= 5570 2040
refl 5568
law 5734
subst 5733 1372 1548 5598 5735
subst 5700 5701 5692 5732 5736
subst 5699 5568 5692 5737 5689
subst 5572 5695 5693 5698 5738
subst 5694 5569 5693 5739 5689
= 5556 4401
= 5555 1
* 725 1140
* 1237 749
= 5744 1
* 5 1372
* 17 1297
= 5747 70
refl 5746
law 5749
subst 5748 1372 1548 5598 5750
* 1711 17
spec 2003 17 2004
* 1455 17
* 1877 122
= 5755 1144
refl 5754
law 5757
subst 5756 1455 1711 1989 5758
= 1 5755
spec 2015 17 2022
subst 5760 5754 5743 5761 5758
subst 5745 5754 5752 5759 5762
subst 5745 5752 5746 5753 5763
subst 5745 5746 5692 5751 5764
= 5555 1263
refl 5562
law 5767
subst 5766 69 1140 1147 5768
subst 5742 5743 5692 5765 5769
refl 5563
law 5771
subst 5741 5562 5692 5770 5772
subst 5567 5695 5693 5698 5773
subst 5567 5693 5569 5740 5774
subst 5567 5569 5564 5691 5775
mp 5565 5566 5776
intro 5777
mp 5560 5561 5778
intro 5779
mp 5554 973 5780
intro 5781
gen 5782
mp 440 973 5783
intro 5784
dne 5785
mp 5545 973 5786
intro 5787
gen 5788
mp 443 973 5789
intro 5790
dne 5791
mp 5537 973 5792
intro 5793
gen 5794
mp 493 973 5795
intro 5796
dne 5797
intro 5798
intro 5799
gen 5800
gen 5801
gen 5802
gen 5803
mp 500 5529 5804
intro 5805
spec 3883 1 973
= 470 468
spec 3871 5 973
+ 137 1620
= 1 5810
refl 468
law 5812
subst 5811 468 470 973 5813
mp 5808 5809 5814
intro 5815
mp 3873 5807 5816
intro 5817
mp 3885 973 5818
intro 5819
gen 5820
mp 473 973 5821
intro 5822
dne 5823
mp 3876 973 5824
intro 5825
gen 5826
mp 476 973 5827
intro 5828
dne 5829
intro 5830
gen 5831
gen 5832
gen 5833
mp 490 5806 5834
intro 5835
= 5238 5530
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
= 5418 5538
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
+ 1237 2016
= 5851 5547
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
+ 1284 1929
* 1750 1
+ 725 5860
= 5859 5861
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
* 1284 143
+ 1237 5869
= 5870 5547
imp 5871 89
all 5872
imp 5873 89
spec 5866 145 973
* 1237 145
+ 725 5876
* 1237 25
+ 137 5878
= 5877 5879
spec 5872 25 973
= 5870 1
+ 725 1297
+ 5883 1482
* 1284 137
+ 1237 5885
+ 5886 1969
= 5887 1
+ 433 1877
+ 5889 1482
+ 725 1885
+ 5891 1969
= 5892 1
+ 3888 1877
+ 725 1969
+ 5895 1885
= 5896 1
+ 5538 1877
+ 433 2016
+ 5899 1885
= 5900 1
+ 1730 137
+ 1971 5902
* 1284 145
+ 433 5904
= 1 5905
= 5905 1
+ 1971 1730
+ 137 5908
* 5 1284
+ 5910 1896
+ 433 5911
= 5912 1
+ 137 1730
+ 1971 5914
+ 433 1896
+ 5910 5916
+ 5910 1
= 5917 5918
spec 5696 1730 5697
refl 5915
law 5921
subst 5919 5914 5902 5920 5922
+ 433 5918
+ 5910 4401
= 5924 5925
+ 725 8
+ 5 4406
= 5927 5928
all 5929
spec 34 137 973
spec 5930 1971 5931
spec 5926 1730 5932
subst 5913 5915 5903 5923 5933
= 5905 4401
= 5904 1
* 1237 42
+ 5 122
* 1284 5938
= 5939 1
+ 1263 1877
+ 2016 1885
= 5942 1
+ 1971 1877
+ 5910 1885
= 5945 5918
refl 5944
law 5947
subst 5946 1877 1730 1922 5948
+ 1 1885
= 5942 5950
spec 1905 1 1906
refl 5941
law 5953
subst 5951 1263 1971 5952 5954
subst 5943 5944 5908 5949 5955
* 1284 8
+ 2016 1309
= 5957 5958
* 1750 8
+ 1929 5860
= 5960 5961
all 5962
spec 74 1237 973
spec 5963 1 5964
spec 5959 17 5965
subst 5940 5941 5908 5956 5966
= 5904 1309
+ 1 122
= 123 5969
spec 15 17 973
spec 5970 1 5971
refl 5878
law 5973
subst 5968 25 42 5972 5974
subst 5936 5937 5908 5967 5975
refl 5879
law 5977
subst 5935 5878 5908 5976 5978
subst 5907 5909 5903 5934 5979
subst 5906 5879 5903 5980 5978
+ 1971 137
+ 5982 1730
+ 5910 433
+ 5984 1896
= 5985 1
+ 5984 1
= 5987 5925
+ 1795 5
+ 5989 1
+ 1795 8
= 5990 5991
all 5992
spec 23 1971 973
spec 5993 137 5994
spec 5988 1730 5995
subst 5986 5915 5903 5923 5996
+ 5982 1877
+ 5984 1885
= 5999 5987
refl 5998
law 6001
subst 6000 1877 1730 1922 6002
= 5900 5950
= 5899 1
+ 137 1971
spec 5696 1971 5697
= 5899 4401
refl 5538
law 6009
subst 6008 1263 1971 5952 6010
subst 6005 6006 5982 6007 6011
refl 5898
law 6013
subst 6004 5538 5982 6012 6014
subst 5901 5998 5983 6003 6015
subst 5901 5983 5903 5997 6016
subst 5901 5903 5879 5981 6017
= 5896 5950
refl 5894
law 6020
subst 6019 3888 5538 973 6021
subst 5897 5898 5879 6018 6022
+ 1730 433
+ 1961 6024
= 1 5896
+ 1961 433
+ 6027 1730
+ 1764 725
+ 6029 1896
= 6030 1
+ 433 1730
+ 1961 6032
+ 725 1896
+ 1764 6034
+ 1764 1
= 6035 6036
+ 1 725
= 4406 6038
spec 15 433 973
spec 6039 1730 6040
refl 6033
law 6042
subst 6037 6032 6024 6041 6043
+ 6029 1
+ 1764 4406
= 6045 6046
* 122 1750
+ 6048 5
+ 6049 1
+ 6048 8
= 6050 6051
all 6052
spec 23 1961 973
spec 6053 433 6054
spec 6047 1730 6055
subst 6031 6033 6025 6044 6056
+ 6027 1877
+ 6029 1885
= 6059 6045
refl 6058
law 6061
subst 6060 1877 1730 1922 6062
= 5895 1
+ 433 1961
spec 6039 1961 6040
= 5895 4406
refl 3888
law 6068
subst 6067 1482 1961 1973 6069
subst 6064 6065 6027 6066 6070
subst 6019 3888 6027 6071 6021
subst 5897 6058 6028 6063 6072
subst 5897 6028 6025 6057 6073
subst 6026 5894 6025 6074 6021
+ 6024 1961
+ 1896 725
+ 6077 1764
= 6078 1
+ 1730 6027
+ 1896 6036
+ 1896 1
+ 1764 6082
= 6081 6083
* 137 1750
+ 6085 8
+ 6085 1
+ 5 6087
= 6086 6088
all 6089
spec 34 1730 973
spec 6090 1961 6091
spec 6084 433 6092
+ 1730 6065
+ 725 1764
+ 1896 6095
= 6096 6082
refl 6094
law 6098
subst 6097 6065 6027 6066 6099
+ 6077 1
+ 1896 4406
= 6101 6102
+ 6085 5
+ 6104 1
= 6105 6086
all 6106
spec 23 1730 973
spec 6107 433 6108
spec 6103 1961 6109
subst 6079 6094 6080 6100 6110
subst 6079 6080 6025 6093 6111
+ 6024 1482
+ 6077 1969
= 6114 6101
refl 6113
law 6116
subst 6115 1482 1961 1973 6117
+ 1 1969
= 5892 6119
= 5891 1
= 5891 4406
refl 5889
law 6123
subst 6122 1877 1730 1922 6124
subst 6121 6032 6024 6041 6125
refl 5890
law 6127
subst 6120 5889 6024 6126 6128
subst 5893 6113 6076 6118 6129
subst 5893 6076 6025 6112 6130
subst 5893 6025 5894 6075 6131
subst 5893 5894 5879 6023 6132
= 5887 6119
refl 5884
law 6135
subst 6134 5883 5889 973 6136
subst 5888 5890 5879 6133 6137
+ 5634 725
+ 1961 6139
= 1 5887
+ 6139 1961
* 137 1284
+ 6143 1237
+ 6144 1764
= 6145 1
+ 1961 725
+ 5634 6147
+ 6143 6036
+ 6143 1
+ 1764 6150
= 6149 6151
* 433 1750
+ 6153 8
+ 6153 1
+ 5 6155
= 6154 6156
all 6157
spec 34 5634 973
spec 6158 1961 6159
spec 6152 725 6160
+ 725 1961
+ 5634 6162
+ 1237 1764
+ 6143 6164
= 6165 6150
+ 1237 1
+ 1 1237
= 6167 6168
spec 15 725 973
spec 6169 1961 6170
refl 6163
law 6172
subst 6166 6162 6147 6171 6173
+ 6144 1
+ 6143 6167
= 6175 6176
+ 6153 5
+ 6178 1
= 6179 6154
all 6180
spec 23 5634 973
spec 6181 725 6182
spec 6177 1961 6183
subst 6146 6163 6148 6174 6184
subst 6146 6148 6140 6161 6185
+ 6139 1482
+ 6144 1969
= 6188 6175
refl 6187
law 6190
subst 6189 1482 1961 1973 6191
= 5886 1
+ 725 5634
spec 6169 5634 6170
= 5886 6167
spec 1905 122 1906
refl 5883
law 6198
subst 6196 1297 5634 6197 6199
subst 6193 6194 6139 6195 6200
subst 6134 5883 6139 6201 6136
subst 5888 6187 6142 6192 6202
subst 5888 6142 6140 6186 6203
subst 6141 5884 6140 6204 6136
+ 1961 5634
+ 725 6206
+ 1764 6143
+ 1237 6208
= 6209 1
+ 1961 6194
+ 1237 6143
+ 1764 6212
= 6213 6036
refl 6211
law 6215
subst 6214 6194 6139 6195 6216
+ 1237 6036
+ 1764 6167
= 6218 6219
+ 1284 8
+ 1284 1
+ 5 6222
= 6221 6223
all 6224
spec 34 725 973
spec 6225 1961 6226
spec 6220 5634 6227
subst 6210 6211 6140 6217 6228
= 5870 6167
= 5869 1
* 1237 5938
+ 17 137
* 1284 6233
= 6234 1
+ 1482 1297
+ 1969 5885
= 6237 1
+ 1961 1297
+ 1764 5885
= 6240 6036
refl 6239
law 6242
subst 6241 1297 5634 6197 6243
+ 1 5885
= 6237 6245
refl 6236
law 6247
subst 6246 1482 1961 1973 6248
subst 6238 6239 6206 6244 6249
* 1284 25
+ 1969 1309
= 6251 6252
spec 5963 5 5964
spec 6253 122 6254
subst 6235 6236 6206 6250 6255
= 5869 1309
spec 5587 5 5588
refl 5876
law 6259
subst 6257 145 5938 6258 6260
subst 6231 6232 6206 6256 6261
refl 5877
law 6263
subst 6230 5876 6206 6262 6264
subst 5882 6207 6140 6229 6265
subst 5882 6140 5884 6205 6266
subst 5882 5884 5879 6138 6267
mp 5880 5881 6268
intro 6269
mp 5874 5875 6270
intro 6271
mp 5868 973 6272
intro 6273
gen 6274
mp 5541 973 6275
intro 6276
dne 6277
mp 5858 973 6278
intro 6279
gen 6280
mp 5544 973 6281
intro 6282
dne 6283
mp 5850 973 6284
intro 6285
gen 6286
mp 440 973 6287
intro 6288
dne 6289
mp 5843 973 6290
intro 6291
gen 6292
mp 443 973 6293
intro 6294
dne 6295
intro 6296
intro 6297
gen 6298
gen 6299
gen 6300
gen 6301
mp 466 5836 6302
intro 6303
+ 122 156
= 469 6305
imp 6306 89
all 6307
imp 6308 89
= 469 156
imp 6310 89
all 6311
imp 6312 89
+ 137 5
= 436 6314
imp 6315 89
all 6316
imp 6317 89
= 436 137
imp 6319 89
all 6320
imp 6321 89
imp 6318 6322
imp 921 6323
= 1010 18
imp 6325 89
all 6326
imp 6327 89
imp 6328 1101
imp 1014 6329
all 6330
spec 415 122 973
spec 6331 17 6332
spec 6324 158 6333
= 158 158
spec 6311 5 973
mp 6335 6336 2541
intro 6337
mp 6313 6334 6338
= 316 417
spec 6307 1 973
= 467 1
= 1 6305
refl 417
law 6344
subst 6343 417 418 973 6345
+ 0 467
= 1 6347
= 6347 1
+ 0 1144
spec 3 1144 973
= 6347 2
refl 418
law 6353
subst 6352 316 1144 2521 6354
subst 6349 6350 1144 6351 6355
subst 6348 418 1144 6356 6354
subst 6342 1144 418 6357 2521
subst 6342 418 417 6346 6358
mp 6340 6341 6359
intro 6360
mp 6309 6339 6361
mp 494 973 6362
intro 6363
gen 6364
mp 421 973 6365
intro 6366
dne 6367
mp 398 973 6368
intro 6369
gen 6370
mp 424 973 6371
intro 6372
dne 6373
intro 6374
gen 6375
gen 6376
mp 432 6304 6377
intro 6378
+ 5 17
= 316 6380
imp 6381 89
all 6382
imp 6383 89
= 469 18
imp 6385 89
all 6386
imp 6387 89
imp 6388 917
imp 1615 6389
= 436 18
imp 6391 89
all 6392
imp 6393 89
imp 6394 921
imp 1020 6395
all 6396
spec 410 17 973
spec 6397 1 6398
spec 6390 5 6399
mp 406 6400 973
spec 4142 1 4143
subst 917 8 13 6402 973
mp 6384 6401 6403
intro 6404
intro 6405
gen 6406
gen 6407
gen 6408
mp 416 6379 6409
intro 6410
+ 122 17
= 469 6412
imp 6413 89
all 6414
+ 137 122
+ 6416 1
= 6417 137
imp 6418 89
all 6419
imp 6420 89
spec 102 137 973
subst 1014 0 17 5124 6422
intro 6423
= 123 0
imp 6425 89
all 6426
imp 6427 89
spec 244 17 973
+ 122 137
+ 6430 1
+ 0 137
= 6431 6432
imp 6433 89
all 6434
imp 6435 89
+ 6314 1
+ 0 5
= 6437 6438
imp 6439 89
all 6440
imp 6441 89
= 138 0
imp 6443 89
all 6444
imp 6445 89
imp 6442 6446
+ 433 5
+ 6448 1
= 6449 18
imp 6450 89
all 6451
imp 6452 89
= 4401 17
imp 6454 89
all 6455
imp 6456 89
imp 6453 6457
all 6458
spec 176 17 973
spec 6459 0 6460
spec 6447 122 6461
= 6417 6432
imp 6463 89
all 6464
imp 6465 89
= 6431 6416
imp 6467 89
all 6468
imp 6469 89
+ 137 433
+ 6471 1
+ 433 137
= 6472 6473
imp 6474 89
all 6475
imp 6476 89
+ 6473 1
= 6478 5
imp 6479 89
all 6480
imp 6481 89
= 6472 5
imp 6483 89
all 6484
imp 6485 89
imp 6482 6486
imp 6477 6487
+ 0 122
+ 433 725
+ 6490 1
= 6491 17
imp 6492 89
all 6493
imp 6494 89
= 6491 5
imp 6496 89
all 6497
imp 6498 89
imp 118 6499
imp 6495 6500
all 6501
+ 17 122
spec 135 6503 973
spec 6502 6412 6504
spec 6488 6489 6505
= 6503 6412
= 6430 1
imp 6508 6486
spec 120 6503 973
spec 6509 6412 6510
= 1 6416
spec 5587 17 5588
refl 6412
law 6514
subst 6512 6412 6503 6513 6515
mp 6507 6511 6516
mp 6470 6506 6517
= 138 6432
imp 6519 89
all 6520
imp 6521 89
= 6478 433
imp 6523 89
all 6524
imp 6525 89
= 4401 5
imp 6527 89
all 6528
imp 6529 89
imp 6530 6482
imp 6526 6531
+ 725 433
+ 6533 1
= 6534 17
imp 6535 89
all 6536
imp 6537 89
= 6534 5
imp 6539 89
all 6540
imp 6541 89
imp 118 6542
imp 6538 6543
all 6544
spec 135 6412 973
spec 6545 122 6546
spec 6532 6489 6547
mp 6421 6548 973
= 122 6489
= 137 1
imp 6551 6530
spec 120 122 973
spec 6552 6489 6553
= 1 6432
spec 3 122 973
refl 6489
law 6557
subst 6555 6489 122 6556 6558
mp 6550 6554 6559
mp 6522 6549 6560
mp 6466 6518 6561
mp 6436 6462 6562
mp 6428 6429 6563
mp 309 6424 6564
intro 6565
all 2397
imp 6567 89
= 6417 434
imp 6569 89
all 6570
imp 6571 89
= 6478 1372
imp 6573 89
all 6574
imp 6575 89
= 2410 5
imp 6577 89
all 6578
imp 6579 89
imp 6580 6482
imp 6576 6581
spec 6545 469 6546
spec 6582 122 6583
= 6412 469
= 6416 1
imp 6586 6482
spec 120 6412 973
spec 6587 469 6588
= 1 434
refl 469
law 6591
subst 6590 469 6412 973 6592
mp 6585 6589 6593
mp 6572 6584 6594
all 2475
imp 6596 89
= 1431 1620
imp 6598 89
all 6599
imp 6600 89
= 2410 1625
imp 6602 89
all 6603
imp 6604 89
+ 1625 1
= 6606 5
imp 6607 89
all 6608
imp 6609 89
imp 6610 6580
imp 6605 6611
+ 1297 1
= 6613 17
imp 6614 89
all 6615
imp 6616 89
= 6613 5
imp 6618 89
all 6619
imp 6620 89
imp 118 6621
imp 6617 6622
all 6623
spec 135 469 973
spec 6624 467 6625
spec 6612 122 6626
= 4401 433
imp 6628 89
all 6629
imp 6630 89
= 4406 725
imp 6632 89
all 6633
imp 6634 89
= 2410 1455
imp 6636 89
all 6637
imp 6638 89
imp 118 6639
imp 6635 6640
= 6167 1237
imp 6642 89
all 6643
imp 6644 89
+ 1877 1
= 6646 1482
imp 6647 89
all 6648
imp 6649 89
imp 118 6650
imp 6645 6651
all 6652
= 6222 122
imp 6654 89
all 6655
imp 6656 89
+ 1969 1
= 6658 158
imp 6659 89
all 6660
imp 6661 89
imp 118 6662
imp 6657 6663
all 6664
all 6665
spec 167 137 973
spec 6666 137 6667
spec 6653 1 6668
spec 6641 5 6669
spec 107 137 973
mp 6631 6670 6671
mp 214 6672 4991
mp 6601 6627 6673
= 1620 1
imp 6675 6610
spec 120 467 973
spec 6676 122 6677
mp 1858 6678 973
mp 6597 6674 6679
mp 6568 6595 6680
mp 6421 6566 6681
mp 3492 973 6682
intro 6683
= 1010 137
imp 6685 89
all 6686
imp 6687 89
spec 6686 1 973
= 3869 6416
+ 1 1455
= 6691 4537
= 1455 137
imp 6692 6693
+ 1 1877
= 6695 13
= 1877 5
imp 6696 6697
all 6698
spec 46 436 973
spec 6699 122 6700
spec 6694 137 6701
= 5238 1
+ 1620 436
+ 1625 1455
= 6705 1
* 433 25
* 725 145
= 6708 1
= 6708 1010
refl 6707
law 6711
subst 6710 25 5 973 6712
subst 6709 434 6416 973 6713
= 1 6708
* 725 123
+ 1625 1010
= 6716 6717
* 1237 8
+ 1482 1263
= 6719 6720
all 6721
spec 74 433 973
spec 6722 17 6723
spec 6718 1 6724
subst 6715 6707 6704 6725 6712
subst 6706 6707 6416 6714 6726
= 5238 6691
= 1 1625
refl 1620
law 6730
subst 6729 1620 137 973 6731
refl 3869
law 6733
subst 6728 137 1620 6732 6734
subst 6703 6704 6416 6727 6735
mp 6690 6702 6736
mp 3489 6689 6737
intro 6738
mp 6688 973 6739
intro 6740
gen 6741
mp 117 973 6742
intro 6743
dne 6744
mp 3492 973 6745
intro 6746
mp 210 6684 6747
intro 6748
dne 6749
mp 3492 973 6750
intro 6751
gen 6752
mp 6415 973 6753
intro 6754
dne 6755
mp 1615 973 6756
intro 6757
gen 6758
mp 397 973 6759
intro 6760
dne 6761
intro 6762
intro 6763
gen 6764
gen 6765
gen 6766
mp 411 6411 6767
intro 6768
mp 378 973 973
intro 6770
intro 6771
mp 380 973 6772
intro 6773
dne 6774
mp 249 973 973
intro 6776
intro 6777
mp 377 6775 6778
intro 6779
dne 6780
mp 249 973 6781
mp 380 973 5289
intro 6783
dne 6784
mp 368 973 6785
mp 896 973 973
intro 6787
intro 6788
mp 898 1356 6789
intro 6790
dne 6791
spec 895 1 6792
mp 372 6793 973
mp 368 6794 973
intro 6795
intro 6796
gen 6797
mp 384 6786 6798
intro 6799
mp 387 6782 6800
intro 6801
intro 6802
gen 6803
gen 6804
gen 6805
mp 394 6769 6806
intro 6807
+ 17 51
+ 6809 1
+ 5 51
= 6810 6811
imp 6812 89
all 6813
imp 6814 89
= 6437 18
imp 6816 89
all 6817
imp 6818 89
= 138 17
imp 6820 89
all 6821
imp 6822 89
imp 6819 6823
all 6824
spec 176 5 973
spec 6825 1 6826
spec 174 51 6827
= 179 6811
imp 6829 89
all 6830
imp 6831 89
= 6810 178
imp 6833 89
all 6834
imp 6835 89
+ 122 51
+ 6837 1
= 6838 272
imp 6839 89
all 6840
imp 6841 89
= 6838 5
imp 6843 89
all 6844
imp 6845 89
imp 3664 6846
imp 6842 6847
+ 1 51
+ 137 51
+ 6850 1
= 6851 17
imp 6852 89
all 6853
imp 6854 89
= 6851 5
imp 6856 89
all 6857
imp 6858 89
imp 118 6859
imp 6855 6860
all 6861
spec 135 6811 973
spec 6862 6 6863
spec 6848 6849 6864
= 6811 6
= 6809 1
imp 6867 6846
spec 120 6811 973
spec 6868 6 6869
+ 51 5
= 1 178
= 178 1
spec 4142 51 4143
= 1 6809
s 5506
+ 17 0
s 6877
= 6878 203
refl 6876
law 6880
subst 6879 5506 5 5508 6881
addS 5 0
law 6883
subst 6867 6876 6 6882 6884
refl 6811
law 6886
subst 6875 6811 6 6885 6887
subst 6873 6811 6871 6874 6888
refl 6
law 6890
subst 6872 6 6871 6889 6891
subst 6867 6871 6 6892 6874
mp 6866 6870 6893
mp 6836 6865 6894
= 7 6811
imp 6896 89
all 6897
imp 6898 89
imp 196 3664
imp 4423 6900
= 568 17
imp 6902 89
all 6903
imp 6904 89
imp 118 4356
imp 6905 6906
all 6907
spec 135 6 973
spec 6908 203 6909
spec 6901 6849 6910
mp 183 6911 973
= 203 6849
= 6 1
imp 6914 196
spec 120 203 973
spec 6915 6849 6916
= 1 6811
spec 15 1 973
spec 14 51 6919
refl 6849
law 6921
subst 6918 6849 260 6920 6922
= 6811 1
s 2528
= 6876 203
add0 1
law 6927
refl 6925
law 6929
subst 6926 2528 1 6928 6930
addS 1 0
law 6932
subst 6924 6925 203 6931 6933
subst 6918 6849 203 6934 6922
subst 6914 6849 260 6920 6935
subst 6914 260 6849 6923 6936
mp 6913 6917 6937
mp 6899 6912 6938
mp 6832 6895 6939
mp 6815 6828 6940
intro 6941
gen 6942
gen 6943
mp 364 6808 6944
intro 6945
imp 328 89
all 6947
imp 6948 89
imp 4069 89
all 6950
imp 6951 89
spec 6950 1 973
imp 541 4069
imp 608 4094
all 6955
imp 4188 4121
all 6957
all 6958
spec 332 122 973
spec 6959 17 6960
spec 6956 5 6961
spec 6954 1 6962
mp 299 6963 973
mp 328 6953 6964
intro 6965
mp 6952 973 6966
intro 6967
gen 6968
mp 301 973 6969
intro 6970
dne 6971
mp 6949 973 6972
intro 6973
gen 6974
mp 304 5026 6975
intro 6976
dne 6977
mp 359 973 6978
intro 6979
= 5 5
imp 201 6981
+ 59 17
= 6983 17
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
imp 196 6988
imp 6989 89
imp 264 6990
imp 6991 89
imp 6982 6992
imp 6993 89
spec 357 5 973
intro 3281
mp 6982 973 6996
mp 6991 6997 5091
intro 6998
mp 6994 6995 6999
intro 7000
mp 359 973 7001
intro 7002
mp 202 6980 7003
intro 7004
dne 7005
gen 7006
gen 7007
mp 361 6946 7008
intro 7009
mp 311 973 5128
mp 294 973 5119
spec 319 5 973
mp 298 973 4203
intro 7014
dne 7015
mp 296 7013 7016
intro 7017
mp 321 7012 7018
intro 7019
intro 7020
mp 325 7011 7021
intro 7022
intro 7023
gen 7024
gen 7025
gen 7026
gen 7027
mp 333 7010 7028
intro 7029
spec 265 1 973
mp 264 7031 973
imp 833 89
all 7033
imp 7034 89
imp 3996 89
all 7036
imp 7037 89
subst 335 5 203 973 3281
= 7 178
imp 7040 89
all 7041
imp 7042 89
+ 4439 5
= 7044 137
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 7043 7049
imp 7050 89
imp 7051 89
all 7052
spec 289 1 973
spec 288 17 7054
+ 4451 1
= 7056 433
imp 7057 89
imp 3644 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
all 7064
imp 7065 89
= 7 569
imp 7067 89
all 7068
imp 7069 89
+ 574 1
= 7071 725
imp 7072 89
imp 7070 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
spec 7079 1 973
= 179 272
imp 7083 89
all 7084
imp 7085 89
imp 7086 7046
imp 7087 89
spec 7061 5 973
mp 7086 973 973
mp 7045 7090 973
intro 7091
mp 7088 7089 7092
intro 7093
mp 7063 7082 7094
intro 7095
mp 7081 973 7096
intro 7097
gen 7098
mp 7047 973 7099
intro 7100
dne 7101
intro 7102
mp 7048 973 973
intro 7104
intro 7105
mp 7050 973 7106
intro 7107
dne 7108
mp 7048 7103 7109
intro 7110
mp 7043 973 973
intro 7112
intro 7113
mp 7050 973 7114
intro 7115
dne 7116
mp 7043 7111 7117
intro 7118
mp 7051 7119 973
mp 7066 973 7120
intro 7121
gen 7122
mp 7053 7055 7123
intro 7124
dne 7125
subst 7038 203 5 7039 7126
mp 7035 973 7127
intro 7128
gen 7129
mp 206 7032 7130
intro 7131
dne 7132
intro 7133
gen 7134
gen 7135
mp 308 7030 7136
intro 7137
= 278 178
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
imp 276 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
imp 288 7148
all 7149
= 7044 0
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
imp 7043 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
ind 288
+ 58 0
= 7162 0
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
imp 270 7167
imp 7168 89
spec 7158 0 973
spec 270 1 973
mp 270 973 7171
* 203 0
+ 7173 0
= 7174 0
spec 7164 0 973
* 6 0
+ 7177 0
= 7178 1
mul0 203
law 7180
add0 7173
law 7182
subst 7179 7173 0 7181 7183
mp 7175 7176 7184
intro 7185
mp 7166 7172 7186
intro 7187
mp 7169 7170 7188
intro 7189
mp 7160 7161 7190
+ 577 5
= 7192 272
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
imp 3644 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
mp 282 973 973
intro 7203
intro 7204
mp 284 973 7205
intro 7206
dne 7207
* 569 1
+ 7209 5
= 7210 567
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
imp 7070 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
= 6 272
imp 7221 89
s 178
+ 7223 1
= 7224 567
imp 7225 89
all 7226
imp 7227 89
+ 577 178
= 7229 272
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 7228 7234
imp 7235 89
spec 7218 6 973
= 179 567
imp 7238 89
all 7239
imp 7240 89
imp 6873 89
s 272
+ 7243 1
= 7244 5
imp 7245 89
all 7246
imp 7247 89
imp 7242 7248
imp 3664 7249
spec 220 6 973
spec 7250 272 7251
mp 7241 7252 973
mp 7222 7253 973
mp 7228 973 7254
+ 277 6
= 7256 178
spec 7231 1 973
+ 574 178
= 7259 1
s 278
+ 574 17
s 7262
= 7263 203
refl 7261
law 7265
subst 7264 278 17 973 7266
addS 277 5
law 7268
subst 7260 7261 178 7267 7269
mp 7257 7258 7270
intro 7271
mp 7233 7255 7272
intro 7273
mp 7236 7237 7274
intro 7275
mp 7220 973 7276
intro 7277
+ 577 0
= 7279 272
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
imp 4352 7284
imp 7285 89
spec 7218 0 973
spec 270 122 973
mp 4352 973 7288
* 272 203
+ 7290 0
= 7291 178
spec 7281 203 973
+ 4870 0
= 7294 1
+ 277 272
= 4713 1
+ 64 1
+ 64 178
= 7298 7299
= 1 567
subst 6872 6 272 973 6891
refl 272
law 7303
subst 7301 272 6 7302 7304
+ 58 6
refl 7306
law 7307
subst 7300 6 272 7305 7308
subst 7297 7256 178 7270 7309
mulS 272 1
law 7311
add0 7290
law 7313
subst 7295 7290 7296 7312 7314
subst 7295 7296 178 7310 7315
mp 7292 7293 7316
intro 7317
mp 7283 7289 7318
intro 7319
mp 7286 7287 7320
intro 7321
mp 7220 973 7322
intro 7323
mp 7222 7278 7324
intro 7325
dne 7326
mp 7220 973 7327
intro 7328
gen 7329
mp 281 7208 7330
intro 7331
dne 7332
intro 7333
mp 276 973 973
intro 7335
intro 7336
mp 284 973 7337
intro 7338
dne 7339
mp 276 7334 7340
mp 7202 973 7341
intro 7342
gen 7343
mp 287 973 7344
intro 7345
dne 7346
intro 7347
gen 7348
mp 7150 7191 7349
gen 7350
mp 290 7138 7351
intro 7352
gen 5115
mp 271 7353 7354
intro 7355
spec 208 1 973
mp 202 7357 5089
intro 7358
gen 7359
mp 266 7356 7360
intro 7361
mp 102 973 3288
spec 92 1 973
mp 92 973 7364
intro 973
intro 7366
gen 7367
mp 252 7365 7368
intro 7369
mp 255 7363 7370
intro 7371
gen 7372
mp 259 7362 7373
intro 7374
spec 224 1 973
spec 223 0 7376
mp 243 7377 973
mp 112 7378 5020
intro 7379
gen 7380
mp 245 7375 7381
intro 7382
imp 127 89
= 231 230
= 123 137
imp 7386 89
all 7387
imp 7388 89
= 230 1374
imp 7390 3700
imp 7389 7391
= 1374 231
imp 7393 609
imp 6823 7394
all 7395
spec 236 5 973
spec 7396 17 7397
spec 7392 1 7398
imp 3654 89
imp 7400 3627
spec 216 17 973
spec 7401 5 7402
mp 7384 7403 973
mp 687 7399 7404
* 122 6
= 1 7406
refl 230
law 7408
subst 7407 230 231 973 7409
mp 7385 7405 7410
subst 335 5 17 7411 3281
mp 37 973 7412
intro 7413
= 1374 230
imp 7415 2621
imp 142 7416
= 1860 231
imp 7418 4267
imp 6457 7419
all 7420
spec 236 17 973
spec 7421 5 7422
spec 7417 1 7423
mp 127 7424 973
mp 232 7425 973
mp 37 973 7426
intro 7427
mp 7384 7414 7428
intro 7429
dne 7430
intro 7431
gen 7432
gen 7433
gen 7434
mp 240 7383 7435
intro 7436
* 1 6
= 7438 0
= 137 138
+ 137 0
= 1 7441
refl 4027
law 7443
subst 7442 4027 122 4029 7444
subst 7440 0 1 5087 7445
subst 6551 123 17 973 7446
intro 7447
= 7298 0
= 2266 0
imp 7450 201
spec 228 64 973
spec 7451 1 7452
+ 1140 5
= 7454 1
* 5 178
= 1 7456
mulS 1 5
law 7458
refl 7438
law 7460
subst 7457 7438 7298 7459 7461
subst 7455 7438 0 973 7462
mp 7449 7453 7463
mp 201 7448 7464
intro 7465
+ 7406 7438
+ 7406 0
= 7467 7468
+ 1 7456
= 7470 2528
= 7456 0
imp 7471 7472
* 17 272
+ 1 7474
= 7475 13
= 7474 5
imp 7476 7477
all 7478
spec 46 7438 973
spec 7479 0 7480
spec 7473 7406 7481
* 137 178
+ 7483 7456
= 7484 1
* 123 6
* 6314 178
= 7487 1
* 17 6
* 122 178
= 7490 1
+ 7483 0
= 1 7492
add0 7406
law 7494
refl 7468
law 7496
subst 7493 7468 7406 7495 7497
= 1 7483
refl 7406
law 7500
subst 7499 7406 7489 973 7501
subst 7491 7406 7468 7498 7502
* 1 178
= 7487 7504
refl 7486
law 7506
subst 7505 123 17 973 7507
subst 7488 7489 7468 7503 7508
+ 1530 122
+ 64 7510
+ 1 7511
= 1 7487
* 5969 6871
+ 5 137
+ 51 17
* 7515 7516
= 7517 1
+ 1 64
+ 7519 7510
+ 5 1140
+ 7521 1
+ 5 2266
= 7522 7523
spec 23 1 973
spec 22 64 7525
spec 7524 7510 7526
* 1 6871
* 122 6871
+ 7528 7529
* 5 7516
* 137 7516
+ 7531 7532
= 7533 1
+ 7519 7529
+ 7521 7532
= 7536 7522
= 7532 1
+ 122 1530
spec 5587 1530 5588
* 122 51
+ 7541 158
+ 2902 156
= 7543 1
+ 122 158
+ 137 156
= 7546 138
refl 7545
law 7548
subst 7547 158 1530 1579 7549
+ 1 156
= 7543 7551
spec 53 122 973
refl 7542
law 7554
subst 7552 7541 122 7553 7555
subst 7544 7545 7539 7550 7556
* 137 260
+ 2902 469
= 7558 7559
* 433 8
+ 434 436
= 7561 7562
all 7563
spec 74 122 973
spec 7564 51 7565
spec 7560 5 7566
subst 7538 7542 7539 7557 7567
subst 7538 7539 7510 7540 7568
refl 7535
law 7570
subst 7537 7529 7510 7569 7571
+ 1 7532
= 7533 7573
= 7531 1
+ 52 64
* 5 51
+ 7577 1140
+ 1 1140
= 7578 7579
spec 53 1 973
refl 7576
law 7582
subst 7580 52 1 7581 7583
* 5 260
+ 7577 59
= 7585 7586
spec 74 1 973
spec 73 51 7588
spec 7587 5 7589
subst 7575 7576 7519 7584 7590
refl 7530
law 7592
subst 7574 7528 7519 7591 7593
subst 7534 7535 7520 7572 7594
* 7515 1
+ 59 469
= 7596 7597
spec 80 1 973
spec 79 122 7599
spec 7598 6871 7600
subst 7518 7530 7520 7595 7601
subst 7518 7520 7512 7527 7602
* 5969 6
* 7515 178
= 7605 7596
refl 7604
law 7607
subst 7606 6 6871 6889 7608
spec 5587 1 5588
subst 7505 123 5969 7610 7507
subst 7488 7604 7514 7609 7611
subst 7488 7514 7512 7603 7612
subst 7513 7486 7512 7613 7507
+ 7510 7519
+ 744 137
+ 7616 7521
= 7617 1
+ 64 122
+ 1 7619
+ 1530 7620
+ 1140 137
+ 5 7622
+ 744 7623
= 7624 1
+ 1530 7619
+ 1 7626
+ 744 7622
+ 5 7628
= 7629 8
+ 744 2266
+ 744 1
+ 1140 7632
= 7631 7633
+ 1527 8
+ 1527 1
+ 5 7636
= 7635 7637
all 7638
spec 34 1530 973
spec 7639 64 7640
spec 7634 122 7641
refl 7627
law 7643
subst 7630 7626 7511 7642 7644
+ 744 8
+ 5 7632
= 7646 7647
spec 7639 1 7640
spec 7648 7619 7649
subst 7625 7627 7512 7645 7650
+ 122 7519
+ 1530 7652
+ 137 7521
+ 744 7654
= 7655 7632
= 7654 1
+ 122 64
+ 1 7658
+ 137 1140
+ 5 7660
= 7661 8
spec 5587 64 5588
refl 7659
law 7664
subst 7662 7658 7619 7663 7665
+ 137 8
+ 5 138
= 7667 7668
+ 433 8
+ 5 4401
= 7670 7671
all 7672
spec 34 122 973
spec 7673 1 7674
spec 7669 64 7675
subst 7657 7659 7620 7666 7676
refl 7653
law 7678
subst 7656 7652 7620 7677 7679
+ 7616 1
+ 744 138
= 7681 7682
+ 1527 5
+ 7684 1
= 7685 7635
all 7686
spec 23 1530 973
spec 7687 122 7688
spec 7683 7519 7689
subst 7618 7653 7621 7680 7690
subst 7618 7621 7512 7651 7691
+ 7510 7438
+ 7616 7456
= 7694 7681
= 7456 1
= 7456 59
subst 7697 6 6871 6889 7461
subst 7696 7528 7519 7591 7698
refl 7693
law 7700
subst 7695 7438 7519 7699 7701
= 7484 7470
= 7483 1
= 7483 469
subst 7705 6 6871 6889 7501
subst 7704 7529 7510 7569 7706
refl 7467
law 7708
subst 7703 7406 7510 7707 7709
subst 7485 7693 7615 7702 7710
subst 7485 7615 7512 7692 7711
subst 7485 7512 7486 7614 7712
subst 7485 7486 7468 7509 7713
mp 7469 7482 7714
mp 7439 7466 7715
mp 2621 973 7716
intro 7717
gen 7718
mp 126 973 7719
intro 7720
dne 7721
intro 7722
intro 7723
gen 7724
gen 7725
gen 7726
mp 237 7437 7727
intro 7728
+ 5 203
= 7730 0
= 203 0
imp 7731 7732
imp 227 7733
all 7734
= 2528 0
imp 7736 860
ind 227
mp 7737 7738 5081
= 9 0
nz 8
law 7741
s 18
= 7743 1
+ 17 6
= 1 7745
addS 5 1
law 7747
refl 7730
law 7749
subst 7746 7730 9 7748 7750
subst 7744 7730 0 973 7751
mp 7740 7742 7752
intro 7753
dne 7754
intro 7755
intro 7756
gen 7757
mp 7735 7739 7758
gen 7759
mp 229 7729 7760
intro 7761
= 179 17
imp 7763 89
all 7764
imp 7765 89
spec 191 5 973
spec 6908 1 6909
spec 3666 5 7768
imp 611 3664
imp 131 7770
spec 220 5 973
spec 7771 1 7772
mp 118 7773 973
mp 197 7774 973
mp 196 7769 7775
mp 214 7776 973
mp 7766 7767 7777
intro 7778
dne 7779
intro 7780
intro 7781
gen 7782
gen 7783
mp 225 7762 7784
intro 7785
mp 202 7357 973
= 568 122
imp 7788 89
all 7789
imp 7790 89
spec 7789 1 973
+ 567 5
= 7793 1
= 1 143
refl 145
law 7796
subst 7795 145 17 973 7797
subst 310 17 145 7798 5123
= 7793 138
+ 51 5969
+ 122 203
+ 137 6
= 1 7803
= 7803 1
+ 122 260
+ 137 6871
= 7807 1
+ 51 123
+ 51 6314
= 7810 260
refl 7809
law 7812
subst 7811 123 5969 7610 7813
+ 137 260
+ 51 138
= 7815 7816
spec 7673 51 7674
spec 7817 1 7818
subst 7808 7809 7801 7814 7819
= 7803 138
refl 7802
law 7822
subst 7821 203 260 6936 7823
subst 7805 7806 7801 7820 7824
subst 7804 7802 7801 7825 7823
+ 51 122
+ 7827 1
+ 51 137
+ 7829 5
= 7830 1
+ 7829 1
= 7832 7816
+ 6871 1
+ 51 8
= 7834 7835
all 7836
spec 23 51 973
spec 7837 122 7838
spec 7833 1 7839
subst 7831 7809 7801 7814 7840
= 7793 13
= 567 1
spec 5587 51 5588
= 1 6850
= 6850 1
s 4027
s 7441
= 7848 203
refl 7847
law 7850
subst 7849 4027 122 4029 7851
addS 122 0
law 7853
subst 7846 7847 272 7852 7854
refl 6837
law 7856
subst 7845 6837 272 7855 7857
subst 7843 6837 7827 7844 7858
refl 589
law 7860
subst 7842 272 7827 7859 7861
subst 7794 7828 7801 7841 7862
subst 7794 7801 7802 7826 7863
subst 7800 203 5 7039 7864
subst 7794 145 17 7799 7865
mp 3657 7792 7866
intro 7867
mp 7791 973 7868
intro 7869
gen 7870
mp 206 7787 7871
intro 7872
dne 7873
mp 3660 973 7874
intro 7875
= 122 123
= 1 4027
add0 17
law 7879
refl 6877
law 7881
subst 7878 6877 17 7880 7882
subst 7877 0 1 5087 7883
subst 2664 25 5 973 7884
mp 37 973 7885
intro 7886
dne 7887
mp 3660 973 7888
intro 7889
mp 202 7876 7890
intro 7891
dne 7892
mp 3660 973 7893
intro 7894
gen 7895
mp 117 973 7896
intro 7897
dne 7898
intro 7899
intro 7900
gen 7901
gen 7902
mp 221 7786 7903
intro 7904
imp 196 89
= 8 178
imp 7907 89
all 7908
imp 7909 89
imp 7906 7910
all 7911
imp 216 7912
all 7913
imp 112 89
imp 7915 243
all 7916
ind 216
mp 112 973 5020
intro 7919
dne 7920
intro 7921
gen 7922
mp 7917 7918 7923
= 8 567
imp 7925 89
all 7926
imp 7927 89
spec 185 1 973
spec 184 17 7929
spec 7401 1 973
imp 3654 4384
spec 185 17 973
spec 7932 1 7933
mp 131 7934 973
subst 4356 203 5 7039 7935
mp 3660 973 7936
intro 7937
mp 4983 7931 7938
mp 4987 7930 7939
subst 7928 203 5 7039 7940
mp 3556 973 7941
intro 7942
gen 7943
mp 206 7787 7944
intro 7945
dne 7946
mp 7910 973 7947
intro 7948
= 8 272
imp 7950 89
all 7951
imp 7952 89
spec 112 6 973
subst 7953 0 1 5087 7954
mp 7910 973 7955
intro 7956
mp 202 7949 7957
intro 7958
dne 7959
intro 7960
gen 7961
intro 7962
gen 7963
mp 7914 7924 7964
mp 217 7905 7965
intro 7966
imp 7732 89
= 6 203
imp 7969 89
all 7970
imp 7971 89
imp 7968 7972
imp 208 7973
all 7974
imp 860 89
= 0 203
imp 7977 89
all 7978
imp 7979 89
imp 7976 7980
ind 208
mp 860 973 2348
intro 7983
dne 7984
intro 7985
mp 7981 7982 7986
= 203 203
spec 7970 1 973
refl 203
law 7990
mp 7988 7989 7991
intro 7992
intro 7993
intro 7994
gen 7995
mp 7975 7987 7996
mp 209 7967 7997
intro 7998
mp 196 7769 973
spec 120 1 973
spec 119 5 8001
subst 335 5 1 973 3281
mp 2239 8002 8003
mp 214 8000 8004
mp 7766 7767 8005
intro 8006
intro 8007
gen 8008
gen 8009
mp 200 7999 8010
intro 8011
nz 1
law 8013
= 7730 5506
+ 1 6
= 8016 2528
= 6 0
imp 8017 8018
+ 1 178
= 8020 13
= 178 5
imp 8021 8022
all 8023
spec 46 203 973
spec 8024 0 8025
spec 8019 5 8026
= 7745 1
+ 178 5
= 8029 1
= 1 6877
refl 5506
law 8032
subst 8031 5506 5 5508 8033
subst 8030 5 5506 8034 973
+ 51 13
= 1 8029
+ 7516 5
= 8038 1
+ 51 18
= 8040 260
refl 7835
law 8042
subst 8041 8 13 6402 8043
+ 7516 1
+ 51 25
= 8045 8046
spec 7837 5 7838
spec 8047 1 8048
subst 8039 7835 8036 8044 8049
= 8029 13
refl 7
law 8052
subst 8051 6 6871 6889 8053
subst 8030 7834 8036 8050 8054
subst 8037 7 8036 8055 8053
+ 5 260
+ 17 6871
= 8058 1
+ 17 260
= 8060 8046
+ 122 8
+ 5 123
= 8062 8063
all 8064
spec 34 5 973
spec 8065 51 8066
spec 8061 1 8067
subst 8059 7835 8036 8044 8068
= 7745 25
subst 8070 203 260 6936 7750
subst 8028 8057 8036 8069 8071
subst 8028 8036 7 8056 8072
subst 8028 7 5506 8035 8073
mp 8015 8027 8074
mp 7732 8014 8075
mp 89 973 8076
intro 8077
gen 8078
mp 189 973 8079
intro 8080
dne 8081
intro 8082
gen 8083
mp 192 8012 8084
intro 8085
spec 4421 1 973
+ 272 5
= 8088 203
= 1 145
refl 25
law 8091
subst 8090 25 5 973 8092
subst 335 5 25 8093 3281
= 8088 1
+ 51 42
s 25
s 145
= 1 8098
= 8098 1
+ 42 51
+ 5938 51
= 8102 1
+ 1 7516
= 8057 7835
spec 34 1 973
spec 33 51 8106
spec 8105 17 8107
+ 1 6809
+ 5 6837
= 8110 8
spec 5970 51 5971
refl 8109
law 8113
subst 8111 6809 7516 8112 8114
+ 5938 1
= 8116 8063
spec 22 17 7525
spec 8117 51 8118
subst 8103 8109 8104 8115 8119
subst 8103 8104 8096 8108 8120
s 42
= 1 8102
+ 42 0
s 8124
+ 5938 0
s 8126
= 8127 203
add0 42
law 8129
refl 8125
law 8131
subst 8128 8124 42 8130 8132
addS 42 0
law 8134
subst 8103 8125 8122 8133 8135
refl 8101
law 8137
subst 8123 8101 8122 8136 8138
= 8098 203
refl 8097
law 8141
subst 8140 25 42 5972 8142
subst 8100 8122 8101 8139 8143
subst 8100 8101 8096 8121 8144
subst 8099 8097 8096 8145 8142
+ 7827 5
= 8147 1
+ 51 145
= 8149 260
refl 8046
law 8151
subst 8150 25 42 5972 8152
= 7828 7809
spec 7837 17 7838
spec 8154 1 8155
subst 8148 8046 8096 8153 8156
= 8088 13
= 272 1
= 1 6837
= 6837 1
= 7847 203
refl 6878
law 8163
subst 8162 6877 17 7880 8164
addS 17 0
law 8166
subst 8161 6878 178 8165 8167
refl 6809
law 8169
subst 8160 6809 178 8168 8170
subst 8159 6809 7516 8112 8171
refl 179
law 8173
subst 8158 178 7516 8172 8174
subst 8095 8045 8096 8157 8175
subst 8095 8096 8097 8146 8176
subst 8089 25 5 8094 8177
mp 180 8087 8178
intro 8179
mp 4423 973 8180
intro 8181
gen 8182
mp 117 973 8183
intro 8184
dne 8185
intro 8186
gen 8187
gen 8188
mp 186 8086 8189
intro 8190
spec 140 1 973
+ 123 5
= 8193 18
= 6437 123
= 6314 122
imp 8195 8196
+ 433 17
+ 8198 1
= 8199 8
= 8198 5
imp 8200 8201
all 8202
spec 40 123 973
spec 8203 17 8204
spec 8197 5 8205
+ 6314 17
= 8207 1
+ 1 5938
+ 143 5
= 1 8210
= 8210 1
+ 6233 5
= 8213 1
+ 5 5969
spec 8065 1 8066
spec 32 122 8216
+ 17 6314
= 8218 25
refl 8063
law 8220
subst 8219 123 5969 7610 8221
+ 6233 1
+ 17 138
= 8223 8224
= 169 8062
all 8226
spec 23 5 973
spec 8227 122 8228
spec 8225 1 8229
subst 8214 8063 8215 8222 8230
subst 8214 8215 8209 8217 8231
= 8210 13
refl 169
law 8234
subst 8233 145 5938 6258 8235
subst 8212 8116 8209 8232 8236
subst 8211 169 8209 8237 8235
+ 5969 5
+ 7515 17
= 8240 1
+ 1 145
+ 5 143
= 8243 8
refl 8242
law 8245
subst 8244 145 5938 6258 8246
+ 7515 1
= 8248 7668
spec 22 122 7525
spec 8249 5 8250
subst 8241 8242 8209 8247 8251
= 8207 42
refl 8193
law 8254
subst 8253 123 5969 7610 8255
subst 8208 8239 8209 8252 8256
subst 8208 8209 169 8238 8257
subst 8208 169 18 973 8258
mp 8194 8206 8259
mp 124 8192 8260
intro 8261
mp 142 973 8262
intro 8263
gen 8264
mp 172 973 8265
intro 8266
dne 8267
intro 8268
gen 8269
gen 8270
gen 8271
mp 177 8191 8272
intro 8273
= 2384 156
imp 8275 89
all 8276
imp 8277 89
+ 1536 1
= 8279 1534
imp 8280 89
all 8281
imp 8282 89
+ 1530 469
+ 1534 8284
= 8285 156
spec 8281 8284 973
+ 744 64
+ 1536 8288
= 8289 1144
+ 725 17
= 1 8291
refl 6448
law 8293
subst 8292 6448 137 973 8294
subst 1003 137 6448 8295 4551
* 8291 5
+ 744 8297
+ 1536 8298
* 8291 1
= 8299 8300
= 1 6314
refl 123
law 8303
subst 8302 123 17 973 8304
subst 310 17 123 8305 5123
= 8299 1
+ 1530 1527
+ 1641 8308
+ 64 8309
* 6448 123
* 8291 6314
= 1 8312
= 8312 1
+ 5 433
* 8315 5969
+ 17 725
* 8317 7515
= 8318 1
+ 64 1530
+ 1641 1527
+ 8320 8321
+ 1140 744
+ 1711 3062
+ 8323 8324
= 8325 1
+ 1530 8321
+ 64 8327
+ 744 8324
+ 1140 8329
= 8330 2266
+ 1711 1
+ 744 8332
+ 1711 7632
= 8333 8334
spec 7639 1641 7640
spec 8335 1527 8336
refl 8328
law 8338
subst 8331 8327 8309 8337 8339
+ 8323 1
= 8341 7633
+ 749 5
+ 8343 1
+ 749 8
= 8344 8345
all 8346
spec 23 64 973
spec 8347 1530 8348
spec 8342 8321 8349
subst 8326 8328 8310 8340 8350
* 5 5969
* 433 5969
+ 8352 8353
* 17 7515
* 725 7515
+ 8355 8356
= 8357 1
+ 8320 8353
+ 8323 8356
= 8360 8341
= 8356 1
+ 436 1534
+ 1455 1536
= 8364 1
+ 1641 1534
+ 1711 1536
= 8367 8332
refl 8366
law 8369
subst 8368 1534 1527 1542 8370
+ 1 1536
= 8364 8372
refl 8363
law 8374
subst 8373 436 1641 1838 8375
subst 8365 8366 8321 8371 8376
* 725 8
+ 1455 1010
= 8378 8379
spec 6722 1 6723
spec 8380 122 8381
subst 8362 8363 8321 8377 8382
refl 8359
law 8384
subst 8361 8353 8321 8383 8385
+ 1 8356
= 8357 8387
= 8355 1
+ 59 1530
+ 69 744
+ 1 744
= 8391 8392
= 70 2040
spec 66 5 973
spec 8394 1 8395
refl 8390
law 8397
subst 8393 59 64 8396 8398
* 122 8
+ 158 316
= 8400 8401
all 8402
spec 74 5 973
spec 8403 1 8404
spec 72 122 8405
subst 8389 8390 8320 8399 8406
refl 8354
law 8408
subst 8388 8352 8320 8407 8409
subst 8358 8359 8322 8386 8410
* 8317 1
+ 70 1010
= 8412 8413
* 145 1
+ 316 59
= 8415 8416
all 8417
spec 80 5 973
spec 8418 433 8419
spec 8414 5969 8420
subst 8319 8354 8322 8411 8421
subst 8319 8322 8310 8351 8422
* 8315 123
* 8317 6314
= 8425 8412
refl 8424
law 8427
subst 8426 123 5969 7610 8428
* 1 6314
= 8312 8430
spec 6039 5 6040
refl 8311
law 8433
subst 8431 6448 8315 8432 8434
subst 8314 8424 8316 8429 8435
subst 8314 8316 8310 8423 8436
subst 8313 8311 8310 8437 8434
+ 1641 1530
+ 64 8439
+ 1527 8440
+ 1711 744
+ 1140 8442
+ 3062 8443
= 8444 1
+ 1527 8439
+ 64 8446
+ 3062 8442
+ 1140 8448
= 8449 2266
= 8448 1
+ 1527 1530
+ 1641 8452
+ 3062 744
+ 1711 8454
= 8455 8332
+ 3062 1
+ 1 3062
= 8457 8458
spec 15 1527 973
spec 8459 1530 8460
refl 8453
law 8462
subst 8456 8452 8308 8461 8463
+ 3062 8332
+ 1711 8457
= 8465 8466
+ 1891 8
+ 1891 1
+ 5 8469
= 8468 8470
all 8471
spec 34 1527 973
spec 8472 1641 8473
spec 8467 1530 8474
subst 8451 8453 8309 8464 8475
refl 8447
law 8477
subst 8450 8446 8309 8476 8478
+ 3062 2266
+ 1140 8457
= 8480 8481
spec 8472 64 8473
spec 8482 8439 8483
subst 8445 8447 8310 8479 8484
* 6448 1
+ 1530 8486
+ 1527 8487
+ 3062 8298
= 8489 8457
= 8298 1
+ 64 1641
+ 1530 8492
+ 1140 1711
+ 744 8494
= 8495 1
+ 1530 1641
+ 64 8497
+ 744 1711
+ 1140 8499
= 8500 2266
= 7632 8392
spec 15 1530 973
spec 8502 1641 8503
refl 8498
law 8505
subst 8501 8497 8439 8504 8506
spec 7634 1641 7641
subst 8496 8498 8440 8507 8508
= 8298 7632
= 8297 1
* 8315 1
* 8317 5
= 8513 1
+ 59 436
+ 69 1455
= 8516 1
+ 64 436
+ 1140 1455
= 8519 2266
refl 8518
law 8521
subst 8520 436 1641 1838 8522
= 8516 6691
refl 8515
law 8525
subst 8524 59 64 8396 8526
subst 8517 8518 8492 8523 8527
spec 8414 1 8420
subst 8514 8515 8492 8528 8529
= 8297 64
refl 8486
law 8532
subst 8531 6448 8315 8432 8533
subst 8511 8512 8492 8530 8534
refl 8487
law 8536
subst 8510 8486 8492 8535 8537
subst 8491 8493 8440 8509 8538
refl 8488
law 8540
subst 8490 8487 8440 8539 8541
+ 1 8298
= 8299 8543
+ 1534 8487
refl 8545
law 8546
subst 8544 1534 1527 1542 8547
subst 8307 8488 8441 8542 8548
subst 8307 8441 8310 8485 8549
subst 8307 8310 8311 8438 8550
subst 8301 123 17 8306 8551
subst 8290 6448 137 8296 8552
mp 8286 8287 8553
intro 8554
mp 8283 973 8555
intro 8556
gen 8557
mp 126 973 8558
intro 8559
dne 8560
mp 8278 973 8561
intro 8562
gen 8563
mp 141 973 8564
intro 8565
dne 8566
intro 8567
intro 8568
gen 8569
gen 8570
gen 8571
gen 8572
mp 168 8274 8573
intro 8574
+ 433 122
+ 8576 1
= 8577 143
imp 8578 89
all 8579
imp 8580 89
+ 725 137
+ 8582 1
= 8583 8576
imp 8584 89
all 8585
imp 8586 89
+ 8576 8
= 8588 143
spec 8585 8 973
+ 8582 18
= 8591 5969
+ 8291 1
= 8591 8593
= 8591 1
+ 122 433
+ 5 8596
+ 1 8597
+ 6448 123
+ 8291 6314
= 1 8600
= 8600 1
+ 8315 5969
+ 8317 7515
= 8604 1
+ 1 8596
+ 5 8606
spec 32 8596 8216
+ 433 5969
+ 5 8609
+ 725 7515
+ 17 8611
= 8612 25
= 8611 1
+ 1 8576
+ 5 8582
= 8616 8
spec 6039 122 6040
refl 8615
law 8619
subst 8617 8576 8596 8618 8620
+ 1237 8
+ 5 6167
= 8622 8623
all 8624
spec 34 433 973
spec 8625 1 8626
spec 5929 122 8627
subst 8614 8615 8606 8621 8628
refl 8610
law 8630
subst 8613 8609 8606 8629 8631
+ 8317 1
+ 17 4406
= 8633 8634
spec 8227 433 8228
spec 8635 5969 8636
subst 8605 8610 8607 8632 8637
subst 8605 8607 8598 8608 8638
+ 8315 123
+ 8317 6314
= 8641 8633
refl 8640
law 8643
subst 8642 123 5969 7610 8644
+ 1 6314
= 8600 8646
refl 8599
law 8648
subst 8647 6448 8315 8432 8649
subst 8602 8640 8603 8645 8650
subst 8602 8603 8598 8639 8651
subst 8601 8599 8598 8652 8649
+ 8596 13
+ 137 725
+ 8655 6380
= 8656 1
+ 1 8315
+ 122 8658
+ 5 8317
+ 137 8660
= 8661 1
+ 122 8315
+ 1 8663
+ 137 8317
+ 5 8665
= 8666 8
+ 137 25
= 8668 8224
spec 7673 5 7674
spec 8669 433 8670
refl 8664
law 8672
subst 8667 8663 8597 8671 8673
spec 7669 8315 7675
subst 8662 8664 8598 8674 8675
+ 433 13
+ 122 8677
+ 725 6380
+ 137 8679
= 8680 138
= 8679 1
+ 1 6448
+ 5 8291
= 8684 8
refl 8683
law 8686
subst 8685 6448 8315 8432 8687
spec 5929 5 8627
subst 8682 8683 8658 8688 8689
refl 8678
law 8691
subst 8681 8677 8658 8690 8692
+ 8655 1
+ 137 4406
= 8694 8695
= 6449 7670
all 8697
spec 23 122 973
spec 8698 433 8699
spec 8696 13 8700
subst 8657 8678 8659 8693 8701
subst 8657 8659 8598 8676 8702
+ 8596 8
+ 8655 18
= 8705 8694
refl 8704
law 8707
subst 8706 8 13 6402 8708
+ 1 18
= 8591 8710
refl 8588
law 8712
subst 8711 8576 8596 8618 8713
subst 8595 8704 8654 8709 8714
subst 8595 8654 8598 8703 8715
subst 8595 8598 8599 8653 8716
subst 8594 123 17 8306 8717
subst 8592 6448 137 8296 8718
mp 8589 8590 8719
intro 8720
mp 8587 973 8721
intro 8722
gen 8723
mp 126 973 8724
intro 8725
dne 8726
mp 8581 973 8727
intro 8728
gen 8729
mp 141 973 8730
intro 8731
dne 8732
intro 8733
intro 8734
gen 8735
gen 8736
gen 8737
gen 8738
mp 155 8575 8739
intro 8740
= 7667 17
spec 4403 8 973
+ 433 18
= 8744 1
= 8744 13
= 1 8198
refl 6314
law 8748
subst 8747 6314 122 973 8749
subst 978 122 6314 8750 2551
+ 1 7515
+ 8198 5
= 1 8753
= 8753 1
+ 17 433
+ 8756 5
= 8757 1
+ 5 4537
spec 32 137 8216
+ 17 6448
= 8761 25
spec 5696 1 5697
refl 7668
law 8764
subst 8762 138 4537 8763 8765
+ 8756 1
+ 17 4401
= 8767 8768
spec 8227 137 8228
spec 8769 1 8770
subst 8758 7668 8759 8766 8771
subst 8758 8759 8752 8760 8772
= 8753 13
spec 5696 5 5697
refl 6437
law 8776
subst 8774 6314 7515 8775 8777
subst 8755 8248 8752 8773 8778
subst 8754 6437 8752 8779 8777
+ 137 13
+ 433 6380
= 8782 1
+ 5 8198
= 8784 8
refl 8646
law 8786
subst 8785 6314 7515 8775 8787
spec 5930 1 5931
spec 7672 5 8789
subst 8783 8646 8752 8788 8790
= 8744 4401
refl 7667
law 8793
subst 8792 8 13 6402 8794
subst 8745 8781 8752 8791 8795
subst 8745 8752 6437 8780 8796
subst 8746 6314 122 8751 8797
subst 8745 123 17 8306 8798
mp 8742 8743 8799
intro 8800
mp 4405 973 8801
intro 8802
gen 8803
mp 126 973 8804
intro 8805
dne 8806
mp 6823 973 8807
intro 8808
gen 8809
mp 126 973 8810
intro 8811
dne 8812
intro 8813
intro 8814
gen 8815
gen 8816
gen 8817
mp 136 8741 8818
intro 8819
= 5506 1
spec 116 0 973
= 6877 1
subst 8823 5 1 973 5508
mp 8821 8822 8824
intro 8825
intro 8826
gen 8827
gen 8828
mp 121 8820 8829
intro 8830
spec 110 1 973
mp 3 8832 4218
intro 8833
gen 8834
mp 113 8831 8835
intro 8836
= 2528 1
spec 105 0 973
mp 8838 8839 6928
intro 8840
gen 8841
mp 108 8837 8842
intro 8843
* 1 0
= 8845 0
spec 100 0 973
mul0 1
law 8848
mp 8846 8847 8849
intro 8850
gen 8851
mp 103 8844 8852
intro 8853
spec 95 1 973
spec 56 1 973
mp 56 8855 8856
intro 8857
gen 8858
mp 98 8854 8859
intro 8860
spec 90 51 973
mp 53 8862 7581
intro 8863
gen 8864
mp 93 8861 8865
intro 8866
* 69 203
* 17 231
= 8868 8869
imp 84 8870
all 8871
* 59 0
* 5 8845
= 8873 8874
ind 84
* 69 0
= 8877 1
= 4016 70
= 1 5067
refl 8845
law 8881
subst 8880 8845 0 8849 8882
refl 5067
law 8884
subst 8879 0 8845 8883 8885
= 1 4016
mul0 5
law 8888
subst 8887 5067 0 8889 8885
subst 2505 5067 8874 8886 8890
mul0 59
law 8892
subst 8878 0 8874 8891 8893
mp 8875 8876 8894
* 536 6
= 8896 1
+ 82 69
* 536 5
+ 8899 536
= 8900 1
+ 83 69
* 122 69
+ 8903 536
= 8904 1
+ 59 5
* 17 8906
+ 69 17
* 122 8908
= 8909 316
= 1 7489
mulS 5 1
law 8912
refl 231
law 8914
subst 8911 231 8906 8913 8915
refl 8907
law 8917
subst 8910 8906 231 8916 8918
= 1 8909
* 122 295
+ 8903 316
= 8921 8922
* 137 8
+ 467 469
= 8924 8925
all 8926
spec 74 17 973
spec 8927 59 8928
spec 8923 5 8929
subst 8920 8907 8902 8930 8918
subst 8905 8907 8869 8919 8931
+ 1 536
= 8900 8933
refl 8898
law 8935
subst 8934 82 83 973 8936
subst 8901 8902 8869 8932 8937
mulS 69 1
law 8939
subst 8897 8898 8869 8938 8940
intro 8941
gen 8942
mp 8872 8895 8943
gen 8944
gen 8945
mp 87 8867 8946
intro 8947
* 6412 5
= 8949 1
* 1 18
* 5 6412
= 8952 1
+ 2040 64
+ 1530 1140
= 8955 1
+ 70 64
+ 158 1140
= 8958 826
spec 66 1 973
spec 65 5 8960
refl 8957
law 8962
subst 8959 64 59 8961 8963
= 8955 7579
spec 65 17 8960
refl 8954
law 8967
subst 8965 2040 70 8966 8968
subst 8956 8957 77 8964 8969
* 5 123
+ 1530 59
= 8971 8972
spec 73 17 7588
spec 8973 5 8974
subst 8953 8954 77 8970 8975
* 6412 1
* 1 6412
= 8977 8978
spec 66 18 973
spec 8979 1 8980
subst 8950 8951 77 8976 8981
gen 8982
gen 8983
gen 8984
mp 81 8948 8985
intro 8986
* 17 7730
+ 69 230
= 8988 8989
imp 72 8990
all 8991
* 5 2528
+ 59 5067
= 8993 8994
ind 72
* 17 5506
= 8997 1
= 69 1
+ 59 0
+ 69 0
= 9001 295
refl 9000
law 9003
subst 9002 0 5067 8890 9004
= 1 9001
add0 59
law 9007
subst 9006 9000 59 9008 9004
subst 8999 9000 8994 9005 9009
= 8997 70
refl 8993
law 9012
subst 9011 2528 1 6928 9013
subst 8998 59 8994 9010 9014
mp 8995 8996 9015
* 122 7745
= 9017 1
* 17 9
* 122 7743
= 9020 1
+ 68 17
* 122 18
+ 9023 122
= 9024 1
+ 71 17
+ 536 158
+ 9027 122
= 9028 1
+ 70 17
+ 69 9030
+ 158 122
+ 536 9032
= 9033 537
mulS 17 1
law 9035
subst 7407 230 9030 9036 7409
refl 9031
law 9038
subst 9034 9030 230 9037 9039
+ 9027 1
+ 536 826
= 9041 9042
+ 2627 1
+ 594 8
= 9044 9045
all 9046
spec 23 69 973
spec 9047 70 9048
spec 9043 17 9049
subst 9029 9031 8989 9040 9050
= 9024 5969
refl 9022
law 9053
subst 9052 68 71 973 9054
subst 9025 9026 8989 9051 9055
mulS 17 8
law 9057
subst 9021 9022 8989 9056 9058
= 9017 316
refl 8988
law 9061
subst 9060 7730 9 7748 9062
subst 9018 9019 8989 9059 9063
intro 9064
gen 9065
mp 8992 9016 9066
gen 9067
gen 9068
mp 75 8987 9069
intro 9070
* 203 5
= 231 9072
imp 65 9073
all 9074
= 8845 48
ind 65
= 5067 1
subst 9078 0 48 2559 8849
mp 9076 9077 9079
= 7489 1
= 8908 1
+ 64 5
* 6 17
= 1 9084
spec 62 1 973
spec 61 5 9086
refl 9072
law 9088
subst 9085 9072 9083 9087 9089
= 8908 42
refl 8906
law 9092
subst 9091 59 64 973 9093
subst 9082 9083 9072 9090 9094
subst 9081 8906 9072 9095 8913
intro 9096
gen 9097
mp 9075 9080 9098
gen 9099
mp 67 9071 9100
intro 9101
* 6 203
+ 231 203
= 9103 9104
imp 61 9105
all 9106
+ 8845 0
= 7173 9108
ind 61
= 7177 1
+ 5067 0
= 1 9112
add0 8845
law 9114
refl 9108
law 9116
subst 9113 9108 8845 9115 9117
subst 2505 8845 9108 9118 8883
subst 9111 0 9108 9119 7181
mp 9109 9110 9120
* 178 6
= 9122 1
+ 4436 178
= 9124 1
+ 60 6
+ 69 5
+ 9127 178
= 9128 1
+ 60 5
s 9130
+ 9127 17
s 9132
= 9133 1
+ 8906 1
s 9135
+ 8908 5
s 9137
= 9138 1
+ 8906 203
+ 8908 6
= 9141 8016
refl 9140
law 9143
subst 9142 8906 231 8916 9144
= 1 9141
addS 8906 1
law 9147
subst 9146 9140 9136 9148 9144
subst 9139 9140 9104 9145 9149
= 9133 203
+ 9127 1
+ 295 5
= 9152 9153
+ 4209 1
+ 537 5
= 9155 9156
all 9157
spec 29 59 973
spec 9158 1 9159
spec 9154 5 9160
refl 9131
law 9162
subst 9151 9130 9135 9161 9163
subst 9134 9136 9104 9150 9164
addS 60 5
law 9166
subst 9129 9131 9104 9165 9167
= 9124 8020
subst 9169 58 60 973 7308
subst 9125 9126 9104 9168 9170
mulS 6 1
law 9172
subst 9123 7306 9104 9171 9173
intro 9174
gen 9175
mp 9107 9121 9176
gen 9177
mp 63 9102 9178
intro 9179
* 51 203
= 9181 203
imp 56 9182
all 9183
* 51 0
= 9185 0
ind 56
mul0 51
law 9188
mp 9186 9187 9189
* 51 6
= 9191 1
+ 55 51
* 51 5
+ 9194 51
= 9195 1
+ 55 0
s 9197
+ 9194 0
s 9199
= 9200 1
s 55
s 9194
= 9203 203
refl 9202
law 9205
subst 9204 55 1 973 9206
= 9200 203
add0 55
law 9209
refl 9198
law 9211
subst 9208 9197 55 9210 9212
subst 9201 9202 203 9207 9213
addS 55 0
law 9215
subst 9196 9198 203 9214 9216
mulS 51 1
law 9218
subst 9192 9193 203 9217 9219
intro 9220
gen 9221
mp 9184 9190 9222
mp 57 9180 9223
intro 9224
= 7577 1
+ 8845 1
+ 5067 5
= 9228 1
= 9228 13
refl 9227
law 9231
subst 9230 8845 0 8849 9232
subst 9229 2 1 4218 9233
mulS 1 0
law 9235
subst 9226 9227 1 9234 9236
gen 9237
mp 54 9225 9238
intro 9239
* 0 203
= 9241 0
imp 49 9242
all 9243
* 0 0
= 9245 0
ind 49
mul0 0
law 9248
mp 9246 9247 9249
* 0 6
= 9251 1
+ 48 0
+ 870 0
= 9254 1
add0 48
law 9256
subst 9255 48 0 973 9257
mulS 0 1
law 9259
subst 9252 9253 0 9258 9260
intro 9261
gen 9262
mp 9244 9250 9263
mp 50 9240 9264
intro 9265
= 123 25
imp 9267 2621
= 138 8
imp 9269 4267
all 9270
spec 40 17 973
spec 9271 5 9272
spec 9268 1 9273
= 145 1
= 5938 1
spec 14 5 6919
subst 9276 13 8 9277 973
subst 9275 42 8 9278 5972
mp 36 9274 9279
intro 9280
gen 9281
gen 9282
gen 9283
mp 47 9266 9284
intro 9285
+ 17 203
= 9287 7730
imp 9288 37
imp 38 9289
all 9290
= 5506 2528
imp 9292 114
ind 38
subst 8823 2528 1 6928 973
subst 610 5506 1 9295 8034
intro 9296
mp 9293 9294 9297
= 8097 9
inj 25 8
law 9300
+ 122 6
= 9302 1
subst 9303 7730 9 7748 973
= 1 9302
addS 17 1
law 9306
refl 9287
law 9308
subst 9305 9287 8097 9307 9309
subst 8100 9287 9 9304 9310
mp 9299 9301 9311
mp 36 973 9312
intro 9313
intro 9314
gen 9315
mp 9291 9298 9316
gen 9317
gen 9318
mp 41 9286 9319
intro 9320
+ 122 18
= 9322 1
+ 6412 5
= 9324 1
+ 6380 1
+ 6503 1
+ 17 123
= 9327 9328
spec 8227 17 8228
spec 9329 1 9330
= 9324 13
spec 5970 5 5971
refl 19
law 9334
subst 9332 18 6380 9333 9335
subst 9325 9326 31 9331 9336
= 1 9324
+ 6412 1
+ 122 25
= 9339 9340
= 6437 7667
all 9342
spec 23 17 973
spec 9343 5 9344
spec 9341 1 9345
subst 9338 19 20 9346 9335
subst 9323 19 31 9337 9347
gen 9348
gen 9349
gen 9350
mp 35 9321 9351
intro 9352
+ 17 13
+ 145 17
= 1 9355
spec 9343 1 9344
spec 8226 5 9357
refl 26
law 9359
subst 9356 26 9354 9358 9360
= 9322 123
refl 20
law 9363
subst 9362 8 13 6402 9364
subst 9323 9354 26 9361 9365
subst 9325 20 26 9366 9346
gen 9367
gen 9368
gen 9369
mp 30 9353 9370
intro 9371
+ 18 203
+ 17 7730
= 9373 9374
imp 21 9375
all 9376
+ 8 0
+ 5 2528
= 9378 9379
ind 21
+ 18 0
= 9382 1
= 18 25
= 1 5506
refl 2528
law 9386
subst 9385 2528 1 6928 9387
refl 8
law 9389
subst 9384 1 2528 9388 9390
add0 8
law 9392
subst 9383 8 9379 9391 9393
mp 9380 9381 9394
+ 6412 6
= 9396 1
s 19
s 9324
= 9399 1
s 20
s 9322
= 9402 1
+ 17 9
+ 122 7743
= 9405 123
refl 9404
law 9407
subst 9406 9 7730 7751 9408
= 1 9405
addS 17 8
law 9411
subst 9410 9404 9401 9412 9408
subst 9403 9404 9374 9409 9413
= 9399 203
refl 9398
law 9416
subst 9415 19 20 973 9417
subst 9400 9401 9374 9414 9418
addS 18 1
law 9420
subst 9397 9398 9374 9419 9421
intro 9422
gen 9423
mp 9377 9395 9424
gen 9425
gen 9426
mp 24 9372 9427
intro 9428
+ 203 5
= 7730 9430
imp 14 9431
all 9432
= 2528 2
ind 14
= 1 6438
refl 2
law 9437
subst 9436 2 1 4218 9438
subst 8821 1 2 9439 6928
mp 9434 9435 9440
s 13
+ 6 17
= 1 9443
spec 11 1 973
spec 10 5 9445
refl 9430
law 9447
subst 9444 9430 9442 9446 9448
= 7743 203
refl 9
law 9451
subst 9450 8 13 973 9452
subst 7744 9442 9430 9449 9453
subst 8028 9 9430 9454 7748
intro 9455
gen 9456
mp 9433 9441 9457
gen 9458
mp 16 9429 9459
intro 9460
+ 6 203
s 7730
= 9462 9463
imp 10 9464
all 9465
+ 203 0
= 9467 6925
ind 10
+ 6 0
= 9470 1
subst 7969 1 2528 9388 7991
add0 203
law 9473
subst 9471 203 6925 9472 9474
mp 9468 9469 9475
+ 178 6
= 9477 1
s 7
s 8029
= 9480 1
s 9
s 7743
= 9483 203
refl 9482
law 9485
subst 9484 9 7730 7751 9486
= 9480 203
refl 9479
law 9489
subst 9488 7 9 973 9490
subst 9481 9482 9463 9487 9491
addS 6 1
law 9493
subst 9478 9479 9463 9492 9494
intro 9495
gen 9496
mp 9466 9476 9497
gen 9498
mp 12 9461 9499
intro 9500
+ 0 203
= 9502 203
imp 3 9503
all 9504
+ 0 0
= 9506 0
ind 3
add0 0
law 9509
mp 9507 9508 9510
+ 0 6
= 9512 1
s 2
s 6438
= 9515 203
refl 9514
law 9517
subst 9516 2 1 973 9518
addS 0 1
law 9520
subst 9513 9514 203 9519 9521
intro 9522
gen 9523
mp 9505 9511 9524
mp 4 9501 9525"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → ((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → False) → ((((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 * n5) = n4) → False)) → False) → (((∀ n5 : Nat, (((n2 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False)))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False))) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (((∃ n3 : Nat, ((n0 * n3) = n1)) → False) → (((∃ n3 : Nat, ((n0 * n3) = n2)) → False) → ((∀ n3 : Nat, (((∃ n4 : Nat, ((n1 * n4) = n3)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n1 * n5) = n4)) → ((∃ n5 : Nat, ((n2 * n5) = n4)) → (∃ n5 : Nat, ((n3 * n5) = n4))))))) → (∃ n4 : Nat, ((n0 * n4) = n3)))) → False))))))) :=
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
