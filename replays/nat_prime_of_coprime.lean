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
s 5
+ 11 3
v n2
= 12 13
imp 14 7
all 15
imp 16 7
= 3 0
imp 18 7
* 5 3
v n3
= 20 21
imp 22 7
all 23
imp 24 7
= 20 13
imp 26 7
all 27
imp 28 7
= 3 1
imp 29 30
imp 25 31
all 32
imp 19 33
imp 17 34
all 35
imp 30 7
= 3 5
imp 37 38
imp 29 39
all 40
imp 41 7
imp 10 42
imp 43 7
imp 36 44
imp 10 45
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
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
* 132 17
+ 138 1
* 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
= 7 5
imp 151 89
all 152
imp 153 89
imp 154 89
all 155
s 17
+ 157 1
= 158 5
imp 159 89
all 160
imp 161 89
imp 109 89
imp 162 163
all 164
all 165
= 1 0
imp 167 89
s 1
= 5 169
imp 170 89
all 171
imp 172 89
imp 168 173
all 174
imp 163 162
imp 113 176
all 177
all 178
s 51
+ 180 1
= 181 5
imp 182 89
all 183
imp 184 89
= 59 17
imp 186 89
all 187
imp 188 89
= 1 51
imp 190 89
= 1 5
imp 191 192
imp 189 193
all 194
imp 195 89
imp 185 196
imp 197 89
imp 198 89
imp 192 89
imp 200 89
imp 191 201
imp 202 89
imp 203 89
imp 189 204
imp 205 89
imp 206 89
all 207
imp 208 89
imp 199 209
imp 185 210
all 211
= 48 5
imp 213 89
all 214
imp 215 89
imp 216 167
all 217
= 70 5
imp 219 89
all 220
imp 221 89
= 5 0
imp 223 89
imp 168 224
imp 222 225
all 226
all 227
+ 51 1
= 229 5
imp 230 89
all 231
imp 232 89
= 25 69
imp 234 89
all 235
imp 236 89
imp 233 237
all 238
all 239
imp 168 113
imp 222 241
all 242
all 243
= 7 17
imp 245 89
all 246
imp 247 89
imp 248 89
imp 185 249
imp 250 89
imp 251 89
imp 189 252
imp 253 89
imp 254 89
all 255
imp 256 89
imp 199 257
imp 185 258
all 259
hyp
spec 259 1 261
mp 185 262 261
mp 199 263 261
= 51 1
imp 265 89
imp 185 266
spec 165 51 261
spec 267 1 268
mp 185 269 261
refl 1
law 271
subst 192 1 51 261 272
mp 265 270 273
intro 274
= 59 117
imp 276 89
all 277
imp 278 89
imp 189 190
imp 279 280
= 7 117
imp 282 89
all 283
imp 284 89
= 59 132
imp 286 89
all 287
imp 288 89
imp 289 280
all 290
imp 168 291
imp 285 292
spec 293 1 261
mp 248 294 261
= 0 1
imp 296 89
imp 233 297
spec 165 0 261
spec 298 1 299
= 229 180
imp 301 89
all 302
imp 303 89
imp 185 233
imp 304 305
= 229 17
imp 307 89
all 308
imp 309 89
imp 113 233
imp 310 311
all 312
spec 130 51 261
spec 313 180 314
spec 306 1 315
spec 107 51 261
mp 304 316 317
mp 185 318 261
mp 233 300 319
subst 192 1 0 261 272
mp 296 320 321
intro 322
mp 168 295 323
spec 281 1 324
mp 189 325 261
spec 92 1 261
mp 92 326 327
mp 190 275 328
intro 329
mp 248 261 261
intro 331
intro 332
mp 250 261 333
intro 334
dne 335
mp 248 330 336
intro 337
mp 185 261 261
intro 339
intro 340
mp 250 261 341
intro 342
dne 343
mp 185 338 344
intro 345
mp 251 261 261
intro 347
intro 348
mp 253 261 349
intro 350
dne 351
mp 251 346 352
intro 353
mp 189 261 261
intro 355
intro 356
mp 253 261 357
intro 358
dne 359
mp 189 354 360
intro 361
mp 254 362 261
mp 89 261 363
intro 364
gen 365
mp 256 264 366
intro 367
dne 368
intro 369
dne 370
intro 371
intro 372
gen 373
intro 374
spec 211 1 261
mp 185 376 261
mp 199 377 261
imp 285 89
imp 185 379
imp 380 89
imp 381 89
imp 279 382
imp 383 89
imp 384 89
all 385
imp 386 89
spec 385 1 261
imp 266 185
imp 233 389
spec 178 51 261
spec 390 1 391
imp 297 233
imp 102 393
spec 178 0 261
spec 394 1 395
spec 102 1 261
mp 102 396 397
spec 227 1 261
spec 226 5 399
mp 189 400 261
= 0 5
spec 298 5 299
= 181 17
imp 404 89
all 405
imp 406 89
spec 306 5 315
mp 304 408 317
mp 407 409 261
mp 310 403 410
= 1 17
refl 5
law 413
subst 412 5 0 261 414
mp 402 411 415
intro 416
mp 224 401 417
refl 0
law 419
subst 167 0 1 261 420
mp 167 418 421
intro 422
mp 297 398 423
mp 233 392 424
refl 51
law 426
subst 190 51 1 261 427
mp 190 261 428
intro 429
mp 266 425 430
mp 185 261 431
= 8 17
imp 433 89
all 434
imp 435 89
spec 178 1 261
spec 177 5 437
spec 243 1 261
spec 242 5 439
mp 189 440 261
mp 224 441 417
mp 436 438 442
mp 200 443 261
mp 248 432 444
intro 445
mp 251 355 446
intro 447
mp 254 388 448
intro 449
intro 450
mp 200 261 261
intro 452
intro 453
mp 202 261 454
intro 455
dne 456
mp 200 451 457
intro 458
mp 191 261 261
intro 460
intro 461
mp 202 261 462
intro 463
dne 464
mp 191 459 465
intro 466
mp 203 261 261
intro 468
intro 469
mp 205 261 470
intro 471
dne 472
mp 203 467 473
intro 474
mp 205 261 357
intro 476
dne 477
mp 189 475 478
intro 479
mp 206 480 261
mp 387 261 481
intro 482
gen 483
mp 208 378 484
intro 485
dne 486
intro 487
intro 488
gen 489
mp 260 375 490
intro 491
+ 140 1
= 493 17
imp 494 89
all 495
imp 496 89
= 118 140
imp 498 89
all 499
imp 500 89
= 133 138
imp 502 89
all 503
imp 504 89
= 139 5
imp 506 89
all 507
imp 508 89
= 133 5
imp 510 89
all 511
imp 512 89
imp 509 513
imp 505 514
v n5
+ 516 1
= 517 17
imp 518 89
all 519
imp 520 89
= 517 5
imp 522 89
all 523
imp 524 89
imp 113 525
imp 521 526
all 527
spec 130 17 261
spec 528 70 529
spec 515 5 530
* 132 5
= 133 532
imp 533 89
all 534
imp 535 89
imp 233 536
spec 239 17 261
spec 537 1 538
mp 167 261 421
intro 540
mp 297 398 541
mp 233 539 542
mp 501 531 543
= 140 1
imp 545 509
spec 115 70 261
spec 546 5 547
mp 219 548 261
mp 497 544 549
intro 550
= 17 1
* 17 0
mul0 17
law 554
* 117 1
= 140 556
refl 70
law 558
subst 557 1 0 261 559
subst 545 553 0 555 560
= 1 140
subst 562 70 5 261 559
subst 552 70 0 561 563
mp 223 261 564
intro 565
mp 168 551 566
mp 122 261 567
intro 568
gen 569
mp 221 261 570
intro 571
dne 572
intro 573
intro 574
gen 575
gen 576
mp 244 492 577
intro 578
* 17 51
+ 580 1
= 581 69
imp 582 89
all 583
imp 584 89
= 25 580
imp 586 89
all 587
imp 588 89
* 117 51
= 118 590
imp 591 89
all 592
imp 593 89
+ 590 1
= 595 5
imp 596 89
all 597
imp 598 89
imp 599 126
imp 594 600
= 133 17
imp 602 89
all 603
imp 604 89
imp 113 513
imp 605 606
all 607
* 5 51
spec 130 5 261
spec 608 609 610
spec 601 59 611
= 5 609
imp 552 126
spec 115 5 261
spec 614 609 615
= 1 580
spec 53 5 261
refl 609
law 619
subst 617 609 5 618 620
mp 613 616 621
mp 589 612 622
= 25 17
imp 624 89
all 625
imp 626 89
= 118 117
imp 628 89
all 629
imp 630 89
= 595 140
imp 632 89
all 633
imp 634 89
imp 233 635
imp 631 636
= 133 132
imp 638 89
all 639
imp 640 89
= 139 532
imp 642 89
all 643
imp 644 89
imp 113 645
imp 641 646
all 647
= 517 117
imp 649 89
all 650
imp 651 89
* 516 17
+ 653 1
= 654 140
imp 655 89
all 656
imp 657 89
imp 113 658
imp 652 659
all 660
all 661
spec 149 5 261
spec 662 5 663
spec 648 51 664
spec 637 1 665
spec 97 5 261
mp 627 666 667
mp 233 668 261
mp 585 623 669
intro 670
gen 671
gen 672
mp 240 579 673
intro 674
spec 217 1 261
subst 189 5 0 261 261
mp 216 676 677
mp 167 261 678
intro 679
intro 680
intro 681
gen 682
gen 683
mp 228 675 684
intro 685
spec 49 1 261
* 0 5
= 1 688
refl 48
law 690
subst 689 48 5 261 691
subst 552 48 0 687 692
mp 223 261 693
intro 694
gen 695
mp 215 261 696
intro 697
dne 698
intro 699
gen 700
mp 218 686 701
intro 702
imp 412 89
imp 704 89
imp 191 705
imp 706 89
imp 707 89
imp 279 708
imp 709 89
imp 710 89
all 711
imp 712 89
spec 711 1 261
mp 200 460 261
intro 715
mp 203 355 716
intro 717
mp 206 714 718
intro 719
mp 713 261 720
intro 721
dne 722
intro 723
intro 724
gen 725
mp 195 339 726
intro 727
mp 198 261 728
intro 729
dne 730
intro 731
intro 732
gen 733
mp 212 703 734
intro 735
s 117
+ 737 1
= 738 17
imp 739 89
all 740
imp 741 89
spec 174 1 261
mp 168 743 261
s 132
+ 745 1
= 746 117
imp 747 89
all 748
imp 749 89
spec 748 1 261
+ 745 5
= 752 1
+ 117 5
= 1 117
+ 132 17
= 1 756
refl 754
law 758
subst 757 754 17 261 759
refl 17
law 761
subst 755 17 754 760 762
= 752 133
subst 412 5 169 261 414
+ 1 117
+ 51 766
+ 117 169
+ 132 6
= 1 769
= 769 1
+ 117 229
+ 51 5
+ 132 773
= 774 1
+ 51 118
+ 132 5
+ 51 777
= 778 229
+ 1 132
= 133 780
spec 15 117 261
spec 781 1 782
refl 776
law 784
subst 779 118 766 783 785
+ 132 229
+ 51 133
= 787 788
+ 516 8
+ 5 517
= 790 791
all 792
spec 34 117 261
spec 793 51 794
spec 789 1 795
subst 775 776 767 786 796
= 769 133
= 6 1
+ 1 51
spec 15 1 261
spec 14 51 801
+ 5 51
= 1 803
= 803 1
+ 1 0
s 806
+ 5 0
s 808
= 809 169
add0 1
law 811
refl 807
law 813
subst 810 806 1 812 814
addS 1 0
law 816
subst 805 807 169 815 817
refl 800
law 819
subst 804 800 169 818 820
subst 799 800 229 802 821
refl 768
law 823
subst 798 169 229 822 824
subst 771 772 767 797 825
subst 770 768 767 826 824
+ 51 117
+ 828 1
+ 51 132
+ 830 5
= 831 1
+ 830 1
= 833 788
+ 773 1
+ 51 8
= 835 836
all 837
spec 23 51 261
spec 838 117 839
spec 834 1 840
subst 832 776 767 786 841
= 752 13
= 745 1
+ 117 51
spec 781 51 782
+ 132 51
= 1 847
= 847 1
+ 117 0
s 850
+ 132 0
s 852
= 853 169
add0 117
law 855
refl 851
law 857
subst 854 850 117 856 858
addS 117 0
law 860
subst 849 851 737 859 861
refl 845
law 863
subst 848 845 737 862 864
subst 844 845 828 846 865
refl 738
law 867
subst 843 737 828 866 868
subst 753 829 767 842 869
subst 753 767 768 827 870
subst 764 169 5 765 871
subst 753 754 17 763 872
mp 739 751 873
intro 874
mp 750 261 875
intro 876
gen 877
mp 172 744 878
intro 879
dne 880
mp 742 261 881
intro 882
= 117 1
= 117 118
= 1 850
+ 17 0
add0 17
law 888
refl 887
law 890
subst 886 887 17 889 891
subst 885 0 1 321 892
subst 884 25 5 261 893
mp 37 261 894
intro 895
dne 896
mp 742 261 897
intro 898
mp 168 883 899
intro 900
dne 901
mp 742 261 902
intro 903
gen 904
mp 112 261 905
intro 906
dne 907
intro 908
intro 909
gen 910
gen 911
mp 179 736 912
intro 913
= 169 0
imp 915 89
= 6 169
imp 917 89
all 918
imp 919 89
imp 916 920
imp 174 921
all 922
= 0 0
imp 924 89
= 0 169
imp 926 89
all 927
imp 928 89
imp 925 929
ind 174
mp 924 261 420
intro 932
dne 933
intro 934
mp 930 931 935
= 169 169
spec 918 1 261
refl 169
law 939
mp 937 938 940
intro 941
intro 942
intro 943
gen 944
mp 923 936 945
mp 175 914 946
intro 947
= 158 17
imp 949 89
all 950
imp 951 89
spec 155 5 261
= 738 5
imp 954 89
all 955
imp 956 89
imp 113 957
imp 742 958
= 746 17
imp 960 89
all 961
imp 962 89
= 746 5
imp 964 89
all 965
imp 966 89
imp 113 967
imp 963 968
all 969
spec 130 6 261
spec 970 1 971
spec 959 5 972
mp 162 973 261
spec 115 1 261
spec 114 5 975
subst 412 5 1 261 414
mp 192 976 977
mp 436 974 978
mp 952 953 979
intro 980
intro 981
gen 982
gen 983
mp 166 948 984
intro 985
nz 1
law 987
+ 5 169
= 989 808
+ 1 6
= 991 806
= 6 0
imp 992 993
+ 1 157
= 995 13
= 157 5
imp 996 997
all 998
spec 46 169 261
spec 999 0 1000
spec 994 5 1001
+ 17 6
= 1003 1
+ 157 5
= 1005 1
= 1 887
add0 5
law 1008
refl 808
law 1010
subst 1007 808 5 1009 1011
subst 1006 5 808 1012 261
+ 51 13
= 1 1005
+ 51 17
+ 1016 5
= 1017 1
+ 51 18
= 1019 229
= 25 42
spec 15 5 261
spec 1021 1 1022
refl 836
law 1024
subst 1020 8 13 1023 1025
+ 1016 1
+ 51 25
= 1027 1028
spec 838 5 839
spec 1029 1 1030
subst 1018 836 1014 1026 1031
= 1005 13
= 157 1
spec 1021 51 1022
+ 17 51
= 1 1036
= 1036 1
s 887
= 1039 169
refl 809
law 1041
subst 1040 808 5 1009 1042
addS 5 0
law 1044
subst 1038 809 6 1043 1045
refl 803
law 1047
subst 1037 803 6 1046 1048
subst 1034 803 773 1035 1049
refl 7
law 1051
subst 1033 6 773 1050 1052
subst 1006 835 1014 1032 1053
subst 1015 7 1014 1054 1052
+ 5 229
+ 17 773
= 1057 1
+ 17 229
= 1059 1028
+ 117 8
+ 5 118
= 1061 1062
all 1063
spec 34 5 261
spec 1064 51 1065
spec 1060 1 1066
subst 1058 836 1014 1026 1067
= 1003 25
refl 989
law 1070
subst 1069 169 229 822 1071
subst 1004 1056 1014 1068 1072
subst 1004 1014 7 1055 1073
subst 1004 7 808 1013 1074
mp 990 1002 1075
mp 915 988 1076
mp 89 261 1077
intro 1078
gen 1079
mp 153 261 1080
intro 1081
dne 1082
intro 1083
gen 1084
mp 156 986 1085
intro 1086
* 516 117
+ 1088 1
= 1089 138
imp 1090 89
all 1091
imp 1092 89
v n6
* 1094 132
+ 1095 1
= 1096 1088
imp 1097 89
all 1098
imp 1099 89
* 5 117
* 132 1
+ 1101 1102
+ 1088 1103
= 1104 138
spec 1098 1103 261
* 17 132
+ 1107 64
+ 1095 1108
* 1 117
= 1109 1110
+ 516 5
= 1 516
+ 1094 17
= 1 1114
refl 1112
law 1116
subst 1115 1112 132 261 1117
refl 132
law 1119
subst 1113 132 1112 1118 1120
* 1114 5
+ 1107 1122
+ 1095 1123
* 1114 1
= 1124 1125
= 1 777
refl 118
law 1128
subst 1127 118 17 261 1129
subst 755 17 118 1130 762
= 1124 1
* 1 516
* 117 516
+ 1101 1134
+ 1133 1135
+ 64 1136
* 1112 118
* 1114 777
= 1 1139
= 1139 1
+ 5 516
* 1142 766
+ 17 1094
+ 5 132
* 1144 1145
= 1146 1
+ 64 1101
+ 1133 1134
+ 1148 1149
* 5 17
+ 1151 1107
* 5 1094
* 132 1094
+ 1153 1154
+ 1152 1155
= 1156 1
+ 1101 1149
+ 64 1158
+ 1107 1155
+ 1151 1160
+ 1151 1
= 1161 1162
+ 1153 1
+ 1107 1164
+ 1107 1
+ 1153 1166
= 1165 1167
+ 1134 8
+ 1134 1
+ 5 1170
= 1169 1171
all 1172
spec 34 1101 261
spec 1173 1133 1174
spec 1168 1134 1175
refl 1159
law 1177
subst 1163 1158 1136 1176 1178
+ 1152 1
+ 1151 1166
= 1180 1181
* 17 117
+ 1183 5
+ 1184 1
+ 1183 8
= 1185 1186
all 1187
spec 23 64 261
spec 1188 1101 1189
spec 1182 1149 1190
subst 1157 1159 1137 1179 1191
* 5 766
* 516 766
+ 1193 1194
* 17 1145
* 1094 1145
+ 1196 1197
= 1198 1
+ 1148 1194
+ 1152 1197
= 1201 1180
= 1197 1
* 516 1
+ 1204 1088
* 1094 5
+ 1206 1095
= 1207 1
+ 1133 1088
+ 1153 1095
= 1210 1164
* 1094 1
* 1 1094
= 1212 1213
spec 66 516 261
spec 1214 117 1215
refl 1209
law 1217
subst 1211 1088 1134 1216 1218
+ 1 1095
= 1207 1220
spec 1214 1 1215
refl 1205
law 1223
subst 1221 1204 1133 1222 1224
subst 1208 1209 1149 1219 1225
* 1094 8
+ 1206 1212
= 1227 1228
v n7
* 1230 8
* 1230 5
* 1230 1
+ 1232 1233
= 1231 1234
all 1235
spec 74 516 261
spec 1236 1 1237
spec 1229 117 1238
subst 1203 1205 1149 1226 1239
refl 1200
law 1241
subst 1202 1194 1149 1240 1242
+ 1 1197
= 1198 1244
= 1196 1
+ 59 1101
+ 69 1107
+ 1 1107
= 1248 1249
* 1 17
= 70 1251
spec 66 5 261
spec 1252 1 1253
refl 1247
law 1255
subst 1250 59 64 1254 1256
* 117 8
+ 140 556
= 1258 1259
all 1260
spec 74 5 261
spec 1261 1 1262
spec 72 117 1263
subst 1246 1247 1148 1257 1264
refl 1195
law 1266
subst 1245 1193 1148 1265 1267
subst 1199 1200 1150 1243 1268
* 1144 1
+ 70 1212
= 1270 1271
* 754 1
+ 556 59
= 1273 1274
all 1275
spec 80 5 261
spec 1276 516 1277
spec 1272 766 1278
subst 1147 1195 1150 1269 1279
subst 1147 1150 1137 1192 1280
* 1142 118
* 1144 777
= 1283 1270
refl 1282
law 1285
subst 1284 118 766 783 1286
* 1 777
= 1139 1288
+ 1094 1
+ 1 1094
= 1290 1291
spec 15 516 261
spec 1292 5 1293
refl 1138
law 1295
subst 1289 1112 1142 1294 1296
subst 1141 1282 1143 1287 1297
subst 1141 1143 1137 1281 1298
subst 1140 1138 1137 1299 1296
+ 1133 1101
+ 64 1301
+ 1134 1302
+ 1153 1107
+ 1151 1304
+ 1154 1305
= 1306 1
+ 1134 1301
+ 64 1308
+ 1154 1304
+ 1151 1310
= 1311 1162
= 1310 1
+ 1134 1101
+ 1133 1314
+ 1154 1107
+ 1153 1316
= 1317 1164
+ 1154 1
+ 1 1154
= 1319 1320
spec 15 1134 261
spec 1321 1101 1322
refl 1315
law 1324
subst 1318 1314 1135 1323 1325
+ 1154 1164
+ 1153 1319
= 1327 1328
* 516 1230
+ 1330 8
+ 1330 1
+ 5 1332
= 1331 1333
all 1334
spec 34 1134 261
spec 1335 1133 1336
spec 1329 1101 1337
subst 1313 1315 1136 1326 1338
refl 1309
law 1340
subst 1312 1308 1136 1339 1341
+ 1154 1162
+ 1151 1319
= 1343 1344
spec 1335 64 1336
spec 1345 1301 1346
subst 1307 1309 1137 1342 1347
* 1112 1
+ 1101 1349
+ 1134 1350
+ 1154 1123
= 1352 1319
= 1123 1
+ 64 1133
+ 1101 1355
+ 1151 1153
+ 1107 1357
= 1358 1
+ 1101 1133
+ 64 1360
+ 1107 1153
+ 1151 1362
= 1363 1162
= 1166 1249
spec 15 1101 261
spec 1365 1133 1366
refl 1361
law 1368
subst 1364 1360 1301 1367 1369
+ 1107 1162
= 1371 1181
spec 1173 64 1174
spec 1372 1133 1373
subst 1359 1361 1302 1370 1374
= 1123 1166
= 1122 1
* 1142 1
* 1144 5
= 1379 1
+ 59 1204
+ 69 1206
= 1382 1
+ 64 1204
+ 1151 1206
= 1385 1162
refl 1384
law 1387
subst 1386 1204 1133 1222 1388
+ 1 1206
= 1382 1390
refl 1381
law 1392
subst 1391 59 64 1254 1393
subst 1383 1384 1355 1389 1394
spec 1272 1 1278
subst 1380 1381 1355 1395 1396
= 1122 64
refl 1349
law 1399
subst 1398 1112 1142 1294 1400
subst 1377 1378 1355 1397 1401
refl 1350
law 1403
subst 1376 1349 1355 1402 1404
subst 1354 1356 1302 1375 1405
refl 1351
law 1407
subst 1353 1350 1302 1406 1408
+ 1 1123
= 1124 1410
+ 1088 1350
refl 1412
law 1413
subst 1411 1088 1134 1216 1414
subst 1132 1351 1303 1409 1415
subst 1132 1303 1137 1348 1416
subst 1132 1137 1138 1300 1417
subst 1126 118 17 1131 1418
subst 1111 1112 132 1121 1419
mp 1105 1106 1420
intro 1421
mp 1100 261 1422
intro 1423
gen 1424
mp 121 261 1425
intro 1426
dne 1427
mp 1093 261 1428
intro 1429
gen 1430
mp 136 261 1431
intro 1432
dne 1433
intro 1434
intro 1435
gen 1436
gen 1437
gen 1438
gen 1439
mp 150 1087 1440
intro 1441
+ 132 8
= 1443 17
spec 650 8 261
+ 516 18
= 1446 1
= 1446 13
= 1 132
+ 516 17
= 1 1450
refl 777
law 1452
subst 1451 777 117 261 1453
refl 117
law 1455
subst 1449 117 777 1454 1456
+ 1 1145
+ 777 1
+ 1450 5
= 1 1460
= 1460 1
+ 1145 1
+ 17 516
+ 1464 5
= 1465 1
+ 5 780
spec 1064 1 1065
spec 32 132 1468
+ 5 133
+ 17 1112
= 1471 25
+ 1 516
= 517 1473
spec 15 132 261
spec 1474 1 1475
refl 1470
law 1477
subst 1472 133 780 1476 1478
+ 1464 1
+ 17 517
= 1480 1481
+ 754 1
= 1483 1061
all 1484
spec 23 5 261
spec 1485 132 1486
spec 1482 1 1487
subst 1466 1470 1467 1479 1488
subst 1466 1467 1458 1469 1489
= 1460 13
spec 1474 5 1475
refl 1459
law 1493
subst 1491 777 1145 1492 1494
subst 1462 1463 1458 1490 1495
subst 1461 1459 1458 1496 1494
+ 132 13
+ 5 17
+ 516 1499
= 1500 1
+ 1 777
+ 5 1450
= 1503 8
refl 1502
law 1505
subst 1504 777 1145 1492 1506
+ 1094 8
+ 5 1290
= 1508 1509
all 1510
spec 34 132 261
spec 1511 1 1512
spec 792 5 1513
subst 1501 1502 1458 1507 1514
= 1446 517
refl 1443
law 1517
subst 1516 8 13 1023 1518
subst 1447 1498 1458 1515 1519
subst 1447 1458 1459 1497 1520
subst 1448 777 117 1457 1521
subst 1447 118 17 1131 1522
mp 1444 1445 1523
intro 1524
mp 652 261 1525
intro 1526
gen 1527
mp 121 261 1528
intro 1529
dne 1530
mp 605 261 1531
intro 1532
gen 1533
mp 121 261 1534
intro 1535
dne 1536
intro 1537
intro 1538
gen 1539
gen 1540
gen 1541
mp 131 1442 1542
intro 1543
= 808 1
spec 111 0 261
= 887 1
subst 1547 5 1 261 1009
mp 1545 1546 1548
intro 1549
intro 1550
gen 1551
gen 1552
mp 116 1544 1553
intro 1554
= 800 169
spec 105 51 261
= 1 6
subst 1558 169 229 822 940
subst 805 229 169 1559 802
mp 1556 1557 1560
intro 1561
gen 1562
mp 108 1555 1563
intro 1564
spec 100 1 261
spec 3 1 261
mp 3 1566 1567
intro 1568
gen 1569
mp 103 1565 1570
intro 1571
= 806 1
spec 95 0 261
mp 1573 1574 812
intro 1575
gen 1576
mp 98 1572 1577
intro 1578
spec 90 51 261
spec 53 1 261
mp 53 1580 1581
intro 1582
gen 1583
mp 93 1579 1584
intro 1585
* 69 169
* 5 169
* 17 1588
= 1587 1589
imp 84 1590
all 1591
* 59 0
* 1 0
* 5 1594
= 1593 1595
ind 84
* 69 0
= 1598 1
* 5 0
= 553 70
= 1 1600
mul0 1
law 1603
refl 1594
law 1605
subst 1602 1594 0 1604 1606
refl 1600
law 1608
subst 1601 0 1594 1607 1609
= 1 553
mul0 5
law 1612
subst 1611 1600 0 1613 1609
subst 296 1600 1595 1610 1614
mul0 59
law 1616
subst 1599 0 1595 1615 1617
mp 1596 1597 1618
* 117 17
* 1620 6
= 1621 1
+ 82 69
* 1620 5
+ 1624 1620
= 1625 1
+ 83 69
* 117 69
+ 1628 1620
= 1629 1
+ 59 5
* 17 1631
+ 69 17
* 117 1633
= 1634 556
* 17 6
= 1 1636
mulS 5 1
law 1638
refl 1588
law 1640
subst 1637 1588 1631 1639 1641
refl 1632
law 1643
subst 1635 1631 1588 1642 1644
= 1 1634
+ 69 1
* 117 1647
+ 1628 556
= 1648 1649
* 132 8
+ 532 1102
= 1651 1652
all 1653
spec 74 17 261
spec 1654 59 1655
spec 1650 5 1656
subst 1646 1632 1627 1657 1644
subst 1630 1632 1589 1645 1658
+ 1 1620
= 1625 1660
refl 1623
law 1662
subst 1661 82 83 261 1663
subst 1626 1627 1589 1659 1664
mulS 69 1
law 1666
subst 1622 1623 1589 1665 1667
intro 1668
gen 1669
mp 1592 1619 1670
gen 1671
gen 1672
mp 87 1586 1673
intro 1674
+ 117 17
* 1676 5
= 1677 1
* 1 18
* 5 1676
= 1680 1
+ 1251 64
+ 1101 1151
= 1683 1
+ 70 64
+ 140 1151
= 1686 493
spec 66 1 261
spec 65 5 1688
refl 1685
law 1690
subst 1687 64 59 1689 1691
+ 1 1151
= 1683 1693
spec 65 17 1688
refl 1682
law 1696
subst 1694 1251 70 1695 1697
subst 1684 1685 77 1692 1698
* 5 118
+ 1101 59
= 1700 1701
spec 74 1 261
spec 73 17 1703
spec 1702 5 1704
subst 1681 1682 77 1699 1705
* 1676 1
* 1 1676
= 1707 1708
spec 66 18 261
spec 1709 1 1710
subst 1678 1679 77 1706 1711
gen 1712
gen 1713
gen 1714
mp 81 1675 1715
intro 1716
* 17 989
* 17 169
+ 69 1719
= 1718 1720
imp 72 1721
all 1722
* 5 806
+ 59 1600
= 1724 1725
ind 72
* 17 808
= 1728 1
= 69 1
+ 59 0
+ 69 0
= 1732 1647
refl 1731
law 1734
subst 1733 0 1600 1614 1735
= 1 1732
add0 59
law 1738
subst 1737 1731 59 1739 1735
subst 1730 1731 1725 1736 1740
= 1728 70
refl 1724
law 1743
subst 1742 806 1 812 1744
subst 1729 59 1725 1741 1745
mp 1726 1727 1746
* 117 1003
= 1748 1
* 17 9
s 18
* 117 1751
= 1752 1
+ 68 17
* 117 18
+ 1755 117
= 1756 1
+ 71 17
+ 1620 140
+ 1759 117
= 1760 1
+ 70 17
+ 69 1762
+ 140 117
+ 1620 1764
+ 1620 1
= 1765 1766
* 117 6
= 1 1768
mulS 17 1
law 1770
refl 1719
law 1772
subst 1769 1719 1762 1771 1773
refl 1763
law 1775
subst 1767 1762 1719 1774 1776
+ 1759 1
+ 1620 493
= 1778 1779
* 132 117
+ 1781 5
+ 1782 1
+ 1781 8
= 1783 1784
all 1785
spec 23 69 261
spec 1786 70 1787
spec 1780 17 1788
subst 1761 1763 1720 1777 1789
= 1756 766
refl 1754
law 1792
subst 1791 68 71 261 1793
subst 1757 1758 1720 1790 1794
mulS 17 8
law 1796
subst 1753 1754 1720 1795 1797
= 1748 556
addS 5 1
law 1800
refl 1718
law 1802
subst 1799 989 9 1801 1803
subst 1749 1750 1720 1798 1804
intro 1805
gen 1806
mp 1723 1747 1807
gen 1808
gen 1809
mp 75 1717 1810
intro 1811
* 169 5
= 1588 1813
imp 65 1814
all 1815
= 1594 48
ind 65
= 1600 1
subst 689 48 0 687 691
subst 1819 0 48 1820 1604
mp 1817 1818 1821
= 1636 1
= 1633 1
+ 64 5
* 6 17
= 1 1826
spec 62 1 261
spec 61 5 1828
refl 1813
law 1830
subst 1827 1813 1825 1829 1831
= 1633 42
refl 1631
law 1834
subst 1833 59 64 261 1835
subst 1824 1825 1813 1832 1836
subst 1823 1631 1813 1837 1639
intro 1838
gen 1839
mp 1816 1822 1840
gen 1841
mp 67 1812 1842
intro 1843
* 6 169
+ 1588 169
= 1845 1846
imp 61 1847
all 1848
* 169 0
+ 1594 0
= 1850 1851
ind 61
* 6 0
= 1854 1
+ 1600 0
= 1 1856
add0 1594
law 1858
refl 1851
law 1860
subst 1857 1851 1594 1859 1861
subst 296 1594 1851 1862 1607
mul0 169
law 1864
subst 1855 0 1851 1863 1865
mp 1852 1853 1866
* 157 6
= 1868 1
+ 58 6
* 157 5
+ 1871 157
= 1872 1
+ 60 6
+ 69 5
+ 1875 157
= 1876 1
+ 60 5
s 1878
+ 1875 17
s 1880
= 1881 1
+ 1631 1
s 1883
+ 1633 5
s 1885
= 1886 1
+ 1631 169
+ 1633 6
= 1889 991
refl 1888
law 1891
subst 1890 1631 1588 1642 1892
= 1 1889
addS 1631 1
law 1895
subst 1894 1888 1884 1896 1892
subst 1887 1888 1846 1893 1897
= 1881 169
+ 1875 1
+ 1647 5
= 1900 1901
+ 1620 5
+ 1903 1
+ 1766 5
= 1904 1905
all 1906
spec 29 59 261
spec 1907 1 1908
spec 1902 5 1909
refl 1879
law 1911
subst 1899 1878 1883 1910 1912
subst 1882 1884 1846 1898 1913
addS 60 5
law 1915
subst 1877 1879 1846 1914 1916
= 1872 995
refl 1870
law 1919
subst 1918 58 60 261 1920
subst 1873 1874 1846 1917 1921
mulS 6 1
law 1923
subst 1869 1870 1846 1922 1924
intro 1925
gen 1926
mp 1849 1867 1927
gen 1928
mp 63 1844 1929
intro 1930
* 51 169
= 1932 169
imp 56 1933
all 1934
* 51 0
= 1936 0
ind 56
mul0 51
law 1939
mp 1937 1938 1940
* 51 6
= 1942 1
+ 55 51
* 51 5
+ 1945 51
= 1946 1
+ 55 0
s 1948
+ 1945 0
s 1950
= 1951 1
s 55
s 1945
= 1954 169
refl 1953
law 1956
subst 1955 55 1 261 1957
= 1951 169
add0 55
law 1960
refl 1949
law 1962
subst 1959 1948 55 1961 1963
subst 1952 1953 169 1958 1964
addS 55 0
law 1966
subst 1947 1949 169 1965 1967
mulS 51 1
law 1969
subst 1943 1944 169 1968 1970
intro 1971
gen 1972
mp 1935 1941 1973
mp 57 1931 1974
intro 1975
= 609 1
+ 1594 1
+ 1600 5
= 1979 1
= 1979 13
refl 1978
law 1982
subst 1981 1594 0 1604 1983
subst 1980 2 1 1567 1984
mulS 1 0
law 1986
subst 1977 1978 1 1985 1987
gen 1988
mp 54 1976 1989
intro 1990
* 0 169
= 1992 0
imp 49 1993
all 1994
* 0 0
= 1996 0
ind 49
mul0 0
law 1999
mp 1997 1998 2000
* 0 6
= 2002 1
+ 48 0
+ 688 0
= 2005 1
add0 48
law 2007
subst 2006 48 0 261 2008
mulS 0 1
law 2010
subst 2003 2004 0 2009 2011
intro 2012
gen 2013
mp 1995 2001 2014
mp 50 1991 2015
intro 2016
= 118 25
= 117 17
imp 2018 2019
= 133 8
= 132 5
imp 2021 2022
all 2023
spec 40 17 261
spec 2024 5 2025
spec 2020 1 2026
= 754 1
+ 5 117
= 2029 1
spec 14 5 801
subst 2030 13 8 2031 261
= 118 766
spec 15 17 261
spec 2033 1 2034
subst 2028 42 8 2032 2035
mp 36 2027 2036
intro 2037
gen 2038
gen 2039
gen 2040
mp 47 2017 2041
intro 2042
+ 17 169
= 2044 989
imp 2045 37
imp 38 2046
all 2047
= 808 806
imp 2049 109
ind 38
subst 1547 806 1 812 261
subst 552 808 1 2052 1012
intro 2053
mp 2050 2051 2054
s 25
= 2056 9
inj 25 8
law 2058
s 754
= 2060 1
+ 117 6
= 2062 1
subst 2063 989 9 1801 261
= 1 2062
addS 17 1
law 2066
refl 2044
law 2068
subst 2065 2044 2056 2067 2069
subst 2061 2044 9 2064 2070
mp 2057 2059 2071
mp 36 261 2072
intro 2073
intro 2074
gen 2075
mp 2048 2055 2076
gen 2077
gen 2078
mp 41 2043 2079
intro 2080
+ 117 18
= 2082 1
+ 1676 5
= 2084 1
+ 1499 1
+ 17 117
+ 2087 1
+ 17 118
= 2088 2089
spec 1485 17 1486
spec 2090 1 2091
= 2084 13
spec 2033 5 2034
refl 19
law 2095
subst 2093 18 1499 2094 2096
subst 2085 2086 31 2092 2097
= 1 2084
+ 1676 1
+ 117 25
= 2100 2101
= 1459 1443
all 2103
spec 23 17 261
spec 2104 5 2105
spec 2102 1 2106
subst 2099 19 20 2107 2096
subst 2083 19 31 2098 2108
gen 2109
gen 2110
gen 2111
mp 35 2081 2112
intro 2113
+ 17 13
+ 754 17
= 1 2116
spec 2104 1 2105
spec 1484 5 2118
refl 26
law 2120
subst 2117 26 2115 2119 2121
= 2082 118
refl 20
law 2124
subst 2123 8 13 1023 2125
subst 2083 2115 26 2122 2126
subst 2085 20 26 2127 2107
gen 2128
gen 2129
gen 2130
mp 30 2114 2131
intro 2132
+ 18 169
+ 17 989
= 2134 2135
imp 21 2136
all 2137
+ 8 0
+ 5 806
= 2139 2140
ind 21
+ 18 0
= 2143 1
= 18 25
= 1 808
refl 806
law 2147
subst 2146 806 1 812 2148
refl 8
law 2150
subst 2145 1 806 2149 2151
add0 8
law 2153
subst 2144 8 2140 2152 2154
mp 2141 2142 2155
+ 1676 6
= 2157 1
s 19
s 2084
= 2160 1
s 20
s 2082
= 2163 1
+ 17 9
+ 117 1751
= 2166 118
= 1 1003
subst 2168 989 9 1801 1071
refl 2165
law 2170
subst 2167 9 989 2169 2171
= 1 2166
addS 17 8
law 2174
subst 2173 2165 2162 2175 2171
subst 2164 2165 2135 2172 2176
= 2160 169
refl 2159
law 2179
subst 2178 19 20 261 2180
subst 2161 2162 2135 2177 2181
addS 18 1
law 2183
subst 2158 2159 2135 2182 2184
intro 2185
gen 2186
mp 2138 2156 2187
gen 2188
gen 2189
mp 24 2133 2190
intro 2191
+ 169 5
= 989 2193
imp 14 2194
all 2195
= 806 2
ind 14
+ 0 5
= 1 2199
refl 2
law 2201
subst 2200 2 1 1567 2202
subst 1545 1 2 2203 812
mp 2197 2198 2204
= 1751 1
s 13
+ 6 17
= 1 2208
spec 11 1 261
spec 10 5 2210
refl 2193
law 2212
subst 2209 2193 2207 2211 2213
= 1751 169
refl 9
law 2216
subst 2215 8 13 261 2217
subst 2206 2207 2193 2214 2218
subst 1004 9 2193 2219 1801
intro 2220
gen 2221
mp 2196 2205 2222
gen 2223
mp 16 2192 2224
intro 2225
+ 6 169
s 989
= 2227 2228
imp 10 2229
all 2230
+ 169 0
= 2232 807
ind 10
+ 6 0
= 2235 1
subst 917 1 806 2149 940
add0 169
law 2238
subst 2236 169 807 2237 2239
mp 2233 2234 2240
+ 157 6
= 2242 1
s 7
s 1005
= 2245 1
s 9
s 1751
= 2248 169
refl 2247
law 2250
subst 2249 9 989 2169 2251
= 2245 169
refl 2244
law 2254
subst 2253 7 9 261 2255
subst 2246 2247 2228 2252 2256
addS 6 1
law 2258
subst 2243 2244 2228 2257 2259
intro 2260
gen 2261
mp 2231 2241 2262
gen 2263
mp 12 2226 2264
intro 2265
+ 0 169
= 2267 169
imp 3 2268
all 2269
+ 0 0
= 2271 0
ind 3
add0 0
law 2274
mp 2272 2273 2275
+ 0 6
= 2277 1
s 2
s 2199
= 2280 169
refl 2279
law 2282
subst 2281 2 1 261 2283
addS 0 1
law 2285
subst 2278 2279 169 2284 2286
intro 2287
gen 2288
mp 2270 2276 2289
mp 4 2266 2290"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 9 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((n1 = 0) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0)))))))) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → ((∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) → (((n1 = 0) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0)))))))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))))))) :=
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
