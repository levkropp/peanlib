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
+ 1 3
= 26 12
imp 27 7
all 28
imp 29 7
= 26 5
imp 30 31
+ 12 3
= 33 1
imp 34 7
all 35
imp 36 7
= 3 0
imp 37 38
imp 39 7
imp 32 40
imp 41 7
imp 31 7
all 43
imp 44 7
imp 42 45
all 46
imp 25 47
all 48"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 2 5
bot
imp 43 44
all 45
imp 46 44
all 47
= 8 6
imp 49 44
all 50
imp 51 44
all 52
= 5 1
= 25 5
imp 55 44
all 56
imp 57 44
imp 54 58
all 59
all 60
v n3
+ 62 1
= 63 17
imp 64 44
all 65
imp 66 44
= 63 5
imp 68 44
all 69
imp 70 44
imp 58 71
imp 67 72
all 73
all 74
all 75
= 7 5
imp 77 44
all 78
imp 79 44
imp 80 44
all 81
s 17
+ 83 1
= 84 5
imp 85 44
all 86
imp 87 44
imp 54 44
imp 88 89
all 90
all 91
= 1 0
imp 93 44
s 1
= 5 95
imp 96 44
all 97
imp 98 44
imp 94 99
all 100
imp 89 88
imp 58 102
all 103
all 104
= 0 1
imp 106 44
s 0
+ 108 1
= 109 5
imp 110 44
all 111
imp 112 44
imp 107 113
imp 47 114
hyp
spec 104 0 116
spec 115 1 117
spec 47 1 116
mp 47 118 119
= 5 108
= 108 5
s 108
+ 123 1
= 124 17
imp 125 44
all 126
imp 127 44
= 124 5
imp 129 44
all 130
imp 131 44
= 108 1
imp 133 44
imp 132 134
spec 91 108 116
spec 135 5 136
* 5 1
= 138 62
imp 139 44
all 140
imp 141 44
= 1 108
imp 143 44
= 1 17
imp 144 145
imp 142 146
all 147
imp 148 44
imp 128 149
mp 128 116 116
intro 151
intro 152
mp 150 116 153
intro 154
dne 155
mp 128 137 156
refl 5
law 158
subst 145 5 108 116 159
mp 122 157 160
intro 161
= 17 1
= 109 108
= 1 5
refl 1
law 166
subst 165 1 0 116 167
add0 108
law 169
subst 164 0 1 168 170
+ 108 5
= 1 172
= 109 17
imp 174 44
all 175
imp 176 44
imp 177 110
= 25 108
imp 179 44
all 180
imp 181 44
imp 182 93
imp 183 44
imp 178 184
mp 178 116 116
intro 186
intro 187
mp 185 116 188
intro 189
dne 190
= 109 123
imp 192 44
all 193
imp 194 44
imp 132 113
imp 195 196
imp 58 113
imp 177 198
all 199
spec 75 108 116
spec 200 123 201
spec 197 5 202
spec 52 108 116
mp 195 203 204
mp 128 205 156
mp 177 191 206
refl 109
law 208
subst 173 109 5 207 209
subst 163 109 108 171 210
mp 121 162 211
intro 212
refl 0
law 214
subst 93 0 1 116 215
mp 93 213 216
intro 217
mp 107 120 218
intro 219
gen 220
intro 221
gen 222
intro 223
s 62
+ 225 1
= 226 17
imp 227 44
all 228
imp 229 44
spec 100 1 116
mp 94 231 116
v n4
s 233
+ 234 1
= 235 62
imp 236 44
all 237
imp 238 44
spec 237 1 116
+ 234 5
= 241 1
+ 62 5
= 1 62
+ 233 17
= 1 245
refl 243
law 247
subst 246 243 17 116 248
refl 17
law 250
subst 244 17 243 249 251
+ 233 1
= 241 253
subst 145 5 95 116 159
+ 1 62
+ 108 256
+ 62 95
+ 233 6
= 1 259
= 259 1
+ 62 109
+ 233 172
= 263 1
+ 108 63
+ 233 5
+ 108 266
= 267 109
+ 1 233
= 253 269
spec 15 62 116
spec 270 1 271
refl 265
law 273
subst 268 63 256 272 274
+ 233 109
+ 108 253
= 276 277
v n5
+ 279 8
+ 279 1
+ 5 281
= 280 282
all 283
spec 29 62 116
spec 284 108 285
spec 278 1 286
subst 264 265 257 275 287
= 259 253
= 6 1
+ 1 108
spec 15 1 116
spec 14 108 292
+ 5 108
= 1 294
= 294 1
+ 1 0
s 297
+ 5 0
s 299
= 300 95
add0 1
law 302
refl 298
law 304
subst 301 297 1 303 305
addS 1 0
law 307
subst 296 298 95 306 308
refl 291
law 310
subst 295 291 95 309 311
subst 290 291 109 293 312
refl 258
law 314
subst 289 95 109 313 315
subst 261 262 257 288 316
subst 260 258 257 317 315
+ 108 62
+ 319 1
+ 108 233
+ 321 5
= 322 1
+ 321 1
= 324 277
+ 172 1
+ 108 8
= 326 327
all 328
spec 23 108 116
spec 329 62 330
spec 325 1 331
subst 323 265 257 275 332
= 241 13
= 234 1
+ 62 108
spec 270 108 271
+ 233 108
= 1 338
= 338 1
+ 62 0
s 341
+ 233 0
s 343
= 344 95
add0 62
law 346
refl 342
law 348
subst 345 341 62 347 349
addS 62 0
law 351
subst 340 342 225 350 352
refl 336
law 354
subst 339 336 225 353 355
subst 335 336 319 337 356
refl 226
law 358
subst 334 225 319 357 359
subst 242 320 257 333 360
subst 242 257 258 318 361
subst 254 95 5 255 362
subst 242 243 17 252 363
mp 227 240 364
intro 365
mp 239 116 366
intro 367
gen 368
mp 98 232 369
intro 370
dne 371
mp 230 116 372
intro 373
= 62 1
= 62 63
= 1 341
+ 17 0
add0 17
law 379
refl 378
law 381
subst 377 378 17 380 382
subst 376 0 1 168 383
subst 375 25 5 116 384
mp 32 116 385
intro 386
dne 387
mp 230 116 388
intro 389
mp 94 374 390
intro 391
dne 392
mp 230 116 393
intro 394
gen 395
mp 57 116 396
intro 397
dne 398
intro 399
intro 400
gen 401
gen 402
mp 105 224 403
intro 404
= 95 0
imp 406 44
= 6 95
imp 408 44
all 409
imp 410 44
imp 407 411
imp 100 412
all 413
= 0 0
imp 415 44
= 0 95
imp 417 44
all 418
imp 419 44
imp 416 420
ind 100
mp 415 116 215
intro 423
dne 424
intro 425
mp 421 422 426
= 95 95
spec 409 1 116
refl 95
law 430
mp 428 429 431
intro 432
intro 433
intro 434
gen 435
mp 414 427 436
mp 101 405 437
intro 438
= 84 17
imp 440 44
all 441
imp 442 44
spec 81 5 116
= 8 17
imp 445 44
all 446
imp 447 44
= 226 5
imp 449 44
all 450
imp 451 44
imp 58 452
imp 230 453
= 235 17
imp 455 44
all 456
imp 457 44
= 235 5
imp 459 44
all 460
imp 461 44
imp 58 462
imp 458 463
all 464
spec 75 6 116
spec 465 1 466
spec 454 5 467
mp 88 468 116
spec 60 1 116
spec 59 5 470
subst 145 5 1 116 159
mp 165 471 472
mp 448 469 473
mp 443 444 474
intro 475
intro 476
gen 477
gen 478
mp 92 439 479
intro 480
nz 1
law 482
+ 5 95
= 484 299
+ 1 6
= 486 297
= 6 0
imp 487 488
+ 1 83
= 490 13
= 83 5
imp 491 492
all 493
spec 41 95 116
spec 494 0 495
spec 489 5 496
+ 17 6
= 498 1
+ 83 5
= 500 1
= 1 378
add0 5
law 503
refl 299
law 505
subst 502 299 5 504 506
subst 501 5 299 507 116
+ 108 13
= 1 500
+ 108 17
+ 511 5
= 512 1
+ 108 18
= 514 109
= 25 37
spec 15 5 116
spec 516 1 517
refl 327
law 519
subst 515 8 13 518 520
+ 511 1
+ 108 25
= 522 523
spec 329 5 330
spec 524 1 525
subst 513 327 509 521 526
= 500 13
= 83 1
spec 516 108 517
+ 17 108
= 1 531
= 531 1
s 378
= 534 95
refl 300
law 536
subst 535 299 5 504 537
addS 5 0
law 539
subst 533 300 6 538 540
refl 294
law 542
subst 532 294 6 541 543
subst 529 294 172 530 544
refl 7
law 546
subst 528 6 172 545 547
subst 501 326 509 527 548
subst 510 7 509 549 547
+ 5 109
+ 17 172
= 552 1
+ 17 109
= 554 523
+ 62 8
+ 5 63
= 556 557
all 558
spec 29 5 116
spec 559 108 560
spec 555 1 561
subst 553 327 509 521 562
= 498 25
refl 484
law 565
subst 564 95 109 313 566
subst 499 551 509 563 567
subst 499 509 7 550 568
subst 499 7 299 508 569
mp 485 497 570
mp 406 483 571
mp 44 116 572
intro 573
gen 574
mp 79 116 575
intro 576
dne 577
intro 578
gen 579
mp 82 481 580
intro 581
= 253 17
imp 583 44
all 584
imp 585 44
= 281 62
imp 587 44
all 588
imp 589 44
+ 233 8
= 591 17
spec 588 8 116
+ 279 18
= 594 1
= 1 266
refl 63
law 597
subst 596 63 17 116 598
subst 244 17 63 599 251
= 594 13
= 1 233
+ 279 17
= 1 603
refl 266
law 605
subst 604 266 62 116 606
refl 62
law 608
subst 602 62 266 607 609
+ 5 233
+ 1 611
+ 266 1
+ 603 5
= 1 614
= 614 1
+ 611 1
+ 17 279
+ 618 5
= 619 1
+ 5 269
spec 559 1 560
spec 27 233 622
+ 5 253
+ 279 5
+ 17 625
= 626 25
+ 1 279
= 281 628
spec 15 233 116
spec 629 1 630
refl 624
law 632
subst 627 253 269 631 633
+ 618 1
+ 17 281
= 635 636
+ 243 1
= 638 556
all 639
spec 23 5 116
spec 640 233 641
spec 637 1 642
subst 620 624 621 634 643
subst 620 621 612 623 644
= 614 13
spec 629 5 630
refl 613
law 648
subst 646 266 611 647 649
subst 616 617 612 645 650
subst 615 613 612 651 649
+ 233 13
+ 5 17
+ 279 654
= 655 1
+ 1 266
+ 5 603
= 658 8
refl 657
law 660
subst 659 266 611 647 661
v n6
+ 663 8
+ 663 1
+ 5 665
= 664 666
all 667
spec 29 233 116
spec 668 1 669
spec 283 5 670
subst 656 657 612 662 671
= 594 281
refl 591
law 674
subst 673 8 13 518 675
subst 595 653 612 672 676
subst 595 612 613 652 677
subst 601 266 62 610 678
subst 595 63 17 600 679
mp 592 593 680
intro 681
mp 590 116 682
intro 683
gen 684
mp 66 116 685
intro 686
dne 687
mp 586 116 688
intro 689
gen 690
mp 66 116 691
intro 692
dne 693
intro 694
intro 695
gen 696
gen 697
gen 698
mp 76 582 699
intro 700
= 299 1
spec 56 0 116
= 378 1
subst 704 5 1 116 504
mp 702 703 705
intro 706
intro 707
gen 708
gen 709
mp 61 701 710
intro 711
= 291 95
spec 50 108 116
= 1 6
subst 715 95 109 313 431
subst 296 109 95 716 293
mp 713 714 717
intro 718
gen 719
mp 53 712 720
intro 721
spec 45 1 116
spec 3 1 116
mp 3 723 724
intro 725
gen 726
mp 48 722 727
intro 728
= 63 25
= 62 17
imp 730 731
= 253 8
= 233 5
imp 733 734
all 735
spec 35 17 116
spec 736 5 737
spec 732 1 738
= 243 1
+ 5 62
= 741 1
spec 14 5 292
subst 742 13 8 743 116
= 63 256
spec 15 17 116
spec 745 1 746
subst 740 37 8 744 747
mp 31 739 748
intro 749
gen 750
gen 751
gen 752
mp 42 729 753
intro 754
+ 17 95
= 756 484
imp 757 32
imp 33 758
all 759
= 299 297
imp 761 54
ind 33
subst 704 297 1 303 116
subst 163 299 1 764 507
intro 765
mp 762 763 766
s 25
= 768 9
inj 25 8
law 770
s 243
= 772 1
+ 62 6
= 774 1
addS 5 1
law 776
subst 775 484 9 777 116
= 1 774
addS 17 1
law 780
refl 756
law 782
subst 779 756 768 781 783
subst 773 756 9 778 784
mp 769 771 785
mp 31 116 786
intro 787
intro 788
gen 789
mp 760 767 790
gen 791
gen 792
mp 36 755 793
intro 794
+ 62 18
= 796 1
+ 62 17
+ 798 5
= 799 1
+ 654 1
+ 17 62
+ 802 1
+ 17 63
= 803 804
spec 640 17 641
spec 805 1 806
= 799 13
spec 745 5 746
refl 19
law 810
subst 808 18 654 809 811
subst 800 801 26 807 812
= 1 799
+ 798 1
+ 62 25
= 815 816
= 613 591
all 818
spec 23 17 116
spec 819 5 820
spec 817 1 821
subst 814 19 20 822 811
subst 797 19 26 813 823
gen 824
gen 825
gen 826
mp 30 795 827
intro 828
+ 18 95
+ 17 484
= 830 831
imp 21 832
all 833
+ 8 0
+ 5 297
= 835 836
ind 21
+ 18 0
= 839 1
= 18 25
= 1 299
refl 297
law 843
subst 842 297 1 303 844
refl 8
law 846
subst 841 1 297 845 847
add0 8
law 849
subst 840 8 836 848 850
mp 837 838 851
+ 798 6
= 853 1
s 19
s 799
= 856 1
s 20
s 796
= 859 1
+ 17 9
s 18
+ 62 862
= 863 63
= 1 498
subst 865 484 9 777 566
refl 861
law 867
subst 864 9 484 866 868
= 1 863
addS 17 8
law 871
subst 870 861 858 872 868
subst 860 861 831 869 873
= 856 95
refl 855
law 876
subst 875 19 20 116 877
subst 857 858 831 874 878
addS 18 1
law 880
subst 854 855 831 879 881
intro 882
gen 883
mp 834 852 884
gen 885
gen 886
mp 24 829 887
intro 888
+ 95 5
= 484 890
imp 14 891
all 892
= 297 2
ind 14
+ 0 5
= 1 896
refl 2
law 898
subst 897 2 1 724 899
subst 702 1 2 900 303
mp 894 895 901
= 862 1
s 13
+ 6 17
= 1 905
spec 11 1 116
spec 10 5 907
refl 890
law 909
subst 906 890 904 908 910
= 862 95
refl 9
law 913
subst 912 8 13 116 914
subst 903 904 890 911 915
subst 499 9 890 916 777
intro 917
gen 918
mp 893 902 919
gen 920
mp 16 889 921
intro 922
+ 6 95
s 484
= 924 925
imp 10 926
all 927
+ 95 0
= 929 298
ind 10
+ 6 0
= 932 1
subst 408 1 297 845 431
add0 95
law 935
subst 933 95 298 934 936
mp 930 931 937
+ 83 6
= 939 1
s 7
s 500
= 942 1
s 9
s 862
= 945 95
refl 944
law 947
subst 946 9 484 866 948
= 942 95
refl 941
law 951
subst 950 7 9 116 952
subst 943 944 925 949 953
addS 6 1
law 955
subst 940 941 925 954 956
intro 957
gen 958
mp 928 938 959
gen 960
mp 12 923 961
intro 962
+ 0 95
= 964 95
imp 3 965
all 966
+ 0 0
= 968 0
ind 3
add0 0
law 971
mp 969 970 972
+ 0 6
= 974 1
s 2
s 896
= 977 95
refl 976
law 979
subst 978 2 1 116 980
addS 0 1
law 982
subst 975 976 95 981 983
intro 984
gen 985
mp 967 973 986
mp 4 963 987"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0)))) → False)) → False) → (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((Nat.succ 0) + n1) = n0)) → ((((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → (((n1 = (Nat.succ 0)) → False) → (n1 = n0))))) → (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (((Nat.succ 0) + n1) = n0)) ∧ ((∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0))) → (n1 = 0))) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)))))) :=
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
