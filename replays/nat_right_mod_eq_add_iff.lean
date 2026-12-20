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
  peanis_table% "v n2
v n4
v n1
* 1 2
+ 0 3
v n3
+ 5 0
v n0
* 1 7
+ 6 8
= 4 9
bot
imp 10 11
all 12
imp 13 11
imp 14 11
all 15
imp 16 11
* 5 7
= 18 0
imp 19 11
all 20
imp 21 11
imp 17 22
imp 22 17
imp 24 11
imp 23 25
imp 26 11
all 27
all 28
all 29"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 52 0
bot
imp 75 76
all 77
imp 78 76
all 79
= 8 5
imp 81 76
all 82
imp 83 76
all 84
= 2 5
imp 86 76
all 87
imp 88 76
all 89
= 5 1
= 25 5
imp 92 76
all 93
imp 94 76
imp 91 95
all 96
all 97
v n3
+ 99 1
= 100 17
imp 101 76
all 102
imp 103 76
= 100 5
imp 105 76
all 106
imp 107 76
imp 95 108
imp 104 109
all 110
all 111
all 112
v n4
+ 114 1
= 115 99
imp 116 76
all 117
imp 118 76
* 114 17
+ 120 1
* 99 5
= 121 122
imp 123 76
all 124
imp 125 76
imp 95 126
imp 119 127
all 128
all 129
all 130
all 131
+ 99 5
+ 133 1
= 134 18
imp 135 76
all 136
imp 137 76
imp 138 104
all 139
all 140
all 141
s 17
+ 143 1
= 144 6
imp 145 76
all 146
imp 147 76
imp 95 148
all 149
all 150
= 7 5
imp 152 76
all 153
imp 154 76
imp 155 76
all 156
= 1 0
imp 158 76
s 1
= 5 160
imp 161 76
all 162
imp 163 76
imp 159 164
all 165
imp 95 76
= 8 17
imp 168 76
all 169
imp 170 76
imp 167 171
all 172
all 173
imp 91 76
= 144 5
imp 176 76
all 177
imp 178 76
imp 175 179
imp 95 180
all 181
all 182
imp 171 91
imp 95 184
all 185
all 186
= 8 0
imp 188 76
all 189
imp 190 76
imp 191 158
all 192
* 99 1
= 194 17
imp 195 76
all 196
imp 197 76
= 194 18
imp 199 76
all 200
imp 201 76
= 194 5
imp 203 76
all 204
imp 205 76
imp 202 206
imp 198 207
all 208
all 209
all 210
imp 202 198
imp 206 212
all 213
all 214
all 215
+ 17 122
+ 0 194
= 217 218
imp 219 76
all 220
imp 221 76
imp 222 76
all 223
imp 224 76
= 63 5
imp 226 76
all 227
imp 228 76
imp 225 229
all 230
all 231
+ 114 17
v n5
* 234 5
+ 233 235
+ 99 17
* 234 1
+ 237 238
= 236 239
imp 240 76
all 241
imp 242 76
imp 243 76
all 244
imp 245 76
+ 114 235
+ 99 238
= 247 248
imp 249 76
all 250
imp 251 76
imp 252 76
all 253
imp 254 76
imp 246 255
all 256
all 257
all 258
all 259
* 114 5
+ 99 261
* 114 1
+ 17 263
= 262 264
imp 265 76
all 266
imp 267 76
imp 268 76
all 269
imp 270 76
+ 17 261
+ 99 263
= 272 273
imp 274 76
all 275
imp 276 76
imp 277 76
all 278
imp 279 76
imp 271 280
all 281
all 282
all 283
imp 255 246
all 285
all 286
all 287
all 288
imp 229 225
all 290
all 291
+ 237 263
= 272 293
imp 294 76
all 295
imp 296 76
imp 297 76
all 298
imp 299 76
imp 198 300
imp 300 198
hyp
+ 0 263
= 262 304
imp 305 76
all 306
imp 307 76
imp 308 76
all 309
imp 310 76
+ 17 235
+ 0 238
= 312 313
imp 314 76
all 315
imp 316 76
imp 317 76
all 318
imp 319 76
= 263 5
imp 321 76
all 322
imp 323 76
imp 320 324
spec 231 17 303
spec 325 5 326
+ 237 261
+ 0 17
+ 329 263
= 328 330
imp 331 76
all 332
imp 333 76
imp 334 76
all 335
imp 336 76
+ 329 238
= 236 338
imp 339 76
all 340
imp 341 76
imp 342 76
all 343
imp 344 76
= 247 313
imp 346 76
all 347
imp 348 76
imp 349 76
all 350
imp 351 76
imp 345 352
+ 234 17
v n6
* 355 5
+ 354 356
* 355 1
+ 237 358
= 357 359
imp 360 76
all 361
imp 362 76
imp 363 76
all 364
imp 365 76
+ 234 356
+ 99 358
= 367 368
imp 369 76
all 370
imp 371 76
imp 372 76
all 373
imp 374 76
imp 366 375
all 376
v n7
* 378 5
+ 233 379
* 378 1
+ 237 381
= 380 382
imp 383 76
all 384
imp 385 76
imp 386 76
all 387
imp 388 76
+ 114 379
+ 99 381
= 390 391
imp 392 76
all 393
imp 394 76
imp 395 76
all 396
imp 397 76
imp 389 398
all 399
all 400
spec 259 17 303
spec 401 5 402
spec 377 0 403
spec 353 1 404
+ 114 99
+ 406 235
+ 17 238
= 407 408
imp 409 76
all 410
imp 411 76
imp 412 76
all 413
imp 414 76
+ 0 5
= 1 416
spec 3 1 303
refl 2
law 419
subst 417 2 1 418 420
= 312 248
imp 422 76
all 423
imp 424 76
imp 425 76
all 426
imp 427 76
refl 8
law 429
+ 99 235
= 431 408
imp 432 76
all 433
imp 434 76
imp 435 76
all 436
imp 437 76
imp 438 428
+ 99 356
+ 17 358
= 440 441
imp 442 76
all 443
imp 444 76
imp 445 76
all 446
imp 447 76
+ 17 356
= 449 368
imp 450 76
all 451
imp 452 76
imp 453 76
all 454
imp 455 76
imp 448 456
all 457
spec 283 17 303
spec 458 1 459
spec 439 8 460
mp 300 461 303
subst 428 8 8 430 462
subst 415 1 2 421 463
mp 337 405 464
mp 311 327 465
intro 466
mp 302 303 467
= 328 264
imp 469 76
all 470
imp 471 76
imp 472 76
all 473
imp 474 76
+ 406 238
= 312 476
imp 477 76
all 478
imp 479 76
imp 480 76
all 481
imp 482 76
imp 415 483
spec 458 8 459
spec 484 1 485
+ 0 99
+ 487 238
= 312 488
imp 489 76
all 490
imp 491 76
imp 492 76
all 493
imp 494 76
imp 352 345
imp 375 366
all 497
imp 398 389
all 499
all 500
spec 288 17 303
spec 501 5 502
spec 498 0 503
spec 496 1 504
imp 324 320
spec 291 17 303
spec 506 5 507
mp 198 508 303
mp 311 505 509
subst 495 8 8 430 510
subst 415 2 1 418 511
mp 475 486 512
intro 513
mp 301 468 514
intro 515
gen 516
gen 517
gen 518
intro 519
* 99 0
+ 17 521
= 522 218
imp 523 76
all 524
imp 525 76
spec 309 0 303
* 17 0
+ 5 528
+ 0 63
= 529 530
spec 524 1 303
= 522 1
= 17 1
= 122 1
* 1 17
+ 0 122
= 1 537
= 537 1
+ 0 536
spec 3 536 303
= 537 2
* 1 99
= 194 543
spec 59 17 303
spec 544 1 545
refl 530
law 547
subst 542 63 536 546 548
subst 539 540 536 541 549
subst 538 530 536 550 548
subst 535 536 530 551 546
= 1 122
refl 63
law 554
subst 553 63 5 303 555
subst 534 63 530 552 556
+ 5 0
add0 5
law 559
= 522 25
mul0 17
law 562
refl 529
law 564
subst 561 528 0 563 565
subst 533 558 5 560 566
subst 533 5 530 557 567
mp 531 532 568
intro 569
mp 526 527 570
intro 571
mp 311 303 572
intro 573
gen 574
mp 228 303 575
intro 576
dne 577
intro 578
gen 579
gen 580
mp 292 520 581
intro 582
+ 234 99
+ 584 356
+ 406 358
= 585 586
imp 587 76
all 588
imp 589 76
imp 590 76
all 591
imp 592 76
+ 355 114
+ 594 379
+ 234 114
+ 596 381
= 595 597
imp 598 76
all 599
imp 600 76
imp 601 76
all 602
imp 603 76
* 355 17
+ 584 605
= 606 586
imp 607 76
all 608
imp 609 76
spec 602 5 303
spec 608 1 303
= 606 1
+ 247 17
+ 234 605
+ 615 99
= 616 1
+ 248 17
+ 114 356
+ 619 99
= 620 1
* 1 234
+ 17 99
+ 622 623
+ 406 356
= 1 625
= 625 1
+ 623 622
+ 99 114
* 5 355
+ 629 630
= 631 1
+ 622 99
+ 17 633
+ 630 1
+ 99 635
+ 630 100
= 636 637
+ 114 8
+ 5 115
= 639 640
all 641
spec 34 17 303
spec 642 622 643
spec 638 99 644
+ 99 622
+ 17 646
+ 114 630
+ 99 648
= 649 100
+ 1 114
= 115 651
spec 15 99 303
spec 652 622 653
refl 647
law 655
subst 650 646 633 654 656
+ 629 1
+ 99 115
= 658 659
+ 114 5
+ 661 1
= 662 639
all 663
spec 23 17 303
spec 664 99 665
spec 660 622 666
subst 632 647 634 657 667
subst 632 634 624 645 668
+ 623 238
+ 629 356
= 671 658
* 1 355
= 358 673
spec 59 234 303
spec 674 1 675
refl 670
law 677
subst 672 238 622 676 678
+ 1 356
= 625 680
spec 652 17 653
refl 239
law 683
subst 681 237 623 682 684
subst 627 670 628 679 685
subst 627 628 624 669 686
subst 626 239 624 687 684
+ 633 17
+ 630 114
+ 690 99
= 691 1
+ 622 237
+ 630 406
= 694 635
refl 693
law 696
subst 695 237 623 682 697
+ 690 1
+ 630 115
= 699 700
* 17 378
+ 702 5
+ 703 1
+ 702 8
= 704 705
all 706
spec 23 622 303
spec 707 99 708
spec 701 17 709
subst 692 693 624 698 710
+ 1 99
= 620 712
= 619 1
= 619 115
refl 248
law 716
subst 715 238 622 676 717
subst 714 646 633 654 718
refl 618
law 720
subst 713 248 633 719 721
subst 621 689 624 711 722
subst 621 624 239 688 723
= 616 712
refl 614
law 726
subst 725 247 248 303 727
subst 617 618 239 724 728
* 5 234
+ 17 114
+ 730 731
= 1 616
+ 730 114
+ 734 17
* 17 355
+ 736 234
+ 737 99
= 738 1
+ 730 233
+ 736 584
+ 736 1
= 741 742
+ 234 1
+ 1 234
= 744 745
spec 15 114 303
spec 746 17 747
refl 740
law 749
subst 743 233 731 748 750
+ 737 1
+ 736 744
= 752 753
* 99 378
+ 755 5
+ 756 1
+ 755 8
= 757 758
all 759
spec 23 730 303
spec 760 114 761
spec 754 17 762
subst 739 740 732 751 763
= 615 1
+ 114 730
spec 746 730 747
= 615 744
spec 674 5 675
refl 247
law 770
subst 768 235 730 769 771
subst 765 766 734 767 772
subst 725 247 734 773 727
subst 617 735 732 764 774
subst 733 614 732 775 727
+ 731 730
+ 99 234
+ 778 736
= 779 1
+ 17 734
+ 99 742
+ 736 100
= 782 783
spec 642 730 643
spec 784 114 785
+ 17 766
+ 234 736
+ 99 788
= 789 100
refl 787
law 791
subst 790 766 734 767 792
+ 778 1
+ 99 744
= 794 795
spec 664 114 665
spec 796 730 797
subst 780 787 781 793 798
subst 780 781 732 786 799
+ 731 235
+ 778 605
= 802 794
refl 801
law 804
subst 803 235 730 769 805
+ 1 605
= 606 807
refl 236
law 809
subst 808 233 731 748 810
subst 613 801 777 806 811
subst 613 777 732 800 812
subst 613 732 614 776 813
subst 613 614 239 729 814
mp 240 612 815
intro 816
mp 610 611 817
intro 818
mp 604 303 819
intro 820
gen 821
mp 251 303 822
intro 823
dne 824
mp 593 303 825
intro 826
gen 827
mp 254 303 828
intro 829
dne 830
intro 831
gen 832
gen 833
gen 834
gen 835
mp 289 583 836
intro 837
+ 114 238
= 431 839
imp 840 76
all 841
imp 842 76
imp 843 76
all 844
imp 845 76
+ 234 358
= 619 847
imp 848 76
all 849
imp 850 76
imp 851 76
all 852
imp 853 76
spec 852 1 303
= 264 262
spec 841 5 303
* 234 17
+ 114 858
= 1 859
refl 262
law 861
subst 860 262 264 303 862
mp 856 857 863
intro 864
mp 843 855 865
intro 866
mp 854 303 867
intro 868
gen 869
mp 267 303 870
intro 871
dne 872
mp 846 303 873
intro 874
gen 875
mp 270 303 876
intro 877
dne 878
intro 879
gen 880
gen 881
gen 882
mp 284 838 883
intro 884
+ 114 358
= 367 886
imp 887 76
all 888
imp 889 76
imp 890 76
all 891
imp 892 76
+ 355 379
+ 234 381
= 894 895
imp 896 76
all 897
imp 898 76
imp 899 76
all 900
imp 901 76
= 615 886
imp 903 76
all 904
imp 905 76
spec 900 5 303
spec 904 1 303
+ 17 247
+ 17 248
= 909 910
+ 1 615
+ 1 619
= 912 913
= 615 619
imp 914 915
* 378 99
+ 355 917
+ 1 918
= 919 13
= 918 5
imp 920 921
all 922
spec 46 247 303
spec 923 248 924
spec 916 17 925
+ 99 615
= 927 1
+ 99 619
= 1 929
= 929 1
= 929 100
refl 910
law 933
subst 932 248 633 719 934
subst 931 634 624 645 935
subst 930 910 624 936 934
subst 627 624 910 937 687
subst 613 239 910 938 303
= 1 606
subst 940 236 732 813 810
= 927 100
refl 909
law 943
subst 942 247 734 773 944
subst 928 781 732 786 945
subst 928 732 236 941 946
subst 928 236 910 939 947
mp 911 926 948
mp 249 908 949
intro 950
mp 906 907 951
intro 952
mp 902 303 953
intro 954
gen 955
mp 242 303 956
intro 957
dne 958
mp 893 303 959
intro 960
gen 961
mp 245 303 962
intro 963
dne 964
intro 965
gen 966
gen 967
gen 968
gen 969
mp 260 885 970
intro 971
= 263 99
imp 973 76
all 974
imp 975 76
+ 99 120
= 263 977
imp 978 76
all 979
imp 980 76
= 263 120
imp 982 76
all 983
imp 984 76
= 238 5
imp 986 76
all 987
imp 988 76
= 238 661
imp 990 76
all 991
imp 992 76
= 238 114
imp 994 76
all 995
imp 996 76
imp 993 997
imp 989 998
= 358 5
imp 1000 76
all 1001
imp 1002 76
= 358 18
imp 1004 76
all 1005
imp 1006 76
= 358 17
imp 1008 76
all 1009
imp 1010 76
imp 1007 1011
imp 1003 1012
all 1013
spec 215 99 303
spec 1014 17 1015
spec 999 122 1016
= 122 122
spec 983 5 303
refl 122
law 1020
mp 1018 1019 1021
intro 1022
mp 985 1017 1023
= 194 217
spec 979 1 303
= 261 1
= 1 977
refl 217
law 1029
subst 1028 217 218 303 1030
+ 0 261
= 1 1032
= 1032 1
+ 0 543
spec 3 543 303
= 1032 2
* 1 114
= 263 1038
spec 59 99 303
spec 1039 1 1040
refl 218
law 1042
subst 1037 194 543 1041 1043
subst 1034 1035 543 1036 1044
subst 1033 218 543 1045 1043
subst 1027 543 218 1046 1041
subst 1027 218 217 1031 1047
mp 1025 1026 1048
intro 1049
mp 981 1024 1050
mp 976 303 1051
intro 1052
gen 1053
mp 221 303 1054
intro 1055
dne 1056
mp 198 303 1057
intro 1058
gen 1059
mp 224 303 1060
intro 1061
dne 1062
intro 1063
gen 1064
gen 1065
mp 232 972 1066
intro 1067
+ 5 17
= 194 1069
imp 1070 76
all 1071
imp 1072 76
= 263 17
imp 1074 76
all 1075
imp 1076 76
= 263 18
imp 1078 76
all 1079
imp 1080 76
imp 1081 324
imp 1077 1082
= 238 17
imp 1084 76
all 1085
imp 1086 76
= 238 18
imp 1088 76
all 1089
imp 1090 76
imp 1091 989
imp 1087 1092
all 1093
spec 210 17 303
spec 1094 1 1095
spec 1083 5 1096
mp 206 1097 303
= 25 42
spec 15 5 303
spec 1099 1 1100
subst 324 8 13 1101 303
mp 1073 1098 1102
intro 1103
intro 1104
gen 1105
gen 1106
gen 1107
mp 216 1068 1108
intro 1109
= 263 237
imp 1111 76
all 1112
= 238 99
imp 1114 76
all 1115
imp 1116 76
+ 406 1
= 1118 114
imp 1119 76
all 1120
imp 1121 76
= 17 0
= 1 99
refl 17
law 1125
subst 1124 17 0 303 1126
spec 79 114 303
subst 1003 0 17 1127 1128
intro 1129
= 100 0
imp 1131 76
all 1132
imp 1133 76
spec 192 17 303
+ 0 114
= 658 1136
imp 1137 76
all 1138
imp 1139 76
= 662 416
imp 1141 76
all 1142
imp 1143 76
= 115 0
imp 1145 76
all 1146
imp 1147 76
imp 1144 1148
+ 234 5
+ 1150 1
= 1151 18
imp 1152 76
all 1153
imp 1154 76
= 744 17
imp 1156 76
all 1157
imp 1158 76
imp 1155 1159
all 1160
spec 141 17 303
spec 1161 0 1162
spec 1149 99 1163
= 1118 1136
imp 1165 76
all 1166
imp 1167 76
= 658 406
imp 1169 76
all 1170
imp 1171 76
+ 114 234
+ 1173 1
= 1174 596
imp 1175 76
all 1176
imp 1177 76
+ 596 1
= 1179 5
imp 1180 76
all 1181
imp 1182 76
= 1174 5
imp 1184 76
all 1185
imp 1186 76
imp 1183 1187
imp 1178 1188
+ 234 355
+ 1190 1
= 1191 17
imp 1192 76
all 1193
imp 1194 76
= 1191 5
imp 1196 76
all 1197
imp 1198 76
imp 95 1199
imp 1195 1200
all 1201
spec 112 623 303
spec 1202 237 1203
spec 1189 487 1204
= 623 237
= 629 1
imp 1207 1187
spec 97 623 303
spec 1208 237 1209
= 1 406
refl 237
law 1212
subst 1211 237 623 682 1213
mp 1206 1210 1214
mp 1172 1205 1215
= 115 1136
imp 1217 76
all 1218
imp 1219 76
= 1179 234
imp 1221 76
all 1222
imp 1223 76
= 744 5
imp 1225 76
all 1226
imp 1227 76
imp 1228 1183
imp 1224 1229
+ 355 234
+ 1231 1
= 1232 17
imp 1233 76
all 1234
imp 1235 76
= 1232 5
imp 1237 76
all 1238
imp 1239 76
imp 95 1240
imp 1236 1241
all 1242
spec 112 237 303
spec 1243 99 1244
spec 1230 487 1245
mp 1122 1246 303
= 99 487
= 114 1
imp 1249 1228
spec 97 99 303
spec 1250 487 1251
= 1 1136
spec 3 99 303
refl 487
law 1255
subst 1253 487 99 1254 1256
mp 1248 1252 1257
mp 1220 1247 1258
mp 1168 1216 1259
mp 1140 1164 1260
mp 1134 1135 1261
mp 1123 1130 1262
intro 1263
+ 235 1
= 1265 114
imp 1266 76
all 1267
imp 1268 76
= 1118 235
imp 1270 76
all 1271
imp 1272 76
= 1179 605
imp 1274 76
all 1275
imp 1276 76
+ 605 1
= 1278 5
imp 1279 76
all 1280
imp 1281 76
imp 1282 1183
imp 1277 1283
spec 1243 263 1244
spec 1284 99 1285
= 237 263
= 406 1
imp 1288 1183
spec 97 237 303
spec 1289 263 1290
= 1 235
refl 263
law 1293
subst 1292 263 237 303 1294
mp 1287 1291 1295
mp 1273 1286 1296
+ 858 1
= 1298 114
imp 1299 76
all 1300
imp 1301 76
= 1265 858
imp 1303 76
all 1304
imp 1305 76
* 355 99
= 1278 1307
imp 1308 76
all 1309
imp 1310 76
+ 1307 1
= 1312 5
imp 1313 76
all 1314
imp 1315 76
imp 1316 1282
imp 1311 1317
+ 917 1
= 1319 17
imp 1320 76
all 1321
imp 1322 76
= 1319 5
imp 1324 76
all 1325
imp 1326 76
imp 95 1327
imp 1323 1328
all 1329
spec 112 263 303
spec 1330 261 1331
spec 1318 99 1332
= 744 234
imp 1334 76
all 1335
imp 1336 76
+ 355 1
= 1338 355
imp 1339 76
all 1340
imp 1341 76
= 1278 356
imp 1343 76
all 1344
imp 1345 76
imp 95 1346
imp 1342 1347
+ 378 1
= 1349 378
imp 1350 76
all 1351
imp 1352 76
* 378 17
+ 1354 1
= 1355 379
imp 1356 76
all 1357
imp 1358 76
imp 95 1359
imp 1353 1360
all 1361
v n8
+ 1363 1
= 1364 99
imp 1365 76
all 1366
imp 1367 76
* 1363 17
+ 1369 1
= 1370 122
imp 1371 76
all 1372
imp 1373 76
imp 95 1374
imp 1368 1375
all 1376
all 1377
spec 131 114 303
spec 1378 114 1379
spec 1362 1 1380
spec 1348 5 1381
spec 84 114 303
mp 1337 1382 1383
imp 108 76
= 8 99
imp 1386 76
all 1387
imp 1388 76
imp 1385 1389
spec 173 5 303
spec 1390 1 1391
mp 167 1392 303
mp 171 1384 1393
mp 1306 1333 1394
= 261 99
= 858 1
imp 1397 1316
spec 97 261 303
spec 1398 99 1399
mp 1396 1400 303
mp 1302 1395 1401
mp 1269 1297 1402
mp 1122 1264 1403
mp 1117 303 1404
intro 1405
= 358 114
imp 1407 76
all 1408
imp 1409 76
spec 1408 1 303
= 839 406
= 680 651
= 356 114
imp 1413 1414
+ 1 1354
= 1416 13
= 1354 5
imp 1417 1418
all 1419
spec 46 238 303
spec 1420 99 1421
spec 1415 114 1422
= 367 1
+ 858 238
+ 1307 356
= 1426 1
* 234 25
* 355 133
= 1429 1
= 1429 358
refl 1428
law 1432
subst 1431 25 5 303 1433
subst 1430 235 406 303 1434
= 1 1429
* 355 100
+ 1307 358
= 1437 1438
* 378 8
+ 379 381
= 1440 1441
all 1442
spec 67 234 303
spec 1443 17 1444
spec 1439 1 1445
subst 1436 1428 1425 1446 1433
subst 1427 1428 406 1435 1447
= 367 680
= 1 1307
refl 858
law 1451
subst 1450 858 114 303 1452
refl 839
law 1454
subst 1449 114 858 1453 1455
subst 1424 1425 406 1448 1456
mp 1412 1423 1457
mp 1114 1411 1458
intro 1459
mp 1410 303 1460
intro 1461
gen 1462
mp 94 303 1463
intro 1464
dne 1465
mp 1117 303 1466
intro 1467
mp 167 1406 1468
intro 1469
dne 1470
mp 1117 303 1471
intro 1472
gen 1473
mp 1113 303 1474
intro 1475
dne 1476
mp 1077 303 1477
intro 1478
gen 1479
mp 197 303 1480
intro 1481
dne 1482
intro 1483
intro 1484
gen 1485
gen 1486
gen 1487
mp 211 1110 1488
intro 1489
spec 186 1 303
spec 185 0 1491
mp 191 1492 303
spec 89 1 303
mp 89 1493 1494
intro 1495
gen 1496
mp 193 1490 1497
intro 1498
= 144 17
imp 1500 76
all 1501
imp 1502 76
spec 156 5 303
s 99
+ 1505 1
= 1506 17
imp 1507 76
all 1508
imp 1509 76
= 1506 5
imp 1511 76
all 1512
imp 1513 76
imp 95 1514
imp 1510 1515
s 114
+ 1517 1
= 1518 17
imp 1519 76
all 1520
imp 1521 76
= 1518 5
imp 1523 76
all 1524
imp 1525 76
imp 95 1526
imp 1522 1527
all 1528
spec 112 6 303
spec 1529 1 1530
spec 1516 5 1531
imp 534 76
imp 1533 1514
imp 108 1534
spec 182 5 303
spec 1535 1 1536
mp 95 1537 303
mp 175 1538 303
mp 179 1532 1539
mp 171 1540 303
mp 1503 1504 1541
intro 1542
dne 1543
intro 1544
intro 1545
gen 1546
gen 1547
mp 187 1499 1548
intro 1549
spec 165 1 303
mp 159 1551 303
= 1518 99
imp 1553 76
all 1554
imp 1555 76
spec 1554 1 303
+ 1517 5
= 1558 1
= 1 233
refl 133
law 1561
subst 1560 133 17 303 1562
subst 1124 17 133 1563 1126
= 1558 115
= 1 17
refl 5
law 1567
subst 1566 5 160 303 1568
s 0
+ 1570 712
+ 99 160
+ 114 6
= 1 1573
= 1573 1
+ 1570 1
+ 99 1576
+ 1570 5
+ 114 1578
= 1579 1
+ 1570 100
+ 1570 661
= 1582 1576
spec 652 1 653
refl 1581
law 1585
subst 1583 100 712 1584 1586
+ 114 1576
+ 1570 115
= 1588 1589
+ 234 8
+ 5 744
= 1591 1592
all 1593
spec 34 99 303
spec 1594 1570 1595
spec 1590 1 1596
subst 1580 1581 1571 1587 1597
= 1573 115
= 6 1
+ 1 1570
spec 15 1 303
spec 14 1570 1602
+ 5 1570
= 1 1604
= 1604 1
+ 1 0
s 1607
s 558
= 1609 160
add0 1
law 1611
refl 1608
law 1613
subst 1610 1607 1 1612 1614
addS 1 0
law 1616
subst 1606 1608 160 1615 1617
refl 1601
law 1619
subst 1605 1601 160 1618 1620
subst 1600 1601 1576 1603 1621
refl 1572
law 1623
subst 1599 160 1576 1622 1624
subst 1575 1577 1571 1598 1625
subst 1574 1572 1571 1626 1624
+ 1570 99
+ 1628 1
+ 1570 114
+ 1630 5
= 1631 1
+ 1630 1
= 1633 1589
+ 1578 1
+ 1570 8
= 1635 1636
all 1637
spec 23 1570 303
spec 1638 99 1639
spec 1634 1 1640
subst 1632 1581 1571 1587 1641
= 1558 13
= 1517 1
+ 99 1570
spec 652 1570 653
+ 114 1570
= 1 1647
= 1647 1
+ 99 0
s 1650
+ 114 0
s 1652
= 1653 160
add0 99
law 1655
refl 1651
law 1657
subst 1654 1650 99 1656 1658
addS 99 0
law 1660
subst 1649 1651 1505 1659 1661
refl 1645
law 1663
subst 1648 1645 1505 1662 1664
subst 1644 1645 1628 1646 1665
refl 1506
law 1667
subst 1643 1505 1628 1666 1668
subst 1559 1629 1571 1642 1669
subst 1559 1571 1572 1627 1670
subst 1565 160 5 1569 1671
subst 1559 133 17 1564 1672
mp 1507 1557 1673
intro 1674
mp 1556 303 1675
intro 1676
gen 1677
mp 163 1552 1678
intro 1679
dne 1680
mp 1510 303 1681
intro 1682
= 99 1
= 99 100
= 1 5
refl 1
law 1687
subst 1686 1 0 303 1688
= 1 1650
+ 17 0
add0 17
law 1692
refl 1691
law 1694
subst 1690 1691 17 1693 1695
subst 1685 0 1 1689 1696
subst 1684 25 5 303 1697
mp 37 303 1698
intro 1699
dne 1700
mp 1510 303 1701
intro 1702
mp 159 1683 1703
intro 1704
dne 1705
mp 1510 303 1706
intro 1707
gen 1708
mp 94 303 1709
intro 1710
dne 1711
intro 1712
intro 1713
gen 1714
gen 1715
mp 183 1550 1716
intro 1717
imp 179 76
= 8 143
imp 1720 76
all 1721
imp 1722 76
imp 1719 1723
all 1724
imp 173 1725
all 1726
imp 89 76
imp 1728 191
all 1729
ind 173
mp 89 303 1494
intro 1732
dne 1733
intro 1734
gen 1735
mp 1730 1731 1736
= 25 1505
imp 1738 76
all 1739
imp 1740 76
= 8 1517
imp 1742 76
all 1743
imp 1744 76
spec 150 1 303
spec 149 17 1746
= 115 5
imp 1748 76
all 1749
imp 1750 76
imp 1751 76
= 8 114
imp 1753 76
all 1754
imp 1755 76
imp 1752 1756
spec 1757 1 303
= 1518 6
imp 1759 76
all 1760
imp 1761 76
imp 1751 1762
spec 150 17 303
spec 1763 1 1764
mp 108 1765 303
subst 1526 160 5 1569 1766
mp 1510 303 1767
intro 1768
mp 1385 1758 1769
mp 1389 1747 1770
subst 1745 160 5 1569 1771
mp 1741 303 1772
intro 1773
gen 1774
mp 163 1552 1775
intro 1776
dne 1777
mp 1723 303 1778
intro 1779
= 8 1505
imp 1781 76
all 1782
imp 1783 76
spec 89 6 303
subst 1784 0 1 1689 1785
mp 1723 303 1786
intro 1787
mp 159 1780 1788
intro 1789
dne 1790
intro 1791
gen 1792
intro 1793
gen 1794
mp 1727 1737 1795
mp 174 1718 1796
intro 1797
= 160 0
imp 1799 76
= 6 160
imp 1801 76
all 1802
imp 1803 76
imp 1800 1804
imp 165 1805
all 1806
= 0 0
imp 1808 76
= 0 160
imp 1810 76
all 1811
imp 1812 76
imp 1809 1813
ind 165
refl 0
law 1816
mp 1808 303 1817
intro 1818
dne 1819
intro 1820
mp 1814 1815 1821
= 160 160
spec 1802 1 303
refl 160
law 1825
mp 1823 1824 1826
intro 1827
intro 1828
intro 1829
gen 1830
mp 1807 1822 1831
mp 166 1798 1832
intro 1833
nz 1
law 1835
+ 5 160
= 1837 558
+ 1 6
= 1839 1607
= 6 0
imp 1840 1841
+ 1 143
= 1843 13
= 143 5
imp 1844 1845
all 1846
spec 46 160 303
spec 1847 0 1848
spec 1842 5 1849
+ 17 6
= 1851 1
+ 143 5
= 1853 1
= 1 1691
refl 558
law 1856
subst 1855 558 5 560 1857
subst 1854 5 558 1858 303
+ 1570 13
= 1 1853
+ 1570 17
+ 1862 5
= 1863 1
+ 1570 18
= 1865 1576
refl 1636
law 1867
subst 1866 8 13 1101 1868
+ 1862 1
+ 1570 25
= 1870 1871
spec 1638 5 1639
spec 1872 1 1873
subst 1864 1636 1860 1869 1874
= 1853 13
= 143 1
spec 1099 1570 1100
+ 17 1570
= 1 1879
= 1879 1
s 1691
= 1882 160
refl 1609
law 1884
subst 1883 558 5 560 1885
addS 5 0
law 1887
subst 1881 1609 6 1886 1888
refl 1604
law 1890
subst 1880 1604 6 1889 1891
subst 1877 1604 1578 1878 1892
refl 7
law 1894
subst 1876 6 1578 1893 1895
subst 1854 1635 1860 1875 1896
subst 1861 7 1860 1897 1895
+ 5 1576
+ 17 1578
= 1900 1
+ 17 1576
= 1902 1871
+ 99 8
+ 5 100
= 1904 1905
all 1906
spec 34 5 303
spec 1907 1570 1908
spec 1903 1 1909
subst 1901 1636 1860 1869 1910
= 1851 25
refl 1837
law 1913
subst 1912 160 1576 1622 1914
subst 1852 1899 1860 1911 1915
subst 1852 1860 7 1898 1916
subst 1852 7 558 1859 1917
mp 1838 1850 1918
mp 1799 1836 1919
mp 76 303 1920
intro 1921
gen 1922
mp 154 303 1923
intro 1924
dne 1925
intro 1926
gen 1927
mp 157 1834 1928
intro 1929
= 1506 143
imp 1931 76
all 1932
imp 1933 76
spec 1932 1 303
+ 1505 5
= 1936 160
= 1 133
refl 25
law 1939
subst 1938 25 5 303 1940
subst 1566 5 25 1941 1568
= 1936 1
+ 1570 42
s 25
s 133
= 1 1946
= 1946 1
+ 42 1570
+ 5 99
+ 1950 1570
= 1951 1
+ 1 1862
= 1899 1636
spec 34 1 303
spec 33 1570 1955
spec 1954 17 1956
+ 1 1879
+ 5 1645
= 1959 8
= 100 712
spec 15 17 303
spec 1961 1570 1962
refl 1958
law 1964
subst 1960 1879 1862 1963 1965
+ 1950 1
= 1967 1905
spec 23 1 303
spec 22 17 1969
spec 1968 1570 1970
subst 1952 1958 1953 1966 1971
subst 1952 1953 1944 1957 1972
s 42
= 1 1951
+ 42 0
s 1976
+ 1950 0
s 1978
= 1979 160
add0 42
law 1981
refl 1977
law 1983
subst 1980 1976 42 1982 1984
addS 42 0
law 1986
subst 1952 1977 1974 1985 1987
refl 1949
law 1989
subst 1975 1949 1974 1988 1990
= 1946 160
spec 1961 1 1962
refl 1945
law 1994
subst 1992 25 42 1993 1995
subst 1948 1974 1949 1991 1996
subst 1948 1949 1944 1973 1997
subst 1947 1945 1944 1998 1995
+ 1628 5
= 2000 1
+ 1570 133
= 2002 1576
refl 1871
law 2004
subst 2003 25 42 1993 2005
= 1629 1581
spec 1638 17 1639
spec 2007 1 2008
subst 2001 1871 1944 2006 2009
= 1936 13
= 1505 1
= 1 1645
= 1645 1
= 1651 160
refl 1882
law 2016
subst 2015 1691 17 1693 2017
addS 17 0
law 2019
subst 2014 1882 143 2018 2020
refl 1879
law 2022
subst 2013 1879 143 2021 2023
subst 2012 1879 1862 1963 2024
refl 144
law 2026
subst 2011 143 1862 2025 2027
subst 1943 1870 1944 2010 2028
subst 1943 1944 1945 1999 2029
subst 1937 25 5 1942 2030
mp 145 1935 2031
intro 2032
mp 1934 303 2033
intro 2034
gen 2035
mp 94 303 2036
intro 2037
dne 2038
intro 2039
gen 2040
gen 2041
mp 151 1930 2042
intro 2043
spec 117 1 303
+ 100 5
= 2046 18
= 662 100
= 661 99
imp 2048 2049
+ 354 1
= 2051 8
= 354 5
imp 2052 2053
all 2054
spec 40 100 303
spec 2055 17 2056
spec 2050 5 2057
+ 661 17
= 2059 1
+ 1 1950
+ 233 5
= 1 2062
= 2062 1
+ 731 5
= 2065 1
+ 5 712
spec 1907 1 1908
spec 32 99 2068
+ 17 661
= 2070 25
refl 1905
law 2072
subst 2071 100 712 1584 2073
+ 731 1
+ 17 115
= 2075 2076
= 134 1904
all 2078
spec 23 5 303
spec 2079 99 2080
spec 2077 1 2081
subst 2066 1905 2067 2074 2082
subst 2066 2067 2061 2069 2083
= 2062 13
spec 652 5 653
refl 134
law 2087
subst 2085 133 1950 2086 2088
subst 2064 1967 2061 2084 2089
subst 2063 134 2061 2090 2088
+ 712 5
+ 5 114
+ 2093 17
= 2094 1
+ 1 133
+ 5 233
= 2097 8
refl 2096
law 2099
subst 2098 133 1950 2086 2100
+ 2093 1
= 2102 640
spec 22 99 1969
spec 2103 5 2104
subst 2095 2096 2061 2101 2105
= 2059 42
refl 2046
law 2108
subst 2107 100 712 1584 2109
subst 2060 2092 2061 2106 2110
subst 2060 2061 134 2091 2111
subst 2060 134 18 303 2112
mp 2047 2058 2113
mp 101 2045 2114
intro 2115
mp 119 303 2116
intro 2117
gen 2118
mp 137 303 2119
intro 2120
dne 2121
intro 2122
gen 2123
gen 2124
gen 2125
mp 142 2044 2126
intro 2127
* 234 99
+ 2129 1
= 2130 120
imp 2131 76
all 2132
imp 2133 76
* 355 114
+ 2135 1
= 2136 2129
imp 2137 76
all 2138
imp 2139 76
* 5 99
+ 2141 263
+ 2129 2142
= 2143 120
spec 2138 2142 303
* 17 114
+ 2146 57
+ 2135 2147
= 2148 543
= 1 234
+ 355 17
= 1 2151
refl 1150
law 2153
subst 2152 1150 114 303 2154
refl 114
law 2156
subst 2150 114 1150 2155 2157
* 2151 5
+ 2146 2159
+ 2135 2160
* 2151 1
= 2161 2162
= 1 661
refl 100
law 2165
subst 2164 100 17 303 2166
subst 1124 17 100 2167 1126
= 2161 1
* 99 234
+ 2141 2170
+ 622 2171
+ 57 2172
* 1150 100
* 2151 661
= 1 2175
= 2175 1
+ 5 234
* 2178 712
+ 17 355
* 2180 2093
= 2181 1
+ 57 2141
+ 622 2170
+ 2183 2184
* 5 17
+ 2186 2146
* 114 355
+ 630 2188
+ 2187 2189
= 2190 1
+ 2141 2184
+ 57 2192
+ 2146 2189
+ 2186 2194
+ 2186 1
= 2195 2196
+ 2146 635
+ 2146 1
+ 630 2199
= 2198 2200
+ 2170 8
+ 2170 1
+ 5 2203
= 2202 2204
all 2205
spec 34 2141 303
spec 2206 622 2207
spec 2201 2170 2208
refl 2193
law 2210
subst 2197 2192 2172 2209 2211
+ 2187 1
+ 2186 2199
= 2213 2214
* 17 99
+ 2216 5
+ 2217 1
+ 2216 8
= 2218 2219
all 2220
spec 23 57 303
spec 2221 2141 2222
spec 2215 2184 2223
subst 2191 2193 2173 2212 2224
* 5 712
* 234 712
+ 2226 2227
* 17 2093
* 355 2093
+ 2229 2230
= 2231 1
+ 2183 2227
+ 2187 2230
= 2234 2213
= 2230 1
+ 238 2129
+ 356 2135
= 2238 1
+ 622 2129
+ 630 2135
= 2241 635
spec 674 99 675
refl 2240
law 2244
subst 2242 2129 2170 2243 2245
+ 1 2135
= 2238 2247
refl 2237
law 2249
subst 2248 238 622 676 2250
subst 2239 2240 2184 2246 2251
* 355 8
+ 356 358
= 2253 2254
spec 1443 1 1444
spec 2255 99 2256
subst 2236 2237 2184 2252 2257
refl 2233
law 2259
subst 2235 2227 2184 2258 2260
+ 1 2230
= 2231 2262
= 2229 1
+ 52 2141
+ 62 2146
+ 1 2146
= 2266 2267
= 63 536
spec 59 5 303
spec 2269 1 2270
refl 2265
law 2272
subst 2268 52 57 2271 2273
* 99 8
+ 122 194
= 2275 2276
all 2277
spec 67 5 303
spec 2278 1 2279
spec 65 99 2280
subst 2264 2265 2183 2274 2281
refl 2228
law 2283
subst 2263 2226 2183 2282 2284
subst 2232 2233 2185 2261 2285
* 2180 1
+ 63 358
= 2287 2288
* 133 1
+ 194 52
= 2290 2291
all 2292
spec 73 5 303
spec 2293 234 2294
spec 2289 712 2295
subst 2182 2228 2185 2286 2296
subst 2182 2185 2173 2225 2297
* 2178 100
* 2180 661
= 2300 2287
refl 2299
law 2302
subst 2301 100 712 1584 2303
* 1 661
= 2175 2305
+ 1 355
= 1338 2307
spec 15 234 303
spec 2308 5 2309
refl 2174
law 2311
subst 2306 1150 2178 2310 2312
subst 2177 2299 2179 2304 2313
subst 2177 2179 2173 2298 2314
subst 2176 2174 2173 2315 2312
+ 622 2141
+ 57 2317
+ 2170 2318
+ 630 2146
+ 2186 2320
+ 2188 2321
= 2322 1
+ 2170 2317
+ 57 2324
+ 2188 2320
+ 2186 2326
= 2327 2196
= 2326 1
+ 2170 2141
+ 622 2330
+ 2188 2146
+ 630 2332
= 2333 635
+ 2188 1
+ 1 2188
= 2335 2336
spec 15 2170 303
spec 2337 2141 2338
refl 2331
law 2340
subst 2334 2330 2171 2339 2341
+ 2188 635
+ 630 2335
= 2343 2344
* 234 378
+ 2346 8
+ 2346 1
+ 5 2348
= 2347 2349
all 2350
spec 34 2170 303
spec 2351 622 2352
spec 2345 2141 2353
subst 2329 2331 2172 2342 2354
refl 2325
law 2356
subst 2328 2324 2172 2355 2357
+ 2188 2196
+ 2186 2335
= 2359 2360
spec 2351 57 2352
spec 2361 2317 2362
subst 2323 2325 2173 2358 2363
* 1150 1
+ 2141 2365
+ 2170 2366
+ 2188 2160
= 2368 2335
= 2160 1
+ 57 622
+ 2141 2371
+ 2186 630
+ 2146 2373
= 2374 1
+ 2141 622
+ 57 2376
+ 2146 630
+ 2186 2378
= 2379 2196
= 2199 2267
spec 15 2141 303
spec 2381 622 2382
refl 2377
law 2384
subst 2380 2376 2317 2383 2385
+ 2146 2196
= 2387 2214
spec 2206 57 2207
spec 2388 622 2389
subst 2375 2377 2318 2386 2390
= 2160 2199
= 2159 1
* 2178 1
* 2180 5
= 2395 1
+ 52 238
+ 62 356
= 2398 1
+ 57 238
+ 2186 356
= 2401 2196
refl 2400
law 2403
subst 2402 238 622 676 2404
= 2398 680
refl 2397
law 2407
subst 2406 52 57 2271 2408
subst 2399 2400 2371 2405 2409
spec 2289 1 2295
subst 2396 2397 2371 2410 2411
= 2159 57
refl 2365
law 2414
subst 2413 1150 2178 2310 2415
subst 2393 2394 2371 2412 2416
refl 2366
law 2418
subst 2392 2365 2371 2417 2419
subst 2370 2372 2318 2391 2420
refl 2367
law 2422
subst 2369 2366 2318 2421 2423
+ 1 2160
= 2161 2425
+ 2129 2366
refl 2427
law 2428
subst 2426 2129 2170 2243 2429
subst 2169 2367 2319 2424 2430
subst 2169 2319 2173 2364 2431
subst 2169 2173 2174 2316 2432
subst 2163 100 17 2168 2433
subst 2149 1150 114 2158 2434
mp 2144 2145 2435
intro 2436
mp 2140 303 2437
intro 2438
gen 2439
mp 103 303 2440
intro 2441
dne 2442
mp 2134 303 2443
intro 2444
gen 2445
mp 118 303 2446
intro 2447
dne 2448
intro 2449
intro 2450
gen 2451
gen 2452
gen 2453
gen 2454
mp 132 2128 2455
intro 2456
= 115 17
imp 2458 76
all 2459
imp 2460 76
= 744 99
imp 2462 76
all 2463
imp 2464 76
= 639 17
spec 2463 8 303
+ 234 18
= 2468 1
= 2468 13
= 1 114
= 1 354
refl 661
law 2473
subst 2472 661 99 303 2474
refl 99
law 2476
subst 2471 99 661 2475 2477
+ 1 2093
+ 354 5
= 1 2480
= 2480 1
+ 17 234
+ 2483 5
= 2484 1
+ 5 651
spec 32 114 2068
+ 17 1150
= 2488 25
spec 746 1 747
refl 640
law 2491
subst 2489 115 651 2490 2492
+ 2483 1
+ 17 744
= 2494 2495
spec 2079 114 2080
spec 2496 1 2497
subst 2485 640 2486 2493 2498
subst 2485 2486 2479 2487 2499
= 2480 13
spec 746 5 747
refl 662
law 2503
subst 2501 661 2093 2502 2504
subst 2482 2102 2479 2500 2505
subst 2481 662 2479 2506 2504
+ 114 13
+ 234 1069
= 2509 1
+ 1 661
+ 5 354
= 2512 8
refl 2511
law 2514
subst 2513 661 2093 2502 2515
+ 355 8
+ 5 1338
= 2517 2518
all 2519
spec 34 114 303
spec 2520 1 2521
spec 1593 5 2522
subst 2510 2511 2479 2516 2523
= 2468 744
refl 639
law 2526
subst 2525 8 13 1101 2527
subst 2469 2508 2479 2524 2528
subst 2469 2479 662 2507 2529
subst 2470 661 99 2478 2530
subst 2469 100 17 2168 2531
mp 2466 2467 2532
intro 2533
mp 2465 303 2534
intro 2535
gen 2536
mp 103 303 2537
intro 2538
dne 2539
mp 2461 303 2540
intro 2541
gen 2542
mp 103 303 2543
intro 2544
dne 2545
intro 2546
intro 2547
gen 2548
gen 2549
gen 2550
mp 113 2457 2551
intro 2552
= 558 1
spec 93 0 303
= 1691 1
subst 2556 5 1 303 560
mp 2554 2555 2557
intro 2558
intro 2559
gen 2560
gen 2561
mp 98 2553 2562
intro 2563
spec 87 1 303
mp 3 2565 418
intro 2566
gen 2567
mp 90 2564 2568
intro 2569
= 1607 1
spec 82 0 303
mp 2571 2572 1612
intro 2573
gen 2574
mp 85 2570 2575
intro 2576
* 1 0
= 2578 0
spec 77 0 303
mul0 1
law 2581
mp 2579 2580 2582
intro 2583
gen 2584
mp 80 2577 2585
intro 2586
* 237 5
= 2588 1
* 1 18
* 5 237
= 2591 1
+ 536 57
+ 2141 2186
= 2594 1
+ 63 57
+ 122 2186
+ 122 1
= 2597 2598
spec 59 1 303
spec 58 5 2600
refl 2596
law 2602
subst 2599 57 52 2601 2603
+ 1 2186
= 2594 2605
spec 58 17 2600
refl 2593
law 2608
subst 2606 536 63 2607 2609
subst 2595 2596 70 2604 2610
* 5 100
+ 2141 52
= 2612 2613
spec 67 1 303
spec 66 17 2615
spec 2614 5 2616
subst 2592 2593 70 2611 2617
* 237 1
* 1 237
= 2619 2620
spec 59 18 303
spec 2621 1 2622
subst 2589 2590 70 2618 2623
gen 2624
gen 2625
gen 2626
mp 74 2587 2627
intro 2628
* 17 1837
* 17 160
+ 62 2631
= 2630 2632
imp 65 2633
all 2634
* 5 1607
* 5 0
+ 52 2637
= 2636 2638
ind 65
* 17 558
= 2641 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 2645 2646
= 1 528
mul0 5
law 2649
refl 2637
law 2651
subst 2648 2637 0 2650 2652
refl 2644
law 2654
subst 2647 0 2637 2653 2655
= 1 2645
add0 52
law 2658
subst 2657 2644 52 2659 2655
subst 2643 2644 2638 2656 2660
= 2641 63
refl 2636
law 2663
subst 2662 1607 1 1612 2664
subst 2642 52 2638 2661 2665
mp 2639 2640 2666
* 99 1851
= 2668 1
* 17 9
s 18
* 99 2671
= 2672 1
+ 61 17
* 99 18
+ 2675 99
= 2676 1
+ 64 17
* 99 17
+ 2679 122
+ 2680 99
= 2681 1
+ 63 17
+ 62 2683
+ 122 99
+ 2679 2685
+ 2679 1
= 2686 2687
* 99 6
= 1 2689
mulS 17 1
law 2691
refl 2631
law 2693
subst 2690 2631 2683 2692 2694
refl 2684
law 2696
subst 2688 2683 2631 2695 2697
+ 2680 1
+ 2679 2598
= 2699 2700
* 114 99
+ 2702 5
+ 2703 1
+ 2702 8
= 2704 2705
all 2706
spec 23 62 303
spec 2707 63 2708
spec 2701 17 2709
subst 2682 2684 2632 2698 2710
= 2676 712
refl 2674
law 2713
subst 2712 61 64 303 2714
subst 2677 2678 2632 2711 2715
mulS 17 8
law 2717
subst 2673 2674 2632 2716 2718
= 2668 194
addS 5 1
law 2721
refl 2630
law 2723
subst 2720 1837 9 2722 2724
subst 2669 2670 2632 2719 2725
intro 2726
gen 2727
mp 2635 2667 2728
gen 2729
gen 2730
mp 68 2629 2731
intro 2732
* 5 160
* 160 5
= 2734 2735
imp 58 2736
all 2737
= 2578 48
ind 58
= 2637 1
* 0 5
= 1 2742
spec 49 1 303
refl 48
law 2745
subst 2743 48 0 2744 2746
subst 2741 0 48 2747 2582
mp 2739 2740 2748
* 17 6
= 2750 1
+ 52 5
+ 62 17
= 2753 1
+ 57 5
* 6 17
= 1 2756
spec 55 1 303
spec 54 5 2758
refl 2735
law 2760
subst 2757 2735 2755 2759 2761
= 2753 42
refl 2752
law 2764
subst 2763 52 57 303 2765
subst 2754 2755 2735 2762 2766
mulS 5 1
law 2768
subst 2751 2752 2735 2767 2769
intro 2770
gen 2771
mp 2738 2749 2772
gen 2773
mp 60 2733 2774
intro 2775
* 6 160
+ 2734 160
= 2777 2778
imp 54 2779
all 2780
* 160 0
+ 2578 0
= 2782 2783
ind 54
* 6 0
= 2786 1
= 0 1
+ 2637 0
= 1 2789
add0 2578
law 2791
refl 2783
law 2793
subst 2790 2783 2578 2792 2794
= 1 2637
refl 2578
law 2797
subst 2796 2578 0 2582 2798
subst 2788 2578 2783 2795 2799
mul0 160
law 2801
subst 2787 0 2783 2800 2802
mp 2784 2785 2803
* 143 6
= 2805 1
+ 51 6
* 143 5
+ 2808 143
= 2809 1
+ 53 6
+ 62 5
+ 2812 143
= 2813 1
+ 53 5
s 2815
+ 2812 17
s 2817
= 2818 1
+ 2752 1
s 2820
+ 2753 5
s 2822
= 2823 1
+ 2752 160
+ 2753 6
= 2826 1839
= 1 2750
refl 2734
law 2829
subst 2828 2734 2752 2769 2830
refl 2825
law 2832
subst 2827 2752 2734 2831 2833
= 1 2826
addS 2752 1
law 2836
subst 2835 2825 2821 2837 2833
subst 2824 2825 2778 2834 2838
= 2818 160
+ 2812 1
+ 2646 5
= 2841 2842
+ 2679 5
+ 2844 1
+ 2687 5
= 2845 2846
all 2847
spec 29 52 303
spec 2848 1 2849
spec 2843 5 2850
refl 2816
law 2852
subst 2840 2815 2820 2851 2853
subst 2819 2821 2778 2839 2854
addS 53 5
law 2856
subst 2814 2816 2778 2855 2857
= 2809 1843
refl 2807
law 2860
subst 2859 51 53 303 2861
subst 2810 2811 2778 2858 2862
mulS 6 1
law 2864
subst 2806 2807 2778 2863 2865
intro 2866
gen 2867
mp 2781 2804 2868
gen 2869
mp 56 2776 2870
intro 2871
* 0 160
= 2873 0
imp 49 2874
all 2875
* 0 0
= 2877 0
ind 49
mul0 0
law 2880
mp 2878 2879 2881
* 0 6
= 2883 1
+ 48 0
+ 2742 0
= 2886 1
add0 48
law 2888
subst 2887 48 0 303 2889
mulS 0 1
law 2891
subst 2884 2885 0 2890 2892
intro 2893
gen 2894
mp 2876 2882 2895
mp 50 2872 2896
intro 2897
= 100 25
= 99 17
imp 2899 2900
= 115 8
= 114 5
imp 2902 2903
all 2904
spec 40 17 303
spec 2905 5 2906
spec 2901 1 2907
= 133 1
= 1950 1
spec 14 5 1602
subst 2910 13 8 2911 303
subst 2909 42 8 2912 1993
mp 36 2908 2913
intro 2914
gen 2915
gen 2916
gen 2917
mp 47 2898 2918
intro 2919
+ 17 160
= 2921 1837
imp 2922 37
imp 38 2923
all 2924
= 558 1607
imp 2926 91
ind 38
subst 2556 1607 1 1612 303
subst 534 558 1 2929 1858
intro 2930
mp 2927 2928 2931
= 1945 9
inj 25 8
law 2934
+ 99 6
= 2936 1
subst 2937 1837 9 2722 303
= 1 2936
addS 17 1
law 2940
refl 2921
law 2942
subst 2939 2921 1945 2941 2943
subst 1948 2921 9 2938 2944
mp 2933 2935 2945
mp 36 303 2946
intro 2947
intro 2948
gen 2949
mp 2925 2932 2950
gen 2951
gen 2952
mp 41 2920 2953
intro 2954
+ 99 18
= 2956 1
+ 237 5
= 2958 1
+ 1069 1
+ 623 1
+ 17 100
= 2961 2962
spec 2079 17 2080
spec 2963 1 2964
= 2958 13
spec 1961 5 1962
refl 19
law 2968
subst 2966 18 1069 2967 2969
subst 2959 2960 31 2965 2970
= 1 2958
+ 237 1
+ 99 25
= 2973 2974
spec 664 5 665
spec 2975 1 2976
subst 2972 19 20 2977 2969
subst 2957 19 31 2971 2978
gen 2979
gen 2980
gen 2981
mp 35 2955 2982
intro 2983
+ 17 13
+ 133 17
= 1 2986
spec 664 1 665
spec 2078 5 2988
refl 26
law 2990
subst 2987 26 2985 2989 2991
= 2956 100
refl 20
law 2994
subst 2993 8 13 1101 2995
subst 2957 2985 26 2992 2996
subst 2959 20 26 2997 2977
gen 2998
gen 2999
gen 3000
mp 30 2984 3001
intro 3002
+ 18 160
+ 17 1837
= 3004 3005
imp 21 3006
all 3007
+ 8 0
+ 5 1607
= 3009 3010
ind 21
+ 18 0
= 3013 1
= 18 25
= 1 558
refl 1607
law 3017
subst 3016 1607 1 1612 3018
subst 3015 1 1607 3019 430
add0 8
law 3021
subst 3014 8 3010 3020 3022
mp 3011 3012 3023
+ 237 6
= 3025 1
s 19
s 2958
= 3028 1
s 20
s 2956
= 3031 1
+ 17 9
+ 99 2671
= 3034 100
= 1 1851
subst 3036 1837 9 2722 1914
refl 3033
law 3038
subst 3035 9 1837 3037 3039
= 1 3034
addS 17 8
law 3042
subst 3041 3033 3030 3043 3039
subst 3032 3033 3005 3040 3044
= 3028 160
refl 3027
law 3047
subst 3046 19 20 303 3048
subst 3029 3030 3005 3045 3049
addS 18 1
law 3051
subst 3026 3027 3005 3050 3052
intro 3053
gen 3054
mp 3008 3024 3055
gen 3056
gen 3057
mp 24 3003 3058
intro 3059
+ 160 5
= 1837 3061
imp 14 3062
all 3063
= 1607 2
ind 14
subst 2554 1 2 421 1612
mp 3065 3066 3067
= 2671 1
s 13
+ 6 17
= 1 3071
spec 11 1 303
spec 10 5 3073
refl 3061
law 3075
subst 3072 3061 3070 3074 3076
= 2671 160
refl 9
law 3079
subst 3078 8 13 303 3080
subst 3069 3070 3061 3077 3081
subst 1852 9 3061 3082 2722
intro 3083
gen 3084
mp 3064 3068 3085
gen 3086
mp 16 3060 3087
intro 3088
+ 6 160
s 1837
= 3090 3091
imp 10 3092
all 3093
+ 160 0
= 3095 1608
ind 10
+ 6 0
= 3098 1
subst 1801 1 1607 3019 1826
add0 160
law 3101
subst 3099 160 1608 3100 3102
mp 3096 3097 3103
+ 143 6
= 3105 1
s 7
s 1853
= 3108 1
s 9
s 2671
= 3111 160
refl 3110
law 3113
subst 3112 9 1837 3037 3114
= 3108 160
refl 3107
law 3117
subst 3116 7 9 303 3118
subst 3109 3110 3091 3115 3119
addS 6 1
law 3121
subst 3106 3107 3091 3120 3122
intro 3123
gen 3124
mp 3094 3104 3125
gen 3126
mp 12 3089 3127
intro 3128
+ 0 160
= 3130 160
imp 3 3131
all 3132
+ 0 0
= 3134 0
ind 3
add0 0
law 3137
mp 3135 3136 3138
+ 0 6
= 3140 1
s 2
s 416
= 3143 160
refl 3142
law 3145
subst 3144 2 1 303 3146
addS 0 1
law 3148
subst 3141 3142 160 3147 3149
intro 3150
gen 3151
mp 3133 3139 3152
mp 4 3129 3153"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 12 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((n2 + (n0 * n3)) = ((n1 + n2) + (n0 * n4))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False)) → ((((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n2 + (n0 * n3)) = ((n1 + n2) + (n0 * n4))) → False)) → False) → False)) → False)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (∃ n4 : Nat, ((n2 + (n0 * n3)) = ((n1 + n2) + (n0 * n4))))) → (∃ n3 : Nat, ((n0 * n3) = n1))) ∧ ((∃ n3 : Nat, ((n0 * n3) = n1)) → (∃ n3 : Nat, (∃ n4 : Nat, ((n2 + (n0 * n3)) = ((n1 + n2) + (n0 * n4)))))))))) :=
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
