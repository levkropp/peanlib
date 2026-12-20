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
v n0
+ 0 1
v n1
+ 3 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
s 11
+ 12 1
* 11 3
s 14
= 13 15
imp 16 6
all 17
imp 18 6
* 1 15
+ 20 11
= 0 21
imp 22 6
all 23
imp 24 6
imp 25 6
imp 19 26
imp 27 6
s 0
+ 29 1
= 30 12
imp 31 6
all 32
imp 33 6
s 3
+ 35 1
v n3
* 29 37
s 38
= 36 39
imp 40 6
all 41
imp 42 6
v n4
* 1 39
+ 45 3
= 44 46
imp 47 6
all 48
imp 49 6
imp 50 6
imp 43 51
imp 52 6
v n7
* 3 54
s 55
+ 56 1
s 29
* 58 37
s 59
= 57 60
imp 61 6
all 62
imp 63 6
* 1 60
+ 65 55
= 44 66
imp 67 6
all 68
imp 69 6
imp 70 6
imp 64 71
imp 72 6
imp 53 73
imp 34 74
all 75
all 76
s 44
+ 78 1
s 12
* 80 3
s 81
= 79 82
imp 83 6
all 84
imp 85 6
* 1 82
+ 87 44
= 0 88
imp 89 6
all 90
imp 91 6
imp 92 6
imp 86 93
imp 94 6
imp 95 6
imp 77 96
imp 97 6
imp 98 6
imp 28 99
imp 100 6
imp 101 6
all 102
imp 103 6
imp 104 6
all 105
imp 106 6
* 3 3
+ 108 1
+ 0 44
= 109 110
imp 111 6
all 112
imp 113 6
s 110
+ 115 1
* 35 35
= 116 117
imp 118 6
all 119
imp 120 6
imp 121 6
imp 114 122
imp 123 6
= 1 0
imp 124 125
imp 107 126
all 127
all 128
imp 9 129
all 130
all 131"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
imp 186 89
imp 223 204
all 224
all 225
* 17 17
+ 227 1
= 228 112
imp 229 89
all 230
imp 231 89
* 5 5
+ 233 1
= 234 112
imp 235 89
all 236
imp 237 89
s 112
+ 239 1
* 6 6
= 240 241
imp 242 89
all 243
imp 244 89
imp 245 89
imp 238 246
imp 247 89
imp 248 108
imp 232 249
all 250
all 251
all 252
* 168 168
= 240 254
imp 255 89
all 256
imp 257 89
imp 258 89
imp 232 259
imp 260 89
imp 248 104
imp 261 262
all 263
all 264
all 265
s 127
+ 267 1
v n5
s 269
= 268 270
imp 271 89
all 272
imp 273 89
* 267 5
+ 275 112
= 276 269
* 267 1
+ 278 17
= 279 269
imp 280 204
imp 277 281
imp 274 282
all 283
all 284
all 285
all 286
all 287
all 288
= 169 239
imp 290 89
all 291
imp 292 89
* 239 1
+ 294 17
= 295 127
imp 296 89
all 297
imp 298 89
imp 299 89
imp 293 300
imp 301 89
= 7 239
imp 303 89
all 304
imp 305 89
+ 294 5
= 307 127
imp 308 89
all 309
imp 310 89
imp 311 89
imp 306 312
imp 313 89
imp 314 104
imp 302 315
all 316
all 317
all 318
all 319
* 168 112
s 321
= 7 322
imp 323 89
all 324
imp 325 89
* 1 322
+ 327 5
= 127 328
imp 329 89
all 330
imp 331 89
imp 332 89
imp 326 333
imp 334 89
* 322 1
+ 336 5
= 337 127
imp 338 89
all 339
imp 340 89
imp 341 89
imp 326 342
imp 343 89
imp 335 344
all 345
all 346
all 347
all 348
* 239 127
s 350
= 169 351
imp 352 89
all 353
imp 354 89
* 1 351
+ 356 17
= 269 357
imp 358 89
all 359
imp 360 89
imp 361 89
imp 355 362
imp 363 89
= 7 351
imp 365 89
all 366
imp 367 89
+ 356 5
= 269 369
imp 370 89
all 371
imp 372 89
imp 373 89
imp 368 374
imp 375 89
imp 376 104
imp 364 377
all 378
all 379
all 380
all 381
all 382
s 51
+ 384 1
* 51 5
s 386
= 385 387
imp 388 89
all 389
imp 390 89
* 1 387
+ 392 51
= 17 393
imp 394 89
all 395
imp 396 89
imp 397 89
imp 391 398
imp 399 89
= 169 0
imp 401 89
all 402
imp 403 89
v n6
* 5 405
s 406
+ 407 1
s 168
* 409 112
s 410
= 408 411
imp 412 89
all 413
imp 414 89
* 1 411
+ 416 406
= 127 417
imp 418 89
all 419
imp 420 89
imp 421 89
imp 415 422
imp 423 89
imp 335 424
imp 404 425
all 426
all 427
= 240 387
imp 429 89
all 430
imp 431 89
+ 392 112
= 17 433
imp 434 89
all 435
imp 436 89
imp 437 89
imp 432 438
imp 439 89
imp 440 89
imp 428 441
imp 442 89
imp 443 89
imp 400 444
imp 445 89
imp 446 89
all 447
imp 448 89
imp 449 89
all 450
imp 451 89
= 1 51
imp 452 453
all 454
all 455
+ 51 1
= 457 6
imp 458 89
all 459
imp 460 89
all 461
= 307 17
imp 463 89
all 464
imp 465 89
imp 466 89
imp 306 467
imp 468 89
imp 469 89
all 470
imp 471 89
all 472
all 473
imp 344 335
all 475
all 476
all 477
all 478
imp 335 89
all 480
imp 481 89
all 482
all 483
all 484
s 405
= 169 486
imp 487 89
all 488
imp 489 89
v n7
* 5 491
s 492
+ 493 1
= 494 411
imp 495 89
all 496
imp 497 89
+ 416 492
= 127 499
imp 500 89
all 501
imp 502 89
imp 503 89
imp 498 504
imp 505 89
imp 335 506
imp 490 507
all 508
all 509
s 267
* 511 5
s 512
= 240 513
imp 514 89
all 515
imp 516 89
* 1 513
+ 518 112
= 17 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
imp 526 89
imp 510 527
imp 528 89
imp 529 89
imp 400 530
imp 531 89
imp 532 89
all 533
imp 534 89
imp 535 89
all 536
imp 537 89
= 169 491
imp 539 89
all 540
imp 541 89
v n8
* 5 543
s 544
+ 545 1
= 546 411
imp 547 89
all 548
imp 549 89
+ 416 544
= 127 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 550 556
imp 557 89
imp 335 558
imp 542 559
all 560
all 561
* 270 5
s 563
= 240 564
imp 565 89
all 566
imp 567 89
* 1 564
+ 569 112
= 17 570
imp 571 89
all 572
imp 573 89
imp 574 89
imp 568 575
imp 576 89
imp 577 89
imp 562 578
imp 579 89
imp 580 89
imp 400 581
imp 582 89
imp 583 89
all 584
imp 585 89
imp 586 89
all 587
imp 588 89
* 1 112
= 5 590
imp 591 89
imp 589 592
imp 593 89
imp 594 89
all 595
imp 596 89
imp 538 597
all 598
all 599
all 600
= 268 564
imp 602 89
all 603
imp 604 89
+ 569 127
= 17 606
imp 607 89
all 608
imp 609 89
imp 610 89
imp 605 611
imp 612 89
imp 613 89
imp 562 614
imp 615 89
imp 616 89
imp 400 617
imp 618 89
imp 619 89
all 620
imp 621 89
imp 622 89
all 623
imp 624 89
imp 589 104
imp 625 626
all 627
all 628
all 629
all 630
= 457 17
imp 632 89
all 633
imp 634 89
= 457 5
imp 636 89
all 637
imp 638 89
= 457 69
imp 640 89
all 641
imp 642 89
imp 639 643
imp 635 644
all 645
all 646
* 112 1
= 648 17
imp 649 89
all 650
imp 651 89
= 648 69
imp 653 89
all 654
imp 655 89
imp 652 656
all 657
all 658
all 659
imp 173 108
all 661
all 662
= 25 69
imp 664 89
all 665
imp 666 89
imp 639 667
all 668
all 669
= 8 112
imp 671 89
all 672
imp 673 89
= 59 17
imp 675 89
all 676
imp 677 89
imp 674 678
imp 639 679
all 680
imp 121 89
imp 681 682
imp 683 89
imp 684 89
imp 639 685
imp 686 89
imp 687 89
all 688
imp 689 89
all 690
all 691
imp 639 197
all 693
* 5 233
s 695
= 58 696
imp 697 89
all 698
imp 699 89
imp 639 700
all 701
* 112 17
* 703 59
* 148 70
= 704 705
all 706
all 707
all 708
all 709
= 457 127
imp 711 89
all 712
imp 713 89
= 8 127
imp 715 89
all 716
imp 717 89
= 59 269
imp 719 89
all 720
imp 721 89
imp 718 722
imp 639 723
all 724
= 25 112
imp 726 89
all 727
imp 728 89
* 168 269
s 730
* 731 5
* 239 269
s 733
* 734 1
s 735
= 732 736
imp 737 89
all 738
imp 739 89
imp 740 89
all 741
imp 742 89
imp 219 743
imp 729 744
imp 725 745
imp 714 746
all 747
all 748
all 749
all 750
s 70
* 5 752
+ 753 1
* 17 754
s 755
s 69
* 757 752
= 756 758
all 759
all 760
all 761
= 59 112
imp 763 89
all 764
imp 765 89
imp 204 766
imp 639 767
all 768
= 7 112
imp 770 89
all 771
imp 772 89
* 6 127
s 774
* 775 1
* 351 17
s 777
= 776 778
imp 779 89
all 780
imp 781 89
imp 773 782
all 783
imp 784 89
all 785
imp 786 89
imp 769 787
imp 635 788
all 789
all 790
s 294
+ 703 5
* 792 793
+ 17 794
* 1 793
+ 796 17
* 797 239
+ 798 5
= 795 799
all 800
all 801
all 802
all 803
* 351 1
= 805 5
imp 806 89
all 807
imp 808 89
+ 269 5
= 810 357
imp 811 89
all 812
imp 813 89
imp 814 89
imp 355 815
imp 816 89
imp 809 817
imp 364 818
all 819
all 820
all 821
all 822
all 823
= 457 112
imp 825 89
all 826
imp 827 89
= 59 127
imp 829 89
all 830
imp 831 89
imp 674 832
imp 639 833
all 834
= 5 357
imp 836 89
all 837
imp 838 89
imp 839 89
imp 355 840
imp 841 89
= 169 269
imp 843 89
all 844
imp 845 89
* 168 405
s 847
= 7 848
imp 849 89
all 850
imp 851 89
* 1 848
+ 853 5
= 491 854
imp 855 89
all 856
imp 857 89
imp 858 89
imp 852 859
imp 860 89
= 112 854
imp 862 89
all 863
imp 864 89
imp 865 89
imp 852 866
imp 867 89
imp 861 868
imp 846 869
all 870
all 871
imp 872 89
imp 842 873
imp 874 89
imp 875 89
all 876
imp 877 89
imp 674 878
imp 835 879
imp 828 880
all 881
all 882
all 883
all 884
imp 335 718
all 886
all 887
all 888
all 889
= 128 5
imp 891 89
all 892
imp 893 89
* 168 127
s 895
= 7 896
imp 897 89
all 898
imp 899 89
* 1 896
+ 901 5
= 112 902
imp 903 89
all 904
imp 905 89
imp 906 89
imp 900 907
imp 908 89
imp 861 909
imp 846 910
all 911
all 912
imp 913 89
all 914
imp 915 89
imp 894 916
imp 681 917
imp 639 918
all 919
all 920
all 921
all 922
s 275
= 240 924
imp 925 89
all 926
imp 927 89
* 1 924
+ 929 112
= 17 930
imp 931 89
all 932
imp 933 89
imp 934 89
imp 928 935
imp 936 89
= 169 405
imp 938 89
all 939
imp 940 89
* 168 491
s 942
= 7 943
imp 944 89
all 945
imp 946 89
* 1 943
+ 948 5
= 543 949
imp 950 89
all 951
imp 952 89
imp 953 89
imp 947 954
imp 955 89
imp 956 335
imp 941 957
all 958
all 959
imp 960 89
imp 937 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
all 969
all 970
all 971
all 972
* 168 543
s 974
= 7 975
imp 976 89
all 977
imp 978 89
v n9
* 1 975
+ 981 5
= 980 982
imp 983 89
all 984
imp 985 89
imp 986 89
imp 979 987
imp 988 89
imp 989 861
imp 846 990
all 991
all 992
= 169 112
imp 994 89
all 995
imp 996 89
= 269 902
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 900 1002
imp 1003 89
imp 1004 861
imp 997 1005
imp 993 1006
all 1007
all 1008
all 1009
all 1010
all 1011
all 1012
all 1013
imp 941 507
all 1015
all 1016
imp 937 89
imp 1017 1018
imp 1019 89
imp 1020 89
imp 400 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
* 112 269
s 1030
+ 1031 1
= 1032 513
imp 1033 89
all 1034
imp 1035 89
+ 518 1030
= 17 1037
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 1036 1042
imp 1043 89
imp 1044 89
imp 510 1045
imp 1046 89
imp 1047 89
imp 400 1048
imp 1049 89
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 1029 1056
all 1057
all 1058
all 1059
* 5 269
s 1061
+ 1062 1
= 1063 411
imp 1064 89
all 1065
imp 1066 89
+ 416 1061
= 127 1068
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
imp 1067 1073
imp 1074 89
imp 335 1075
imp 404 1076
all 1077
all 1078
imp 400 89
imp 1079 1080
imp 1081 89
imp 1082 89
imp 400 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
all 1091
= 169 51
imp 1093 89
all 1094
imp 1095 89
imp 1096 1076
all 1097
all 1098
* 384 5
s 1100
= 240 1101
imp 1102 89
all 1103
imp 1104 89
* 1 1101
+ 1106 112
= 17 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1105 1112
imp 1113 89
imp 1114 89
imp 1099 1115
imp 1116 89
imp 1117 89
imp 400 1118
imp 1119 89
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
all 1126
= 169 384
imp 1128 89
all 1129
imp 1130 89
imp 1131 1076
all 1132
all 1133
* 112 112
s 1135
+ 1136 1
s 384
* 1138 5
s 1139
= 1137 1140
imp 1141 89
all 1142
imp 1143 89
* 1 1140
+ 1145 1135
= 17 1146
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
imp 1144 1151
imp 1152 89
imp 1153 89
imp 1134 1154
imp 1155 89
imp 1156 89
imp 400 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
all 1165
+ 5 5
= 25 1167
imp 1168 89
all 1169
imp 1170 89
+ 233 17
= 234 1172
imp 1173 89
all 1174
imp 1175 89
s 1172
+ 1177 1
= 1178 241
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
imp 1171 1185
all 1186
all 1187
+ 1135 1
+ 1135 127
= 1189 1190
imp 1191 89
all 1192
imp 1193 89
s 1190
+ 1195 1
* 239 239
= 1196 1197
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
imp 1194 1202
imp 1203 89
= 234 1190
imp 1205 89
all 1206
imp 1207 89
= 1196 241
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
imp 1208 1213
imp 1214 89
* 127 127
+ 1216 269
= 228 1217
imp 1218 89
all 1219
imp 1220 89
s 1217
+ 1222 1
= 1223 254
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
imp 1221 1228
imp 1229 89
= 234 1217
imp 1231 89
all 1232
imp 1233 89
= 1223 241
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
imp 1234 1239
imp 1240 89
imp 1241 104
imp 1230 1242
* 269 269
+ 1244 405
= 228 1245
imp 1246 89
all 1247
imp 1248 89
s 1245
+ 1250 1
= 1251 254
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
imp 1249 1256
imp 1257 89
= 234 1245
imp 1259 89
all 1260
imp 1261 89
= 1251 241
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
imp 1262 1267
imp 1268 89
imp 1269 104
imp 1258 1270
all 1271
+ 227 112
hyp
spec 265 1273 1274
spec 1272 1 1275
spec 1243 17 1276
+ 5 269
= 228 1278
imp 1279 89
all 1280
imp 1281 89
s 1278
+ 1283 1
= 1284 254
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
imp 1282 1289
imp 1290 89
imp 1131 507
all 1292
all 1293
s 1244
+ 1295 1
= 1296 1140
imp 1297 89
all 1298
imp 1299 89
+ 1145 1244
= 17 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1300 1306
imp 1307 89
imp 1308 89
imp 1294 1309
imp 1310 89
imp 1311 89
imp 400 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
= 268 1140
imp 1321 89
all 1322
imp 1323 89
+ 1145 127
= 17 1325
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
imp 1324 1330
imp 1331 89
imp 1332 89
imp 1294 1333
imp 1334 89
imp 1335 89
imp 400 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
imp 1131 559
all 1345
all 1346
+ 270 1
= 1348 1140
imp 1349 89
all 1350
imp 1351 89
+ 1145 269
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1347 1361
imp 1362 89
imp 1363 89
imp 400 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
= 240 1140
imp 1373 89
all 1374
imp 1375 89
+ 1145 112
= 17 1377
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
imp 1376 1382
imp 1383 89
imp 1384 89
imp 1347 1385
imp 1386 89
imp 1387 89
imp 400 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
= 17 1
imp 1396 1397
imp 1372 1398
* 5 980
s 1400
+ 1401 1
= 1402 411
imp 1403 89
all 1404
imp 1405 89
+ 416 1400
= 127 1407
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 1406 1412
imp 1413 89
imp 335 1414
imp 1131 1415
all 1416
all 1417
imp 1418 1333
imp 1419 89
imp 1420 89
imp 400 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 1418 1385
imp 1430 89
imp 1431 89
imp 400 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
imp 1440 104
imp 1429 1441
all 1442
v n10
* 5 1444
s 1445
+ 1446 1
= 1447 411
imp 1448 89
all 1449
imp 1450 89
+ 416 1445
= 127 1452
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
imp 1451 1457
imp 1458 89
imp 335 1459
imp 542 1460
all 1461
all 1462
imp 1463 614
imp 1464 89
imp 1465 89
imp 400 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
imp 1463 578
imp 1475 89
imp 1476 89
imp 400 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 1485 104
imp 1474 1486
all 1487
all 1488
spec 630 17 1274
spec 1489 384 1490
spec 1443 5 1491
spec 1399 227 1492
mp 1344 1493 1274
spec 1165 17 1274
mp 1320 1494 1495
subst 1291 5 227 1496 1274
mp 1215 1277 1497
+ 112 112
= 128 1499
imp 1500 89
all 1501
imp 1502 89
+ 269 1
= 1504 1167
imp 1505 89
all 1506
imp 1507 89
+ 233 269
= 234 1509
imp 1510 89
all 1511
imp 1512 89
s 1509
+ 1514 1
= 1515 241
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
imp 1513 1520
imp 1521 89
imp 1508 1522
spec 1187 112 1274
spec 1523 17 1524
mp 1503 1525 1274
mp 1204 1498 1526
intro 1527
intro 1528
gen 1529
gen 1530
intro 1531
gen 1532
gen 1533
intro 1534
* 1 1
+ 1536 5
= 1537 1537
spec 1174 5 1274
refl 1537
law 1540
mp 1538 1539 1541
intro 1542
mp 1176 1274 1543
= 1178 1177
imp 1545 89
all 1546
imp 1547 89
s 1273
+ 1549 1
= 1550 1549
imp 1551 89
all 1552
imp 1553 89
= 1550 5
imp 1555 89
all 1556
imp 1557 89
imp 1558 1558
imp 1554 1559
* 193 193
= 1196 17
imp 1562 89
all 1563
imp 1564 89
= 1196 5
imp 1566 89
all 1567
imp 1568 89
imp 108 1569
imp 1565 1570
all 1571
s 1537
spec 125 1573 1274
spec 1572 1573 1574
spec 1560 1561 1575
= 1573 1573
= 1177 1
imp 1578 1558
spec 110 1573 1274
spec 1579 1573 1580
refl 1573
law 1582
mp 1577 1581 1583
mp 1548 1576 1584
+ 233 1167
s 1586
+ 1587 1
= 1588 241
imp 1589 89
all 1590
imp 1591 89
= 1178 1587
imp 1593 89
all 1594
imp 1595 89
+ 17 17
+ 227 1597
s 1598
= 1550 1599
imp 1600 89
all 1601
imp 1602 89
+ 1599 1
= 1604 5
imp 1605 89
all 1606
imp 1607 89
imp 1608 1558
imp 1603 1609
+ 1 1
+ 1536 1611
s 1612
spec 1572 1613 1574
spec 1610 1561 1614
+ 1172 1
= 1616 1586
imp 1617 89
all 1618
imp 1619 89
+ 1273 1
= 1621 5
imp 1622 89
all 1623
imp 1624 89
= 1550 6
imp 1626 89
all 1627
imp 1628 89
imp 1625 1629
spec 175 1537 1274
spec 1630 1612 1631
= 234 233
imp 1633 89
all 1634
imp 1635 89
= 228 227
imp 1637 89
all 1638
imp 1639 89
+ 227 5
= 1621 1641
imp 1642 89
all 1643
imp 1644 89
imp 121 1645
imp 1640 1646
= 1189 1135
imp 1648 89
all 1649
imp 1650 89
+ 1135 17
+ 1652 1
+ 1135 5
= 1653 1654
imp 1655 89
all 1656
imp 1657 89
imp 108 1658
imp 1651 1659
all 1660
+ 1216 1
= 1662 112
imp 1663 89
all 1664
imp 1665 89
+ 1216 17
+ 1667 1
= 1668 135
imp 1669 89
all 1670
imp 1671 89
imp 108 1672
imp 1666 1673
all 1674
all 1675
spec 144 1536 1274
spec 1676 1536 1677
spec 1661 5 1678
spec 1647 1611 1679
spec 92 1536 1274
mp 1636 1680 1681
mp 1171 1682 1274
mp 1620 1632 1683
mp 1596 1615 1684
= 1613 1561
= 1587 1
imp 1687 1608
spec 110 1613 1274
spec 1688 1561 1689
+ 1 1536
+ 1 1691
+ 51 1692
= 1 241
= 241 1
* 457 457
+ 51 5
* 1697 1697
= 1698 1
+ 457 1691
+ 1697 1
+ 51 8
= 1701 1702
all 1703
spec 23 51 1274
spec 1704 1 1705
spec 1703 1691 1706
* 51 457
* 1 457
+ 1708 1709
* 51 1697
* 5 1697
+ 1711 1712
= 1713 1
+ 457 1709
+ 1697 1712
= 1716 1701
= 1712 1
+ 52 1536
* 5 51
+ 1720 233
+ 1 233
= 1721 1722
spec 53 1 1274
refl 1719
law 1725
subst 1723 52 1 1724 1726
* 5 457
+ 1720 59
= 1728 1729
spec 74 1 1274
spec 73 51 1731
spec 1730 1 1732
subst 1718 1719 1691 1727 1733
refl 1715
law 1735
subst 1717 1709 1691 1734 1736
+ 1 1712
= 1713 1738
= 1711 1
* 51 51
+ 1741 55
+ 1741 386
= 1743 1
+ 51 55
+ 51 386
= 1746 457
spec 56 1 1274
refl 1745
law 1749
subst 1747 55 1 1748 1750
+ 1 386
= 1743 1752
spec 56 51 1274
refl 1742
law 1755
subst 1753 1741 51 1754 1756
subst 1744 1745 457 1751 1757
= 1708 1742
* 51 8
+ 386 55
= 1760 1761
all 1762
spec 74 51 1274
spec 1763 51 1764
spec 1759 1 1765
subst 1740 1742 457 1758 1766
refl 1710
law 1768
subst 1739 1708 457 1767 1769
subst 1714 1715 1700 1737 1770
* 1697 1
+ 55 59
= 1772 1773
all 1774
spec 80 51 1274
spec 1775 1 1776
spec 1774 457 1777
subst 1699 1710 1700 1771 1778
subst 1699 1700 1693 1707 1779
* 457 193
* 1697 6
= 1782 1772
= 6 1
+ 1 51
spec 15 1 1274
spec 14 51 1786
+ 5 51
= 1 1788
= 1788 1
+ 1 0
s 1791
+ 5 0
s 1793
= 1794 193
add0 1
law 1796
refl 1792
law 1798
subst 1795 1791 1 1797 1799
addS 1 0
law 1801
subst 1790 1792 193 1800 1802
refl 1785
law 1804
subst 1789 1785 193 1803 1805
subst 1784 1785 457 1787 1806
refl 1781
law 1808
subst 1783 193 457 1807 1809
* 1 6
= 241 1811
refl 1561
law 1813
subst 1812 193 457 1807 1814
subst 1695 1781 1696 1810 1815
subst 1695 1696 1693 1780 1816
subst 1694 1561 1693 1817 1814
+ 1692 51
+ 5 233
+ 5 1820
+ 1821 51
= 1822 1
+ 51 1691
+ 1 1824
+ 5 457
= 1826 1702
spec 34 1 1274
spec 33 51 1828
spec 1827 1691 1829
+ 1691 51
+ 1 1831
+ 1820 51
+ 5 1833
= 1834 8
= 1833 1
+ 51 1536
+ 1 1837
spec 1827 1536 1829
+ 1536 51
+ 1 1840
+ 233 51
+ 5 1842
= 1843 8
= 234 1722
spec 15 1536 1274
spec 1845 51 1846
refl 1841
law 1848
subst 1844 1840 1837 1847 1849
+ 1820 1
+ 5 234
= 1851 1852
spec 23 1 1274
spec 22 1536 1854
spec 1853 51 1855
subst 1836 1841 1838 1850 1856
subst 1836 1838 1824 1839 1857
refl 1832
law 1859
subst 1835 1831 1824 1858 1860
+ 1821 1
+ 5 1851
= 1862 1863
spec 22 1691 1854
spec 1864 51 1865
subst 1823 1832 1825 1861 1866
subst 1823 1825 1693 1830 1867
s 1692
= 1 1822
+ 1692 0
s 1871
+ 1821 0
s 1873
= 1874 193
add0 1692
law 1876
refl 1872
law 1878
subst 1875 1871 1692 1877 1879
addS 1692 0
law 1881
subst 1823 1872 1869 1880 1882
refl 1819
law 1884
subst 1870 1819 1869 1883 1885
= 1587 193
= 1586 1
+ 1536 1
+ 1 1889
+ 233 5
+ 5 1891
= 1892 8
spec 1845 1 1846
refl 1890
law 1895
subst 1893 1889 1691 1894 1896
+ 233 8
= 1898 1852
+ 227 8
+ 5 228
= 1900 1901
all 1902
spec 34 1536 1274
spec 1903 1 1904
spec 1899 1 1905
subst 1888 1890 1692 1897 1906
refl 1613
law 1908
subst 1887 1612 1692 1907 1909
subst 1687 1869 1819 1886 1910
subst 1687 1819 1693 1868 1911
subst 1687 1693 1561 1818 1912
mp 1686 1690 1913
mp 1592 1685 1914
mp 1182 1585 1915
mp 1182 1544 1916
intro 1917
intro 1918
gen 1919
gen 1920
mp 1188 1535 1921
intro 1922
imp 1096 425
all 1924
all 1925
imp 1926 1115
imp 1927 89
imp 1928 89
imp 400 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1131 425
all 1938
all 1939
* 112 127
s 1941
+ 1942 1
= 1943 1140
imp 1944 89
all 1945
imp 1946 89
+ 1145 1941
= 17 1948
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
imp 1947 1953
imp 1954 89
imp 1955 89
imp 1940 1956
imp 1957 89
imp 1958 89
imp 400 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1937 1967
spec 1059 1 1274
spec 1058 51 1969
spec 1968 1 1970
spec 1126 1 1274
mp 1126 1971 1972
gen 1973
mp 1166 1923 1974
intro 1975
= 1943 1101
imp 1977 89
all 1978
imp 1979 89
+ 1106 1941
= 17 1981
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
imp 1980 1986
imp 1987 89
imp 1988 89
imp 1926 1989
imp 1990 89
imp 1991 89
imp 400 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 452 2000
spec 1058 0 1969
spec 2001 51 2002
spec 1091 1 1274
mp 1091 2003 2004
subst 1937 55 1 1748 2005
gen 2006
mp 1127 1976 2007
intro 2008
= 51 393
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
imp 391 2014
imp 2015 89
= 51 328
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
imp 326 2021
imp 2022 89
* 5 127
s 2024
+ 2025 1
= 2026 411
imp 2027 89
all 2028
imp 2029 89
+ 416 2024
= 51 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2030 2036
imp 2037 89
imp 2023 2038
imp 404 2039
all 2040
all 2041
imp 2016 89
imp 2042 2043
imp 2044 89
imp 2045 89
imp 2016 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
spec 1089 51 1274
s 1741
= 385 2053
imp 2054 89
all 2055
imp 2056 89
* 1 2053
+ 2058 51
= 51 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 2057 2064
imp 2065 89
* 168 51
s 2067
= 7 2068
imp 2069 89
all 2070
imp 2071 89
* 1 2068
+ 2073 5
= 51 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 2072 2079
imp 2080 89
* 5 112
s 2082
+ 2083 1
* 409 51
s 2085
= 2084 2086
imp 2087 89
all 2088
imp 2089 89
* 1 2086
+ 2091 2082
= 51 2092
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
imp 2090 2097
imp 2098 89
imp 2081 2099
imp 404 2100
all 2101
all 2102
imp 2066 89
imp 2103 2104
imp 2105 89
imp 2106 89
imp 2066 2107
imp 2108 89
spec 2049 51 1274
+ 384 0
= 2111 2053
spec 2055 0 1274
= 2111 1
+ 51 51
= 1 2053
= 2053 1
= 1 2115
= 2115 1
+ 51 0
s 2120
= 2121 193
add0 51
law 2123
refl 2121
law 2125
subst 2122 2120 51 2124 2126
addS 51 0
law 2128
subst 2119 2121 384 2127 2129
refl 2115
law 2131
subst 2118 2115 384 2130 2132
= 2053 193
refl 2053
law 2135
subst 2134 1741 51 1754 2136
subst 2117 384 2115 2133 2137
subst 2116 2053 2115 2138 2136
+ 2115 0
add0 2115
law 2141
= 2111 1791
refl 2111
law 2144
subst 2143 384 2115 2133 2145
subst 2114 2140 2115 2142 2146
subst 2114 2115 2053 2139 2147
mp 2112 2113 2148
intro 2149
mp 2057 1274 2150
* 0 2053
+ 2152 51
= 51 2153
spec 2061 0 1274
= 1 2153
= 2153 1
+ 0 51
spec 3 51 1274
= 2153 1785
= 2152 1
* 0 2115
spec 49 2115 1274
= 2152 48
refl 2152
law 2165
subst 2164 2053 2115 2138 2166
subst 2161 2162 0 2163 2167
refl 2153
law 2169
subst 2160 2152 0 2168 2170
subst 2157 2158 51 2159 2171
subst 2156 2153 51 2172 2170
mp 2154 2155 2173
intro 2174
mp 2063 2151 2175
intro 2176
mp 2066 1274 2177
= 169 17
imp 2179 89
all 2180
imp 2181 89
spec 181 5 1274
= 2 17
imp 2184 89
all 2185
imp 2186 89
= 240 0
imp 2188 89
all 2189
imp 2190 89
= 240 5
imp 2192 89
all 2193
imp 2194 89
imp 97 2195
imp 2191 2196
= 268 17
imp 2198 89
all 2199
imp 2200 89
= 268 5
imp 2202 89
all 2203
imp 2204 89
imp 108 2205
imp 2201 2206
all 2207
spec 125 6 1274
spec 2208 0 2209
spec 2197 5 2210
mp 404 2211 1274
spec 97 5 1274
mp 2187 2212 2213
mp 2182 2183 2214
intro 2215
dne 2216
intro 2217
intro 2218
gen 2219
gen 2220
mp 2103 1274 2221
mp 2066 2222 2177
intro 2223
mp 2106 2178 2224
intro 2225
mp 2109 2110 2226
intro 2227
mp 2051 2052 2228
intro 2229
gen 2230
mp 1092 2009 2231
intro 2232
s 491
= 169 2234
imp 2235 89
all 2236
imp 2237 89
imp 2238 559
all 2239
all 2240
* 127 405
s 2242
+ 2243 1
s 270
* 2245 5
s 2246
= 2244 2247
imp 2248 89
all 2249
imp 2250 89
* 1 2247
+ 2252 2242
= 17 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
imp 2251 2258
imp 2259 89
imp 2260 89
imp 2241 2261
imp 2262 89
imp 2263 89
imp 400 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
s 543
= 169 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 1415
all 2278
all 2279
* 269 491
s 2281
+ 2282 1
s 486
* 2284 5
s 2285
= 2283 2286
imp 2287 89
all 2288
imp 2289 89
* 1 2286
+ 2291 2281
= 17 2292
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
imp 2290 2297
imp 2298 89
imp 2299 89
imp 2280 2300
imp 2301 89
imp 2302 89
imp 400 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
= 7 731
imp 2312 89
all 2313
imp 2314 89
* 1 731
+ 2316 5
= 405 2317
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
imp 2315 2322
imp 2323 89
imp 2324 335
imp 2277 2325
all 2326
all 2327
imp 2328 89
imp 2299 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
all 2335
s 2234
* 2337 5
s 2338
= 240 2339
imp 2340 89
all 2341
imp 2342 89
* 1 2339
+ 2344 112
= 17 2345
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
imp 2343 2350
imp 2351 89
s 980
= 169 2353
imp 2354 89
all 2355
imp 2356 89
imp 861 335
imp 2357 2358
all 2359
all 2360
imp 2361 89
imp 2352 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
* 17 127
= 980 949
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
imp 947 2376
imp 2377 89
imp 2378 335
imp 941 2379
all 2380
all 2381
imp 2382 89
imp 937 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
all 2391
all 2392
spec 972 5 1274
spec 2393 1 2394
spec 970 239 2395
spec 2370 2371 2396
imp 2357 1460
all 2398
all 2399
* 405 543
s 2401
+ 2402 1
= 2403 2339
imp 2404 89
all 2405
imp 2406 89
+ 2344 2401
= 17 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
imp 2407 2413
imp 2414 89
imp 2415 89
imp 2400 2416
imp 2417 89
imp 2418 89
imp 400 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
s 1444
= 169 2428
imp 2429 89
all 2430
imp 2431 89
v n11
* 5 2433
s 2434
+ 2435 1
= 2436 411
imp 2437 89
all 2438
imp 2439 89
+ 416 2434
= 127 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 2440 2446
imp 2447 89
imp 335 2448
imp 2432 2449
all 2450
all 2451
* 491 980
s 2453
+ 2454 1
s 2273
* 2456 5
s 2457
= 2455 2458
imp 2459 89
all 2460
imp 2461 89
* 1 2458
+ 2463 2453
= 17 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
imp 2462 2469
imp 2470 89
imp 2471 89
imp 2452 2472
imp 2473 89
imp 2474 89
imp 400 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
= 112 393
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
imp 391 2488
imp 2489 89
= 269 328
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
imp 326 2495
imp 2496 89
= 269 1452
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
imp 1451 2502
imp 2503 89
imp 2497 2504
imp 2357 2505
all 2506
all 2507
= 112 2408
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
imp 2407 2513
imp 2514 89
imp 2515 89
imp 2508 2516
imp 2517 89
imp 2518 89
imp 2490 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
spec 2481 5 1274
spec 2522 1 1274
* 51 112
s 2527
= 385 2528
imp 2529 89
all 2530
imp 2531 89
* 1 2528
+ 2533 51
= 127 2534
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
imp 2532 2539
imp 2540 89
= 457 486
imp 2542 89
all 2543
imp 2544 89
= 457 2234
imp 2546 89
all 2547
imp 2548 89
* 51 127
s 2550
= 7 2551
imp 2552 89
all 2553
imp 2554 89
* 1 2551
+ 2556 5
= 269 2557
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
imp 2555 2562
imp 2563 89
* 51 17
s 2565
= 7 2566
imp 2567 89
all 2568
imp 2569 89
* 1 2566
+ 2571 5
= 112 2572
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
imp 2570 2577
imp 2578 89
imp 2564 2579
imp 2549 2580
spec 2327 0 1274
spec 2581 51 2582
spec 461 269 1274
mp 2545 2583 2584
mp 2541 2585 1274
mp 400 1274 2586
= 5 491
imp 2588 89
= 169 543
imp 2590 89
all 2591
imp 2592 89
* 409 269
s 2594
= 1402 2595
imp 2596 89
all 2597
imp 2598 89
* 1 2595
+ 2600 1400
= 405 2601
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
imp 2599 2606
imp 2607 89
+ 409 1
= 2609 2273
imp 2610 89
all 2611
imp 2612 89
s 239
+ 2614 1
= 2615 2353
imp 2616 89
all 2617
imp 2618 89
* 2614 405
s 2620
= 7 2621
imp 2622 89
all 2623
imp 2624 89
* 1 2621
+ 2626 5
= 491 2627
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
imp 2625 2632
imp 2633 89
* 2614 127
s 2635
= 7 2636
imp 2637 89
all 2638
imp 2639 89
* 1 2636
+ 2641 5
= 269 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 2640 2647
imp 2648 89
imp 2634 2649
imp 2619 2650
* 1 543
imp 956 2324
imp 2432 2653
all 2654
spec 2655 6 1274
spec 2651 2652 2656
= 2615 6
imp 2658 89
all 2659
imp 2660 89
imp 2195 2661
spec 175 6 1274
spec 2662 491 2663
mp 2593 2664 1274
mp 2613 2657 2665
= 240 980
imp 2667 89
all 2668
imp 2669 89
* 239 405
s 2671
= 7 2672
imp 2673 89
all 2674
imp 2675 89
* 1 2672
+ 2677 5
= 491 2678
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
imp 2676 2683
imp 2684 89
= 1447 2621
imp 2686 89
all 2687
imp 2688 89
+ 2626 1445
= 491 2690
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
imp 2689 2695
imp 2696 89
imp 2685 2697
imp 2670 2698
= 169 1444
imp 2700 89
all 2701
imp 2702 89
* 409 491
s 2704
= 2436 2705
imp 2706 89
all 2707
imp 2708 89
* 1 2705
+ 2710 2434
= 543 2711
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
imp 2709 2716
imp 2717 89
imp 956 2718
imp 2703 2719
all 2720
spec 2721 5 1274
spec 2699 1 2722
mp 2593 2723 1274
all 2655
s 2433
= 169 2726
imp 2727 89
all 2728
imp 2729 89
imp 2730 990
all 2731
all 2732
= 240 2353
imp 2734 89
all 2735
imp 2736 89
imp 376 2685
imp 2737 2738
imp 2733 2739
v n12
s 2741
= 169 2742
imp 2743 89
all 2744
imp 2745 89
* 168 980
s 2747
= 7 2748
imp 2749 89
all 2750
imp 2751 89
* 1 2748
+ 2753 5
= 1444 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
imp 2752 2759
imp 2760 89
imp 2761 956
imp 2746 2762
all 2763
all 2764
imp 2324 956
imp 2432 2766
imp 2765 2767
all 2768
* 168 1444
s 2770
= 7 2771
imp 2772 89
all 2773
imp 2774 89
* 1 2771
+ 2776 5
= 2433 2777
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
imp 2775 2782
imp 2783 89
imp 2784 989
imp 846 2785
all 2786
all 2787
imp 861 989
imp 997 2789
imp 2788 2790
all 2791
all 2792
* 168 2433
s 2794
= 7 2795
imp 2796 89
all 2797
imp 2798 89
* 1 2795
+ 2800 5
= 2741 2801
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
imp 2799 2806
imp 2807 89
= 1444 854
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 852 2813
imp 2814 89
imp 2808 2815
imp 846 2816
all 2817
all 2818
= 543 902
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
imp 900 2824
imp 2825 89
imp 2826 2761
imp 997 2827
imp 2819 2828
all 2829
all 2830
all 2831
* 168 2741
s 2833
= 7 2834
imp 2835 89
all 2836
imp 2837 89
v n13
* 1 2834
+ 2840 5
= 2839 2841
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 2838 2846
imp 2847 89
imp 2848 861
imp 846 2849
all 2850
all 2851
imp 1004 2784
imp 997 2853
imp 2852 2854
all 2855
all 2856
all 2857
all 2858
v n14
= 2860 982
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
imp 979 2865
imp 2866 89
imp 2867 861
imp 846 2868
all 2869
all 2870
= 2741 854
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
imp 852 2876
imp 2877 89
imp 1004 2878
imp 997 2879
imp 2871 2880
all 2881
all 2882
all 2883
all 2884
all 2885
spec 1013 269 1274
spec 2886 127 2887
spec 2859 112 2888
spec 2832 17 2889
spec 2793 2234 2890
spec 2769 5 2891
spec 2740 1 2892
mp 2725 2893 1274
mp 2277 2894 1274
mp 335 2895 1274
mp 2324 2724 2896
mp 2608 2666 2897
intro 2898
= 25 543
imp 2900 89
all 2901
imp 2902 89
imp 1397 89
imp 2904 2195
imp 121 2905
spec 210 5 1274
spec 2906 491 2907
= 240 6
imp 2909 89
all 2910
imp 2911 89
imp 2912 121
spec 662 5 1274
spec 2913 491 2914
mp 2277 2915 1274
mp 2903 2908 2916
mp 2589 2917 1274
mp 2593 2899 2918
mp 1414 1274 2919
intro 2920
* 17 1444
s 2922
+ 2923 1
s 6
* 2925 127
s 2926
= 2924 2927
imp 2928 89
all 2929
imp 2930 89
* 1 2927
+ 2932 2922
= 269 2933
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
imp 2931 2938
imp 2939 89
= 1 17
refl 5
law 2942
subst 2941 5 491 1274 2943
s 2353
* 2945 127
s 2946
= 1447 2947
imp 2948 89
all 2949
imp 2950 89
* 1 2947
+ 2952 1445
= 269 2953
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
imp 2951 2958
imp 2959 89
* 2273 112
s 2961
= 7 2962
imp 2963 89
all 2964
imp 2965 89
* 1 2962
+ 2967 5
= 127 2968
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
imp 2966 2973
imp 2974 89
+ 2234 1
= 2976 2962
imp 2977 89
all 2978
imp 2979 89
+ 2967 491
= 127 2981
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 2980 2986
imp 2987 89
+ 2273 1
* 2353 127
s 2990
= 2989 2991
imp 2992 89
all 2993
imp 2994 89
* 1 2991
+ 2996 543
= 269 2997
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
imp 2995 3002
imp 3003 89
= 7 2991
imp 3005 89
all 3006
imp 3007 89
+ 2996 5
= 269 3009
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
imp 3008 3014
imp 3015 89
= 491 1
imp 3016 3017
imp 3004 3018
* 2428 269
s 3020
= 169 3021
imp 3022 89
all 3023
imp 3024 89
* 1 3021
+ 3026 17
= 405 3027
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
imp 3025 3032
imp 3033 89
= 7 3021
imp 3035 89
all 3036
imp 3037 89
+ 3026 5
= 405 3039
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
imp 3038 3044
imp 3045 89
imp 3046 104
imp 3034 3047
all 3048
= 169 2672
imp 3050 89
all 3051
imp 3052 89
+ 2677 17
= 491 3054
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
imp 3053 3059
imp 3060 89
imp 2685 104
imp 3061 3062
all 3063
all 3064
= 543 357
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
imp 355 3070
imp 3071 89
= 543 369
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
imp 368 3077
imp 3078 89
imp 3079 104
imp 3072 3080
all 3081
all 3082
all 3083
spec 382 112 1274
spec 3084 17 3085
spec 3065 491 3086
spec 3049 405 3087
spec 3019 1 3088
* 2273 269
s 3090
= 2976 3091
imp 3092 89
all 3093
imp 3094 89
* 1 3091
+ 3096 491
= 405 3097
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 3095 3102
imp 3103 89
= 2989 2273
imp 3105 89
all 3106
imp 3107 89
+ 2353 1
= 3109 2353
imp 3110 89
all 3111
imp 3112 89
* 2353 405
s 3114
= 7 3115
imp 3116 89
all 3117
imp 3118 89
* 1 3115
+ 3120 5
= 491 3121
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
imp 3119 3126
imp 3127 89
imp 3128 3016
imp 3113 3129
spec 2655 491 1274
spec 3130 405 3131
spec 92 2234 1274
mp 3108 3132 3133
mp 3104 3134 1274
mp 2988 3089 3135
= 169 775
imp 3137 89
all 3138
imp 3139 89
* 1 775
+ 3141 17
= 269 3142
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
imp 3140 3147
imp 3148 89
subst 3149 5 491 1274 1274
mp 2975 3136 3150
subst 2960 405 1 3151 1274
subst 2940 491 5 2944 3152
mp 1414 1274 3153
intro 3154
mp 2589 2921 3155
intro 3156
dne 3157
intro 3158
intro 3159
gen 3160
gen 3161
mp 2280 1274 3162
mp 2299 3163 1274
intro 3164
mp 2302 2587 3165
intro 3166
mp 2305 2526 3167
intro 3168
mp 2524 2525 3169
intro 3170
intro 3171
mp 2328 1274 1274
intro 3173
intro 3174
mp 2330 1274 3175
intro 3176
dne 3177
mp 2328 3172 3178
intro 3179
mp 2299 1274 1274
intro 3181
intro 3182
mp 2330 1274 3183
intro 3184
dne 3185
mp 2299 3180 3186
intro 3187
mp 2331 3188 1274
mp 2483 1274 3189
intro 3190
gen 3191
mp 2333 1274 3192
intro 3193
dne 3194
mp 2427 1274 3195
intro 3196
gen 3197
mp 2336 2397 3198
intro 3199
dne 3200
intro 3201
mp 937 1274 1274
intro 3203
intro 3204
mp 1019 1274 3205
intro 3206
dne 3207
mp 937 3202 3208
intro 3209
mp 1017 1274 1274
intro 3211
intro 3212
mp 1019 1274 3213
intro 3214
dne 3215
mp 1017 3210 3216
intro 3217
mp 1020 1274 1274
intro 3219
intro 3220
mp 1022 1274 3221
intro 3222
dne 3223
mp 1020 3218 3224
intro 3225
mp 400 1274 1274
intro 3227
intro 3228
mp 1022 1274 3229
intro 3230
dne 3231
mp 400 3226 3232
intro 3233
mp 1023 3234 1274
mp 2311 1274 3235
intro 3236
gen 3237
mp 1025 1274 3238
intro 3239
dne 3240
mp 2272 1274 3241
intro 3242
gen 3243
mp 1028 1274 3244
intro 3245
dne 3246
intro 3247
gen 3248
gen 3249
gen 3250
mp 1060 2233 3251
intro 3252
* 239 491
s 3254
= 7 3255
imp 3256 89
all 3257
imp 3258 89
* 1 3255
+ 3260 5
= 543 3261
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
imp 3259 3266
imp 3267 89
imp 3268 89
all 3269
imp 989 89
all 3271
imp 3272 89
= 1444 328
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
imp 326 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
all 3283
spec 484 405 1274
spec 3284 269 3285
spec 3273 5 3286
= 169 3255
imp 3288 89
all 3289
imp 3290 89
+ 3260 17
= 543 3292
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
imp 3291 3297
imp 3298 89
* 267 543
s 3300
= 7 3301
imp 3302 89
all 3303
imp 3304 89
* 1 3301
+ 3306 5
= 980 3307
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
imp 3305 3312
imp 3313 89
= 169 734
imp 3315 89
all 3316
imp 3317 89
* 1 734
+ 3319 17
= 405 3320
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
imp 3318 3325
imp 3326 89
= 7 734
imp 3328 89
all 3329
imp 3330 89
+ 3319 5
= 405 3332
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
imp 3331 3337
imp 3338 89
* 267 405
s 3340
= 169 3341
imp 3342 89
all 3343
imp 3344 89
* 1 3341
+ 3346 17
= 491 3347
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
imp 3345 3352
imp 3353 89
= 7 3341
imp 3355 89
all 3356
imp 3357 89
+ 3346 5
= 491 3359
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
imp 3358 3364
imp 3365 89
imp 3366 104
imp 3354 3367
* 270 491
s 3369
= 169 3370
imp 3371 89
all 3372
imp 3373 89
* 1 3370
+ 3375 17
= 543 3376
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 3374 3381
imp 3382 89
= 7 3370
imp 3384 89
all 3385
imp 3386 89
+ 3375 5
= 543 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 3387 3393
imp 3394 89
imp 3395 104
imp 3383 3396
all 3397
* 239 543
s 3399
= 169 3400
imp 3401 89
all 3402
imp 3403 89
* 1 3400
+ 3405 17
= 980 3406
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
imp 3404 3411
imp 3412 89
= 7 3400
imp 3414 89
all 3415
imp 3416 89
+ 3405 5
= 980 3418
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
imp 3417 3423
imp 3424 89
imp 3425 104
imp 3413 3426
all 3427
all 3428
= 1444 357
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
imp 355 3434
imp 3435 89
= 1444 369
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
imp 368 3441
imp 3442 89
imp 3443 104
imp 3436 3444
all 3445
all 3446
all 3447
spec 382 269 1274
spec 3448 127 3449
spec 3429 17 3450
spec 3398 1 3451
spec 3368 5 3452
= 240 127
imp 3454 89
all 3455
imp 3456 89
= 268 269
imp 3458 89
all 3459
imp 3460 89
imp 3314 3366
imp 3461 3462
imp 941 2762
all 3464
spec 3465 17 1274
spec 3463 1 3466
mp 3457 3467 1274
mp 3268 3468 1274
mp 3339 3453 3469
mp 3327 3470 1274
subst 3314 1 5 3471 1274
mp 3299 1274 3472
intro 3473
gen 3474
mp 3270 3287 3475
intro 3476
dne 3477
intro 3478
intro 3479
intro 3480
gen 3481
gen 3482
gen 3483
gen 3484
gen 3485
gen 3486
gen 3487
mp 1014 3253 3488
intro 3489
imp 718 678
imp 639 3491
all 3492
+ 269 17
+ 3494 1
= 3495 5
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
imp 3493 3500
imp 3501 89
imp 3502 89
imp 639 3503
imp 3504 89
imp 3505 89
all 3506
+ 405 112
+ 3508 1
= 3509 5
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
imp 681 3514
imp 3515 89
imp 3516 89
imp 639 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
spec 691 113 1274
spec 3522 5 3523
imp 989 335
imp 542 3525
all 3526
all 3527
imp 3528 89
imp 613 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 956 909
imp 941 3538
all 3539
all 3540
imp 3541 89
all 3542
= 1504 5
imp 3544 89
all 3545
imp 3546 89
= 8 269
imp 3548 89
all 3549
imp 3550 89
imp 3551 678
imp 639 3552
all 3553
+ 405 1
= 3555 5
imp 3556 89
all 3557
imp 3558 89
imp 989 909
imp 542 3560
all 3561
all 3562
imp 3563 89
all 3564
imp 3565 89
imp 3559 3566
imp 3554 3567
imp 639 3568
+ 491 1
= 3570 5
imp 3571 89
all 3572
imp 3573 89
imp 2761 909
imp 846 3575
all 3576
all 3577
imp 3578 89
all 3579
imp 3580 89
imp 3574 3581
imp 681 3582
imp 639 3583
all 3584
+ 543 1
= 3586 5
imp 3587 89
all 3588
imp 3589 89
= 2433 854
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
imp 852 3595
imp 3596 89
imp 3597 909
imp 846 3598
all 3599
all 3600
imp 3601 89
all 3602
imp 3603 89
imp 3590 3604
imp 681 3605
imp 639 3606
all 3607
all 3608
spec 922 127 1274
spec 3609 112 3610
spec 3585 17 3611
spec 3569 1 3612
mp 639 3613 1274
mp 3493 3614 1274
= 1504 3494
imp 3616 89
all 3617
imp 3618 89
= 3555 3508
imp 3620 89
all 3621
imp 3622 89
imp 3513 3559
imp 3623 3624
= 3570 17
imp 3626 89
all 3627
imp 3628 89
imp 108 3574
imp 3629 3630
all 3631
+ 127 5
spec 125 127 1274
spec 3632 3633 3634
spec 3625 1 3635
= 3633 3633
spec 3617 5 1274
refl 3633
law 3639
mp 3637 3638 3640
intro 3641
mp 3619 3636 3642
mp 3499 3643 1274
mp 3547 3615 3644
* 486 5
s 3646
= 1348 3647
imp 3648 89
all 3649
imp 3650 89
* 1 3647
+ 3652 269
= 17 3653
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
imp 3651 3658
imp 3659 89
imp 2761 335
imp 2593 3661
all 3662
all 3663
imp 3664 89
imp 3660 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
* 270 112
s 3674
= 268 3675
imp 3676 89
all 3677
imp 3678 89
* 1 3675
+ 3680 127
= 5 3681
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 3679 3686
imp 3687 89
= 127 2317
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
imp 2315 3693
imp 3694 89
= 112 2317
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
imp 2315 3700
imp 3701 89
imp 3695 3702
imp 542 3703
all 3704
all 3705
imp 3706 89
imp 3688 3707
imp 3708 89
imp 3709 89
all 3710
imp 3551 766
imp 639 3712
all 3713
= 8 405
imp 3715 89
all 3716
imp 3717 89
imp 3718 832
imp 639 3719
all 3720
* 486 127
s 3722
= 169 3723
imp 3724 89
all 3725
imp 3726 89
* 1 3723
+ 3728 17
= 5 3729
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
imp 3727 3734
imp 3735 89
= 269 854
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 852 3741
imp 3742 89
imp 3743 868
imp 2593 3744
all 3745
all 3746
imp 3747 89
imp 3736 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 674 3753
imp 3721 3754
imp 828 3755
imp 674 722
imp 639 3757
all 3758
= 5 3320
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
imp 3318 3764
imp 3765 89
= 405 949
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
imp 947 3771
imp 3772 89
= 112 949
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 947 3778
imp 3779 89
imp 3773 3780
imp 846 3781
all 3782
all 3783
imp 3784 89
imp 3766 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 718 3790
imp 3759 3791
imp 714 3792
all 3793
spec 884 1 1274
spec 883 5 3795
spec 3794 112 3796
spec 3756 17 3797
mp 635 3798 1274
mp 3714 3799 1274
= 3509 17
imp 3801 89
all 3802
imp 3803 89
= 113 3508
imp 3805 89
all 3806
imp 3807 89
+ 491 127
= 128 3809
imp 3810 89
all 3811
imp 3812 89
+ 3809 1
= 3814 5
imp 3815 89
all 3816
imp 3817 89
imp 3818 894
imp 3813 3819
= 1504 17
imp 3821 89
all 3822
imp 3823 89
imp 108 3547
imp 3824 3825
all 3826
spec 125 17 1274
spec 3827 3494 3828
spec 3820 5 3829
+ 17 269
= 3831 3494
spec 3806 269 1274
+ 1 112
= 113 3834
spec 15 17 1274
spec 3835 269 3836
mp 3832 3833 3837
intro 3838
mp 3808 3830 3839
mp 3804 3840 1274
mp 117 3800 3841
+ 486 1
* 2234 5
s 3844
= 3843 3845
imp 3846 89
all 3847
imp 3848 89
* 1 3845
+ 3850 405
= 17 3851
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
imp 3849 3856
imp 3857 89
= 169 980
imp 3859 89
all 3860
imp 3861 89
imp 2784 335
imp 3862 3863
all 3864
all 3865
imp 3866 89
imp 3858 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
spec 3873 1 1274
imp 989 3702
imp 542 3877
all 3878
all 3879
imp 3880 89
imp 3688 3881
imp 3882 89
spec 3668 17 1274
mp 3688 1274 1274
= 240 543
imp 3886 89
all 3887
imp 3888 89
= 269 2678
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
imp 2676 3894
imp 3895 89
= 127 2678
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
imp 2676 3901
imp 3902 89
imp 3896 3903
imp 3889 3904
= 269 949
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
imp 947 3910
imp 3911 89
imp 3773 3912
imp 3862 3913
all 3914
spec 3915 5 1274
spec 3905 1 3916
mp 542 3917 1274
* 239 980
s 3919
= 7 3920
imp 3921 89
all 3922
imp 3923 89
* 1 3920
+ 3925 5
= 1444 3926
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
imp 3924 3931
imp 3932 89
imp 3933 3896
imp 3889 3934
imp 2784 3773
imp 3862 3936
all 3937
spec 3938 5 1274
spec 3935 1 3939
mp 542 3940 1274
mp 989 3941 1274
mp 3695 3918 3942
intro 3943
intro 3944
gen 3945
gen 3946
mp 3880 3885 3947
intro 3948
mp 3883 3884 3949
intro 3950
mp 3670 3876 3951
intro 3952
intro 3953
mp 3706 1274 1274
intro 3955
intro 3956
mp 3708 1274 3957
intro 3958
dne 3959
mp 3706 3954 3960
intro 3961
intro 3885
intro 3963
mp 3708 1274 3964
intro 3965
dne 3966
mp 3688 3962 3967
intro 3968
mp 3709 3969 1274
mp 3875 1274 3970
intro 3971
gen 3972
mp 3711 3842 3973
intro 3974
dne 3975
mp 3673 1274 3976
intro 3977
gen 3978
mp 3543 3645 3979
intro 3980
dne 3981
intro 3982
mp 3499 1274 1274
intro 3984
intro 3985
mp 3501 1274 3986
intro 3987
dne 3988
mp 3499 3983 3989
intro 3990
mp 3493 1274 1274
intro 3992
intro 3993
mp 3501 1274 3994
intro 3995
dne 3996
mp 3493 3991 3997
intro 3998
mp 3502 1274 1274
intro 4000
intro 4001
mp 3504 1274 4002
intro 4003
dne 4004
mp 3502 3999 4005
intro 4006
mp 639 1274 1274
intro 4008
intro 4009
mp 3504 1274 4010
intro 4011
dne 4012
mp 639 4007 4013
intro 4014
mp 3505 4015 1274
mp 3537 1274 4016
intro 4017
gen 4018
mp 3507 3524 4019
intro 4020
dne 4021
gen 4022
gen 4023
gen 4024
gen 4025
mp 973 3490 4026
intro 4027
= 169 127
imp 4029 89
all 4030
imp 4031 89
imp 956 3702
imp 4032 4033
all 4034
all 4035
imp 4036 89
all 4037
imp 4038 89
imp 674 4039
all 4040
= 25 17
imp 4042 89
all 4043
imp 4044 89
spec 4040 5 1274
spec 92 5 1274
mp 4045 4046 4047
intro 4048
= 169 267
imp 4050 89
all 4051
imp 4052 89
imp 4053 4033
all 4054
all 4055
imp 4056 89
all 4057
imp 4058 89
imp 773 4059
imp 4040 4060
all 4061
imp 404 910
all 4063
all 4064
imp 4065 89
all 4066
imp 4067 89
imp 2187 4068
ind 4040
= 0 328
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
imp 326 4075
imp 4076 89
imp 2324 4077
imp 404 4078
all 4079
all 4080
spec 4066 0 1274
mp 4081 4082 2221
intro 4083
intro 4084
mp 4069 4070 4085
mp 674 1274 1274
= 169 270
imp 4088 89
all 4089
imp 4090 89
imp 989 868
imp 4091 4092
all 4093
all 4094
imp 4095 89
all 4096
imp 4097 89
imp 2685 89
all 4099
imp 956 89
all 4101
imp 4102 89
= 980 328
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
imp 326 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
all 4113
spec 484 269 1274
spec 4114 127 4115
spec 4103 5 4116
imp 2761 3780
imp 490 4118
all 4119
all 4120
imp 4121 89
all 4122
imp 4123 89
* 267 269
s 4125
= 169 4126
imp 4127 89
all 4128
imp 4129 89
* 1 4126
+ 4131 17
= 5 4132
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
imp 4130 4137
imp 4138 89
imp 3912 3780
imp 941 4140
all 4141
all 4142
imp 4143 89
imp 4139 4144
imp 4145 89
imp 4146 89
all 4147
= 457 269
imp 4149 89
all 4150
imp 4151 89
= 59 405
imp 4153 89
all 4154
imp 4155 89
imp 3551 4156
imp 639 4157
all 4158
* 270 405
s 4160
= 169 4161
imp 4162 89
all 4163
imp 4164 89
* 1 4161
+ 4166 17
= 5 4167
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
imp 4165 4172
imp 4173 89
= 405 982
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
imp 979 4179
imp 4180 89
= 112 982
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
imp 979 4186
imp 4187 89
imp 4181 4188
imp 542 4189
all 4190
all 4191
imp 4192 89
imp 4174 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 3551 4198
imp 4159 4199
imp 4152 4200
= 457 405
imp 4202 89
all 4203
imp 4204 89
= 59 491
imp 4206 89
all 4207
imp 4208 89
imp 674 4209
imp 639 4210
all 4211
= 5 3292
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
imp 3291 4217
imp 4218 89
= 491 2754
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 2752 4224
imp 4225 89
= 112 2754
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
imp 2752 4231
imp 4232 89
imp 4226 4233
imp 846 4234
all 4235
all 4236
imp 4237 89
imp 4219 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 3718 4243
imp 4212 4244
imp 4205 4245
all 4246
= 543 854
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 852 4252
imp 4253 89
imp 4254 868
imp 846 4255
all 4256
all 4257
imp 4258 89
imp 842 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 674 4264
imp 835 4265
imp 828 4266
all 4267
all 4268
spec 884 5 1274
spec 4269 112 4270
spec 4247 17 4271
spec 4201 1 4272
mp 714 4273 1274
= 8 491
imp 4275 89
all 4276
imp 4277 89
imp 4278 4156
imp 639 4279
spec 4280 1 1274
mp 639 4281 1274
= 128 405
imp 4283 89
all 4284
imp 4285 89
= 25 269
imp 4287 89
all 4288
imp 4289 89
imp 3547 108
imp 4290 4291
spec 125 1 1274
spec 124 112 4293
spec 4292 269 4294
mp 718 4295 1274
mp 4286 4296 1274
mp 3718 4282 4297
intro 4298
intro 4299
gen 4300
mp 725 4274 4301
= 3570 127
imp 4303 89
all 4304
imp 4305 89
imp 3590 108
imp 2903 4307
spec 124 405 4293
spec 4308 112 4309
* 267 491
s 4311
= 7 4312
imp 4313 89
all 4314
imp 4315 89
* 1 4312
+ 4317 5
= 543 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 4316 4323
imp 4324 89
= 8 543
imp 4326 89
all 4327
imp 4328 89
imp 4325 4329
= 8 980
imp 4331 89
all 4332
imp 4333 89
imp 989 4334
all 4335
= 8 1444
imp 4337 89
all 4338
imp 4339 89
imp 3280 4340
all 4341
all 4342
spec 889 405 1274
spec 4343 269 4344
spec 4336 17 4345
spec 4330 1 4346
mp 2685 4347 1274
mp 4278 4310 4348
mp 4306 4349 1274
mp 718 4302 4350
imp 2784 4188
imp 2238 4352
all 4353
all 4354
imp 4355 89
all 4356
imp 4357 89
spec 4356 1 1274
= 5 269
imp 4360 89
= 240 491
imp 4362 89
all 4363
imp 4364 89
= 405 3418
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
imp 3417 4370
imp 4371 89
= 127 3418
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
imp 3417 4377
imp 4378 89
imp 4372 4379
imp 4365 4380
= 269 2754
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
imp 2752 4386
imp 4387 89
imp 4226 4388
imp 2593 4389
all 4390
spec 4391 5 1274
spec 4381 1 4392
mp 941 4393 1274
* 239 1444
s 4395
= 7 4396
imp 4397 89
all 4398
imp 4399 89
* 1 4396
+ 4401 5
= 2433 4402
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
imp 4400 4407
imp 4408 89
imp 4409 4372
imp 4365 4410
imp 2808 4226
imp 2593 4412
all 4413
spec 4414 5 1274
spec 4411 1 4415
mp 941 4416 1274
mp 2761 4417 1274
mp 3912 4394 4418
intro 4419
= 25 405
imp 4421 89
all 4422
imp 4423 89
spec 2906 269 2907
spec 2913 269 2914
mp 490 4426 1274
mp 4424 4425 4427
mp 4361 4428 1274
mp 941 4420 4429
mp 3780 1274 4430
intro 4431
* 6 543
s 4433
= 169 4434
imp 4435 89
all 4436
imp 4437 89
* 1 4434
+ 4439 17
= 127 4440
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
imp 4438 4445
imp 4446 89
subst 2941 5 269 1274 2943
* 486 980
s 4449
= 7 4450
imp 4451 89
all 4452
imp 4453 89
* 1 4450
+ 4455 5
= 1444 4456
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
imp 4454 4461
imp 4462 89
* 2234 543
s 4464
= 7 4465
imp 4466 89
all 4467
imp 4468 89
* 1 4465
+ 4470 5
= 127 4471
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
imp 4469 4476
imp 4477 89
= 268 4450
imp 4479 89
all 4480
imp 4481 89
+ 4455 127
= 1444 4483
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 4482 4488
imp 4489 89
* 2234 1444
s 4491
= 1348 4492
imp 4493 89
all 4494
imp 4495 89
* 1 4492
+ 4497 269
= 2433 4498
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 4496 4503
imp 4504 89
= 7 4492
imp 4506 89
all 4507
imp 4508 89
+ 4497 5
= 2433 4510
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 4509 4515
imp 4516 89
= 127 1
imp 4517 4518
imp 4505 4519
* 2273 2433
s 4521
= 169 4522
imp 4523 89
all 4524
imp 4525 89
* 1 4522
+ 4527 17
= 2741 4528
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
imp 4526 4533
imp 4534 89
= 7 4522
imp 4536 89
all 4537
imp 4538 89
+ 4527 5
= 2741 4540
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
imp 4539 4545
imp 4546 89
imp 4547 104
imp 4535 4548
all 4549
* 239 2741
s 4551
= 169 4552
imp 4553 89
all 4554
imp 4555 89
* 1 4552
+ 4557 17
= 2839 4558
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 4556 4563
imp 4564 89
= 7 4552
imp 4566 89
all 4567
imp 4568 89
+ 4557 5
= 2839 4570
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
imp 4569 4575
imp 4576 89
imp 4577 104
imp 4565 4578
all 4579
all 4580
= 2860 357
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
imp 355 4586
imp 4587 89
= 2860 369
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
imp 368 4593
imp 4594 89
imp 4595 104
imp 4588 4596
all 4597
all 4598
all 4599
spec 382 980 1274
spec 4600 543 4601
spec 4581 269 4602
spec 4550 112 4603
spec 4520 1 4604
mp 4490 4605 1274
mp 4463 4606 1274
subst 4478 112 1 4607 1274
intro 4608
* 6 1444
s 4610
= 169 4611
imp 4612 89
all 4613
imp 4614 89
* 1 4611
+ 4616 17
= 2433 4617
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
imp 4615 4622
imp 4623 89
= 1 405
refl 269
law 4626
subst 4625 269 5 4448 4627
subst 4624 5 269 4628 1274
mp 4463 4609 4629
subst 4447 269 5 4448 4630
mp 3780 1274 4631
intro 4632
mp 4361 4432 4633
intro 4634
dne 4635
intro 4636
intro 4637
gen 4638
gen 4639
mp 4121 4359 4640
intro 4641
intro 4642
mp 4143 1274 1274
intro 4644
intro 4645
mp 4145 1274 4646
intro 4647
dne 4648
mp 4143 4643 4649
intro 4650
mp 4139 1274 1274
intro 4652
intro 4653
mp 4145 1274 4654
intro 4655
dne 4656
mp 4139 4651 4657
intro 4658
mp 4146 4659 1274
mp 4358 1274 4660
intro 4661
gen 4662
mp 4148 4351 4663
intro 4664
dne 4665
mp 4124 1274 4666
intro 4667
gen 4668
mp 4100 4117 4669
intro 4670
dne 4671
mp 4098 1274 4672
intro 4673
gen 4674
mp 4038 4087 4675
intro 4676
dne 4677
intro 4678
= 25 168
imp 4680 89
all 4681
imp 4682 89
imp 186 108
imp 4683 4684
spec 124 193 4293
spec 4685 17 4686
spec 102 1 1274
mp 102 4687 4688
mp 773 4689 1274
mp 674 4679 4690
intro 4691
intro 4692
gen 4693
mp 4062 4086 4694
mp 4041 4049 4695
intro 4696
intro 4697
intro 4698
gen 4699
gen 4700
gen 4701
gen 4702
mp 923 4028 4703
intro 4704
mp 332 1274 1274
intro 4706
intro 4707
mp 334 1274 4708
intro 4709
dne 4710
+ 5 327
= 4712 127
spec 4288 327 1274
* 5 351
+ 17 4715
= 4716 1
= 1 269
refl 127
law 4719
subst 4718 127 328 1274 4720
= 25 42
spec 15 5 1274
spec 4722 327 4723
subst 4717 328 127 4721 4724
mp 4713 4714 4725
intro 4726
mp 4290 1274 4727
intro 4728
gen 4729
mp 331 4711 4730
intro 4731
dne 4732
intro 4733
gen 4734
gen 4735
gen 4736
gen 4737
mp 890 4705 4738
intro 4739
= 7 127
imp 4741 89
all 4742
imp 4743 89
* 6 269
s 4745
* 4746 1
* 4126 17
s 4748
= 4747 4749
imp 4750 89
all 4751
imp 4752 89
imp 4744 4753
all 4754
imp 4755 89
all 4756
imp 204 722
imp 639 4758
all 4759
* 6 405
s 4761
* 4762 1
* 2672 17
s 4764
= 4763 4765
imp 4766 89
all 4767
imp 4768 89
imp 773 4769
all 4770
imp 4771 89
all 4772
imp 4773 89
imp 4760 4774
imp 714 4775
spec 790 17 1274
spec 4776 5 4777
mp 828 4778 1274
mp 835 4779 1274
= 240 4126
imp 4781 89
all 4782
imp 4783 89
+ 4131 112
= 5 4785
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
imp 4784 4790
imp 4791 89
imp 956 3780
imp 941 4793
all 4794
all 4795
imp 4796 89
imp 4792 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
* 351 5
s 4803
* 350 269
+ 4805 17
* 4804 4806
+ 269 4807
= 4808 357
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 355 4813
imp 4814 89
* 4161 112
s 4816
* 4160 491
+ 4818 127
* 4817 4819
+ 491 4820
= 4821 854
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
imp 852 4826
imp 4827 89
imp 861 4828
imp 846 4829
all 4830
all 4831
imp 4832 89
imp 4815 4833
imp 4834 89
s 336
* 321 127
+ 4837 5
* 4836 4838
+ 127 4839
spec 4800 4840 1274
= 25 350
imp 4842 89
all 4843
imp 4844 89
imp 121 2912
spec 175 5 1274
spec 4846 321 4847
= 128 350
imp 4849 89
all 4850
imp 4851 89
= 25 127
imp 4853 89
all 4854
imp 4855 89
= 113 269
imp 4857 89
all 4858
imp 4859 89
imp 3547 121
imp 4860 4861
= 128 17
imp 4863 89
all 4864
imp 4865 89
imp 108 894
imp 4866 4867
all 4868
spec 125 5 1274
spec 4869 112 4870
spec 4862 321 4871
mp 4856 4872 1274
+ 2550 1
= 4874 350
imp 4875 89
all 4876
imp 4877 89
= 128 2550
imp 4879 89
all 4880
imp 4881 89
* 51 269
= 1504 4883
imp 4884 89
all 4885
imp 4886 89
+ 4883 1
= 4888 5
imp 4889 89
all 4890
imp 4891 89
imp 4892 3547
imp 4887 4893
= 3555 17
imp 4895 89
all 4896
imp 4897 89
imp 108 3559
imp 4898 4899
all 4900
spec 125 112 1274
spec 4901 2527 4902
spec 4894 321 4903
= 112 2527
imp 4518 3547
spec 110 112 1274
spec 4906 2527 4907
= 1 2550
spec 56 112 1274
refl 2527
law 4911
subst 4909 2527 112 4910 4912
mp 4905 4908 4913
mp 4882 4904 4914
= 128 127
imp 4916 89
all 4917
imp 4918 89
= 457 239
imp 4920 89
all 4921
imp 4922 89
= 457 267
imp 4924 89
all 4925
imp 4926 89
= 4888 275
imp 4928 89
all 4929
imp 4930 89
imp 3547 4931
imp 4927 4932
= 457 270
imp 4934 89
all 4935
imp 4936 89
+ 2565 1
= 4938 563
imp 4939 89
all 4940
imp 4941 89
imp 108 4942
imp 4937 4943
all 4944
= 4938 148
imp 4946 89
all 4947
imp 4948 89
imp 108 4949
imp 828 4950
all 4951
all 4952
spec 157 51 1274
spec 4953 168 4954
spec 4945 112 4955
spec 4933 112 4956
spec 461 17 1274
mp 4923 4957 4958
spec 92 112 1274
mp 4919 4959 4960
mp 4878 4915 4961
mp 4852 4873 4962
mp 4845 4848 4963
mp 355 1274 4964
* 1 4838
+ 4966 127
* 4967 322
+ 4968 5
= 4840 4969
spec 4810 4967 1274
s 805
* 4972 4806
+ 269 4973
* 1 4806
+ 4975 269
* 4976 351
+ 4977 17
= 4974 4978
* 4126 1
s 4980
* 4125 405
+ 4982 5
* 4981 4983
+ 405 4984
* 1 4983
+ 4986 405
* 4987 4126
+ 4988 5
= 4985 4989
all 4990
* 4161 1
s 4992
* 4160 17
+ 4994 5
* 4993 4995
+ 17 4996
* 1 4995
+ 4998 17
* 4999 4161
+ 5000 5
= 4997 5001
all 5002
all 5003
spec 803 321 1274
spec 5004 127 5005
spec 4991 5 5006
spec 4979 1 5007
mp 4970 4971 5008
intro 5009
mp 4812 4965 5010
intro 5011
mp 4815 1274 5012
* 848 1
= 5014 4820
imp 5015 89
all 5016
imp 5017 89
* 3255 1
= 5019 5
imp 5020 89
all 5021
imp 5022 89
+ 543 5
= 5024 3292
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
imp 3291 5029
imp 5030 89
imp 5023 5031
imp 3299 5032
+ 4982 112
* 4749 5034
= 169 3301
imp 5036 89
all 5037
imp 5038 89
+ 3306 17
= 980 5040
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
imp 5039 5045
imp 5046 89
* 3301 1
= 5048 5
imp 5049 89
all 5050
imp 5051 89
+ 980 5
= 5053 5040
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
imp 5039 5058
imp 5059 89
imp 5052 5060
imp 5047 5061
all 5062
= 169 3920
imp 5064 89
all 5065
imp 5066 89
+ 3925 17
= 1444 5068
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
imp 5067 5073
imp 5074 89
* 3920 1
= 5076 5
imp 5077 89
all 5078
imp 5079 89
+ 1444 5
= 5081 5068
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
imp 5067 5086
imp 5087 89
imp 5080 5088
imp 5075 5089
all 5090
all 5091
= 2433 357
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
imp 355 5097
imp 5098 89
+ 2433 5
= 5100 357
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
imp 355 5105
imp 5106 89
imp 809 5107
imp 5099 5108
all 5109
all 5110
all 5111
spec 823 405 1274
spec 5112 269 5113
spec 5092 5 5114
spec 5063 1 5115
spec 5033 5035 5116
mp 861 5117 1274
= 5014 4817
imp 5119 89
all 5120
imp 5121 89
* 486 491
s 5123
* 5124 127
s 5125
= 5019 5126
imp 5127 89
all 5128
imp 5129 89
* 5126 5
= 5019 5131
imp 5132 89
all 5133
imp 5134 89
imp 5130 5135
= 5048 17
imp 5137 89
all 5138
imp 5139 89
= 5048 69
imp 5141 89
all 5142
imp 5143 89
imp 5140 5144
all 5145
spec 659 4746 1274
spec 5146 4749 5147
spec 5136 5034 5148
= 7 405
imp 5150 89
all 5151
imp 5152 89
* 6 491
s 5154
* 5155 1
= 5156 5126
imp 5157 89
all 5158
imp 5159 89
imp 5153 5160
spec 5161 5 1274
mp 846 5162 1274
mp 5122 5149 5163
mp 5018 5118 5164
intro 5165
intro 5166
gen 5167
gen 5168
mp 4832 5013 5169
intro 5170
mp 4835 4841 5171
intro 5172
mp 4802 1274 5173
intro 5174
gen 5175
mp 4757 4780 5176
intro 5177
dne 5178
intro 5179
intro 5180
intro 5181
gen 5182
gen 5183
gen 5184
gen 5185
mp 885 4740 5186
intro 5187
mp 355 1274 1274
intro 5189
intro 5190
mp 363 1274 5191
intro 5192
dne 5193
mp 355 1274 5194
mp 361 1274 1274
intro 5196
intro 5197
mp 363 1274 5198
intro 5199
dne 5200
+ 405 17
= 5202 4785
imp 5203 89
all 5204
imp 5205 89
= 4980 17
imp 5207 89
all 5208
+ 491 112
+ 4166 127
= 5210 5211
imp 5212 89
all 5213
imp 5214 89
* 8 4126
+ 5216 112
= 5202 5217
spec 5213 8 1274
* 18 4161
+ 5220 127
= 3834 5221
* 5 4126
+ 5223 112
= 1 491
refl 405
law 5226
subst 5225 405 5224 1274 5227
* 17 4161
+ 5229 127
+ 5230 1
= 5231 5221
= 1 112
* 4161 5
= 1 5234
refl 4980
law 5236
subst 5235 4980 17 1274 5237
refl 17
law 5239
subst 5233 17 4980 5238 5240
+ 5230 5234
= 5242 1
* 127 269
* 1 5244
* 1 269
* 5 5244
+ 1061 112
+ 5247 5248
+ 5 5249
+ 5246 5250
+ 5245 5251
+ 1 5252
= 1 5221
= 5221 1
+ 5247 1061
+ 5 5256
+ 5246 5257
+ 5245 5258
+ 1 5259
+ 5260 112
* 269 405
* 5 5262
* 17 5262
* 17 405
+ 5264 5265
+ 17 5266
+ 406 5267
+ 5263 5268
+ 5 5269
+ 5270 127
= 5271 1
+ 5259 112
+ 1 5273
+ 5269 127
+ 5 5275
= 5276 8
= 5275 1
+ 5258 112
+ 5245 5279
+ 5268 127
+ 5263 5281
+ 5263 1
= 5282 5283
= 5281 1
+ 5257 112
+ 5246 5286
+ 5267 127
+ 406 5288
+ 406 1
= 5289 5290
= 5288 1
+ 5256 112
+ 5 5293
+ 5266 127
+ 17 5295
= 5296 25
+ 5266 1
+ 5265 1
+ 5264 5299
= 5298 5300
* 405 491
* 112 5302
+ 5303 5
+ 5304 1
+ 5303 8
= 5305 5306
all 5307
spec 23 5247 1274
spec 5308 1061 5309
spec 5301 112 5310
refl 5294
law 5312
subst 5297 5293 5249 5311 5313
+ 5267 1
+ 17 5298
= 5315 5316
+ 112 8
= 159 5318
all 5319
spec 23 5 1274
spec 5320 5256 5321
spec 5317 112 5322
subst 5292 5294 5250 5314 5323
refl 5287
law 5325
subst 5291 5286 5250 5324 5326
+ 5268 1
+ 406 5315
= 5328 5329
* 17 491
+ 5331 5
+ 5332 1
+ 5331 8
= 5333 5334
all 5335
spec 23 5246 1274
spec 5336 5257 5337
spec 5330 112 5338
subst 5285 5287 5251 5327 5339
refl 5280
law 5341
subst 5284 5279 5251 5340 5342
+ 5269 1
+ 5263 5328
= 5344 5345
* 17 5302
+ 5347 5
+ 5348 1
+ 5347 8
= 5349 5350
all 5351
spec 23 5245 1274
spec 5352 5258 5353
spec 5346 112 5354
subst 5278 5280 5252 5343 5355
refl 5274
law 5357
subst 5277 5273 5252 5356 5358
+ 5270 1
+ 5 5344
= 5360 5361
spec 22 5259 1854
spec 5362 112 5363
subst 5272 5274 5253 5359 5364
+ 1 127
= 5221 5366
= 5220 1
+ 5244 269
+ 51 5369
* 13 5370
+ 5 17
+ 5262 405
+ 51 5373
* 5372 5374
= 5375 1
+ 5245 5246
+ 1 5377
+ 5378 5257
+ 5263 406
+ 5 5380
+ 5381 5267
= 5382 1
+ 5377 5257
+ 1 5384
+ 5380 5267
+ 5 5386
= 5387 8
+ 5380 1
+ 5263 5290
= 5389 5390
spec 5352 5246 5353
spec 5391 5257 5392
refl 5385
law 5394
subst 5388 5384 5259 5393 5395
+ 5381 1
+ 5 5389
= 5397 5398
spec 22 5377 1854
spec 5399 5257 5400
subst 5383 5385 5260 5396 5401
* 1 5370
* 5 5370
+ 5403 5404
* 5 5374
* 17 5374
+ 5406 5407
= 5408 1
+ 5378 5404
+ 5381 5407
= 5411 5397
= 5407 1
* 5 5369
+ 1720 5414
* 17 51
* 17 5373
+ 5416 5417
= 5418 1
+ 5 5414
+ 17 5417
= 5421 25
+ 5262 1
* 17 5423
+ 5264 70
= 5424 5425
* 112 8
+ 148 648
= 5427 5428
all 5429
spec 74 5 1274
spec 5430 5244 5431
spec 5426 269 5432
refl 5420
law 5434
subst 5422 5414 5256 5433 5435
+ 1 5417
= 5418 5437
spec 53 5 1274
refl 5415
law 5440
subst 5438 1720 5 5439 5441
subst 5419 5420 5257 5436 5442
* 17 457
+ 5416 70
= 5444 5445
spec 5430 51 5431
spec 5446 5369 5447
subst 5413 5415 5257 5443 5448
refl 5410
law 5450
subst 5412 5404 5257 5449 5451
+ 1 5407
= 5408 5453
= 5406 1
* 1 5369
+ 52 5456
* 5 5373
+ 1720 5458
= 5459 1
+ 1 5456
+ 5 5458
= 5462 8
* 5 5423
+ 5263 59
= 5464 5465
spec 73 5244 1731
spec 5466 269 5467
refl 5461
law 5469
subst 5463 5456 5377 5468 5470
+ 1 5458
= 5459 5472
refl 5457
law 5474
subst 5473 52 1 1724 5475
subst 5460 5461 5378 5471 5476
spec 1730 5369 1732
subst 5455 5457 5378 5477 5478
refl 5405
law 5480
subst 5454 5403 5378 5479 5481
subst 5409 5410 5379 5452 5482
* 5372 1
+ 59 70
= 5484 5485
spec 80 1 1274
spec 79 5 5487
spec 5486 5370 5488
subst 5376 5405 5379 5483 5489
subst 5376 5379 5260 5402 5490
* 13 4126
* 5372 4161
= 5493 5484
= 4161 1
+ 5369 51
+ 5373 51
= 5497 1
+ 51 269
+ 5244 5499
+ 5262 457
+ 51 5423
= 5501 5502
+ 5302 8
+ 5302 1
+ 5 5505
= 5504 5506
all 5507
spec 34 5244 1274
spec 5508 51 5509
spec 5503 269 5510
+ 269 51
+ 5244 5512
+ 405 51
+ 5262 5514
= 5515 5423
+ 1 405
= 3555 5517
spec 15 269 1274
spec 5518 51 5519
refl 5513
law 5521
subst 5516 5512 5499 5520 5522
+ 5373 1
+ 5262 3555
= 5524 5525
+ 5302 5
+ 5527 1
= 5528 5504
all 5529
spec 23 5244 1274
spec 5530 269 5531
spec 5526 51 5532
subst 5498 5513 5500 5523 5533
subst 5498 5500 5370 5511 5534
s 5369
= 1 5497
+ 5369 0
s 5538
+ 5373 0
s 5540
= 5541 193
add0 5369
law 5543
refl 5539
law 5545
subst 5542 5538 5369 5544 5546
addS 5369 0
law 5548
subst 5498 5539 5536 5547 5549
refl 5496
law 5551
subst 5537 5496 5536 5550 5552
= 4161 193
= 4160 1
+ 51 127
* 5556 269
* 5499 405
= 5558 1
+ 269 5244
spec 5518 5244 5519
+ 4883 5244
* 51 405
+ 5563 5262
+ 1 5262
= 5564 5565
spec 56 269 1274
refl 5562
law 5568
subst 5566 4883 269 5567 5569
* 5499 1
* 269 1
+ 55 5572
= 5571 5573
spec 1775 127 1776
spec 5574 269 5575
subst 5559 5562 5560 5570 5576
subst 5559 5560 5369 5561 5577
* 1 405
= 4160 5579
= 270 1
+ 127 51
+ 1 269
= 1504 5583
spec 15 127 1274
spec 5584 51 5585
= 1 5512
= 5512 1
+ 127 0
s 5589
+ 269 0
s 5591
= 5592 193
add0 127
law 5594
refl 5590
law 5596
subst 5593 5589 127 5595 5597
addS 127 0
law 5599
subst 5588 5590 267 5598 5600
refl 5582
law 5602
subst 5587 5582 267 5601 5603
subst 5581 5582 5556 5586 5604
refl 4125
law 5606
subst 5580 267 5556 5605 5607
subst 5555 5557 5369 5578 5608
refl 4126
law 5610
subst 5554 4125 5369 5609 5611
subst 5495 5536 5496 5553 5612
subst 5495 5496 5370 5535 5613
refl 5492
law 5615
subst 5494 4126 5370 5614 5616
= 5220 4166
spec 4722 1 4723
refl 5216
law 5620
subst 5618 8 13 5619 5621
subst 5368 5492 5371 5617 5622
subst 5368 5371 5260 5491 5623
refl 5217
law 5625
subst 5367 5216 5260 5624 5626
subst 5255 5261 5253 5365 5627
subst 5254 5217 5253 5628 5626
+ 5250 5378
+ 5265 127
+ 5264 5631
+ 17 5632
+ 5633 5381
= 5634 1
+ 5246 5249
+ 5245 5636
+ 1 5637
+ 5 5638
+ 406 5632
+ 5263 5640
+ 5 5641
+ 17 5642
= 5643 1
+ 5 5637
+ 1 5645
+ 17 5641
+ 5 5647
= 5648 8
= 5647 1
+ 5 5636
+ 5245 5651
+ 17 5640
+ 5263 5653
= 5654 5283
+ 17 5290
+ 406 25
= 5656 5657
+ 5 113
= 5318 5659
all 5660
spec 34 5 1274
spec 5661 5246 5662
spec 5658 5249 5663
refl 5652
law 5665
subst 5655 5651 5251 5664 5666
+ 17 5283
+ 5263 25
= 5668 5669
spec 5661 5245 5662
spec 5670 5636 5671
subst 5650 5652 5252 5667 5672
refl 5646
law 5674
subst 5649 5645 5252 5673 5675
spec 5661 1 5662
spec 32 5637 5677
subst 5644 5646 5253 5676 5678
+ 5249 5378
+ 5 5680
+ 5632 5381
+ 17 5682
= 5683 25
= 5682 1
+ 5246 5248
+ 5245 5686
+ 1 5687
+ 5247 5688
+ 406 5631
+ 5263 5690
+ 5 5691
+ 5264 5692
= 5693 1
+ 5247 5687
+ 1 5695
+ 5264 5691
+ 5 5697
= 5698 8
= 5697 1
+ 5247 5686
+ 5245 5701
+ 5264 5690
+ 5263 5703
= 5704 5283
+ 5264 5290
+ 5264 1
+ 406 5707
= 5706 5708
+ 5303 1
+ 5 5710
= 5306 5711
all 5712
spec 34 5247 1274
spec 5713 5246 5714
spec 5709 5248 5715
refl 5702
law 5717
subst 5705 5701 5636 5716 5718
+ 5264 5283
+ 5263 5707
= 5720 5721
spec 5713 5245 5714
spec 5722 5686 5723
subst 5700 5702 5637 5719 5724
refl 5696
law 5726
subst 5699 5695 5637 5725 5727
+ 5264 8
+ 5 5707
= 5729 5730
spec 5713 1 5714
spec 5731 5687 5732
subst 5694 5696 5638 5728 5733
+ 5248 5378
+ 5247 5735
+ 5631 5381
+ 5264 5737
= 5738 5707
= 5737 1
+ 5246 112
+ 5245 5741
+ 1 5742
+ 1061 5743
+ 406 127
+ 5263 5745
+ 5 5746
+ 5265 5747
= 5748 1
+ 1061 5742
+ 1 5750
+ 5265 5746
+ 5 5752
= 5753 8
= 5752 1
+ 1061 5741
+ 5245 5756
+ 5265 5745
+ 5263 5758
= 5759 5283
+ 5265 5290
+ 406 5299
= 5761 5762
* 112 491
+ 5764 8
+ 5764 1
+ 5 5766
= 5765 5767
all 5768
spec 34 1061 1274
spec 5769 5246 5770
spec 5763 112 5771
refl 5757
law 5773
subst 5760 5756 5686 5772 5774
+ 5265 5283
+ 5263 5299
= 5776 5777
spec 5769 5245 5770
spec 5778 5741 5779
subst 5755 5757 5687 5775 5780
refl 5751
law 5782
subst 5754 5750 5687 5781 5783
+ 5265 8
+ 5 5299
= 5785 5786
spec 5769 1 5770
spec 5787 5742 5788
subst 5749 5751 5688 5784 5789
+ 112 5378
+ 1061 5791
+ 127 5381
+ 5265 5793
= 5794 5299
= 5793 1
+ 112 5377
+ 1 5797
+ 127 5380
+ 5 5799
= 5800 8
= 5799 1
+ 112 5246
+ 5245 5803
+ 127 406
+ 5263 5805
= 5806 5283
= 128 5366
spec 15 112 1274
spec 5808 5246 5809
refl 5804
law 5811
subst 5807 5803 5741 5810 5812
+ 127 5283
+ 5263 128
= 5814 5815
+ 269 8
+ 5 1504
= 5817 5818
all 5819
spec 34 112 1274
spec 5820 5245 5821
spec 5816 5246 5822
subst 5802 5804 5742 5813 5823
refl 5798
law 5825
subst 5801 5797 5742 5824 5826
+ 127 8
+ 5 128
= 5828 5829
spec 5820 1 5821
spec 5830 5377 5831
subst 5796 5798 5743 5827 5832
refl 5792
law 5834
subst 5795 5791 5743 5833 5835
+ 5631 1
+ 5265 128
= 5837 5838
+ 5764 5
+ 5840 1
= 5841 5765
all 5842
spec 23 1061 1274
spec 5843 112 5844
spec 5839 5378 5845
subst 5740 5792 5744 5836 5846
subst 5740 5744 5688 5790 5847
refl 5736
law 5849
subst 5739 5735 5688 5848 5850
+ 5632 1
+ 5264 5837
= 5852 5853
spec 5308 5248 5309
spec 5854 5378 5855
subst 5685 5736 5689 5851 5856
subst 5685 5689 5638 5734 5857
refl 5681
law 5859
subst 5684 5680 5638 5858 5860
+ 5633 1
+ 17 5852
= 5862 5863
spec 5320 5249 5321
spec 5864 5378 5865
subst 5635 5681 5639 5861 5866
subst 5635 5639 5253 5679 5867
+ 5250 4980
+ 5633 5234
= 5870 5862
= 5234 1
* 5370 1
* 5374 5
= 5874 1
* 5369 1
+ 55 5876
* 5373 5
+ 386 5878
= 5879 1
+ 1 5876
+ 5 5878
= 5882 8
= 5878 1
* 5244 1
+ 5885 5572
* 5262 5
* 405 5
+ 5887 5888
= 5889 1
+ 5245 5572
+ 5263 5888
= 5892 5283
* 405 1
= 5894 5579
spec 66 269 1274
spec 5895 1 5896
refl 5891
law 5898
subst 5893 5572 5246 5897 5899
+ 1 5888
= 5889 5901
= 5887 1
* 127 5246
* 269 406
= 5905 1
* 1 127
* 5907 269
* 1061 1
* 5 5572
= 5909 5910
spec 86 1 1274
spec 85 127 5912
spec 5911 269 5913
* 127 1
* 5915 269
* 269 5
* 5917 405
= 5918 5579
= 5572 5246
spec 66 127 1274
spec 5920 1 5921
refl 5916
law 5923
subst 5919 5915 5907 5922 5924
= 1 5918
* 5917 1
* 269 59
= 5927 5928
* 5888 1
* 405 59
= 5930 5931
all 5932
spec 86 127 1274
spec 5933 1 5934
spec 5929 269 5935
subst 5926 5916 5904 5936 5924
subst 5906 5916 5908 5925 5937
subst 5906 5908 5245 5914 5938
* 127 5572
* 269 5888
= 5941 5572
refl 5940
law 5943
subst 5942 5572 5246 5897 5944
* 5262 1
* 269 5894
= 5946 5947
spec 5933 269 5934
spec 5948 1 5949
subst 5903 5940 5904 5945 5950
subst 5903 5904 5245 5939 5951
refl 5886
law 5953
subst 5902 5885 5245 5952 5954
subst 5890 5891 5377 5900 5955
* 5373 1
+ 5946 5894
= 5957 5958
* 5527 1
* 5302 1
+ 5961 59
= 5960 5962
all 5963
spec 80 5244 1274
spec 5964 269 5965
spec 5959 1 5966
subst 5884 5886 5377 5956 5967
refl 5881
law 5969
subst 5883 5876 5377 5968 5970
+ 1 5878
= 5879 5972
refl 5877
law 5974
subst 5973 55 1 1748 5975
subst 5880 5881 5378 5971 5976
* 5374 1
+ 55 5957
= 5978 5979
spec 1775 5369 1776
spec 5980 1 5981
subst 5875 5877 5378 5977 5982
= 5234 64
subst 5984 4126 5370 5614 5237
subst 5872 5873 5378 5983 5985
refl 5869
law 5987
subst 5871 4980 5378 5986 5988
+ 1 5234
= 5242 5990
= 5230 1
= 5230 5366
= 5229 1
= 5229 70
refl 5223
law 5996
subst 5995 4126 5370 5614 5997
subst 5994 5404 5257 5449 5998
refl 5224
law 6000
subst 5993 5223 5257 5999 6001
subst 5992 5286 5250 5324 6002
+ 5224 4980
refl 6004
law 6005
subst 5991 5224 5250 6003 6006
subst 5243 5869 5630 5989 6007
subst 5243 5630 5253 5868 6008
subst 5243 5253 5217 5629 6009
subst 5232 4980 17 5241 6010
subst 5222 5224 405 5228 6011
mp 5218 5219 6012
intro 6013
mp 5215 1274 6014
intro 6015
gen 6016
mp 5209 1274 6017
intro 6018
dne 6019
mp 5206 1274 6020
intro 6021
gen 6022
mp 360 5201 6023
intro 6024
dne 6025
mp 814 5195 6026
intro 6027
intro 6028
intro 6029
gen 6030
gen 6031
gen 6032
gen 6033
gen 6034
mp 824 5188 6035
intro 6036
* 127 112
+ 6038 17
* 924 6039
+ 112 6040
= 6041 1
* 1 2082
* 17 112
* 1 6044
* 17 1135
* 1 6046
+ 17 6044
+ 5 6048
+ 6047 6049
+ 6045 6050
+ 6043 6051
+ 64 6052
* 5 6039
+ 6054 112
* 6055 267
+ 6056 17
= 1 6057
= 6057 1
+ 6047 6048
+ 6045 6060
+ 6043 6061
+ 64 6062
+ 6063 5
* 5 17
* 5 2371
* 5 1941
* 112 1216
* 5 6068
+ 112 1941
+ 6069 6070
+ 6067 6071
+ 6066 6072
+ 6065 6073
+ 6074 17
= 6075 1
+ 6062 5
+ 64 6077
+ 6073 17
+ 6065 6079
+ 6065 1
= 6080 6081
= 6079 1
+ 6061 5
+ 6043 6084
+ 6072 17
+ 6066 6086
+ 6066 1
= 6087 6088
= 6086 1
+ 6060 5
+ 6045 6091
+ 6071 17
+ 6067 6093
+ 6067 1
= 6094 6095
= 6093 1
+ 6048 5
+ 6047 6098
+ 6070 17
+ 6069 6100
+ 6069 1
= 6101 6102
= 6100 1
+ 5 6044
+ 17 6105
+ 112 25
+ 17 113
= 6107 6108
all 5830
spec 34 17 1274
spec 6110 5 6111
spec 6109 6044 6112
+ 6044 5
+ 17 6114
+ 1941 17
+ 112 6116
= 6117 113
+ 1941 1
+ 1 1941
= 6119 6120
spec 15 6044 1274
spec 6121 5 6122
refl 6115
law 6124
subst 6118 6114 6105 6123 6125
+ 6070 1
+ 112 6119
= 6127 6128
+ 3633 1
= 6130 5828
all 6131
spec 23 17 1274
spec 6132 6044 6133
spec 6129 5 6134
subst 6104 6115 6106 6126 6135
subst 6104 6106 6049 6113 6136
refl 6099
law 6138
subst 6103 6098 6049 6137 6139
+ 6071 1
+ 6069 6127
= 6141 6142
* 127 1244
* 17 6144
+ 6145 5
+ 6146 1
+ 6145 8
= 6147 6148
all 6149
spec 23 6047 1274
spec 6150 6048 6151
spec 6143 5 6152
subst 6097 6099 6050 6140 6153
refl 6092
law 6155
subst 6096 6091 6050 6154 6156
+ 6072 1
+ 6067 6141
= 6158 6159
* 17 5244
+ 6161 5
+ 6162 1
+ 6161 8
= 6163 6164
all 6165
spec 23 6045 1274
spec 6166 6060 6167
spec 6160 5 6168
subst 6090 6092 6051 6157 6169
refl 6085
law 6171
subst 6089 6084 6051 6170 6172
+ 6073 1
+ 6066 6158
= 6174 6175
* 17 1030
+ 6177 5
+ 6178 1
+ 6177 8
= 6179 6180
all 6181
spec 23 6043 1274
spec 6182 6061 6183
spec 6176 5 6184
subst 6083 6085 6052 6173 6185
refl 6078
law 6187
subst 6082 6077 6052 6186 6188
+ 6074 1
+ 6065 6174
= 6190 6191
+ 6114 1
+ 6044 8
= 6193 6194
all 6195
spec 23 64 1274
spec 6196 6062 6197
spec 6192 5 6198
subst 6076 6078 6053 6189 6199
= 6057 42
= 6056 1
+ 6045 17
+ 64 6203
+ 51 112
* 6204 6205
+ 6067 112
+ 6065 6207
* 6208 5556
= 6209 1
+ 64 6043
+ 6211 6061
+ 6065 6066
+ 6213 1
+ 6065 6088
= 6214 6215
spec 6196 6043 6197
spec 6216 6061 6217
* 64 6205
* 6203 6205
+ 6219 6220
* 6065 5556
* 6207 5556
+ 6222 6223
= 6224 1
+ 6211 6220
+ 6213 6223
= 6227 6214
= 6223 1
+ 6045 6047
+ 6230 6048
+ 6067 6069
+ 6232 1
+ 6067 6102
= 6233 6234
spec 6166 6047 6167
spec 6235 6048 6236
* 6045 6205
* 17 6205
+ 6238 6239
* 6067 5556
* 112 5556
+ 6241 6242
= 6243 1
+ 6230 6239
+ 6232 6242
= 6246 6233
= 6242 1
+ 5416 6044
* 112 51
+ 6250 1941
= 6251 6120
spec 53 17 1274
refl 6249
law 6254
subst 6252 5416 17 6253 6255
* 112 457
+ 6250 648
= 6257 6258
* 127 8
* 127 5
+ 6261 5915
= 6260 6262
all 6263
spec 74 17 1274
spec 6264 51 6265
spec 6259 112 6266
subst 6248 6249 6048 6256 6267
refl 6245
law 6269
subst 6247 6239 6048 6268 6270
+ 1 6242
= 6243 6272
= 6241 1
* 6045 51
* 6045 112
+ 6275 6276
* 6067 51
* 6067 127
+ 6278 6279
= 6280 1
+ 6045 6276
+ 6067 6279
= 6283 6095
= 6279 1
* 6044 112
* 1 6286
* 1941 127
* 5 6288
= 6289 59
* 1941 1
* 112 5915
= 6291 6292
* 6261 1
* 127 59
= 6294 6295
all 6296
spec 86 17 1274
spec 6297 112 6298
spec 6293 112 6299
refl 6287
law 6301
subst 6290 6286 6046 6300 6302
* 6067 1
* 5 6291
= 6304 6305
spec 85 6044 5912
spec 6306 112 6307
subst 6285 6287 6047 6303 6308
refl 6282
law 6310
subst 6284 6276 6047 6309 6311
+ 1 6279
= 6280 6313
spec 53 6045 1274
refl 6277
law 6316
subst 6314 6275 6045 6315 6317
subst 6281 6282 6230 6312 6318
* 6067 457
+ 6278 6304
= 6320 6321
* 6161 8
* 6161 5
* 6161 1
+ 6324 6325
= 6323 6326
all 6327
spec 74 6045 1274
spec 6328 51 6329
spec 6322 112 6330
subst 6274 6277 6230 6319 6331
refl 6240
law 6333
subst 6273 6238 6230 6332 6334
subst 6244 6245 6231 6271 6335
* 6207 1
+ 6304 648
= 6337 6338
* 6162 1
+ 6325 59
= 6340 6341
all 6342
spec 80 6045 1274
spec 6343 17 6344
spec 6339 6205 6345
subst 6229 6240 6231 6336 6346
subst 6229 6231 6061 6237 6347
refl 6226
law 6349
subst 6228 6220 6061 6348 6350
+ 1 6223
= 6224 6352
= 6222 1
* 64 51
* 64 112
+ 6355 6356
* 6065 51
* 6065 127
+ 6358 6359
= 6360 1
+ 64 6356
+ 6065 6359
= 6363 6081
* 6065 1
* 5 70
= 6365 6366
spec 85 5 5912
spec 6367 112 6368
refl 6362
law 6370
subst 6364 6356 6043 6369 6371
+ 1 6359
= 6360 6373
spec 53 64 1274
refl 6357
law 6376
subst 6374 6355 64 6375 6377
subst 6361 6362 6211 6372 6378
* 6065 457
+ 6358 6365
= 6380 6381
* 6044 8
* 6044 5
* 6044 1
+ 6384 6385
= 6383 6386
all 6387
spec 74 64 1274
spec 6388 51 6389
spec 6382 112 6390
subst 6354 6357 6211 6379 6391
refl 6221
law 6393
subst 6353 6219 6211 6392 6394
subst 6225 6226 6212 6351 6395
* 6208 1
+ 6365 6337
= 6397 6398
* 6114 1
+ 6385 59
= 6400 6401
all 6402
spec 80 64 1274
spec 6403 6203 6404
spec 6399 6205 6405
subst 6210 6221 6212 6396 6406
subst 6210 6212 6063 6218 6407
* 6204 239
* 6208 267
= 6410 6397
= 267 1
+ 112 51
spec 5808 51 5809
= 1 5582
= 5582 1
+ 112 0
s 6417
= 5590 193
add0 112
law 6420
refl 6418
law 6422
subst 6419 6417 112 6421 6423
addS 112 0
law 6425
subst 6416 6418 239 6424 6426
refl 6413
law 6428
subst 6415 6413 239 6427 6429
subst 6412 6413 6205 6414 6430
refl 6409
law 6432
subst 6411 239 6205 6431 6433
* 1 267
= 6056 6435
= 6055 1
+ 64 6045
+ 6438 17
+ 6065 6067
+ 6440 1
+ 6065 6095
= 6441 6442
spec 6196 6045 6197
spec 6443 17 6444
= 6055 3834
= 6054 1
* 1 6105
* 5 25
+ 6065 59
= 6449 6450
spec 73 5 1731
spec 6451 6044 6452
= 6054 59
= 6039 1
= 6039 42
= 5915 5907
spec 66 112 1274
spec 6457 17 6458
refl 793
law 6460
subst 6456 703 6044 6459 6461
subst 6455 6114 6105 6123 6462
refl 796
law 6464
subst 6454 793 6105 6463 6465
subst 6447 6448 6438 6453 6466
refl 797
law 6468
subst 6446 796 6438 6467 6469
subst 6437 6439 6204 6445 6470
refl 798
law 6472
subst 6436 797 6204 6471 6473
subst 6202 6409 6206 6434 6474
subst 6202 6206 6063 6408 6475
refl 799
law 6477
subst 6201 798 6063 6476 6478
subst 6059 6064 6053 6200 6479
subst 6058 799 6053 6480 6478
+ 6047 6105
+ 6045 6482
+ 6043 6483
+ 64 6484
+ 17 6485
+ 17 1941
+ 6069 6487
+ 6067 6488
+ 6066 6489
+ 6065 6490
+ 112 6491
= 6492 1
+ 17 6484
+ 64 6494
+ 112 6490
+ 6065 6496
= 6497 6081
= 6496 1
+ 17 6483
+ 6043 6500
+ 112 6489
+ 6066 6502
= 6503 6088
= 6502 1
+ 17 6482
+ 6045 6506
+ 112 6488
+ 6067 6508
= 6509 6095
= 6508 1
+ 6047 6106
+ 112 6487
+ 6069 6513
= 6514 6102
refl 6512
law 6516
subst 6515 6106 6049 6113 6517
+ 112 6102
+ 6069 113
= 6519 6520
spec 6110 6047 6111
spec 6521 6105 6522
subst 6511 6512 6050 6518 6523
refl 6507
law 6525
subst 6510 6506 6050 6524 6526
+ 112 6095
+ 6067 113
= 6528 6529
spec 6110 6045 6111
spec 6530 6482 6531
subst 6505 6507 6051 6527 6532
refl 6501
law 6534
subst 6504 6500 6051 6533 6535
+ 112 6088
+ 6066 113
= 6537 6538
spec 6110 6043 6111
spec 6539 6483 6540
subst 6499 6501 6052 6536 6541
refl 6495
law 6543
subst 6498 6494 6052 6542 6544
+ 112 6081
+ 6065 113
= 6546 6547
spec 6110 64 6111
spec 6548 6484 6549
subst 6493 6495 6053 6545 6550
= 6041 113
= 6040 1
+ 1 590
+ 51 6554
* 6555 6105
+ 5 2024
+ 51 6557
* 6558 6487
= 6559 1
+ 6043 6230
+ 64 6561
+ 6105 6562
+ 6066 6232
+ 6065 6564
+ 6487 6565
= 6566 1
+ 6047 6044
+ 6045 6568
+ 6043 6569
+ 64 6570
+ 5 6571
+ 6069 1941
+ 6067 6573
+ 6066 6574
+ 6065 6575
+ 17 6576
= 6577 1
+ 5 6570
+ 64 6579
+ 17 6575
+ 6065 6581
= 6582 6081
= 6581 1
+ 5 6569
+ 6043 6585
+ 17 6574
+ 6066 6587
= 6588 6088
= 6587 1
+ 5 6568
+ 6045 6591
+ 17 6573
+ 6067 6593
= 6594 6095
+ 17 6102
+ 6069 25
= 6596 6597
spec 5661 6047 5662
spec 6598 6044 6599
refl 6592
law 6601
subst 6595 6591 6482 6600 6602
+ 17 6095
+ 6067 25
= 6604 6605
spec 5661 6045 5662
spec 6606 6568 6607
subst 6590 6592 6483 6603 6608
refl 6586
law 6610
subst 6589 6585 6483 6609 6611
+ 17 6088
+ 6066 25
= 6613 6614
spec 5661 6043 5662
spec 6615 6569 6616
subst 6584 6586 6484 6612 6617
refl 6580
law 6619
subst 6583 6579 6484 6618 6620
+ 17 6081
+ 6065 25
= 6622 6623
spec 5661 64 5662
spec 6624 6570 6625
subst 6578 6580 6485 6621 6626
+ 6044 6562
+ 5 6628
+ 1941 6565
+ 17 6630
= 6631 25
= 6630 1
+ 6044 6561
+ 64 6634
+ 1941 6564
+ 6065 6636
= 6637 6081
= 6636 1
+ 6044 6230
+ 6043 6640
+ 1941 6232
+ 6066 6642
= 6643 6088
= 6642 1
+ 6044 6047
+ 6045 6646
+ 1941 6069
+ 6067 6648
= 6649 6095
spec 6121 6047 6122
refl 6647
law 6652
subst 6650 6646 6568 6651 6653
+ 1941 6095
+ 6067 6119
= 6655 6656
+ 5244 8
+ 5244 1
+ 5 6659
= 6658 6660
all 6661
spec 34 6044 1274
spec 6662 6045 6663
spec 6657 6047 6664
subst 6645 6647 6569 6654 6665
refl 6641
law 6667
subst 6644 6640 6569 6666 6668
+ 1941 6088
+ 6066 6119
= 6670 6671
spec 6662 6043 6663
spec 6672 6230 6673
subst 6639 6641 6570 6669 6674
refl 6635
law 6676
subst 6638 6634 6570 6675 6677
+ 1941 6081
+ 6065 6119
= 6679 6680
spec 6662 64 6663
spec 6681 6561 6682
subst 6633 6635 6571 6678 6683
refl 6629
law 6685
subst 6632 6628 6571 6684 6686
+ 6487 1
+ 17 6119
= 6688 6689
spec 5320 6044 5321
spec 6690 6562 6691
subst 6567 6629 6572 6687 6692
subst 6567 6572 6485 6627 6693
* 51 6105
* 6554 6105
+ 6695 6696
* 51 6487
* 6557 6487
+ 6698 6699
= 6700 1
+ 6105 6696
+ 6487 6699
= 6703 6688
= 6699 1
+ 6043 6047
+ 6438 6706
+ 6066 6069
+ 6440 6708
= 6709 1
+ 6045 6706
+ 64 6711
+ 6067 6708
+ 6065 6713
= 6714 6081
+ 6067 6088
+ 6066 6095
= 6716 6717
+ 6161 1
+ 5 6719
= 6164 6720
all 6721
spec 34 6045 1274
spec 6722 6043 6723
spec 6718 6047 6724
refl 6712
law 6726
subst 6715 6711 6561 6725 6727
spec 6443 6706 6444
subst 6710 6712 6562 6728 6729
* 590 6105
+ 6448 6731
* 5 6487
* 2024 6487
+ 6733 6734
= 6735 1
+ 6438 6731
+ 6440 6734
= 6738 6441
= 6734 1
* 590 5
* 590 6044
+ 6741 6742
* 2024 17
* 2024 1941
+ 6744 6745
= 6746 1
+ 6043 6742
+ 6066 6745
= 6749 6088
= 6745 1
* 112 6044
* 1 6752
* 127 1941
* 5 6754
= 6755 59
= 6754 1
* 703 112
* 6038 127
= 6759 5907
refl 6758
law 6761
subst 6760 703 6044 6459 6762
= 1 6759
* 6038 1
* 127 648
= 6765 6766
all 5929
spec 86 112 1274
spec 6768 17 6769
spec 6767 112 6770
subst 6764 6758 6752 6771 6762
subst 6757 6758 6286 6763 6772
subst 6757 6286 6046 6300 6773
refl 6753
law 6775
subst 6756 6752 6046 6774 6776
* 2024 1
* 5 5915
= 6778 6779
spec 85 112 5912
spec 6780 6044 6781
subst 6751 6753 6047 6777 6782
refl 6748
law 6784
subst 6750 6742 6047 6783 6785
+ 1 6745
= 6746 6787
= 6744 1
* 1 148
* 5 146
= 6791 59
spec 6457 5 6458
refl 6790
law 6794
subst 6792 148 2082 6793 6795
spec 6780 5 6781
subst 6789 6790 6043 6796 6797
refl 6743
law 6799
subst 6788 6741 6043 6798 6800
subst 6747 6748 6706 6786 6801
* 2024 25
+ 6744 6778
= 6803 6804
* 17 269
* 6806 8
* 6806 5
* 6806 1
+ 6808 6809
= 6807 6810
all 6811
spec 74 590 1274
spec 6812 5 6813
spec 6805 6044 6814
subst 6740 6743 6706 6802 6815
refl 6737
law 6817
subst 6739 6731 6706 6816 6818
+ 1 6734
= 6735 6820
refl 6732
law 6822
subst 6821 6448 6438 6453 6823
subst 6736 6737 6707 6819 6824
* 6557 1
+ 59 6778
= 6826 6827
spec 79 590 5487
spec 6828 6105 6829
subst 6705 6732 6707 6825 6830
subst 6705 6707 6562 6730 6831
refl 6702
law 6833
subst 6704 6696 6562 6832 6834
+ 1 6699
= 6700 6836
= 6698 1
* 51 6044
+ 386 6839
* 51 1941
+ 2565 6841
= 6842 1
+ 5 6839
+ 17 6841
= 6845 25
spec 56 6044 1274
refl 6844
law 6848
subst 6846 6839 6044 6847 6849
+ 1 6841
= 6842 6851
spec 56 5 1274
refl 6840
law 6854
subst 6852 386 5 6853 6855
subst 6843 6844 6105 6850 6856
* 51 25
+ 2565 55
= 6858 6859
spec 1763 5 1764
spec 6860 6044 6861
subst 6838 6840 6105 6857 6862
refl 6697
law 6864
subst 6837 6695 6105 6863 6865
subst 6701 6702 6563 6835 6866
* 6558 1
+ 55 6826
= 6868 6869
spec 1775 6554 1776
spec 6870 6105 6871
subst 6560 6697 6563 6867 6872
subst 6560 6563 6485 6694 6873
* 6555 793
* 6558 6039
= 6876 6868
refl 6875
law 6878
subst 6877 793 6105 6463 6879
* 1 6039
= 6040 6881
= 924 1
+ 6554 51
+ 6557 51
= 6885 1
+ 51 590
+ 1 6887
spec 1827 590 1829
+ 590 51
+ 1 6890
+ 2024 51
+ 5 6892
= 6893 8
+ 2024 1
+ 1 2024
= 6895 6896
spec 15 590 1274
spec 6897 51 6898
refl 6891
law 6900
subst 6894 6890 6887 6899 6901
+ 6557 1
+ 5 6895
= 6903 6904
spec 22 590 1854
spec 6905 51 6906
subst 6886 6891 6888 6902 6907
subst 6886 6888 6555 6889 6908
s 6554
= 1 6885
+ 6554 0
s 6912
+ 6557 0
s 6914
= 6915 193
add0 6554
law 6917
refl 6913
law 6919
subst 6916 6912 6554 6918 6920
addS 6554 0
law 6922
subst 6886 6913 6910 6921 6923
refl 6884
law 6925
subst 6911 6884 6910 6924 6926
= 924 193
= 275 1
* 6205 1
* 5556 5
= 6931 1
+ 55 648
+ 386 6261
= 6934 1
+ 1 648
+ 5 6261
= 6937 8
spec 6457 1 6458
refl 6936
law 6940
subst 6938 648 590 6939 6941
+ 1 6261
= 6934 6943
refl 6933
law 6945
subst 6944 55 1 1748 6946
subst 6935 6936 6554 6942 6947
* 5556 1
+ 55 5915
= 6949 6950
spec 1775 112 1776
spec 6951 1 6952
subst 6932 6933 6554 6948 6953
= 275 64
refl 294
law 6956
subst 6955 239 6205 6431 6957
subst 6929 6930 6554 6954 6958
refl 792
law 6960
subst 6928 294 6554 6959 6961
subst 6883 6910 6884 6927 6962
subst 6883 6884 6555 6909 6963
refl 794
law 6965
subst 6882 792 6555 6964 6966
subst 6553 6875 6556 6880 6967
subst 6553 6556 6485 6874 6968
refl 795
law 6970
subst 6552 794 6485 6969 6971
subst 6042 6486 6053 6551 6972
subst 6042 6053 799 6481 6973
gen 6974
gen 6975
gen 6976
gen 6977
mp 804 6037 6978
intro 6979
imp 773 4753
all 6981
imp 6982 89
all 6983
imp 6984 89
imp 204 6985
all 6986
spec 6986 1 1274
spec 92 1 1274
mp 92 6988 6989
intro 6990
imp 306 4753
all 6992
imp 6993 89
all 6994
imp 6995 89
imp 219 6996
imp 6986 6997
all 6998
= 7 0
imp 7000 89
all 7001
imp 7002 89
imp 7003 782
all 7004
imp 7005 89
all 7006
imp 7007 89
imp 97 7008
ind 6986
* 6 112
s 7011
* 7012 1
* 322 0
s 7014
= 7013 7015
imp 7016 89
all 7017
imp 7018 89
imp 7003 7019
all 7020
spec 7006 0 1274
spec 181 1 1274
imp 97 186
imp 404 7024
= 240 17
imp 7026 89
all 7027
imp 7028 89
imp 108 2195
imp 7029 7030
all 7031
spec 125 193 1274
spec 7032 0 7033
spec 7025 1 7034
mp 7003 7035 1274
spec 97 1 1274
mp 97 7036 7037
mp 180 7023 7038
intro 7039
dne 7040
intro 7041
gen 7042
mp 7021 7022 7043
intro 7044
intro 7045
mp 7009 7010 7046
spec 4685 5 4686
mp 102 7048 4688
mp 219 7049 1274
mp 204 1274 7050
= 7 267
imp 7052 89
all 7053
imp 7054 89
* 4161 17
s 7056
= 4763 7057
imp 7058 89
all 7059
imp 7060 89
imp 7055 7061
all 7062
imp 7063 89
all 7064
imp 7065 89
* 734 5
= 7067 4981
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
all 7072
= 113 112
imp 7074 89
all 7075
imp 7076 89
* 848 5
= 7078 4993
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
imp 4744 7085
imp 4919 7086
imp 4159 7087
imp 4152 7088
imp 3718 4209
imp 639 7090
all 7091
* 943 5
s 5019
= 7093 7094
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
imp 219 7101
imp 4290 7102
imp 7092 7103
imp 4205 7104
all 7105
= 457 491
imp 7107 89
all 7108
imp 7109 89
= 59 543
imp 7111 89
all 7112
imp 7113 89
imp 718 7114
imp 639 7115
all 7116
* 975 5
* 3400 1
s 7119
= 7118 7120
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
all 7125
imp 7126 89
imp 219 7127
imp 729 7128
imp 7117 7129
imp 7110 7130
all 7131
all 7132
spec 750 112 1274
spec 7133 17 7134
spec 7106 17 7135
spec 7089 5 7136
mp 714 7137 1274
mp 725 7138 1274
spec 92 17 1274
mp 7077 7139 7140
mp 997 7141 1274
= 7 270
imp 7143 89
all 7144
imp 7145 89
* 5124 17
s 7147
= 5156 7148
imp 7149 89
all 7150
imp 7151 89
imp 7146 7152
all 7153
imp 7154 89
all 7155
imp 7156 89
= 7 486
imp 7158 89
all 7159
imp 7160 89
* 4434 1
* 4465 17
s 7163
= 7162 7164
imp 7165 89
all 7166
imp 7167 89
imp 7161 7168
all 7169
imp 7170 89
all 7171
imp 7172 89
* 127 7148
+ 7174 17
* 5124 7175
s 7176
= 5156 7177
imp 7178 89
all 7179
imp 7180 89
imp 7146 7181
all 7182
* 17 4981
+ 7184 1
spec 7171 7185 1274
* 975 1
= 7187 5
imp 7188 89
all 7189
imp 7190 89
s 5234
* 4817 7192
* 112 7192
+ 7194 5
* 4161 7195
s 7196
= 1 7177
* 5124 1
s 7199
* 127 7200
+ 7201 1
* 5124 7202
s 7203
* 5126 7200
= 7204 7205
* 4465 1
s 7207
* 5 7208
+ 7209 1
* 4465 7210
s 7211
* 4465 5
s 7213
* 7214 7208
= 7212 7215
all 7216
spec 761 4161 1274
spec 7217 112 7218
spec 7206 5 7219
refl 7197
law 7221
subst 7198 7197 7193 7220 7222
= 1 127
imp 7224 89
* 5126 7148
= 5156 7226
imp 7227 89
all 7228
imp 7229 89
* 4465 269
s 7231
= 7187 7232
imp 7233 89
all 7234
imp 7235 89
* 7232 5
= 7187 7237
imp 7238 89
all 7239
imp 7240 89
imp 7236 7241
= 5076 17
imp 7243 89
all 7244
imp 7245 89
= 5076 69
imp 7247 89
all 7248
imp 7249 89
imp 7246 7250
all 7251
* 193 405
s 7253
spec 659 7254 1274
spec 7252 4817 7255
spec 7242 7192 7256
= 7 269
imp 7258 89
all 7259
imp 7260 89
= 7162 7232
imp 7262 89
all 7263
imp 7264 89
imp 5153 7265
spec 7266 1 1274
spec 210 1 1274
spec 209 127 7268
spec 662 1 1274
spec 661 127 7270
mp 7146 7271 1274
mp 3551 7269 7272
mp 7225 7273 1274
mp 7261 7267 7274
mp 5160 7257 7275
mp 7230 1274 7276
intro 7277
* 4465 112
s 7279
* 7232 7280
= 7162 7281
imp 7282 89
all 7283
imp 7284 89
= 1 5
refl 1
law 7287
subst 7286 1 127 1274 7288
* 486 543
s 7290
* 7291 1
= 7292 5
imp 7293 89
all 7294
imp 7295 89
* 7192 4817
= 1 7226
* 5126 1
* 1 5126
= 7299 7300
spec 66 4817 1274
spec 7301 7192 7302
refl 7193
law 7304
subst 7298 7193 7297 7303 7305
* 3370 1
= 7307 7148
imp 7308 89
all 7309
imp 7310 89
= 7292 7280
imp 7312 89
all 7313
imp 7314 89
* 7280 5
= 7292 7316
imp 7317 89
all 7318
imp 7319 89
imp 7315 7320
* 2234 980
s 7322
* 7323 1
= 7324 17
imp 7325 89
all 7326
imp 7327 89
= 7324 69
imp 7329 89
all 7330
imp 7331 89
imp 7328 7332
all 7333
spec 659 3341 1274
spec 7334 7192 7335
spec 7321 4817 7336
* 3341 17
= 7338 7192
spec 7309 17 1274
mp 7339 7340 1274
intro 7341
mp 7311 7337 7342
subst 7296 7297 7193 7306 7343
subst 7285 127 1 7289 7344
mp 7230 1274 7345
intro 7346
mp 7225 7278 7347
intro 7348
dne 7349
subst 7191 7193 7197 7223 7350
intro 7351
gen 7352
mp 7183 7186 7353
intro 7354
mp 7173 1274 7355
intro 7356
gen 7357
mp 7070 1274 7358
intro 7359
dne 7360
mp 7157 1274 7361
intro 7362
gen 7363
mp 7073 7142 7364
intro 7365
dne 7366
mp 7066 1274 7367
intro 7368
gen 7369
mp 6984 7051 7370
intro 7371
dne 7372
intro 7373
intro 7374
gen 7375
mp 6999 7047 7376
mp 6987 6991 7377
intro 7378
intro 7379
gen 7380
gen 7381
mp 791 6980 7382
intro 7383
s 148
* 17 7385
+ 7386 5
* 112 7387
s 7388
= 7389 1
* 5 227
* 1 7391
* 1 17
+ 7393 6065
+ 7392 7394
+ 51 7395
s 703
* 7397 7385
= 1 7398
= 7398 1
+ 51 6065
+ 51 7393
* 7401 7402
+ 51 6044
+ 51 2082
* 7404 7405
= 7406 1
+ 7392 6065
+ 7402 7408
* 5 6046
+ 7410 6044
+ 7405 7411
= 7412 1
+ 7393 7408
+ 51 7414
+ 2082 7411
+ 51 7416
= 7417 457
+ 7410 1
+ 2082 7419
+ 2082 1
+ 7410 7421
= 7420 7422
+ 2371 8
+ 2371 1
+ 5 7425
= 7424 7426
all 7427
spec 34 7393 1274
spec 7428 7392 7429
spec 7423 6065 7430
refl 7415
law 7432
subst 7418 7414 7395 7431 7433
+ 7405 1
+ 51 7421
= 7435 7436
spec 1704 7393 1705
spec 7437 7408 7438
subst 7413 7415 7396 7434 7439
* 51 7402
* 6065 7402
+ 7441 7442
* 51 7405
* 6044 7405
+ 7444 7445
= 7446 1
+ 7402 7442
+ 7405 7445
= 7449 7435
= 7445 1
+ 6065 7392
+ 6044 1
+ 1 6044
= 7453 7454
spec 15 6065 1274
spec 7455 7392 7456
* 6065 7393
+ 6358 7458
* 6044 51
* 6044 2082
+ 7460 7461
= 7462 1
+ 6065 7458
+ 6044 7461
= 7465 7453
= 7461 1
* 1 227
* 5 7468
* 5 1135
* 17 7470
= 7471 1
* 64 227
spec 6367 227 6368
* 59 227
* 69 1135
* 1 1135
= 7476 7477
= 70 7393
spec 66 5 1274
spec 7479 1 7480
refl 7475
law 7482
subst 7478 59 64 7481 7483
= 1 7476
* 148 1
* 112 59
= 7486 7487
all 7488
spec 86 5 1274
spec 7489 1 7490
spec 84 227 7491
subst 7485 7475 7469 7492 7483
subst 7472 7475 7473 7484 7493
subst 7472 7473 7392 7474 7494
* 17 7393
* 5 7496
* 112 2082
* 17 7498
= 7499 70
= 7498 1
* 7393 17
* 2082 1
* 5 648
= 7503 7504
spec 85 17 5912
spec 7505 17 7506
* 70 17
* 148 112
= 7509 590
= 648 590
spec 66 17 1274
spec 7511 1 7512
refl 7508
law 7514
subst 7510 70 7393 7513 7515
= 1 7509
spec 6297 1 6298
spec 7488 17 7518
subst 7517 7508 7496 7519 7515
subst 7501 7508 7502 7516 7520
subst 7501 7502 7468 7507 7521
refl 7497
law 7523
subst 7500 7496 7468 7522 7524
* 17 648
= 6385 7526
spec 7489 17 7490
spec 7527 7393 7528
subst 7467 7497 7469 7525 7529
subst 7467 7469 7392 7495 7530
refl 7464
law 7532
subst 7466 7458 7392 7531 7533
+ 1 7461
= 7462 7535
spec 53 6065 1274
refl 7459
law 7538
subst 7536 6358 6065 7537 7539
subst 7463 7464 7452 7534 7540
* 6044 457
+ 7460 6385
= 7542 7543
* 1941 8
* 1941 5
+ 7546 6291
= 7545 7547
all 7548
spec 74 6065 1274
spec 7549 51 7550
spec 7544 7393 7551
subst 7451 7459 7452 7541 7552
subst 7451 7452 7408 7457 7553
refl 7448
law 7555
subst 7450 7442 7408 7554 7556
+ 1 7445
= 7446 7558
= 7444 1
* 51 7393
+ 1741 7561
* 51 2082
+ 1741 7563
= 7564 1
+ 51 7561
+ 51 7563
= 7567 457
spec 56 7393 1274
refl 7566
law 7570
subst 7568 7561 7393 7569 7571
+ 1 7563
= 7564 7573
refl 7562
law 7575
subst 7574 1741 51 1754 7576
subst 7565 7566 7402 7572 7577
spec 1759 7393 1765
subst 7560 7562 7402 7578 7579
refl 7443
law 7581
subst 7559 7441 7402 7580 7582
subst 7447 7448 7409 7557 7583
* 7404 1
+ 55 6385
= 7585 7586
spec 1775 6065 1776
spec 7587 7402 7588
subst 7407 7443 7409 7584 7589
subst 7407 7409 7396 7440 7590
* 7401 752
* 7404 7385
= 7593 7585
= 7385 1
+ 7393 51
+ 1 2082
= 7421 7597
spec 15 7393 1274
spec 7598 51 7599
s 7393
+ 2082 51
= 1 7602
= 7602 1
+ 7393 0
s 7605
+ 2082 0
s 7607
= 7608 193
add0 7393
law 7610
refl 7606
law 7612
subst 7609 7605 7393 7611 7613
addS 7393 0
law 7615
subst 7604 7606 7601 7614 7616
refl 7596
law 7618
subst 7603 7596 7601 7617 7619
= 7385 193
refl 752
law 7622
subst 7621 70 7393 7513 7623
subst 7595 7601 7596 7620 7624
subst 7595 7596 7402 7600 7625
refl 7592
law 7627
subst 7594 752 7402 7626 7628
* 1 7385
= 7398 7630
= 7397 1
+ 6065 51
spec 7455 51 7456
s 6065
+ 6044 51
= 1 7636
= 7636 1
+ 6065 0
s 7639
+ 6044 0
s 7641
= 7642 193
add0 6065
law 7644
refl 7640
law 7646
subst 7643 7639 6065 7645 7647
addS 6065 0
law 7649
subst 7638 7640 7635 7648 7650
refl 7633
law 7652
subst 7637 7633 7635 7651 7653
= 7397 193
spec 7511 5 7512
refl 757
law 7657
subst 7655 69 6065 7656 7658
subst 7632 7635 7633 7654 7659
subst 7632 7633 7401 7634 7660
refl 758
law 7662
subst 7631 757 7401 7661 7663
subst 7400 7592 7403 7629 7664
subst 7400 7403 7396 7591 7665
subst 7399 758 7396 7666 7663
+ 7395 51
+ 2082 6044
+ 7410 7669
+ 7670 51
= 7671 1
+ 51 7394
+ 7392 7673
+ 7410 457
+ 51 7419
= 7675 7676
* 17 6068
+ 7678 8
+ 7678 1
+ 5 7680
= 7679 7681
all 7682
spec 34 7392 1274
spec 7683 51 7684
spec 7677 7394 7685
+ 7394 51
+ 7392 7687
+ 7669 51
+ 7410 7689
= 7690 7419
= 7689 1
+ 7393 7401
+ 2082 457
= 7694 7436
spec 7428 51 7429
spec 7695 6065 7696
+ 7393 7633
+ 2082 7636
= 7699 7421
refl 7698
law 7701
subst 7700 7633 7401 7634 7702
+ 7669 1
+ 2082 7453
= 7704 7705
+ 2371 5
+ 7707 1
= 7708 7424
all 7709
spec 23 7393 1274
spec 7710 6065 7711
spec 7706 51 7712
subst 7692 7698 7693 7703 7713
subst 7692 7693 7673 7697 7714
refl 7688
law 7716
subst 7691 7687 7673 7715 7717
+ 7670 1
+ 7410 7704
= 7719 7720
+ 7678 5
+ 7722 1
= 7723 7679
all 7724
spec 23 7392 1274
spec 7725 7394 7726
spec 7721 51 7727
subst 7672 7688 7674 7718 7728
subst 7672 7674 7396 7686 7729
s 7395
= 1 7671
+ 7395 0
s 7733
+ 7670 0
s 7735
= 7736 193
add0 7395
law 7738
refl 7734
law 7740
subst 7737 7733 7395 7739 7741
addS 7395 0
law 7743
subst 7672 7734 7731 7742 7744
refl 7668
law 7746
subst 7732 7668 7731 7745 7747
= 7389 193
= 7388 1
* 1 6065
+ 7751 5
+ 1 7752
* 17 7753
* 5 6044
+ 7755 17
+ 5 7756
* 112 7757
= 7758 1
* 17 7752
+ 70 7760
* 112 7756
+ 148 7762
= 7763 1
+ 7393 7760
+ 2082 7762
= 7766 7421
= 7762 1
* 17 7751
+ 7769 69
* 112 7755
+ 7771 703
= 7772 1
+ 7392 69
+ 7410 703
= 7775 7419
refl 7774
law 7777
subst 7776 69 6065 7656 7778
+ 1 703
= 7772 7780
= 7771 1
* 17 6065
* 1 7783
* 5 6752
= 7785 59
= 6752 1
* 6065 17
spec 7527 17 7528
* 69 17
= 6758 590
refl 7790
law 7792
subst 7791 69 6065 7656 7793
= 1 6758
* 703 1
* 112 70
= 7796 7797
spec 6297 5 6298
spec 7798 17 7799
subst 7795 7790 7783 7800 7793
subst 7787 7790 7788 7794 7801
subst 7787 7788 7391 7789 7802
refl 7784
law 7804
subst 7786 7783 7391 7803 7805
* 7393 6065
spec 7505 6065 7506
* 70 6065
* 148 6044
= 7810 6045
refl 7809
law 7812
subst 7811 70 7393 7513 7813
= 1 7810
spec 7488 6065 7518
subst 7815 7809 7769 7816 7813
subst 7782 7809 7807 7814 7817
subst 7782 7807 7784 7808 7818
subst 7782 7784 7392 7806 7819
refl 7770
law 7821
subst 7781 7769 7392 7820 7822
subst 7773 7774 7408 7779 7823
+ 7755 1
* 112 7825
+ 7771 648
= 7826 7827
spec 6264 7751 6265
spec 7828 5 7829
subst 7768 7770 7408 7824 7830
refl 7765
law 7832
subst 7767 7760 7408 7831 7833
+ 1 7762
= 7763 7835
refl 7761
law 7837
subst 7836 70 7393 7513 7838
subst 7764 7765 7414 7834 7839
spec 6264 1 6265
spec 5429 7752 7841
subst 7759 7761 7414 7840 7842
subst 7759 7414 7395 7431 7843
= 7388 648
= 7387 1
+ 7752 1
+ 7756 5
= 7848 1
+ 7751 13
+ 7755 8
+ 5 7825
= 7851 7852
* 17 1941
+ 7854 8
+ 7854 1
+ 5 7856
= 7855 7857
all 7858
spec 34 7751 1274
spec 7859 1 7860
spec 7853 5 7861
+ 7751 8
+ 7755 18
= 7864 7825
refl 7863
law 7866
subst 7865 8 13 5619 7867
+ 7756 1
+ 7755 25
= 7869 7870
+ 7854 5
+ 7872 1
= 7873 7855
all 7874
spec 23 7751 1274
spec 7875 5 7876
spec 7871 1 7877
subst 7849 7863 7850 7868 7878
subst 7849 7850 7753 7862 7879
= 7387 13
= 7386 1
* 5 7402
* 17 7405
= 7884 1
+ 5 7751
spec 4722 7751 4723
* 5 7393
+ 1720 7888
* 17 2082
+ 5416 7890
= 7891 1
+ 5 7888
+ 17 7890
= 7894 25
= 7890 1
* 64 17
spec 6367 17 6368
* 59 17
* 69 112
= 7900 590
refl 7899
law 7902
subst 7901 59 64 7481 7903
= 1 7900
spec 84 17 7491
subst 7905 7899 7888 7906 7903
subst 7896 7899 7897 7904 7907
subst 7896 7897 7751 7898 7908
refl 7893
law 7910
subst 7895 7888 7751 7909 7911
+ 1 7890
= 7891 7913
refl 7889
law 7915
subst 7914 1720 5 5439 7916
subst 7892 7893 7886 7912 7917
spec 5446 7393 5447
subst 7885 7889 7886 7918 7919
subst 7885 7886 7752 7887 7920
= 7386 70
refl 753
law 7923
subst 7922 752 7402 7626 7924
subst 7882 7883 7752 7921 7925
refl 754
law 7927
subst 7881 753 7752 7926 7928
subst 7846 7847 7753 7880 7929
refl 755
law 7931
subst 7845 754 7753 7930 7932
subst 7750 7754 7395 7844 7933
refl 756
law 7935
subst 7749 755 7395 7934 7936
subst 7390 7731 7668 7748 7937
subst 7390 7668 7396 7730 7938
subst 7390 7396 758 7667 7939
gen 7940
gen 7941
gen 7942
mp 762 7384 7943
intro 7944
* 2672 5
* 3341 1
s 7947
= 7946 7948
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
= 58 269
imp 7956 89
all 7957
spec 4158 193 1274
spec 461 1 1274
mp 461 7959 7960
= 113 127
imp 7962 89
all 7963
imp 7964 89
imp 894 186
imp 4032 7966
spec 7032 17 7033
spec 7967 112 7968
+ 193 5
= 7970 17
spec 771 5 1274
+ 6 17
= 7973 1
+ 51 13
+ 168 5
= 1 7976
= 7976 1
+ 51 17
+ 7979 5
= 7980 1
+ 51 18
= 7982 457
refl 1702
law 7984
subst 7983 8 13 5619 7985
+ 7979 1
+ 51 25
= 7987 7988
spec 1704 5 1705
spec 7989 1 7990
subst 7981 1702 7975 7986 7991
= 7976 13
= 168 1
spec 4722 51 4723
+ 17 51
= 1 7996
= 7996 1
+ 17 0
s 7999
= 8000 193
add0 5
law 8002
refl 1794
law 8004
subst 8001 1793 5 8003 8005
addS 5 0
law 8007
subst 7998 1794 6 8006 8008
refl 1788
law 8010
subst 7997 1788 6 8009 8011
subst 7994 1788 1697 7995 8012
refl 7
law 8014
subst 7993 6 1697 8013 8015
subst 7978 1701 7975 7992 8016
subst 7977 7 7975 8017 8015
+ 457 5
spec 1703 5 1706
= 7973 42
refl 7970
law 8022
subst 8021 193 457 1807 8023
subst 7974 8019 7975 8020 8024
subst 7974 7975 7 8018 8025
subst 7974 7 17 1274 8026
mp 7971 7972 8027
intro 8028
mp 773 7969 8029
mp 7965 8030 1274
mp 4744 7961 8031
* 4312 5
s 7307
= 8033 8034
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
all 8039
imp 8040 89
* 2672 1
* 2671 2671
* 2671 8043
s 8044
= 8042 8045
imp 8046 89
all 8047
= 457 2671
imp 8049 89
all 8050
imp 8051 89
spec 701 730 1274
= 457 275
imp 8054 89
all 8055
imp 8056 89
imp 639 8057
imp 4927 8058
spec 646 168 1274
spec 8059 269 8060
mp 4923 8061 4958
mp 4205 8062 1274
mp 8052 8053 8063
* 270 543
s 8065
* 8066 5
s 7292
= 8067 8068
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
* 267 17
* 267 4311
* 8076 8077
+ 8078 5
* 4312 8079
= 8080 8034
imp 8081 89
all 8082
imp 8083 89
* 239 5
* 239 2671
* 8085 8086
+ 8087 1
spec 8073 8088 1274
* 2672 8088
* 3341 8087
s 8091
= 8090 8092
spec 8082 8087 1274
= 8080 1
* 2672 8087
+ 8096 8042
* 4312 8078
+ 8098 8033
= 8099 1
+ 8096 8045
* 4311 4311
* 4311 8102
s 8103
+ 8098 8104
= 8105 1
* 847 8087
s 8107
+ 8096 8108
* 3254 8078
s 8110
+ 8098 8111
= 8112 1
+ 2672 847
* 8114 8087
s 8115
+ 4312 3254
* 8117 8078
s 8118
* 1 8078
s 8120
= 8119 8121
= 1 3370
= 3370 1
+ 239 168
* 8125 405
s 8126
+ 267 239
* 8128 491
s 8129
= 8130 1
+ 2671 847
s 8132
= 1 8117
+ 4312 1
+ 4311 1
s 8136
= 8135 8137
spec 11 2671 1274
spec 8138 847 8139
refl 8114
law 8141
subst 8134 8114 8133 8140 8142
= 8130 193
* 8128 1
+ 278 294
= 8145 8146
+ 270 5
* 8148 1
* 270 1
+ 8150 59
= 8149 8151
all 8152
spec 80 239 1274
spec 8153 168 8154
spec 8147 405 8155
refl 8127
law 8157
subst 8144 8126 8132 8156 8158
subst 8131 8133 8114 8143 8159
* 1 491
s 8161
= 3370 8162
+ 239 17
s 8164
= 1 8128
addS 239 17
law 8167
refl 8125
law 8169
subst 8166 8125 8165 8168 8170
= 270 193
+ 267 112
= 1 8173
refl 8164
law 8175
subst 8174 8164 127 1274 8176
refl 267
law 8178
subst 8172 127 8164 8177 8179
subst 5581 8165 8125 8171 8180
refl 3341
law 8182
subst 8163 267 8125 8181 8183
subst 8124 8127 8114 8160 8184
subst 8123 3341 8114 8185 8183
refl 8116
law 8187
subst 8122 8114 3341 8186 8188
+ 8096 8107
s 8190
+ 8098 8110
s 8192
= 8193 193
= 1 8118
* 8117 1
* 4312 1
* 3254 1
+ 8197 8198
= 8196 8199
+ 8066 5
* 8201 1
* 8066 1
+ 8203 59
= 8202 8204
all 8205
spec 80 2672 1274
spec 8206 847 8207
spec 8200 8087 8208
refl 8115
law 8210
subst 8195 8115 8190 8209 8211
refl 8191
law 8213
subst 8194 8190 8115 8212 8214
addS 8096 8107
law 8216
subst 8113 8191 8116 8215 8217
subst 8113 8116 8092 8189 8218
+ 8098 193
= 8105 8220
= 1 8110
= 8110 1
* 168 8085
* 405 8086
* 8224 8225
* 491 8077
* 1 8227
= 8228 8103
* 239 8076
= 1 8230
= 8230 1
* 168 5
* 239 8233
* 239 17
* 267 8235
= 8236 278
refl 8234
law 8238
subst 8237 8233 405 1274 8239
+ 7755 2082
+ 6065 8241
+ 5 8242
= 1 8236
= 8236 1
+ 5 6065
* 6205 8246
* 5556 6048
= 8248 1
+ 8246 8241
+ 6048 1
+ 17 7453
= 8251 8252
spec 5320 6065 5321
spec 8253 8241 8254
* 51 8246
* 112 8246
+ 8256 8257
* 51 6048
* 127 6048
+ 8259 8260
= 8261 1
+ 8246 8257
+ 6048 8260
= 8264 8251
= 8260 1
+ 2082 7755
+ 1 2371
= 7425 8268
spec 15 2082 1274
spec 8269 7755 8270
* 112 6065
+ 148 8272
* 127 6044
+ 146 8274
= 8275 1
+ 2082 8272
+ 2371 8274
= 8278 7425
= 8274 1
* 5 703
* 17 6038
= 8282 70
refl 8281
law 8284
subst 8283 703 6044 6459 8285
* 2082 17
* 2371 1
* 17 5915
= 8288 8289
spec 7489 112 7490
spec 8290 17 8291
* 148 17
* 146 112
= 8294 590
refl 8293
law 8296
subst 8295 148 2082 6793 8297
= 1 8294
* 146 1
* 127 70
= 8300 8301
spec 6768 5 6769
spec 8302 17 8303
subst 8299 8293 8272 8304 8297
subst 8280 8293 8287 8298 8305
subst 8280 8287 8281 8292 8306
subst 8280 8281 7755 8286 8307
refl 8277
law 8309
subst 8279 8272 7755 8308 8310
+ 1 8274
= 8275 8312
refl 8273
law 8314
subst 8313 148 2082 6793 8315
subst 8276 8277 8267 8311 8316
* 127 25
+ 146 5915
= 8318 8319
* 269 8
+ 5917 5572
= 8321 8322
all 8323
spec 74 112 1274
spec 8324 5 8325
spec 8320 6065 8326
subst 8266 8273 8267 8317 8327
subst 8266 8267 8241 8271 8328
refl 8263
law 8330
subst 8265 8257 8241 8329 8331
+ 1 8260
= 8261 8333
= 8259 1
* 51 6065
+ 386 8336
+ 2565 6839
= 8338 1
+ 5 8336
+ 17 6839
= 8341 25
spec 56 6065 1274
refl 8340
law 8344
subst 8342 8336 6065 8343 8345
+ 1 6839
= 8338 8347
refl 8337
law 8349
subst 8348 386 5 6853 8350
subst 8339 8340 8246 8346 8351
spec 6860 6065 6861
subst 8335 8337 8246 8352 8353
refl 8258
law 8355
subst 8334 8256 8246 8354 8356
subst 8262 8263 8250 8332 8357
spec 6951 8246 6952
subst 8249 8258 8250 8358 8359
subst 8249 8250 8243 8255 8360
* 6205 8233
* 5556 8235
= 8363 6949
= 8235 1
* 7979 5
* 6205 17
= 8367 1
+ 386 69
+ 2565 703
= 8370 1
+ 5 69
+ 17 703
= 8373 25
refl 8372
law 8375
subst 8374 69 6065 7656 8376
= 8370 7780
refl 8369
law 8379
subst 8378 386 5 6853 8380
subst 8371 8372 8246 8377 8381
= 6930 6933
spec 1775 17 1776
spec 8383 5 8384
subst 8368 8369 8246 8382 8385
= 8235 7393
= 239 1
spec 3835 51 3836
= 1 6413
= 6413 1
= 6418 193
add0 17
law 8393
refl 8000
law 8395
subst 8392 7999 17 8394 8396
addS 17 0
law 8398
subst 8391 8000 168 8397 8399
refl 7996
law 8401
subst 8390 7996 168 8400 8402
subst 8388 7996 7979 8389 8403
refl 8233
law 8405
subst 8387 168 7979 8404 8406
subst 8365 8366 8246 8386 8407
refl 8362
law 8409
subst 8364 8233 8246 8408 8410
* 1 8235
= 8236 8412
subst 8413 239 6205 6431 8239
subst 8245 8362 8247 8411 8414
subst 8245 8247 8243 8361 8415
subst 8244 8234 8243 8416 8239
+ 5 2082
* 7979 8418
+ 17 2371
* 6205 8420
= 8421 1
+ 6065 7755
+ 8418 8423
+ 6044 7854
+ 8420 8425
= 8426 1
+ 2082 8423
+ 5 8428
+ 2371 8425
+ 17 8430
= 8431 25
= 8430 1
+ 6065 8267
+ 2371 7854
+ 6044 8435
= 8436 7453
refl 8434
law 8438
subst 8437 8267 8241 8271 8439
+ 2371 7453
+ 6044 7425
= 8441 8442
+ 1030 8
+ 1030 1
+ 5 8445
= 8444 8446
all 8447
spec 34 2082 1274
spec 8448 6065 8449
spec 8443 7755 8450
subst 8433 8434 8242 8440 8451
refl 8429
law 8453
subst 8432 8428 8242 8452 8454
+ 8420 1
+ 17 7425
= 8456 8457
spec 5320 2082 5321
spec 8458 8423 8459
subst 8427 8429 8243 8455 8460
* 51 8418
* 17 8418
+ 8462 8463
* 51 8420
* 112 8420
+ 8465 8466
= 8467 1
+ 8418 8463
+ 8420 8466
= 8470 8456
= 8466 1
+ 69 7890
* 112 2371
+ 703 8474
= 8475 1
+ 6065 7890
+ 6044 8474
= 8478 7453
= 8474 1
* 6065 112
spec 7527 112 7528
* 703 127
= 8483 5907
refl 7900
law 8485
subst 8484 69 6065 7656 8486
= 1 8483
spec 7798 112 7799
subst 8488 7900 7890 8489 8486
subst 8480 7900 8481 8487 8490
subst 8480 8481 7755 8482 8491
refl 8477
law 8493
subst 8479 7890 7755 8492 8494
+ 1 8474
= 8475 8496
refl 8473
law 8498
subst 8497 69 6065 7656 8499
subst 8476 8477 8423 8495 8500
* 112 25
+ 703 648
= 8502 8503
spec 6264 5 6265
spec 8504 2082 8505
subst 8472 8473 8423 8501 8506
refl 8469
law 8508
subst 8471 8463 8423 8507 8509
+ 1 8466
= 8467 8511
= 8465 1
+ 386 7563
* 51 2371
+ 2565 8515
= 8516 1
+ 5 7563
+ 17 8515
= 8519 25
spec 56 2082 1274
refl 8518
law 8522
subst 8520 7563 2082 8521 8523
+ 1 8515
= 8516 8525
refl 8514
law 8527
subst 8526 386 5 6853 8528
subst 8517 8518 8418 8524 8529
spec 6860 2082 6861
subst 8513 8514 8418 8530 8531
refl 8464
law 8533
subst 8512 8462 8418 8532 8534
subst 8468 8469 8424 8510 8535
spec 8383 8418 8384
subst 8422 8464 8424 8536 8537
subst 8422 8424 8243 8461 8538
* 7979 8085
* 6205 8076
= 8541 6930
= 8076 1
* 6205 5
* 5556 17
= 8545 1
+ 386 148
+ 2565 146
= 8548 1
+ 5 148
+ 17 146
= 8551 25
refl 8550
law 8553
subst 8552 148 2082 6793 8554
+ 1 146
= 8548 8556
refl 8547
law 8558
subst 8557 386 5 6853 8559
subst 8549 8550 8418 8555 8560
spec 6951 5 6952
subst 8546 8547 8418 8561 8562
= 8076 7393
refl 8085
law 8565
subst 8564 239 6205 6431 8566
subst 8543 8544 8418 8563 8567
refl 8540
law 8569
subst 8542 8085 8418 8568 8570
* 1 8076
= 8230 8572
refl 8224
law 8574
subst 8573 168 7979 8404 8575
subst 8232 8540 8419 8571 8576
subst 8232 8419 8243 8539 8577
subst 8232 8243 8234 8417 8578
subst 8232 8234 2671 8240 8579
subst 8231 8224 2671 8580 8575
* 4311 1
= 8582 8103
= 1 8227
= 8227 1
* 405 239
* 8586 2671
* 491 267
* 8588 4311
* 1 4311
= 8589 8590
* 491 1
= 8592 8161
spec 66 405 1274
spec 8593 239 8594
refl 8587
law 8596
subst 8591 8586 2671 8595 8597
= 1 8589
* 8588 1
* 491 278
= 8600 8601
* 543 5
* 8603 1
* 543 59
= 8604 8605
all 8606
spec 86 405 1274
spec 8607 239 8608
spec 8602 2671 8609
subst 8599 8587 8225 8610 8597
subst 8585 8587 8043 8598 8611
refl 8225
law 8613
subst 8584 8225 8043 8612 8614
refl 8044
law 8616
subst 8583 8043 8225 8615 8617
subst 8229 2671 8224 8581 8618
* 8076 1
* 3254 8620
* 8230 8592
= 8621 8622
* 3300 59
* 543 1
* 275 8625
= 8624 8626
all 8627
* 270 17
* 8629 59
* 563 70
= 8630 8631
all 8632
all 8633
spec 709 168 1274
spec 8634 405 8635
spec 8628 8085 8636
spec 8623 8086 8637
subst 8223 8226 8044 8619 8638
refl 8107
law 8640
subst 8222 8107 8044 8639 8641
refl 8101
law 8643
subst 8221 8044 8107 8642 8644
subst 8106 8109 8092 8219 8645
+ 8098 1
= 8099 8647
refl 8097
law 8649
subst 8648 8042 8045 1274 8650
subst 8100 8101 8092 8646 8651
+ 8078 1
* 4312 8653
+ 8098 8197
= 8654 8655
* 8066 8
+ 8067 8203
= 8657 8658
all 8659
spec 74 2672 1274
spec 8660 8087 8661
spec 8656 1 8662
subst 8095 8097 8092 8652 8663
mp 8093 8094 8664
intro 8665
mp 8084 8089 8666
intro 8667
mp 8075 1274 8668
intro 8669
gen 8670
mp 8048 8064 8671
intro 8672
dne 8673
mp 8041 1274 8674
intro 8675
gen 8676
mp 7958 8032 8677
intro 8678
dne 8679
mp 7955 1274 8680
intro 8681
gen 8682
mp 218 1274 8683
intro 8684
dne 8685
intro 8686
intro 8687
intro 8688
intro 8689
gen 8690
gen 8691
gen 8692
gen 8693
mp 751 7945 8694
intro 8695
* 6038 69
= 8697 1
* 112 83
* 112 69
* 127 8700
= 8701 1
* 112 6366
* 146 148
= 1 8704
spec 8302 70 8303
refl 705
law 8707
subst 8705 705 8703 8706 8708
= 8701 5915
= 8700 1
* 17 148
= 1 8712
= 8712 1
= 8712 70
refl 6366
law 8716
subst 8715 70 7393 7513 8717
subst 8714 7888 7751 7909 8718
subst 8713 6366 7751 8719 8717
* 17 64
= 8272 1
* 1 69
= 8281 59
refl 8723
law 8725
subst 8724 69 6065 7656 8726
* 7393 5
spec 7505 5 7506
* 70 5
= 8293 7393
refl 8730
law 8732
subst 8731 70 7393 7513 8733
= 1 8293
spec 7488 5 7518
subst 8735 8730 8721 8736 8733
subst 8722 8730 8728 8734 8737
subst 8722 8728 8723 8729 8738
subst 8722 8723 7751 8727 8739
= 8700 648
refl 83
law 8742
subst 8741 59 64 7481 8743
subst 8711 8721 7751 8740 8744
subst 8711 7751 6366 8720 8745
refl 8699
law 8747
subst 8710 83 6366 8746 8748
subst 8702 8703 705 8709 8749
spec 6767 59 6770
subst 8698 8699 705 8750 8751
gen 8752
gen 8753
gen 8754
gen 8755
mp 710 8696 8756
intro 8757
spec 693 1 1274
mp 639 8759 1274
* 168 1
* 17 227
s 8762
= 8761 8763
imp 8764 89
all 8765
imp 8766 89
s 59
* 6 8768
= 8769 696
spec 8765 8768 1274
s 64
* 193 8772
* 1 1536
s 8774
= 8773 8775
subst 2941 5 193 1274 2943
* 6 5
s 8778
* 2925 8779
= 8780 1
+ 1536 8774
+ 1536 8782
+ 1536 8783
+ 1 8784
+ 1 8785
+ 1 8786
+ 51 8787
+ 51 8788
* 193 1561
s 8790
* 6 241
s 8792
= 1 8793
= 8793 1
+ 8788 51
+ 233 695
+ 233 8797
+ 233 8798
+ 5 8799
+ 5 8800
+ 5 8801
+ 51 8802
+ 8803 51
= 8804 1
+ 8787 51
+ 51 8806
+ 8802 51
+ 51 8808
= 8809 457
= 8808 1
+ 51 8786
+ 1 8812
spec 1827 8786 1829
+ 8786 51
+ 1 8815
+ 8801 51
+ 5 8817
= 8818 8
= 8817 1
+ 51 8785
+ 1 8821
spec 1827 8785 1829
+ 8785 51
+ 1 8824
+ 8800 51
+ 5 8826
= 8827 8
= 8826 1
+ 51 8784
+ 1 8830
spec 1827 8784 1829
+ 8784 51
+ 1 8833
+ 8799 51
+ 5 8835
= 8836 8
= 8835 1
+ 51 8783
+ 1536 8839
+ 233 457
+ 51 234
= 8841 8842
spec 1903 51 1904
spec 8843 8783 8844
+ 8783 51
+ 1536 8846
+ 8798 51
+ 233 8848
= 8849 234
= 8848 1
+ 51 8782
+ 1536 8852
spec 8843 8782 8844
+ 8782 51
+ 1536 8855
+ 8797 51
+ 233 8857
= 8858 234
= 8857 1
+ 51 8774
+ 1536 8861
spec 8843 8774 8844
+ 8774 51
+ 1536 8864
+ 695 51
+ 233 8866
= 8867 234
+ 695 1
+ 1 695
= 8869 8870
spec 15 8774 1274
spec 8871 51 8872
refl 8865
law 8874
subst 8868 8864 8861 8873 8875
+ 8797 1
+ 233 8869
= 8877 8878
+ 1641 1
= 8880 1900
all 8881
spec 23 1536 1274
spec 8882 8774 8883
spec 8879 51 8884
subst 8860 8865 8862 8876 8885
subst 8860 8862 8852 8863 8886
refl 8856
law 8888
subst 8859 8855 8852 8887 8889
+ 8798 1
+ 233 8877
= 8891 8892
spec 8882 8782 8883
spec 8893 51 8894
subst 8851 8856 8853 8890 8895
subst 8851 8853 8839 8854 8896
refl 8847
law 8898
subst 8850 8846 8839 8897 8899
+ 8799 1
+ 233 8891
= 8901 8902
spec 8882 8783 8883
spec 8903 51 8904
subst 8838 8847 8840 8900 8905
subst 8838 8840 8830 8845 8906
refl 8834
law 8908
subst 8837 8833 8830 8907 8909
+ 8800 1
+ 5 8901
= 8911 8912
spec 22 8784 1854
spec 8913 51 8914
subst 8829 8834 8831 8910 8915
subst 8829 8831 8821 8832 8916
refl 8825
law 8918
subst 8828 8824 8821 8917 8919
+ 8801 1
+ 5 8911
= 8921 8922
spec 22 8785 1854
spec 8923 51 8924
subst 8820 8825 8822 8920 8925
subst 8820 8822 8812 8823 8926
refl 8816
law 8928
subst 8819 8815 8812 8927 8929
+ 8802 1
+ 5 8921
= 8931 8932
spec 22 8786 1854
spec 8933 51 8934
subst 8811 8816 8813 8930 8935
subst 8811 8813 8788 8814 8936
refl 8807
law 8938
subst 8810 8806 8788 8937 8939
+ 8803 1
+ 51 8931
= 8941 8942
spec 1704 8787 1705
spec 8943 51 8944
subst 8805 8807 8789 8940 8945
s 8788
= 1 8804
+ 8788 0
s 8949
+ 8803 0
s 8951
= 8952 193
add0 8788
law 8954
refl 8950
law 8956
subst 8953 8949 8788 8955 8957
addS 8788 0
law 8959
subst 8805 8950 8947 8958 8960
refl 8796
law 8962
subst 8948 8796 8947 8961 8963
= 8793 193
= 8792 1
* 457 1693
+ 51 1821
* 1697 8968
= 8969 1
+ 1 8783
+ 1693 8971
+ 5 8798
+ 8968 8973
= 8974 1
+ 1692 8971
+ 51 8976
+ 1821 8973
+ 51 8978
= 8979 457
= 8978 1
+ 1691 8971
+ 1 8982
+ 1820 8973
+ 5 8984
= 8985 8
= 8984 1
+ 1536 8971
+ 1 8988
+ 233 8973
+ 5 8990
= 8991 8
spec 1899 8783 1905
refl 8989
law 8994
subst 8992 8988 8785 8993 8995
spec 1853 8971 1855
subst 8987 8989 8786 8996 8997
refl 8983
law 8999
subst 8986 8982 8786 8998 9000
spec 1864 8971 1865
subst 8981 8983 8787 9001 9002
refl 8977
law 9004
subst 8980 8976 8787 9003 9005
+ 8968 1
+ 51 1862
= 9007 9008
spec 1704 1692 1705
spec 9009 8971 9010
subst 8975 8977 8788 9006 9011
* 51 1693
* 1 1693
+ 9013 9014
* 51 8968
* 5 8968
+ 9016 9017
= 9018 1
+ 1693 9014
+ 8968 9017
= 9021 9007
= 9017 1
* 1 1692
+ 52 9024
* 5 1821
+ 1720 9026
= 9027 1
+ 1 9024
+ 5 9026
= 9030 8
= 9026 1
* 1 1691
+ 1536 9033
* 5 1820
+ 233 9035
= 9036 234
* 5 8
+ 233 59
= 9038 9039
spec 73 1 1731
spec 9040 1536 9041
refl 9034
law 9043
subst 9037 9033 8782 9042 9044
spec 9040 1691 9041
subst 9032 9034 8783 9045 9046
refl 9029
law 9048
subst 9031 9024 8783 9047 9049
+ 1 9026
= 9027 9051
refl 9025
law 9053
subst 9052 52 1 1724 9054
subst 9028 9029 8971 9050 9055
spec 1730 1692 1732
subst 9023 9025 8971 9056 9057
refl 9020
law 9059
subst 9022 9014 8971 9058 9060
+ 1 9017
= 9018 9062
= 9016 1
* 51 1692
+ 1741 9065
* 51 1821
+ 1741 9067
= 9068 1
+ 51 9065
+ 51 9067
= 9071 457
= 9067 1
* 51 1691
+ 55 9074
* 51 1820
+ 386 9076
= 9077 1
+ 1 9074
+ 5 9076
= 9080 8
= 9076 1
* 51 1536
+ 55 9083
* 51 233
+ 386 9085
= 9086 1
+ 1 9083
+ 5 9085
= 9089 8
spec 56 1536 1274
refl 9088
law 9092
subst 9090 9083 1536 9091 9093
+ 1 9085
= 9086 9095
refl 9084
law 9097
subst 9096 55 1 1748 9098
subst 9087 9088 1691 9094 9099
spec 1763 1 1764
spec 1762 1536 9101
subst 9082 9084 1691 9100 9102
refl 9079
law 9104
subst 9081 9074 1691 9103 9105
+ 1 9076
= 9077 9107
refl 9075
law 9109
subst 9108 55 1 1748 9110
subst 9078 9079 1692 9106 9111
spec 1762 1691 9101
subst 9073 9075 1692 9112 9113
refl 9070
law 9115
subst 9072 9065 1692 9114 9116
+ 1 9067
= 9068 9118
refl 9066
law 9120
subst 9119 1741 51 1754 9121
subst 9069 9070 1693 9117 9122
spec 1759 1692 1765
subst 9064 9066 1693 9123 9124
refl 9015
law 9126
subst 9063 9013 1693 9125 9127
subst 9019 9020 8972 9061 9128
spec 1774 1693 1777
subst 8970 9015 8972 9129 9130
subst 8970 8972 8788 9012 9131
* 457 1561
* 1697 241
= 9134 1772
refl 9133
law 9136
subst 9135 1561 1693 1817 9137
* 1 241
= 8792 9139
refl 8790
law 9141
subst 9140 193 457 1807 9142
subst 8966 9133 8967 9138 9143
subst 8966 8967 8788 9132 9144
refl 8791
law 9146
subst 8965 8790 8788 9145 9147
subst 8795 8947 8796 8964 9148
subst 8795 8796 8789 8946 9149
subst 8794 8791 8789 9150 9147
+ 51 457
* 9152 1824
+ 51 1697
+ 51 1820
* 9154 9155
= 9156 1
+ 1 8971
+ 51 9158
+ 1824 9159
+ 5 8973
+ 51 9161
+ 9155 9162
= 9163 1
+ 1691 9159
+ 51 9165
+ 1820 9162
+ 51 9167
= 9168 457
= 9167 1
+ 1536 9159
+ 1 9171
+ 233 9162
+ 5 9173
= 9174 8
= 9173 1
+ 1536 9158
+ 51 9177
+ 233 9161
+ 51 9179
= 9180 457
= 9179 1
spec 1899 8971 1905
subst 9182 8989 8786 8996 9183
refl 9178
law 9185
subst 9181 9177 8786 9184 9186
spec 8843 9158 8844
subst 9176 9178 8812 9187 9188
refl 9172
law 9190
subst 9175 9171 8812 9189 9191
spec 1853 9159 1855
subst 9170 9172 8813 9192 9193
subst 9170 8813 8788 8814 9194
refl 9166
law 9196
subst 9169 9165 8788 9195 9197
+ 9155 1
+ 51 1851
= 9199 9200
spec 1704 1691 1705
spec 9201 9159 9202
subst 9164 9166 8789 9198 9203
* 51 1824
* 457 1824
+ 9205 9206
* 51 9155
* 1697 9155
+ 9208 9209
= 9210 1
+ 1824 9206
+ 9155 9209
= 9213 9199
= 9209 1
+ 1 8782
+ 1824 9216
+ 5 8797
+ 9155 9218
= 9219 1
+ 1691 9216
+ 51 9221
+ 1820 9218
+ 51 9223
= 9224 457
= 9223 1
+ 1536 9216
+ 1 9227
+ 233 9218
+ 5 9229
= 9230 8
spec 1899 8782 1905
refl 9228
law 9233
subst 9231 9227 8971 9232 9234
spec 1853 9216 1855
subst 9226 9228 9158 9235 9236
refl 9222
law 9238
subst 9225 9221 9158 9237 9239
spec 9201 9216 9202
subst 9220 9222 9159 9240 9241
* 1 1824
+ 9205 9243
* 5 9155
+ 9208 9245
= 9246 1
+ 1824 9243
+ 9155 9245
= 9249 9199
= 9245 1
+ 52 9033
+ 1720 9035
= 9253 1
+ 1 9033
+ 5 9035
= 9256 8
refl 9255
law 9258
subst 9257 9033 8782 9042 9259
+ 1 9035
= 9253 9261
refl 9252
law 9263
subst 9262 52 1 1724 9264
subst 9254 9255 9216 9260 9265
spec 1730 1691 1732
subst 9251 9252 9216 9266 9267
refl 9248
law 9269
subst 9250 9243 9216 9268 9270
+ 1 9245
= 9246 9272
= 9208 1
+ 1741 9074
+ 1741 9076
= 9276 1
+ 51 9074
+ 51 9076
= 9279 457
refl 9278
law 9281
subst 9280 9074 1691 9103 9282
= 9276 9107
refl 9275
law 9285
subst 9284 1741 51 1754 9286
subst 9277 9278 1824 9283 9287
spec 1759 1691 1765
subst 9274 9275 1824 9288 9289
refl 9244
law 9291
subst 9273 9205 1824 9290 9292
subst 9247 9248 9217 9271 9293
spec 1774 1824 1777
subst 9215 9244 9217 9294 9295
subst 9215 9217 9159 9242 9296
refl 9212
law 9298
subst 9214 9206 9159 9297 9299
+ 1 9209
= 9210 9301
refl 9207
law 9303
subst 9302 9205 1824 9290 9304
subst 9211 9212 9160 9300 9305
* 9154 1
+ 55 1772
= 9307 9308
spec 1775 457 1776
spec 9309 1824 9310
subst 9157 9207 9160 9306 9311
subst 9157 9160 8789 9204 9312
* 193 1
s 9314
* 9152 9315
* 9154 8779
= 9317 9307
= 8779 1
s 1691
= 1 1833
+ 1691 0
s 9322
+ 1820 0
s 9324
= 9325 193
add0 1691
law 9327
refl 9323
law 9329
subst 9326 9322 1691 9328 9330
addS 1691 0
law 9332
subst 1836 9323 9320 9331 9333
refl 1831
law 9335
subst 9321 1831 9320 9334 9336
= 8779 193
= 8778 1
* 457 1
* 1697 5
= 9341 1
+ 55 1536
+ 386 233
= 9344 1722
refl 9343
law 9346
subst 9345 55 1 1748 9347
spec 1774 1 1777
subst 9342 9343 1691 9348 9349
= 8778 64
refl 9314
law 9352
subst 9351 193 457 1807 9353
subst 9339 9340 1691 9350 9354
refl 9315
law 9356
subst 9338 9314 1691 9355 9357
subst 9319 9320 1831 9337 9358
subst 9319 1831 1824 1858 9359
refl 9316
law 9361
subst 9318 9315 1824 9360 9362
* 1 8779
= 8780 9364
s 193
= 2925 1
+ 457 51
+ 1697 51
= 9369 1
+ 51 1785
+ 51 1788
= 9372 457
refl 9371
law 9374
subst 9373 1785 457 1787 9375
spec 1703 51 1706
subst 9370 9371 9152 9376 9377
s 457
= 1 9369
+ 457 0
s 9381
+ 1697 0
s 9383
= 9384 193
add0 457
law 9386
refl 9382
law 9388
subst 9385 9381 457 9387 9389
addS 457 0
law 9391
subst 9370 9382 9379 9390 9392
refl 9368
law 9394
subst 9380 9368 9379 9393 9395
= 2925 193
refl 9366
law 9398
subst 9397 193 457 1807 9399
subst 9367 9379 9368 9396 9400
subst 9367 9368 9152 9378 9401
* 9366 9315
refl 9403
law 9404
subst 9365 9366 9152 9402 9405
subst 8781 9316 9153 9363 9406
subst 8781 9153 8789 9313 9407
subst 8781 8789 8791 9151 9408
subst 8776 193 5 8777 9409
mp 8770 8771 9410
intro 9411
mp 8767 1274 9412
intro 9413
gen 9414
mp 196 8760 9415
intro 9416
dne 9417
intro 9418
gen 9419
mp 702 8758 9420
intro 9421
spec 198 1 1274
= 0 1
imp 9424 89
imp 639 9425
spec 189 0 1274
spec 9426 1 9427
mp 639 9428 1274
subst 7286 1 0 1274 7288
mp 9424 9429 9430
intro 9431
mp 192 9423 9432
intro 9433
gen 9434
mp 694 9422 9435
intro 9436
= 8 239
imp 9438 89
all 9439
imp 9440 89
imp 9441 678
imp 639 9442
all 9443
imp 9444 682
imp 9445 89
imp 9446 89
imp 639 9447
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
imp 690 9452
all 9453
= 8 0
imp 9455 89
all 9456
imp 9457 89
imp 9458 678
imp 639 9459
all 9460
imp 9461 200
imp 9462 89
imp 9463 89
imp 639 9464
imp 9465 89
imp 9466 89
all 9467
imp 9468 89
ind 690
= 59 168
imp 9471 89
all 9472
imp 9473 89
imp 9458 9474
imp 639 9475
all 9476
imp 102 89
imp 9477 9478
imp 9479 89
imp 9480 89
imp 461 9481
imp 9482 89
spec 9467 193 1274
mp 461 1274 7960
= 457 0
imp 9486 89
all 9487
imp 9488 89
spec 181 0 1274
imp 108 639
imp 635 9491
all 9492
spec 125 51 1274
spec 9493 1 9494
spec 9492 0 9495
mp 639 9496 1274
mp 9458 9497 1274
mp 9489 9490 9498
intro 9499
dne 9500
intro 9501
intro 9502
gen 9503
mp 9477 1274 9504
mp 102 9505 4688
intro 9506
mp 9480 9485 9507
intro 9508
mp 9483 9484 9509
intro 9510
mp 9469 9470 9511
= 8 267
imp 9513 89
all 9514
imp 9515 89
imp 9516 678
imp 639 9517
all 9518
imp 894 89
imp 9519 9520
imp 9521 89
imp 9522 89
imp 639 9523
imp 9524 89
imp 9525 89
all 9526
imp 9527 89
* 5 168
= 457 9529
imp 9530 89
all 9531
imp 9532 89
* 17 239
= 59 9534
imp 9535 89
all 9536
imp 9537 89
imp 9441 9538
imp 639 9539
all 9540
= 113 9529
imp 9542 89
all 9543
imp 9544 89
imp 9545 89
imp 9541 9546
imp 9547 89
imp 9548 89
imp 9533 9549
imp 9550 89
spec 9526 1811 1274
= 457 168
imp 9553 89
all 9554
imp 9555 89
spec 646 1 1274
spec 645 6 9557
mp 639 9558 1274
spec 461 5 1274
mp 9556 9559 9560
mp 9533 1274 9561
= 1 168
imp 9563 89
= 70 112
imp 9565 89
all 9566
imp 9567 89
= 70 148
imp 9569 89
all 9570
imp 9571 89
imp 9568 9572
spec 659 1 1274
spec 658 5 9574
spec 9573 168 9575
imp 718 766
imp 639 9577
spec 9578 1 1274
mp 639 9579 1274
spec 661 17 7270
spec 209 168 7268
mp 9441 9582 1274
mp 9564 9583 1274
mp 306 9581 9584
mp 674 9580 9585
mp 678 9576 9586
mp 9538 1274 9587
intro 9588
= 64 9529
spec 9536 5 1274
= 7393 9534
subst 7286 1 168 1274 7288
* 1 239
= 294 9594
spec 66 168 1274
spec 9595 5 9596
subst 9592 168 1 9593 9597
mp 9590 9591 9598
intro 9599
mp 9538 1274 9600
intro 9601
mp 9564 9589 9602
intro 9603
dne 9604
intro 9605
intro 9606
gen 9607
mp 9541 1274 9608
= 8 9529
imp 9610 89
all 9611
imp 9612 89
spec 3827 1 3828
spec 4868 1811 9614
mp 121 9615 1274
spec 669 1 1274
spec 668 6 9617
mp 9556 9618 9560
mp 9613 9616 9619
mp 9545 9609 9620
intro 9621
mp 9548 9562 9622
intro 9623
mp 9551 9552 9624
intro 9625
intro 9626
mp 121 1274 1274
intro 9628
intro 9629
mp 683 1274 9630
intro 9631
dne 9632
mp 121 9627 9633
intro 9634
mp 681 1274 1274
intro 9636
intro 9637
mp 683 1274 9638
intro 9639
dne 9640
mp 681 9635 9641
intro 9642
mp 684 1274 1274
intro 9644
intro 9645
mp 686 1274 9646
intro 9647
dne 9648
mp 684 9643 9649
intro 9650
mp 686 1274 4010
intro 9652
dne 9653
mp 639 9651 9654
intro 9655
mp 687 9656 1274
mp 9528 1274 9657
intro 9658
gen 9659
mp 689 1274 9660
intro 9661
dne 9662
intro 9663
gen 9664
mp 9454 9512 9665
gen 9666
mp 692 9437 9667
intro 9668
+ 5416 1
= 9670 69
imp 9671 89
all 9672
imp 9673 89
= 25 5416
imp 9675 89
all 9676
imp 9677 89
= 113 6250
imp 9679 89
all 9680
imp 9681 89
+ 6250 1
= 9683 5
imp 9684 89
all 9685
imp 9686 89
imp 9687 121
imp 9682 9688
spec 4869 1720 4870
spec 9689 59 9690
= 5 1720
imp 1397 121
spec 110 5 1274
spec 9693 1720 9694
= 1 5416
refl 1720
law 9697
subst 9696 1720 5 5439 9698
mp 9692 9695 9699
mp 9678 9691 9700
= 9683 148
imp 9702 89
all 9703
imp 9704 89
imp 639 9705
imp 7077 9706
= 147 6261
imp 9708 89
all 9709
imp 9710 89
imp 108 9711
imp 4919 9712
all 9713
= 1504 112
imp 9715 89
all 9716
imp 9717 89
* 269 17
+ 9719 1
= 9720 148
imp 9721 89
all 9722
imp 9723 89
imp 108 9724
imp 9718 9725
all 9726
all 9727
spec 157 5 1274
spec 9728 5 9729
spec 9714 51 9730
spec 9707 1 9731
mp 4045 9732 4047
mp 639 9733 1274
mp 9674 9701 9734
intro 9735
gen 9736
gen 9737
mp 670 9669 9738
intro 9739
+ 7996 1
= 9741 1788
imp 9742 89
all 9743
imp 9744 89
= 6130 18
imp 9746 89
all 9747
imp 9748 89
imp 9749 4866
all 9750
spec 166 5 1274
spec 9751 1 9752
spec 164 51 9753
= 169 1788
imp 9755 89
all 9756
imp 9757 89
= 9741 168
imp 9759 89
all 9760
imp 9761 89
+ 6413 1
= 9763 239
imp 9764 89
all 9765
imp 9766 89
= 9763 5
imp 9768 89
all 9769
imp 9770 89
imp 2195 9771
imp 9767 9772
+ 5582 1
= 9774 17
imp 9775 89
all 9776
imp 9777 89
= 9774 5
imp 9779 89
all 9780
imp 9781 89
imp 108 9782
imp 9778 9783
all 9784
spec 125 1788 1274
spec 9785 6 9786
spec 9773 1785 9787
= 1788 6
imp 7998 9771
spec 110 1788 1274
spec 9790 6 9791
refl 6
law 9793
subst 9563 6 1697 8013 9794
subst 7998 1697 6 9795 7995
mp 9789 9792 9796
mp 9762 9788 9797
= 7 1788
imp 9799 89
all 9800
imp 9801 89
= 240 168
imp 9803 89
all 9804
imp 9805 89
imp 186 2195
imp 9806 9807
spec 2208 193 2209
spec 9808 1785 9809
mp 173 9810 1274
= 193 1785
imp 1784 186
spec 110 193 1274
spec 9813 1785 9814
subst 1789 1785 457 1787 1805
subst 1784 457 1785 9816 1807
mp 9812 9815 9817
mp 9802 9811 9818
mp 9758 9798 9819
mp 9745 9754 9820
intro 9821
gen 9822
gen 9823
mp 663 9740 9824
intro 9825
= 5915 703
imp 9827 89
all 9828
imp 9829 89
* 112 64
= 9831 69
spec 9828 64 1274
* 127 6065
= 9834 1
* 648 5
* 6261 17
= 9837 7393
refl 9836
law 9839
subst 9838 648 17 1274 9840
= 1 9837
spec 6768 1 6769
spec 6296 5 9843
subst 9842 9836 9831 9844 9840
subst 9835 9836 69 9841 9845
mp 9832 9833 9846
intro 9847
mp 9830 1274 9848
intro 9849
gen 9850
mp 651 1274 9851
intro 9852
dne 9853
intro 9854
gen 9855
gen 9856
gen 9857
mp 660 9826 9858
intro 9859
+ 1741 1
= 9861 69
imp 9862 89
all 9863
imp 9864 89
= 457 1741
imp 9866 89
all 9867
imp 9868 89
= 9861 5
imp 9870 89
all 9871
imp 9872 89
imp 9873 639
imp 9869 9874
spec 9493 1741 9494
spec 9875 59 9876
= 51 1741
= 51 1
imp 9879 639
spec 110 51 1274
spec 9880 1741 9881
= 1 1741
refl 1741
law 9884
subst 9883 1741 51 1754 9885
mp 9878 9882 9886
mp 9869 9877 9887
= 9861 148
imp 9889 89
all 9890
imp 9891 89
imp 639 9892
imp 828 9893
= 4938 6261
imp 9895 89
all 9896
imp 9897 89
imp 108 9898
imp 714 9899
all 9900
spec 4953 5 4954
spec 9901 51 9902
spec 9894 1 9903
mp 635 9904 1274
mp 639 9905 1274
mp 9865 9888 9906
intro 9907
intro 9908
gen 9909
gen 9910
mp 647 9860 9911
intro 9912
= 268 2247
imp 9914 89
all 9915
imp 9916 89
+ 2252 127
= 17 9918
imp 9919 89
all 9920
imp 9921 89
imp 9922 89
imp 9917 9923
imp 9924 89
imp 9925 89
imp 2241 9926
imp 9927 89
imp 9928 89
imp 400 9929
imp 9930 89
imp 9931 89
all 9932
imp 9933 89
imp 9934 89
all 9935
imp 9936 89
= 240 2247
imp 9938 89
all 9939
imp 9940 89
+ 2252 112
= 17 9942
imp 9943 89
all 9944
imp 9945 89
imp 9946 89
imp 9941 9947
imp 9948 89
imp 9949 89
imp 2241 9950
imp 9951 89
imp 9952 89
imp 400 9953
imp 9954 89
imp 9955 89
all 9956
imp 9957 89
imp 9958 89
all 9959
imp 9960 89
imp 9961 104
imp 9937 9962
all 9963
all 9964
imp 629 9965
all 9966
imp 404 507
all 9968
all 9969
= 268 387
imp 9971 89
all 9972
imp 9973 89
+ 392 127
= 17 9975
imp 9976 89
all 9977
imp 9978 89
imp 9979 89
imp 9974 9980
imp 9981 89
imp 9982 89
imp 9970 9983
imp 9984 89
imp 9985 89
imp 400 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
imp 9991 89
all 9992
imp 9993 89
imp 9970 441
imp 9995 89
imp 9996 89
imp 400 9997
imp 9998 89
imp 9999 89
all 10000
imp 10001 89
imp 10002 89
all 10003
imp 10004 89
imp 10005 104
imp 9994 10006
all 10007
all 10008
ind 629
imp 404 559
all 10011
all 10012
imp 10013 441
imp 10014 89
imp 10015 89
imp 400 10016
imp 10017 89
imp 10018 89
all 10019
imp 10020 89
imp 10021 89
all 10022
imp 10023 89
imp 10024 453
spec 455 17 1274
spec 10025 1 10026
mp 10005 10027 1274
subst 7286 1 51 10028 7288
spec 10025 5 10026
mp 9994 10030 1274
subst 1397 51 1 10029 10031
intro 10032
intro 10033
gen 10034
gen 10035
mp 10009 10010 10036
imp 2593 1415
all 10038
all 10039
= 240 3647
imp 10041 89
all 10042
imp 10043 89
+ 3652 112
= 17 10045
imp 10046 89
all 10047
imp 10048 89
imp 10049 89
imp 10044 10050
imp 10051 89
imp 10052 89
imp 10040 10053
imp 10054 89
imp 10055 89
imp 400 10056
imp 10057 89
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
= 17 5907
imp 10065 89
imp 10064 10066
imp 10067 89
imp 10068 89
all 10069
= 240 2286
imp 10071 89
all 10072
imp 10073 89
+ 2291 112
= 17 10075
imp 10076 89
all 10077
imp 10078 89
imp 10079 89
imp 10074 10080
imp 10081 89
imp 10082 89
imp 2280 10083
imp 10084 89
imp 10085 89
imp 400 10086
imp 10087 89
imp 10088 89
all 10089
imp 10090 89
imp 10091 89
all 10092
imp 10093 89
imp 3862 1460
all 10095
all 10096
= 240 3845
imp 10098 89
all 10099
imp 10100 89
+ 3850 112
= 17 10102
imp 10103 89
all 10104
imp 10105 89
imp 10106 89
imp 10101 10107
imp 10108 89
imp 10109 89
imp 10097 10110
imp 10111 89
imp 10112 89
imp 400 10113
imp 10114 89
imp 10115 89
all 10116
imp 10117 89
imp 10118 89
all 10119
imp 10120 89
= 5 5246
imp 10122 89
imp 10121 10123
imp 10124 89
imp 10125 89
all 10126
imp 10127 89
imp 10094 10128
imp 490 1460
all 10130
all 10131
imp 10132 527
imp 10133 89
imp 10134 89
imp 400 10135
imp 10136 89
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
all 10141
imp 10142 89
imp 542 2449
all 10144
all 10145
imp 10146 578
imp 10147 89
imp 10148 89
imp 400 10149
imp 10150 89
imp 10151 89
all 10152
imp 10153 89
imp 10154 89
all 10155
imp 10156 89
= 5 5579
imp 10158 89
imp 10157 10159
imp 10160 89
imp 10161 89
all 10162
imp 10163 89
imp 10143 10164
all 10165
spec 600 112 1274
spec 10166 17 10167
spec 10129 5 10168
mp 9937 10169 1274
= 17 5246
imp 10171 89
imp 10121 10172
imp 10173 89
imp 10174 89
all 10175
= 268 2286
imp 10177 89
all 10178
imp 10179 89
+ 2291 127
= 17 10181
imp 10182 89
all 10183
imp 10184 89
imp 10185 89
imp 10180 10186
imp 10187 89
imp 10188 89
imp 2280 10189
imp 10190 89
imp 10191 89
imp 400 10192
imp 10193 89
imp 10194 89
all 10195
imp 10196 89
imp 10197 89
all 10198
imp 10199 89
imp 2352 89
imp 2400 10201
imp 10202 89
imp 10203 89
imp 400 10204
imp 10205 89
imp 10206 89
all 10207
imp 10208 89
imp 10209 89
all 10210
imp 10211 89
imp 2703 2449
all 10213
all 10214
* 2273 5
s 10216
= 240 10217
imp 10218 89
all 10219
imp 10220 89
* 1 10217
+ 10222 112
= 17 10223
imp 10224 89
all 10225
imp 10226 89
imp 10227 89
imp 10221 10228
imp 10229 89
imp 10230 89
imp 10215 10231
imp 10232 89
imp 10233 89
imp 400 10234
imp 10235 89
imp 10236 89
all 10237
imp 10238 89
imp 10239 89
all 10240
imp 10241 89
imp 10242 10159
imp 10243 89
imp 10244 89
all 10245
imp 10246 89
imp 10212 10247
imp 490 2449
all 10249
all 10250
imp 10251 527
imp 10252 89
imp 10253 89
imp 400 10254
imp 10255 89
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
* 5 2741
s 10263
+ 10264 1
= 10265 411
imp 10266 89
all 10267
imp 10268 89
+ 416 10263
= 127 10270
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
imp 10269 10275
imp 10276 89
imp 335 10277
imp 542 10278
all 10279
all 10280
imp 10281 578
imp 10282 89
imp 10283 89
imp 400 10284
imp 10285 89
imp 10286 89
all 10287
imp 10288 89
imp 10289 89
all 10290
imp 10291 89
= 5 8161
imp 10293 89
imp 10292 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
imp 10262 10299
all 10300
spec 600 127 1274
spec 10301 112 10302
spec 10248 5 10303
mp 10200 10304 1274
= 112 17
= 5265 1
mp 10171 1274 1274
intro 10308
intro 10309
mp 10173 1274 10310
intro 10311
dne 10312
subst 5233 17 5246 10313 5240
= 5265 5579
= 268 3845
imp 10316 89
all 10317
imp 10318 89
+ 3850 127
= 17 10320
imp 10321 89
all 10322
imp 10323 89
imp 10324 89
imp 10319 10325
imp 10326 89
imp 10327 89
imp 10097 10328
imp 10329 89
imp 10330 89
imp 400 10331
imp 10332 89
imp 10333 89
all 10334
imp 10335 89
imp 10336 89
all 10337
imp 10338 89
= 1348 10217
imp 10340 89
all 10341
imp 10342 89
+ 10222 269
= 17 10344
imp 10345 89
all 10346
imp 10347 89
imp 10348 89
imp 10343 10349
imp 10350 89
imp 10351 89
imp 10215 10352
imp 10353 89
imp 10354 89
imp 400 10355
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
imp 10242 1397
imp 10363 10364
= 169 2433
imp 10366 89
all 10367
imp 10368 89
imp 10369 10278
all 10370
all 10371
* 2353 5
s 10373
= 268 10374
imp 10375 89
all 10376
imp 10377 89
* 1 10374
+ 10379 127
= 17 10380
imp 10381 89
all 10382
imp 10383 89
imp 10384 89
imp 10378 10385
imp 10386 89
imp 10387 89
imp 10372 10388
imp 10389 89
imp 10390 89
imp 400 10391
imp 10392 89
imp 10393 89
all 10394
imp 10395 89
imp 10396 89
all 10397
imp 10398 89
= 240 10374
imp 10400 89
all 10401
imp 10402 89
+ 10379 112
= 17 10404
imp 10405 89
all 10406
imp 10407 89
imp 10408 89
imp 10403 10409
imp 10410 89
imp 10411 89
imp 10372 10412
imp 10413 89
imp 10414 89
imp 400 10415
imp 10416 89
imp 10417 89
all 10418
imp 10419 89
imp 10420 89
all 10421
imp 10422 89
imp 10423 104
imp 10399 10424
all 10425
spec 10426 5 1274
spec 10365 1 10427
= 112 1061
imp 10429 89
imp 10339 10430
mp 10339 1274 1274
intro 10432
intro 10433
mp 10431 1274 10434
intro 10435
dne 10436
mp 10339 10428 10437
mp 10121 1274 1274
intro 10439
intro 10440
mp 10173 1274 10441
intro 10442
dne 10443
mp 10121 10438 10444
refl 1061
law 10446
subst 10315 5 1 10445 10447
subst 10307 5246 17 10314 10448
mp 10429 1274 1274
intro 10450
intro 10451
mp 10431 1274 10452
intro 10453
dne 10454
subst 4518 1061 17 10449 10455
mp 10306 1274 10456
intro 10457
gen 10458
mp 10176 10305 10459
intro 10460
dne 10461
mp 37 1274 10462
intro 10463
gen 10464
mp 10070 10170 10465
intro 10466
dne 10467
intro 10468
intro 10469
gen 10470
gen 10471
intro 10472
gen 10473
mp 9967 10037 10474
gen 10475
mp 631 9913 10476
intro 10477
imp 10070 89
= 112 5246
imp 10480 89
imp 10121 10481
imp 10482 89
imp 10483 89
all 10484
imp 10485 89
s 8629
= 7 10487
imp 10488 89
all 10489
imp 10490 89
* 1 10487
+ 10492 5
= 112 10493
imp 10494 89
all 10495
imp 10496 89
imp 10497 89
imp 10491 10498
imp 10499 89
imp 10500 89
all 10501
imp 2497 89
all 10503
imp 10504 89
all 10505
spec 484 5 1274
spec 10506 1 10507
spec 482 112 10508
= 127 5579
imp 10510 89
imp 10242 10511
imp 10512 89
imp 10513 89
all 10514
imp 10515 89
spec 10514 1 1274
= 127 393
imp 10518 89
all 10519
imp 10520 89
imp 10521 89
imp 391 10522
imp 10523 89
= 405 328
imp 10525 89
all 10526
imp 10527 89
imp 10528 89
imp 326 10529
imp 10530 89
= 405 1407
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
imp 1406 10536
imp 10537 89
imp 10531 10538
imp 2593 10539
all 10540
all 10541
= 169 3647
imp 10543 89
all 10544
imp 10545 89
+ 3652 17
= 127 10547
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
imp 10546 10552
imp 10553 89
imp 10554 89
imp 10542 10555
imp 10556 89
imp 10557 89
imp 10524 10558
imp 10559 89
imp 10560 89
all 10561
imp 10562 89
spec 10119 17 1274
= 385 2566
imp 10565 89
all 10566
imp 10567 89
+ 2571 51
= 112 10569
imp 10570 89
all 10571
imp 10572 89
imp 10573 89
imp 10568 10574
imp 10575 89
* 409 127
s 10577
= 546 10578
imp 10579 89
all 10580
imp 10581 89
* 1 10578
+ 10583 544
= 269 10584
imp 10585 89
all 10586
imp 10587 89
imp 10588 89
imp 10582 10589
imp 10590 89
imp 1004 10591
imp 542 10592
all 10593
all 10594
imp 10595 10501
imp 10596 89
imp 10597 89
imp 10576 10598
imp 10599 89
spec 10561 5 1274
mp 10576 1274 1274
= 240 2273
imp 10603 89
all 10604
imp 10605 89
* 2614 269
s 10607
= 1402 10608
imp 10609 89
all 10610
imp 10611 89
* 1 10608
+ 10613 1400
= 405 10614
imp 10615 89
all 10616
imp 10617 89
imp 10618 89
imp 10612 10619
imp 10620 89
imp 3339 10621
imp 10606 10622
* 409 405
s 10624
= 1447 10625
imp 10626 89
all 10627
imp 10628 89
* 1 10625
+ 10630 1445
= 491 10631
imp 10632 89
all 10633
imp 10634 89
imp 10635 89
imp 10629 10636
imp 10637 89
imp 861 10638
imp 2357 10639
all 10640
spec 10641 5 1274
spec 10623 1 10642
= 3570 2234
imp 10644 89
all 10645
imp 10646 89
imp 3590 2195
imp 3889 10648
spec 2208 405 2209
spec 10649 486 10650
mp 542 10651 1274
spec 102 405 1274
mp 10647 10652 10653
mp 2238 10643 10654
mp 1004 10655 1274
intro 10656
intro 10657
gen 10658
gen 10659
mp 10595 1274 10660
mp 10500 10661 1274
intro 10662
mp 10597 10602 10663
intro 10664
mp 10600 10601 10665
intro 10666
mp 10563 10564 10667
intro 10668
mp 10121 1274 10669
* 2245 17
s 10671
= 408 10672
imp 10673 89
all 10674
imp 10675 89
* 1 10672
+ 10677 406
= 112 10678
imp 10679 89
all 10680
imp 10681 89
imp 10682 89
imp 10676 10683
imp 10684 89
= 268 10672
imp 10686 89
all 10687
imp 10688 89
+ 10677 127
= 112 10690
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
imp 10689 10695
imp 10696 89
* 2284 112
s 10698
= 1348 10699
imp 10700 89
all 10701
imp 10702 89
* 1 10699
+ 10704 269
= 127 10705
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
imp 10703 10710
imp 10711 89
= 7 10699
imp 10713 89
all 10714
imp 10715 89
+ 10704 5
= 127 10717
imp 10718 89
all 10719
imp 10720 89
imp 10721 89
imp 10716 10722
imp 10723 89
imp 10724 4518
imp 10712 10725
* 2337 127
s 10727
= 169 10728
imp 10729 89
all 10730
imp 10731 89
* 1 10728
+ 10733 17
= 269 10734
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
imp 10732 10739
imp 10740 89
= 7 10728
imp 10742 89
all 10743
imp 10744 89
+ 10733 5
= 269 10746
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
imp 10745 10751
imp 10752 89
imp 10753 104
imp 10741 10754
all 10755
imp 3339 104
imp 3327 10757
all 10758
all 10759
= 491 357
imp 10761 89
all 10762
imp 10763 89
imp 10764 89
imp 355 10765
imp 10766 89
= 491 369
imp 10768 89
all 10769
imp 10770 89
imp 10771 89
imp 368 10772
imp 10773 89
imp 10774 104
imp 10767 10775
all 10776
all 10777
all 10778
spec 382 17 1274
spec 10779 5 10780
spec 10760 267 10781
spec 10756 112 10782
spec 10726 5246 10783
mp 10697 10784 1274
= 1348 270
imp 10786 89
all 10787
imp 10788 89
= 3843 486
imp 10790 89
all 10791
imp 10792 89
* 486 112
s 10794
= 7 10795
imp 10796 89
all 10797
imp 10798 89
* 1 10795
+ 10800 5
= 127 10801
imp 10802 89
all 10803
imp 10804 89
imp 10805 89
imp 10799 10806
imp 10807 89
= 494 10699
imp 10809 89
all 10810
imp 10811 89
+ 10704 492
= 127 10813
imp 10814 89
all 10815
imp 10816 89
imp 10817 89
imp 10812 10818
imp 10819 89
imp 10808 10820
imp 10793 10821
imp 2238 10592
all 10823
spec 10824 127 1274
spec 10822 1 10825
spec 92 267 1274
mp 10789 10826 10827
mp 10500 10828 1274
mp 10685 10785 10829
mp 10480 10670 10830
intro 10831
mp 10483 10517 10832
intro 10833
mp 10516 1274 10834
intro 10835
gen 10836
mp 10502 10509 10837
intro 10838
dne 10839
intro 10840
mp 526 1274 1274
intro 10842
intro 10843
mp 528 1274 10844
intro 10845
dne 10846
mp 526 10841 10847
intro 10848
mp 510 1274 1274
intro 10850
intro 10851
mp 528 1274 10852
intro 10853
dne 10854
mp 510 10849 10855
intro 10856
mp 529 1274 1274
intro 10858
intro 10859
mp 531 1274 10860
intro 10861
dne 10862
mp 529 10857 10863
intro 10864
mp 531 1274 3229
intro 10866
dne 10867
mp 400 10865 10868
intro 10869
mp 532 10870 1274
mp 10486 1274 10871
intro 10872
gen 10873
mp 534 1274 10874
intro 10875
dne 10876
mp 10479 1274 10877
intro 10878
gen 10879
mp 537 1274 10880
intro 10881
dne 10882
intro 10883
gen 10884
gen 10885
gen 10886
mp 601 10478 10887
intro 10888
imp 344 89
all 10890
+ 805 5
= 10892 17
imp 10893 89
all 10894
imp 10895 89
imp 10896 89
imp 368 10897
imp 10898 89
imp 10899 89
all 10900
imp 10901 89
* 193 5
spec 473 10903 1274
spec 10902 17 10904
imp 376 89
all 10906
imp 10907 89
spec 10906 1 1274
= 10892 269
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
imp 368 10914
imp 10915 89
imp 10916 376
* 731 1
+ 10918 5
= 10919 405
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
imp 2315 10924
imp 10925 89
imp 10926 2324
all 10927
= 337 491
imp 10929 89
all 10930
imp 10931 89
imp 10932 89
imp 326 10933
imp 10934 89
= 491 328
imp 10936 89
all 10937
imp 10938 89
imp 10939 89
imp 326 10940
imp 10941 89
imp 10935 10942
all 10943
all 10944
spec 478 112 1274
spec 10945 17 10946
spec 10928 5 10947
spec 10917 1 10948
mp 344 10949 1274
mp 335 10909 10950
intro 10951
mp 10908 1274 10952
intro 10953
gen 10954
mp 10891 10905 10955
intro 10956
dne 10957
gen 10958
gen 10959
gen 10960
mp 485 10889 10961
intro 10962
mp 326 1274 1274
intro 10964
intro 10965
mp 343 1274 10966
intro 10967
dne 10968
mp 326 1274 10969
mp 341 1274 1274
intro 10971
intro 10972
mp 343 1274 10973
intro 10974
dne 10975
spec 359 1 1274
= 269 1
+ 4803 17
= 10979 42
= 805 356
spec 66 322 1274
spec 10981 1 10982
refl 337
law 10984
subst 10980 336 327 10983 10985
= 1 10979
subst 10987 337 127 1274 10985
subst 10978 337 328 10986 10988
mp 329 10977 10989
intro 10990
mp 361 1274 10991
intro 10992
gen 10993
mp 340 10976 10994
intro 10995
dne 10996
mp 332 10970 10997
intro 10998
intro 10999
gen 11000
gen 11001
gen 11002
gen 11003
mp 479 10963 11004
intro 11005
= 307 168
imp 11007 89
all 11008
imp 11009 89
imp 11010 89
imp 306 11011
imp 11012 89
imp 11013 89
all 11014
imp 11015 89
imp 472 11016
all 11017
= 7 168
imp 11019 89
all 11020
imp 11021 89
+ 8761 5
= 11023 0
imp 11024 89
all 11025
imp 11026 89
imp 11027 89
imp 11022 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
ind 472
+ 58 0
= 11035 0
imp 11036 89
all 11037
imp 11038 89
imp 11039 89
imp 461 11040
imp 11041 89
spec 11031 0 1274
* 193 0
+ 11044 0
= 11045 0
spec 11037 0 1274
* 6 0
+ 11048 0
= 11049 1
mul0 193
law 11051
add0 11044
law 11053
subst 11050 11044 0 11052 11054
mp 11046 11047 11055
intro 11056
mp 11039 9485 11057
intro 11058
mp 11042 11043 11059
intro 11060
mp 11033 11034 11061
+ 278 5
= 11063 239
imp 11064 89
all 11065
imp 11066 89
imp 11067 89
imp 7055 11068
imp 11069 89
imp 11070 89
all 11071
imp 11072 89
mp 466 1274 1274
intro 11074
intro 11075
mp 468 1274 11076
intro 11077
dne 11078
+ 8150 5
= 11080 267
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
imp 7146 11085
imp 11086 89
imp 11087 89
all 11088
imp 11089 89
= 6 239
imp 11091 89
= 2609 267
imp 11093 89
all 11094
imp 11095 89
+ 278 168
= 11097 239
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
imp 11096 11102
imp 11103 89
spec 11088 6 1274
imp 7994 89
= 2615 5
imp 11107 89
all 11108
imp 11109 89
imp 11106 11110
imp 2195 11111
spec 210 6 1274
spec 11112 239 11113
mp 4053 11114 1274
mp 11092 11115 1274
mp 11096 1274 11116
+ 294 6
= 11118 168
spec 11099 1 1274
+ 275 168
= 11121 1
s 307
+ 275 17
s 11124
= 11125 193
refl 11123
law 11127
subst 11126 307 17 1274 11128
addS 294 5
law 11130
subst 11122 11123 168 11129 11131
mp 11119 11120 11132
intro 11133
mp 11101 11117 11134
intro 11135
mp 11104 11105 11136
intro 11137
mp 11090 1274 11138
intro 11139
+ 278 0
= 11141 239
imp 11142 89
all 11143
imp 11144 89
imp 11145 89
imp 4927 11146
imp 11147 89
spec 11088 0 1274
spec 461 112 1274
mp 4927 1274 11150
* 239 193
+ 11152 0
= 11153 168
spec 11143 193 1274
* 267 6
+ 11156 0
= 11157 1
+ 294 239
+ 275 267
= 11160 1
+ 64 1
+ 64 168
= 11162 11163
= 1 267
subst 9563 6 239 1274 9794
refl 239
law 11167
subst 11165 239 6 11166 11168
+ 58 6
refl 11170
law 11171
subst 11164 6 239 11169 11172
subst 11161 11118 168 11132 11173
mulS 239 1
law 11175
add0 11152
law 11177
subst 11158 11152 11159 11176 11178
subst 11158 11159 168 11174 11179
mp 11154 11155 11180
intro 11181
mp 11145 11151 11182
intro 11183
mp 11148 11149 11184
intro 11185
mp 11090 1274 11186
intro 11187
mp 11092 11140 11188
intro 11189
dne 11190
mp 11090 1274 11191
intro 11192
gen 11193
mp 465 11079 11194
intro 11195
dne 11196
intro 11197
mp 306 1274 1274
intro 11199
intro 11200
mp 468 1274 11201
intro 11202
dne 11203
mp 306 11198 11204
mp 11073 1274 11205
intro 11206
gen 11207
mp 471 1274 11208
intro 11209
dne 11210
intro 11211
gen 11212
mp 11018 11062 11213
gen 11214
mp 474 11006 11215
intro 11216
imp 97 461
spec 175 0 1274
spec 11218 1 11219
mp 97 11220 7037
gen 11221
mp 462 11217 11222
intro 11223
= 5 51
= 17 51
= 268 2566
imp 11227 89
all 11228
imp 11229 89
+ 2571 127
= 112 11231
imp 11232 89
all 11233
imp 11234 89
imp 11235 89
imp 11230 11236
imp 11237 89
= 112 1
imp 2579 11239
imp 11238 11240
= 169 2528
imp 11242 89
all 11243
imp 11244 89
+ 2533 17
= 127 11246
imp 11247 89
all 11248
imp 11249 89
imp 11250 89
imp 11245 11251
imp 11252 89
= 7 2528
imp 11254 89
all 11255
imp 11256 89
+ 2533 5
= 127 11258
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
imp 11257 11263
imp 11264 89
imp 11265 104
imp 11253 11266
all 11267
= 405 357
imp 11269 89
all 11270
imp 11271 89
imp 11272 89
imp 355 11273
imp 11274 89
= 405 369
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
imp 368 11280
imp 11281 89
imp 11282 104
imp 11275 11283
all 11284
all 11285
all 11286
spec 382 5 1274
spec 11287 1 11288
spec 380 0 11289
spec 11268 17 11290
spec 11241 51 11291
mp 440 11292 1274
mp 400 11293 1274
intro 11294
mp 440 1274 1274
intro 11296
intro 11297
mp 442 1274 11298
intro 11299
dne 11300
mp 440 11295 11301
intro 11302
mp 428 1274 1274
intro 11304
intro 11305
mp 442 1274 11306
intro 11307
dne 11308
mp 428 11303 11309
intro 11310
mp 443 1274 1274
intro 11312
intro 11313
mp 445 1274 11314
intro 11315
dne 11316
mp 443 11311 11317
intro 11318
mp 445 1274 3229
intro 11320
dne 11321
mp 400 11319 11322
intro 11323
mp 446 11324 1274
mp 11226 1274 11325
intro 11326
gen 11327
mp 448 1274 11328
intro 11329
dne 11330
mp 11225 1274 11331
intro 11332
gen 11333
mp 451 1274 11334
intro 11335
dne 11336
intro 11337
gen 11338
gen 11339
mp 456 11224 11340
intro 11341
+ 805 17
= 11343 269
imp 11344 89
all 11345
imp 11346 89
imp 11347 89
imp 355 11348
imp 11349 89
+ 4980 112
= 11351 405
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
imp 4784 11356
imp 11357 89
= 7 4126
imp 11359 89
all 11360
imp 11361 89
+ 4980 5
= 11363 405
imp 11364 89
all 11365
imp 11366 89
imp 11367 89
imp 11362 11368
imp 11369 89
imp 11370 1397
imp 11358 11371
+ 4992 17
= 11373 491
imp 11374 89
all 11375
imp 11376 89
imp 11377 89
imp 4165 11378
imp 11379 89
= 7 4161
imp 11381 89
all 11382
imp 11383 89
+ 4992 5
= 11385 491
imp 11386 89
all 11387
imp 11388 89
imp 11389 89
imp 11384 11390
imp 11391 89
imp 11392 104
imp 11380 11393
all 11394
= 295 543
imp 11396 89
all 11397
imp 11398 89
imp 11399 89
imp 293 11400
imp 11401 89
= 307 543
imp 11403 89
all 11404
imp 11405 89
imp 11406 89
imp 306 11407
imp 11408 89
imp 11409 104
imp 11402 11410
all 11411
all 11412
spec 319 127 1274
spec 11413 321 11414
spec 11395 5 11415
spec 11372 1 11416
+ 4131 5
= 405 11418
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
imp 11362 11423
imp 11424 89
imp 11425 11370
+ 5014 5
= 11427 491
imp 11428 89
all 11429
imp 11430 89
imp 11431 89
imp 852 11432
imp 11433 89
imp 861 11434
all 11435
= 543 328
imp 11437 89
all 11438
imp 11439 89
imp 11440 89
imp 326 11441
imp 11442 89
= 337 543
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
imp 326 11448
imp 11449 89
imp 11443 11450
all 11451
all 11452
spec 348 127 1274
spec 11453 112 11454
spec 11436 17 11455
spec 11426 5 11456
mp 364 11457 1274
mp 11350 11417 11458
spec 11426 1 11456
mp 376 11460 1274
mp 10916 11459 11461
intro 11462
intro 11463
gen 11464
gen 11465
gen 11466
gen 11467
gen 11468
mp 383 11342 11469
intro 11470
mp 334 1274 10966
intro 11472
dne 11473
mp 326 1274 11474
spec 11345 1 1274
= 10979 1
subst 11477 328 127 4721 10986
mp 338 11476 11478
intro 11479
mp 11347 1274 11480
intro 11481
gen 11482
mp 331 4711 11483
intro 11484
dne 11485
mp 341 11475 11486
intro 11487
intro 11488
gen 11489
gen 11490
gen 11491
gen 11492
mp 349 11471 11493
intro 11494
imp 280 89
all 11496
= 276 11124
= 5366 3834
= 127 112
imp 11499 11500
= 5583 13
= 269 5
imp 11502 11503
all 11504
spec 46 112 1274
spec 11505 17 11506
spec 11501 275 11507
+ 8629 127
= 11509 1
= 405 1
+ 8150 112
+ 8629 112
= 11512 11513
imp 674 1397
imp 121 11515
spec 214 5 1274
spec 11516 1 11517
= 240 270
imp 11519 89
all 11520
imp 11521 89
= 268 486
imp 11523 89
all 11524
imp 11525 89
+ 563 112
= 11527 405
+ 8150 127
= 11529 405
imp 11530 204
imp 11528 11531
imp 11526 11532
= 1348 2234
imp 11534 89
all 11535
imp 11536 89
+ 3646 127
= 11538 491
* 486 1
+ 11540 269
= 11541 491
imp 11542 204
imp 11539 11543
imp 11537 11544
all 11545
= 3843 2273
imp 11547 89
all 11548
imp 11549 89
+ 3844 269
= 11551 543
* 2234 1
+ 11553 17
= 11554 543
imp 11555 204
imp 11552 11556
imp 11550 11557
all 11558
all 11559
= 268 2353
imp 11561 89
all 11562
imp 11563 89
+ 10216 112
= 11565 980
* 2273 1
+ 11567 17
= 11568 980
imp 11569 204
imp 11566 11570
imp 11564 11571
all 11572
all 11573
all 11574
= 276 1444
= 279 1444
imp 11577 204
imp 11576 11578
imp 274 11579
all 11580
all 11581
all 11582
all 11583
spec 288 269 1274
spec 11584 127 11585
spec 11575 17 11586
spec 11560 112 11587
spec 11546 1 11588
spec 11533 5 11589
mp 11522 11590 1274
mp 280 11591 1274
mp 277 11592 1274
mp 108 11518 11593
= 1348 486
imp 11595 89
all 11596
imp 11597 89
= 11509 405
= 11512 405
imp 11600 674
imp 11599 11601
imp 11598 11602
= 3843 2234
imp 11604 89
all 11605
imp 11606 89
+ 3646 269
= 11608 491
+ 11540 127
= 11610 491
imp 11611 204
imp 11609 11612
imp 11607 11613
all 11614
= 2976 2273
imp 11616 89
all 11617
imp 11618 89
+ 3844 405
= 11620 543
imp 11621 11556
imp 11619 11622
all 11623
all 11624
spec 11575 112 11586
spec 11625 17 11626
spec 11615 5 11627
spec 11603 1 11628
mp 274 11629 1274
mp 277 11630 1274
mp 280 11631 1274
mp 204 11594 11632
subst 2941 5 1 11633 2943
subst 7286 1 5 11634 7288
refl 11124
law 11636
subst 11514 5 1 11635 11637
= 1 11527
refl 279
law 11640
subst 11639 279 269 1274 11641
subst 11511 279 11124 11638 11642
subst 11510 269 11124 11643 1274
mp 11498 11508 11644
mp 10306 1274 11645
intro 11646
gen 11647
mp 11497 1274 11648
intro 11649
dne 11650
mp 37 1274 11651
intro 11652
gen 11653
mp 298 1274 11654
intro 11655
dne 11656
intro 11657
mp 311 1274 1274
intro 11659
intro 11660
mp 313 1274 11661
intro 11662
dne 11663
mp 311 11658 11664
intro 11665
mp 313 1274 11201
intro 11667
dne 11668
mp 306 11666 11669
intro 11670
mp 314 11671 1274
intro 11672
mp 299 1274 1274
intro 11674
intro 11675
mp 301 1274 11676
intro 11677
dne 11678
mp 299 11673 11679
intro 11680
mp 293 1274 1274
intro 11682
intro 11683
mp 301 1274 11684
intro 11685
dne 11686
mp 293 11681 11687
intro 11688
mp 302 11689 1274
intro 11690
intro 11691
gen 11692
gen 11693
gen 11694
gen 11695
mp 320 11495 11696
intro 11697
s 11509
+ 11699 1
= 11700 11509
imp 11701 89
all 11702
imp 11703 89
spec 181 276 1274
+ 11527 1
= 11706 11509
imp 11707 89
all 11708
imp 11709 89
= 11700 11527
imp 11711 89
all 11712
imp 11713 89
+ 10794 269
s 11715
+ 11716 1
* 486 17
+ 11718 127
= 11717 11719
imp 11720 89
all 11721
imp 11722 89
+ 11719 1
= 11724 5
imp 11725 89
all 11726
imp 11727 89
= 11717 5
imp 11729 89
all 11730
imp 11731 89
imp 11728 11732
imp 11723 11733
* 2234 127
+ 11735 405
s 11736
+ 11737 1
= 11738 17
imp 11739 89
all 11740
imp 11741 89
= 11738 5
imp 11743 89
all 11744
imp 11745 89
imp 108 11746
imp 11742 11747
all 11748
s 276
spec 125 11750 1274
spec 11749 279 11751
spec 11734 276 11752
+ 8629 270
+ 11754 1
= 11755 11527
imp 11756 89
all 11757
imp 11758 89
= 11700 11754
imp 11760 89
all 11761
imp 11762 89
+ 10794 486
= 11717 11764
imp 11765 89
all 11766
imp 11767 89
+ 11764 1
= 11769 5
imp 11770 89
all 11771
imp 11772 89
imp 11773 11732
imp 11768 11774
spec 11749 11160 11751
spec 11775 279 11776
+ 8629 267
+ 11778 1
= 11779 11754
imp 11780 89
all 11781
imp 11782 89
= 11700 11778
imp 11784 89
all 11785
imp 11786 89
+ 10794 270
= 11717 11788
imp 11789 89
all 11790
imp 11791 89
+ 11788 1
= 11793 5
imp 11794 89
all 11795
imp 11796 89
imp 11797 11732
imp 11792 11798
+ 275 239
spec 11749 11800 11751
spec 11799 11160 11801
= 11750 11800
= 11699 1
imp 11804 11732
spec 110 11750 1274
spec 11805 11800 11806
= 1 11778
addS 275 112
law 11809
refl 11800
law 11811
subst 11808 11800 11750 11810 11812
mp 11803 11807 11813
mp 11787 11802 11814
+ 8629 1
= 11816 8629
imp 11817 89
all 11818
imp 11819 89
+ 10794 1
= 11821 10794
imp 11822 89
all 11823
imp 11824 89
= 1348 5
imp 11826 89
all 11827
imp 11828 89
+ 10794 5
= 11793 11830
imp 11831 89
all 11832
imp 11833 89
imp 11829 11834
imp 11825 11835
+ 11735 1
= 11837 11735
imp 11838 89
all 11839
imp 11840 89
+ 11735 17
+ 11842 1
+ 11735 5
= 11843 11844
imp 11845 89
all 11846
imp 11847 89
imp 108 11848
imp 11841 11849
all 11850
+ 3090 1
= 11852 112
imp 11853 89
all 11854
imp 11855 89
+ 3090 17
+ 11857 1
= 11858 135
imp 11859 89
all 11860
imp 11861 89
imp 108 11862
imp 11856 11863
all 11864
all 11865
spec 144 275 1274
spec 11866 275 11867
spec 11851 239 11868
spec 11836 267 11869
spec 92 275 1274
mp 11820 11870 11871
mp 274 11872 1274
mp 11783 11815 11873
mp 11763 11777 11874
+ 563 1
= 11876 11527
imp 11877 89
all 11878
imp 11879 89
= 11755 563
imp 11881 89
all 11882
imp 11883 89
= 11769 11718
imp 11885 89
all 11886
imp 11887 89
+ 11718 1
= 11889 5
imp 11890 89
all 11891
imp 11892 89
imp 11893 11773
imp 11888 11894
+ 11735 2234
+ 11896 1
= 11897 17
imp 11898 89
all 11899
imp 11900 89
= 11897 5
imp 11902 89
all 11903
imp 11904 89
imp 108 11905
imp 11901 11906
all 11907
spec 125 11160 1274
spec 11908 278 11909
spec 11895 279 11910
* 270 168
+ 11912 1
= 11913 563
imp 11914 89
all 11915
imp 11916 89
= 11755 11912
imp 11918 89
all 11919
imp 11920 89
* 486 239
= 11769 11922
imp 11923 89
all 11924
imp 11925 89
+ 11922 1
= 11927 5
imp 11928 89
all 11929
imp 11930 89
imp 11931 11773
imp 11926 11932
spec 11908 11156 11909
spec 11933 278 11934
= 11160 11156
= 11754 1
imp 11937 11773
spec 110 11160 1274
spec 11938 11156 11939
= 1 11912
mulS 267 5
law 11942
refl 11156
law 11944
subst 11941 11156 11160 11943 11945
mp 11936 11940 11946
mp 11921 11935 11947
= 11927 3646
imp 11949 89
all 11950
imp 11951 89
imp 2195 11952
imp 10793 11953
= 2976 2234
imp 11955 89
all 11956
imp 11957 89
* 2234 17
+ 11959 1
= 11960 3844
imp 11961 89
all 11962
imp 11963 89
imp 108 11964
imp 11958 11965
all 11966
= 2989 112
imp 11968 89
all 11969
imp 11970 89
* 2273 17
+ 11972 1
= 11973 148
imp 11974 89
all 11975
imp 11976 89
imp 108 11977
imp 11971 11978
all 11979
all 11980
spec 157 267 1274
spec 11981 267 11982
spec 11967 6 11983
spec 11954 1 11984
mp 10789 11985 10827
mp 186 11986 1274
mp 11917 11948 11987
mp 11884 11911 11988
= 279 279
spec 11878 17 1274
mp 11990 11991 11641
intro 11992
mp 11880 11989 11993
mp 11759 11875 11994
mp 11714 11753 11995
= 279 276
= 11527 1
imp 11998 11728
spec 110 279 1274
spec 11999 276 12000
= 1 11509
refl 276
law 12003
subst 12002 276 269 1274 12004
subst 11998 269 276 12005 1274
mp 11997 12001 12006
mp 11710 11996 12007
mp 11704 11705 12008
intro 12009
imp 204 89
spec 221 1 1274
spec 220 5 12012
mp 12011 12013 1274
mp 186 12010 12014
intro 12015
dne 12016
intro 12017
intro 12018
intro 12019
gen 12020
gen 12021
gen 12022
gen 12023
gen 12024
gen 12025
mp 289 11698 12026
intro 12027
= 1189 127
imp 12029 89
all 12030
imp 12031 89
= 234 127
imp 12033 89
all 12034
imp 12035 89
= 268 241
imp 12037 89
all 12038
imp 12039 89
imp 12040 89
imp 12036 12041
imp 12042 89
imp 12043 121
imp 12032 12044
= 228 269
imp 12046 89
all 12047
imp 12048 89
= 234 269
imp 12050 89
all 12051
imp 12052 89
= 1348 241
imp 12054 89
all 12055
imp 12056 89
imp 12057 89
imp 12053 12058
imp 12059 89
imp 12060 108
imp 12049 12061
all 12062
spec 252 17 1274
spec 12063 5 12064
spec 12045 1 12065
mp 232 1274 1274
intro 12067
intro 12068
mp 260 1274 12069
intro 12070
dne 12071
mp 232 12066 12072
mp 248 12073 1274
mp 108 11518 12074
= 228 127
imp 12076 89
all 12077
imp 12078 89
imp 12043 108
imp 12079 12080
spec 12063 1 12064
spec 12081 5 12082
mp 238 1274 1274
intro 12084
intro 12085
mp 247 1274 12086
intro 12087
dne 12088
mp 238 12083 12089
mp 261 12090 1274
mp 204 12075 12091
intro 12092
intro 12093
gen 12094
gen 12095
gen 12096
mp 266 12028 12097
intro 12098
imp 219 89
spec 225 1 1274
spec 224 5 12101
= 240 112
imp 12103 89
all 12104
imp 12105 89
spec 181 17 1274
+ 241 1
= 12108 112
imp 12109 89
all 12110
imp 12111 89
= 268 254
imp 12113 89
all 12114
imp 12115 89
+ 254 1
= 12117 5
imp 12118 89
all 12119
imp 12120 89
imp 12121 2205
imp 12116 12122
= 1348 17
imp 12124 89
all 12125
imp 12126 89
imp 108 11829
imp 12127 12128
all 12129
spec 125 168 1274
spec 12130 1561 12131
spec 12123 17 12132
mp 245 1274 1274
intro 12134
intro 12135
mp 247 1274 12136
intro 12137
dne 12138
mp 245 12133 12139
= 12108 227
imp 12141 89
all 12142
imp 12143 89
= 12117 1135
imp 12145 89
all 12146
imp 12147 89
= 1189 5
imp 12149 89
all 12150
imp 12151 89
imp 12152 12121
imp 12148 12153
+ 1197 1
= 12155 17
imp 12156 89
all 12157
imp 12158 89
= 12155 5
imp 12160 89
all 12161
imp 12162 89
imp 108 12163
imp 12159 12164
all 12165
spec 125 1561 1274
spec 12166 233 12167
spec 12154 17 12168
= 12117 148
imp 12170 89
all 12171
imp 12172 89
imp 186 12173
imp 997 12174
+ 8235 1
= 12176 6261
imp 12177 89
all 12178
imp 12179 89
imp 108 12180
imp 3457 12181
all 12182
= 268 112
imp 12184 89
all 12185
imp 12186 89
+ 8076 1
= 12188 148
imp 12189 89
all 12190
imp 12191 89
imp 108 12192
imp 12187 12193
all 12194
all 12195
spec 157 193 1274
spec 12196 5 12197
spec 12183 193 12198
spec 12175 5 12199
mp 219 12200 1274
mp 219 12201 1274
mp 12144 12169 12202
mp 232 12203 1274
mp 12112 12140 12204
mp 12106 12107 12205
intro 12206
mp 12100 12102 12207
intro 12208
intro 12209
gen 12210
gen 12211
gen 12212
mp 253 12099 12213
intro 12214
mp 186 1274 12014
intro 12216
dne 12217
intro 12218
gen 12219
gen 12220
mp 226 12215 12221
intro 12222
imp 7286 89
spec 209 5 7268
imp 682 674
spec 206 5 1274
spec 12226 1 12227
mp 200 12228 1274
mp 204 12225 12229
spec 9693 1 9694
subst 7286 1 5 1274 7288
mp 104 12231 12232
mp 108 1274 12233
intro 12234
mp 12224 12230 12235
intro 12236
gen 12237
gen 12238
mp 222 12223 12239
intro 12240
spec 2208 1 2209
spec 7031 5 12242
spec 2906 1 2907
mp 108 12244 1274
mp 187 12245 1274
mp 186 12243 12246
mp 204 12247 1274
mp 2182 2183 12248
intro 12249
dne 12250
intro 12251
intro 12252
gen 12253
gen 12254
mp 215 12241 12255
intro 12256
mp 192 9423 1274
spec 12185 1 1274
+ 267 5
= 12260 1
= 1 133
refl 135
law 12263
subst 12262 135 17 1274 12264
subst 5233 17 135 12265 5240
= 12260 128
+ 51 3834
+ 112 193
+ 127 6
= 1 12270
= 12270 1
+ 112 457
+ 127 1697
= 12274 1
+ 51 113
+ 51 3633
= 12277 457
spec 5808 1 5809
refl 12276
law 12280
subst 12278 113 3834 12279 12281
+ 127 457
+ 51 128
= 12283 12284
spec 5820 51 5821
spec 12285 1 12286
subst 12275 12276 12268 12282 12287
= 12270 128
refl 12269
law 12290
subst 12289 193 457 1807 12291
subst 12272 12273 12268 12288 12292
subst 12271 12269 12268 12293 12291
+ 6205 1
+ 5556 5
= 12296 1
+ 5556 1
= 12298 12284
spec 1704 112 1705
spec 12299 1 12300
subst 12297 12276 12268 12282 12301
= 12260 13
refl 240
law 12304
subst 12303 239 6205 6431 12305
subst 12261 12295 12268 12302 12306
subst 12261 12268 12269 12294 12307
subst 12267 193 5 8777 12308
subst 12261 135 17 12266 12309
mp 7026 12259 12310
intro 12311
mp 12187 1274 12312
intro 12313
gen 12314
mp 196 12258 12315
intro 12316
dne 12317
mp 7029 1274 12318
intro 12319
= 112 113
= 1 6417
refl 7999
law 12323
subst 12322 7999 17 8394 12324
subst 12321 0 1 9430 12325
subst 11239 25 5 1274 12326
mp 37 1274 12327
intro 12328
dne 12329
mp 7029 1274 12330
intro 12331
mp 192 12320 12332
intro 12333
dne 12334
mp 7029 1274 12335
intro 12336
gen 12337
mp 107 1274 12338
intro 12339
dne 12340
intro 12341
intro 12342
gen 12343
gen 12344
mp 211 12257 12345
intro 12346
= 8 168
imp 12348 89
all 12349
imp 12350 89
imp 223 12351
all 12352
imp 206 12353
all 12354
imp 97 89
imp 12356 9458
all 12357
ind 206
mp 97 1274 7037
intro 12360
dne 12361
intro 12362
gen 12363
mp 12358 12359 12364
= 25 239
imp 12366 89
all 12367
imp 12368 89
spec 175 1 1274
spec 174 17 12370
imp 9520 718
spec 12372 1 1274
= 268 6
imp 12374 89
all 12375
imp 12376 89
imp 894 12377
spec 175 17 1274
spec 12378 1 12379
mp 121 12380 1274
subst 2205 193 5 8777 12381
mp 7029 1274 12382
intro 12383
mp 682 12373 12384
mp 674 12371 12385
subst 9516 193 5 8777 12386
mp 12369 1274 12387
intro 12388
gen 12389
mp 196 12258 12390
intro 12391
dne 12392
mp 12351 1274 12393
intro 12394
spec 97 6 1274
subst 9441 0 1 9430 12396
mp 12351 1274 12397
intro 12398
mp 192 12395 12399
intro 12400
dne 12401
intro 12402
gen 12403
intro 12404
gen 12405
mp 12355 12365 12406
mp 207 12347 12407
intro 12408
= 193 0
imp 12410 89
= 6 193
imp 12412 89
all 12413
imp 12414 89
imp 12411 12415
imp 198 12416
all 12417
= 0 0
imp 12419 89
= 0 193
imp 12421 89
all 12422
imp 12423 89
imp 12420 12424
ind 198
refl 0
law 12427
mp 12419 1274 12428
intro 12429
dne 12430
intro 12431
mp 12425 12426 12432
= 193 193
spec 12413 1 1274
refl 193
law 12436
mp 12434 12435 12437
intro 12438
intro 12439
intro 12440
gen 12441
mp 12418 12433 12442
mp 199 12409 12443
intro 12444
mp 186 12243 1274
spec 110 1 1274
spec 109 5 12447
subst 2941 5 1 1274 2943
mp 7286 12448 12449
mp 204 12446 12450
mp 2182 2183 12451
intro 12452
intro 12453
gen 12454
gen 12455
mp 190 12445 12456
intro 12457
nz 1
law 12459
+ 5 193
= 12461 1793
+ 1 6
= 12463 1791
= 6 0
imp 12464 12465
+ 1 168
= 12467 13
= 168 5
imp 12468 12469
all 12470
spec 46 193 1274
spec 12471 0 12472
spec 12466 5 12473
+ 17 6
= 12475 1
= 1 7999
refl 1793
law 12478
subst 12477 1793 5 8003 12479
subst 7978 5 1793 12480 1274
+ 17 1697
= 12482 1
+ 17 457
= 12484 7988
spec 5661 51 5662
spec 12485 1 12486
subst 12483 1702 7975 7986 12487
= 12475 25
refl 12461
law 12490
subst 12489 193 457 1807 12491
subst 12476 1826 7975 12488 12492
subst 12476 7975 7 8018 12493
subst 12476 7 1793 12481 12494
mp 12462 12474 12495
mp 12410 12460 12496
mp 89 1274 12497
intro 12498
gen 12499
mp 179 1274 12500
intro 12501
dne 12502
intro 12503
gen 12504
mp 182 12458 12505
intro 12506
spec 9804 1 1274
+ 239 5
= 12509 193
= 1 135
refl 25
law 12512
subst 12511 25 5 1274 12513
subst 2941 5 25 12514 2943
= 12509 1
+ 51 42
s 25
s 135
= 1 12519
= 12519 1
+ 42 51
+ 5 112
+ 12523 51
= 12524 1
+ 1 7979
spec 1827 17 1829
+ 1 7996
+ 5 6413
= 12529 8
refl 12528
law 12531
subst 12530 7996 7979 8389 12532
+ 12523 1
= 12534 5659
spec 22 17 1854
spec 12535 51 12536
subst 12525 12528 12526 12533 12537
subst 12525 12526 12517 12527 12538
s 42
= 1 12524
+ 42 0
s 12542
+ 12523 0
s 12544
= 12545 193
add0 42
law 12547
refl 12543
law 12549
subst 12546 12542 42 12548 12550
addS 42 0
law 12552
subst 12525 12543 12540 12551 12553
refl 12522
law 12555
subst 12541 12522 12540 12554 12556
= 12519 193
spec 3835 1 3836
refl 12518
law 12560
subst 12558 25 42 12559 12561
subst 12521 12540 12522 12557 12562
subst 12521 12522 12517 12539 12563
subst 12520 12518 12517 12564 12561
+ 6205 5
= 12566 1
+ 51 135
= 12568 457
refl 7988
law 12570
subst 12569 25 42 12559 12571
= 12295 12276
spec 1704 17 1705
spec 12573 1 12574
subst 12567 7988 12517 12572 12575
= 12509 13
refl 169
law 12578
subst 12577 168 7979 8404 12579
subst 12516 7987 12517 12576 12580
subst 12516 12517 12518 12565 12581
subst 12510 25 5 12515 12582
mp 170 12508 12583
intro 12584
mp 9806 1274 12585
intro 12586
gen 12587
mp 107 1274 12588
intro 12589
dne 12590
intro 12591
gen 12592
gen 12593
mp 176 12507 12594
intro 12595
spec 130 1 1274
+ 113 5
= 12598 18
= 6130 113
= 3633 112
imp 12600 12601
= 3495 8
= 3494 5
imp 12603 12604
all 12605
spec 40 113 1274
spec 12606 17 12607
spec 12602 5 12608
+ 3633 17
= 12610 1
+ 1 12523
+ 133 5
= 1 12613
= 12613 1
+ 17 127
+ 12616 5
= 12617 1
+ 5 3834
spec 32 112 5677
+ 17 3633
= 12621 25
refl 5659
law 12623
subst 12622 113 3834 12279 12624
+ 12616 1
+ 17 128
= 12626 12627
spec 5320 112 5321
spec 12628 1 12629
subst 12618 5659 12619 12625 12630
subst 12618 12619 12612 12620 12631
= 12613 13
spec 5808 5 5809
refl 159
law 12635
subst 12633 135 12523 12634 12636
subst 12615 12534 12612 12632 12637
subst 12614 159 12612 12638 12636
+ 3834 5
+ 5 127
+ 12641 17
= 12642 1
+ 1 135
+ 5 133
= 12645 8
refl 12644
law 12647
subst 12646 135 12523 12634 12648
+ 12641 1
= 12650 5829
spec 22 112 1854
spec 12651 5 12652
subst 12643 12644 12612 12649 12653
= 12610 42
refl 12598
law 12656
subst 12655 113 3834 12279 12657
subst 12611 12640 12612 12654 12658
subst 12611 12612 159 12639 12659
subst 12611 159 18 1274 12660
mp 12599 12609 12661
mp 114 12597 12662
intro 12663
mp 132 1274 12664
intro 12665
gen 12666
mp 162 1274 12667
intro 12668
dne 12669
intro 12670
gen 12671
gen 12672
gen 12673
mp 167 12596 12674
intro 12675
* 269 112
+ 12677 1
= 12678 146
imp 12679 89
all 12680
imp 12681 89
* 405 127
+ 12683 1
= 12684 12677
imp 12685 89
all 12686
imp 12687 89
+ 2082 5915
+ 12677 12689
= 12690 146
spec 12686 12689 1274
+ 2371 64
+ 12683 12693
= 12694 590
= 1 5202
refl 810
law 12697
subst 12696 810 127 1274 12698
subst 4718 127 810 12699 4720
* 5202 5
+ 2371 12701
+ 12683 12702
* 5202 1
= 12703 12704
= 1 3633
refl 113
law 12707
subst 12706 113 17 1274 12708
subst 5233 17 113 12709 5240
= 12703 1
+ 2082 1030
+ 5246 12712
+ 64 12713
* 810 113
* 5202 3633
= 1 12716
= 12716 1
* 1278 3834
+ 17 405
* 12720 12641
= 12721 1
+ 64 2082
+ 5246 1030
+ 12723 12724
+ 6065 2371
+ 406 2242
+ 12726 12727
= 12728 1
+ 2082 12724
+ 64 12730
+ 2371 12727
+ 6065 12732
= 12733 6081
+ 2371 5290
+ 406 7425
= 12735 12736
spec 8448 5246 8449
spec 12737 1030 12738
refl 12731
law 12740
subst 12734 12730 12713 12739 12741
+ 12726 1
+ 6065 7425
= 12743 12744
spec 6196 2082 6197
spec 12745 12724 12746
subst 12729 12731 12714 12742 12747
* 5 3834
* 269 3834
+ 12749 12750
* 17 12641
* 405 12641
+ 12752 12753
= 12754 1
+ 12723 12750
+ 12726 12753
= 12757 12743
= 12753 1
+ 5572 12677
+ 5888 12683
= 12761 1
+ 5246 12677
+ 406 12683
= 12764 5290
spec 5895 112 5896
refl 12763
law 12767
subst 12765 12677 1030 12766 12768
+ 1 12683
= 12761 12770
refl 12760
law 12772
subst 12771 5572 5246 5897 12773
subst 12762 12763 12724 12769 12774
* 405 8
+ 5888 5894
= 12776 12777
* 491 8
* 491 5
+ 12780 8592
= 12779 12781
all 12782
spec 74 269 1274
spec 12783 1 12784
spec 12778 112 12785
subst 12759 12760 12724 12775 12786
refl 12756
law 12788
subst 12758 12750 12724 12787 12789
+ 1 12753
= 12754 12791
= 12752 1
+ 59 2082
+ 69 2371
= 12795 8268
refl 12794
law 12797
subst 12796 59 64 7481 12798
spec 5430 1 5431
spec 72 112 12800
subst 12793 12794 12723 12799 12801
refl 12751
law 12803
subst 12792 12749 12723 12802 12804
subst 12755 12756 12725 12790 12805
* 12720 1
+ 70 5894
= 12807 12808
* 135 1
+ 648 59
= 12810 12811
all 12812
spec 80 5 1274
spec 12813 269 12814
spec 12809 3834 12815
subst 12722 12751 12725 12806 12816
subst 12722 12725 12714 12748 12817
* 1278 113
* 12720 3633
= 12820 12807
refl 12819
law 12822
subst 12821 113 3834 12279 12823
* 1 3633
= 12716 12825
spec 5518 5 5519
refl 12715
law 12828
subst 12826 810 1278 12827 12829
subst 12718 12819 12719 12824 12830
subst 12718 12719 12714 12818 12831
subst 12717 12715 12714 12832 12829
+ 5246 2082
+ 64 12834
+ 1030 12835
+ 406 2371
+ 6065 12837
+ 2242 12838
= 12839 1
+ 1030 12834
+ 64 12841
+ 2242 12837
+ 6065 12843
= 12844 6081
= 12843 1
+ 1030 2082
+ 5246 12847
+ 2242 2371
+ 406 12849
= 12850 5290
+ 2242 1
+ 1 2242
= 12852 12853
spec 15 1030 1274
spec 12854 2082 12855
refl 12848
law 12857
subst 12851 12847 12712 12856 12858
+ 2242 5290
+ 406 12852
= 12860 12861
+ 2281 8
+ 2281 1
+ 5 12864
= 12863 12865
all 12866
spec 34 1030 1274
spec 12867 5246 12868
spec 12862 2082 12869
subst 12846 12848 12713 12859 12870
refl 12842
law 12872
subst 12845 12841 12713 12871 12873
+ 2242 6081
+ 6065 12852
= 12875 12876
spec 12867 64 12868
spec 12877 12834 12878
subst 12840 12842 12714 12874 12879
* 810 1
+ 2082 12881
+ 1030 12882
+ 2242 12702
= 12884 12852
= 12702 1
+ 64 5246
+ 2082 12887
+ 6065 406
+ 2371 12889
= 12890 1
+ 2082 5246
+ 64 12892
+ 2371 406
+ 6065 12894
= 12895 6081
spec 8269 5246 8270
refl 12893
law 12898
subst 12896 12892 12834 12897 12899
+ 2371 6081
= 12901 12744
spec 8448 64 8449
spec 12902 5246 12903
subst 12891 12893 12835 12900 12904
= 12702 7425
= 12701 1
* 1278 1
* 12720 5
= 12909 1
+ 59 5572
+ 69 5888
= 12912 1
+ 64 5572
+ 6065 5888
= 12915 6081
refl 12914
law 12917
subst 12916 5572 5246 5897 12918
= 12912 5901
refl 12911
law 12921
subst 12920 59 64 7481 12922
subst 12913 12914 12887 12919 12923
spec 12809 1 12815
subst 12910 12911 12887 12924 12925
= 12701 64
refl 12881
law 12928
subst 12927 810 1278 12827 12929
subst 12907 12908 12887 12926 12930
refl 12882
law 12932
subst 12906 12881 12887 12931 12933
subst 12886 12888 12835 12905 12934
refl 12883
law 12936
subst 12885 12882 12835 12935 12937
+ 1 12702
= 12703 12939
+ 12677 12882
refl 12941
law 12942
subst 12940 12677 1030 12766 12943
subst 12711 12883 12836 12938 12944
subst 12711 12836 12714 12880 12945
subst 12711 12714 12715 12833 12946
subst 12705 113 17 12710 12947
subst 12695 810 127 12700 12948
mp 12691 12692 12949
intro 12950
mp 12688 1274 12951
intro 12952
gen 12953
mp 116 1274 12954
intro 12955
dne 12956
mp 12682 1274 12957
intro 12958
gen 12959
mp 131 1274 12960
intro 12961
dne 12962
intro 12963
intro 12964
gen 12965
gen 12966
gen 12967
gen 12968
mp 158 12676 12969
intro 12970
+ 269 112
+ 12972 1
= 12973 133
imp 12974 89
all 12975
imp 12976 89
+ 405 127
+ 12978 1
= 12979 12972
imp 12980 89
all 12981
imp 12982 89
+ 12972 8
= 12984 133
spec 12981 8 1274
+ 12978 18
= 12987 3834
+ 5202 1
= 12987 12989
= 12987 1
+ 112 269
+ 5 12992
+ 1 12993
+ 810 113
+ 5202 3633
= 1 12996
= 12996 1
+ 1278 3834
+ 12720 12641
= 13000 1
+ 1 12992
+ 5 13002
spec 32 12992 5677
+ 269 3834
+ 5 13005
+ 405 12641
+ 17 13007
= 13008 25
= 13007 1
+ 1 12972
+ 5 12978
= 13012 8
spec 5518 112 5519
refl 13011
law 13015
subst 13013 12972 12992 13014 13016
+ 405 8
+ 5 3555
= 13018 13019
+ 491 8
+ 5 3570
= 13021 13022
all 13023
spec 34 269 1274
spec 13024 1 13025
spec 13020 112 13026
subst 13010 13011 13002 13017 13027
refl 13006
law 13029
subst 13009 13005 13002 13028 13030
+ 12720 1
+ 17 3555
= 13032 13033
spec 5320 269 5321
spec 13034 3834 13035
subst 13001 13006 13003 13031 13036
subst 13001 13003 12994 13004 13037
+ 1278 113
+ 12720 3633
= 13040 13032
refl 13039
law 13042
subst 13041 113 3834 12279 13043
+ 1 3633
= 12996 13045
refl 12995
law 13047
subst 13046 810 1278 12827 13048
subst 12998 13039 12999 13044 13049
subst 12998 12999 12994 13038 13050
subst 12997 12995 12994 13051 13048
+ 12992 13
+ 127 405
+ 13054 5372
= 13055 1
+ 1 1278
+ 112 13057
+ 5 12720
+ 127 13059
= 13060 1
+ 112 1278
+ 1 13062
+ 127 12720
+ 5 13064
= 13065 8
+ 127 25
= 13067 12627
spec 5820 5 5821
spec 13068 269 13069
refl 13063
law 13071
subst 13066 13062 12993 13070 13072
spec 5830 1278 5831
subst 13061 13063 12994 13073 13074
+ 269 13
+ 112 13076
+ 405 5372
+ 127 13078
= 13079 128
= 13078 1
+ 1 810
+ 5 5202
= 13083 8
refl 13082
law 13085
subst 13084 810 1278 12827 13086
spec 13020 5 13026
subst 13081 13082 13057 13087 13088
refl 13077
law 13090
subst 13080 13076 13057 13089 13091
+ 13054 1
+ 127 3555
= 13093 13094
+ 810 1
= 13096 5817
all 13097
spec 23 112 1274
spec 13098 269 13099
spec 13095 13 13100
subst 13056 13077 13058 13092 13101
subst 13056 13058 12994 13075 13102
+ 12992 8
+ 13054 18
= 13105 13093
refl 13104
law 13107
subst 13106 8 13 5619 13108
+ 1 18
= 12987 13110
refl 12984
law 13112
subst 13111 12972 12992 13014 13113
subst 12991 13104 13053 13109 13114
subst 12991 13053 12994 13103 13115
subst 12991 12994 12995 13052 13116
subst 12990 113 17 12710 13117
subst 12988 810 127 12700 13118
mp 12985 12986 13119
intro 13120
mp 12983 1274 13121
intro 13122
gen 13123
mp 116 1274 13124
intro 13125
dne 13126
mp 12977 1274 13127
intro 13128
gen 13129
mp 131 1274 13130
intro 13131
dne 13132
intro 13133
intro 13134
gen 13135
gen 13136
gen 13137
gen 13138
mp 145 12971 13139
intro 13140
= 5828 17
spec 9716 8 1274
+ 269 18
= 13144 1
= 13144 13
= 1 3494
subst 13147 3633 112 1274 3640
refl 112
law 13149
subst 7224 112 3633 13148 13150
+ 1 12641
+ 3494 5
= 1 13153
= 13153 1
+ 3831 5
= 13156 1
+ 5 5366
spec 32 127 5677
+ 17 810
= 13160 25
spec 5584 1 5585
refl 5829
law 13163
subst 13161 128 5366 13162 13164
+ 3831 1
+ 17 1504
= 13166 13167
spec 5320 127 5321
spec 13168 1 13169
subst 13157 5829 13158 13165 13170
subst 13157 13158 13152 13159 13171
= 13153 13
spec 5584 5 5585
refl 6130
law 13175
subst 13173 3633 12641 13174 13176
subst 13155 12650 13152 13172 13177
subst 13154 6130 13152 13178 13176
+ 127 13
+ 269 5372
= 13181 1
+ 5 3494
= 13183 8
refl 13045
law 13185
subst 13184 3633 12641 13174 13186
all 13020
spec 34 127 1274
spec 13188 1 13189
spec 5819 5 13190
subst 13182 13045 13152 13187 13191
= 13144 1504
refl 5828
law 13194
subst 13193 8 13 5619 13195
subst 13145 13180 13152 13192 13196
subst 13145 13152 6130 13179 13197
subst 13146 3633 112 13151 13198
subst 13145 113 17 12710 13199
mp 13142 13143 13200
intro 13201
mp 9718 1274 13202
intro 13203
gen 13204
mp 116 1274 13205
intro 13206
dne 13207
mp 4866 1274 13208
intro 13209
gen 13210
mp 116 1274 13211
intro 13212
dne 13213
intro 13214
intro 13215
gen 13216
gen 13217
gen 13218
mp 126 13141 13219
intro 13220
= 1793 1
spec 106 0 1274
= 7999 1
subst 13224 5 1 1274 8003
mp 13222 13223 13225
intro 13226
intro 13227
gen 13228
gen 13229
mp 111 13221 13230
intro 13231
= 1785 193
spec 100 51 1274
= 1 6
subst 13235 193 457 1807 12437
subst 1790 457 193 13236 1787
mp 13233 13234 13237
intro 13238
gen 13239
mp 103 13232 13240
intro 13241
spec 95 1 1274
spec 3 1 1274
mp 3 13243 13244
intro 13245
gen 13246
mp 98 13242 13247
intro 13248
= 1791 1
spec 90 0 1274
mp 13250 13251 1797
intro 13252
gen 13253
mp 93 13249 13254
intro 13255
* 69 193
* 5 193
* 17 13258
= 13257 13259
imp 84 13260
all 13261
* 59 0
* 1 0
* 5 13264
= 13263 13265
ind 84
* 69 0
= 13268 1
* 5 0
* 17 0
= 13271 70
= 1 13270
mul0 1
law 13274
refl 13264
law 13276
subst 13273 13264 0 13275 13277
refl 13270
law 13279
subst 13272 0 13264 13278 13280
= 1 13271
mul0 5
law 13283
subst 13282 13270 0 13284 13280
subst 9424 13270 13265 13281 13285
mul0 59
law 13287
subst 13269 0 13265 13286 13288
mp 13266 13267 13289
* 703 6
= 13291 1
+ 82 69
* 703 5
+ 13294 703
= 13295 1
+ 83 69
+ 8700 703
= 13298 1
+ 59 5
* 17 13300
+ 69 17
* 112 13302
= 13303 648
* 17 6
= 1 13305
mulS 5 1
law 13307
refl 13258
law 13309
subst 13306 13258 13300 13308 13310
refl 13301
law 13312
subst 13304 13300 13258 13311 13313
= 1 13303
+ 69 1
* 112 13316
+ 8700 648
= 13317 13318
spec 6264 59 6265
spec 13319 5 13320
subst 13315 13301 13297 13321 13313
subst 13299 13301 13259 13314 13322
= 13295 7780
refl 13293
law 13325
subst 13324 82 83 1274 13326
subst 13296 13297 13259 13323 13327
mulS 69 1
law 13329
subst 13292 13293 13259 13328 13330
intro 13331
gen 13332
mp 13262 13290 13333
gen 13334
gen 13335
mp 87 13256 13336
intro 13337
+ 112 17
* 13339 5
= 13340 1
* 1 18
* 5 13339
= 13343 1
+ 7393 64
+ 2082 6065
= 13346 1
+ 70 64
+ 148 6065
+ 148 1
= 13349 13350
spec 66 1 1274
spec 65 5 13352
refl 13348
law 13354
subst 13351 64 59 13353 13355
+ 1 6065
= 13346 13357
spec 65 17 13352
refl 13345
law 13360
subst 13358 7393 70 13359 13361
subst 13347 13348 77 13356 13362
* 5 113
+ 2082 59
= 13364 13365
spec 73 17 1731
spec 13366 5 13367
subst 13344 13345 77 13363 13368
* 13339 1
* 1 13339
= 13370 13371
spec 66 18 1274
spec 13372 1 13373
subst 13341 13342 77 13369 13374
gen 13375
gen 13376
gen 13377
mp 81 13338 13378
intro 13379
* 17 12461
* 17 193
+ 69 13382
= 13381 13383
imp 72 13384
all 13385
* 5 1791
+ 59 13270
= 13387 13388
ind 72
* 17 1793
= 13391 1
= 69 1
+ 59 0
+ 69 0
= 13395 13316
refl 13394
law 13397
subst 13396 0 13270 13285 13398
= 1 13395
add0 59
law 13401
subst 13400 13394 59 13402 13398
subst 13393 13394 13388 13399 13403
= 13391 70
refl 13387
law 13406
subst 13405 1791 1 1797 13407
subst 13392 59 13388 13404 13408
mp 13389 13390 13409
* 112 12475
= 13411 1
* 17 9
s 18
* 112 13414
= 13415 1
+ 68 17
* 112 18
+ 13418 112
= 13419 1
+ 71 17
+ 703 148
+ 13422 112
= 13423 1
+ 70 17
+ 69 13425
+ 148 112
+ 703 13427
+ 703 1
= 13428 13429
* 112 6
= 1 13431
mulS 17 1
law 13433
refl 13382
law 13435
subst 13432 13382 13425 13434 13436
refl 13426
law 13438
subst 13430 13425 13382 13437 13439
+ 13422 1
+ 703 13350
= 13441 13442
+ 6038 5
+ 13444 1
+ 6038 8
= 13445 13446
all 13447
spec 23 69 1274
spec 13448 70 13449
spec 13443 17 13450
subst 13424 13426 13383 13440 13451
= 13419 3834
refl 13417
law 13454
subst 13453 68 71 1274 13455
subst 13420 13421 13383 13452 13456
mulS 17 8
law 13458
subst 13416 13417 13383 13457 13459
= 13411 648
addS 5 1
law 13462
refl 13381
law 13464
subst 13461 12461 9 13463 13465
subst 13412 13413 13383 13460 13466
intro 13467
gen 13468
mp 13386 13410 13469
gen 13470
gen 13471
mp 75 13380 13472
intro 13473
= 13258 10903
imp 65 13475
all 13476
= 13264 48
ind 65
= 13270 1
* 0 5
= 1 13481
spec 49 1 1274
refl 48
law 13484
subst 13482 48 0 13483 13485
subst 13480 0 48 13486 13275
mp 13478 13479 13487
= 13305 1
= 13302 1
+ 64 5
* 6 17
= 1 13492
spec 62 1 1274
spec 61 5 13494
refl 10903
law 13496
subst 13493 10903 13491 13495 13497
= 13302 42
refl 13300
law 13500
subst 13499 59 64 1274 13501
subst 13490 13491 10903 13498 13502
subst 13489 13300 10903 13503 13308
intro 13504
gen 13505
mp 13477 13488 13506
gen 13507
mp 67 13474 13508
intro 13509
* 6 193
+ 13258 193
= 13511 13512
imp 61 13513
all 13514
+ 13264 0
= 11044 13516
ind 61
= 11048 1
+ 13270 0
= 1 13520
add0 13264
law 13522
refl 13516
law 13524
subst 13521 13516 13264 13523 13525
subst 9424 13264 13516 13526 13278
subst 13519 0 13516 13527 11052
mp 13517 13518 13528
* 168 6
= 13530 1
+ 8233 168
= 13532 1
+ 60 6
+ 69 5
+ 13535 168
= 13536 1
+ 60 5
s 13538
+ 13535 17
s 13540
= 13541 1
+ 13300 1
s 13543
+ 13302 5
s 13545
= 13546 1
+ 13300 193
+ 13302 6
= 13549 12463
refl 13548
law 13551
subst 13550 13300 13258 13311 13552
= 1 13549
addS 13300 1
law 13555
subst 13554 13548 13544 13556 13552
subst 13547 13548 13512 13553 13557
= 13541 193
+ 13535 1
+ 13316 5
= 13560 13561
+ 793 1
+ 13429 5
= 13563 13564
all 13565
spec 29 59 1274
spec 13566 1 13567
spec 13562 5 13568
refl 13539
law 13570
subst 13559 13538 13543 13569 13571
subst 13542 13544 13512 13558 13572
addS 60 5
law 13574
subst 13537 13539 13512 13573 13575
= 13532 12467
subst 13577 58 60 1274 11172
subst 13533 13534 13512 13576 13578
mulS 6 1
law 13580
subst 13531 11170 13512 13579 13581
intro 13582
gen 13583
mp 13515 13529 13584
gen 13585
mp 63 13510 13586
intro 13587
* 51 193
= 13589 193
imp 56 13590
all 13591
* 51 0
= 13593 0
ind 56
mul0 51
law 13596
mp 13594 13595 13597
* 51 6
= 13599 1
+ 55 51
+ 386 51
= 13602 1
+ 55 0
s 13604
+ 386 0
s 13606
= 13607 1
s 55
= 387 193
refl 13609
law 13611
subst 13610 55 1 1274 13612
= 13607 193
add0 55
law 13615
refl 13605
law 13617
subst 13614 13604 55 13616 13618
subst 13608 13609 193 13613 13619
addS 55 0
law 13621
subst 13603 13605 193 13620 13622
mulS 51 1
law 13624
subst 13600 13601 193 13623 13625
intro 13626
gen 13627
mp 13592 13598 13628
mp 57 13588 13629
intro 13630
= 1720 1
+ 13264 1
+ 13270 5
= 13634 1
= 13634 13
refl 13633
law 13637
subst 13636 13264 0 13275 13638
subst 13635 2 1 13244 13639
mulS 1 0
law 13641
subst 13632 13633 1 13640 13642
gen 13643
mp 54 13631 13644
intro 13645
* 0 193
= 13647 0
imp 49 13648
all 13649
* 0 0
= 13651 0
ind 49
mul0 0
law 13654
mp 13652 13653 13655
* 0 6
= 13657 1
+ 48 0
+ 13481 0
= 13660 1
add0 48
law 13662
subst 13661 48 0 1274 13663
mulS 0 1
law 13665
subst 13658 13659 0 13664 13666
intro 13667
gen 13668
mp 13650 13656 13669
mp 50 13646 13670
intro 13671
= 113 25
imp 13673 10306
= 128 8
= 127 5
imp 13675 13676
all 13677
spec 40 17 1274
spec 13678 5 13679
spec 13674 1 13680
= 135 1
= 12523 1
spec 14 5 1786
subst 13683 13 8 13684 1274
subst 13682 42 8 13685 12559
mp 36 13681 13686
intro 13687
gen 13688
gen 13689
gen 13690
mp 47 13672 13691
intro 13692
+ 17 193
= 13694 12461
imp 13695 37
imp 38 13696
all 13697
= 1793 1791
imp 13699 104
ind 38
subst 13224 1791 1 1797 1274
subst 1397 1793 1 13702 12480
intro 13703
mp 13700 13701 13704
= 12518 9
inj 25 8
law 13707
+ 112 6
= 13709 1
subst 13710 12461 9 13463 1274
= 1 13709
addS 17 1
law 13713
refl 13694
law 13715
subst 13712 13694 12518 13714 13716
subst 12521 13694 9 13711 13717
mp 13706 13708 13718
mp 36 1274 13719
intro 13720
intro 13721
gen 13722
mp 13698 13705 13723
gen 13724
gen 13725
mp 41 13693 13726
intro 13727
+ 112 18
= 13729 1
+ 13339 5
= 13731 1
+ 5372 1
+ 17 112
+ 13734 1
= 13735 6108
spec 5320 17 5321
spec 13736 1 13737
= 13731 13
spec 3835 5 3836
refl 19
law 13741
subst 13739 18 5372 13740 13742
subst 13732 13733 31 13738 13743
= 1 13731
+ 13339 1
= 13746 6107
spec 6132 5 6133
spec 13747 1 13748
subst 13745 19 20 13749 13742
subst 13730 19 31 13744 13750
gen 13751
gen 13752
gen 13753
mp 35 13728 13754
intro 13755
+ 17 13
+ 135 17
= 1 13758
spec 6132 1 6133
spec 5319 5 13760
refl 26
law 13762
subst 13759 26 13757 13761 13763
= 13729 113
refl 20
law 13766
subst 13765 8 13 5619 13767
subst 13730 13757 26 13764 13768
subst 13732 20 26 13769 13749
gen 13770
gen 13771
gen 13772
mp 30 13756 13773
intro 13774
+ 18 193
+ 17 12461
= 13776 13777
imp 21 13778
all 13779
+ 8 0
+ 5 1791
= 13781 13782
ind 21
+ 18 0
= 13785 1
= 18 25
= 1 1793
refl 1791
law 13789
subst 13788 1791 1 1797 13790
refl 8
law 13792
subst 13787 1 1791 13791 13793
add0 8
law 13795
subst 13786 8 13782 13794 13796
mp 13783 13784 13797
+ 13339 6
= 13799 1
s 19
s 13731
= 13802 1
s 20
s 13729
= 13805 1
+ 17 9
+ 112 13414
= 13808 113
= 1 12475
subst 13810 12461 9 13463 12491
refl 13807
law 13812
subst 13809 9 12461 13811 13813
= 1 13808
addS 17 8
law 13816
subst 13815 13807 13804 13817 13813
subst 13806 13807 13777 13814 13818
= 13802 193
refl 13801
law 13821
subst 13820 19 20 1274 13822
subst 13803 13804 13777 13819 13823
addS 18 1
law 13825
subst 13800 13801 13777 13824 13826
intro 13827
gen 13828
mp 13780 13798 13829
gen 13830
gen 13831
mp 24 13775 13832
intro 13833
= 12461 7970
imp 14 13835
all 13836
= 1791 2
ind 14
+ 0 5
= 1 13840
refl 2
law 13842
subst 13841 2 1 13244 13843
subst 13222 1 2 13844 1797
mp 13838 13839 13845
= 13414 1
s 13
= 1 7973
spec 11 1 1274
spec 10 5 13850
subst 13849 7970 13848 13851 8023
= 13414 193
refl 9
law 13854
subst 13853 8 13 1274 13855
subst 13847 13848 7970 13852 13856
subst 12476 9 7970 13857 13463
intro 13858
gen 13859
mp 13837 13846 13860
gen 13861
mp 16 13834 13862
intro 13863
+ 6 193
s 12461
= 13865 13866
imp 10 13867
all 13868
+ 193 0
= 13870 1792
ind 10
+ 6 0
= 13873 1
subst 12412 1 1791 13791 12437
add0 193
law 13876
subst 13874 193 1792 13875 13877
mp 13871 13872 13878
+ 168 6
= 13880 1
s 7
s 7976
= 13883 1
s 9
s 13414
= 13886 193
refl 13885
law 13888
subst 13887 9 12461 13811 13889
= 13883 193
refl 13882
law 13892
subst 13891 7 9 1274 13893
subst 13884 13885 13866 13890 13894
addS 6 1
law 13896
subst 13881 13882 13866 13895 13897
intro 13898
gen 13899
mp 13869 13879 13900
gen 13901
mp 12 13864 13902
intro 13903
+ 0 193
= 13905 193
imp 3 13906
all 13907
+ 0 0
= 13909 0
ind 3
add0 0
law 13912
mp 13910 13911 13913
+ 0 6
= 13915 1
s 2
s 13840
= 13918 193
refl 13917
law 13920
subst 13919 2 1 1274 13921
addS 0 1
law 13923
subst 13916 13917 193 13922 13924
intro 13925
gen 13926
mp 13908 13914 13927
mp 4 13904 13928"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 4 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = (n1 + n1)) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((n3 * n3) + n4) = (n2 + n0)) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (n2 + n0)) + n4) = ((Nat.succ n3) * (Nat.succ n3))) → False)) → False) → False)) → False) → (n3 = n1)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = (n1 + n1))) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ (Nat.succ 0)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5))) + n2)))))))) → (((∃ n4 : Nat, (((n3 * n3) + n4) = (n2 + n0))) ∧ (∃ n4 : Nat, (((Nat.succ (n2 + n0)) + n4) = ((Nat.succ n3) * (Nat.succ n3))))) → (n3 = n1)))))))) :=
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
