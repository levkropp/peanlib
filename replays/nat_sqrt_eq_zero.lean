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
  peanis_table% "v n1
* 0 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 4
+ 10 2
s 0
* 12 12
= 11 13
imp 14 6
all 15
imp 16 6
imp 17 6
imp 9 18
imp 19 6
z
= 2 21
imp 20 22
all 23
imp 24 22
imp 22 24
imp 26 6
imp 25 27
imp 28 6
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
* 121 17
+ 127 1
* 106 5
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
+ 106 5
+ 140 1
= 141 18
imp 142 83
all 143
imp 144 83
imp 145 111
all 146
all 147
all 148
s 17
+ 150 1
= 151 6
imp 152 83
all 153
imp 154 83
imp 102 155
all 156
all 157
= 7 5
imp 159 83
all 160
imp 161 83
imp 162 83
all 163
= 1 0
imp 165 83
s 1
= 5 167
imp 168 83
all 169
imp 170 83
imp 166 171
all 172
imp 102 83
= 8 17
imp 175 83
all 176
imp 177 83
imp 174 178
all 179
all 180
imp 98 83
= 151 5
imp 183 83
all 184
imp 185 83
imp 182 186
imp 102 187
all 188
all 189
imp 178 98
imp 102 191
all 192
all 193
* 0 0
+ 195 1
= 196 0
imp 197 83
all 198
imp 199 83
+ 51 1
* 51 51
= 201 202
imp 203 83
all 204
imp 205 83
imp 206 83
imp 200 207
imp 208 83
= 7 17
imp 210 83
all 211
imp 212 83
imp 174 213
all 214
all 215
imp 186 83
imp 217 178
all 218
all 219
* 5 5
s 221
+ 222 1
* 6 6
= 223 224
imp 225 83
all 226
imp 227 83
all 228
+ 221 1
= 230 221
imp 231 83
all 232
imp 233 83
imp 228 83
imp 234 235
imp 236 83
all 237
= 230 17
imp 239 83
all 240
imp 241 83
= 151 224
imp 243 83
all 244
imp 245 83
imp 246 83
imp 242 247
imp 248 83
s 106
= 230 250
imp 251 83
all 252
imp 253 83
s 250
+ 255 1
= 256 224
imp 257 83
all 258
imp 259 83
imp 260 83
imp 254 261
imp 262 83
imp 263 83
all 264
imp 265 83
imp 249 266
all 267
all 268
imp 249 83
all 270
imp 271 83
all 272
= 8 0
imp 274 83
all 275
imp 276 83
imp 277 165
all 278
imp 155 102
all 280
all 281
* 17 17
+ 283 1
= 284 106
imp 285 83
all 286
imp 287 83
= 230 106
imp 289 83
all 290
imp 291 83
+ 250 1
= 293 224
imp 294 83
all 295
imp 296 83
imp 297 83
imp 292 298
imp 299 83
imp 300 102
imp 288 301
all 302
all 303
all 304
* 150 150
= 293 306
imp 307 83
all 308
imp 309 83
imp 310 83
imp 288 311
imp 312 83
imp 300 98
imp 313 314
all 315
all 316
all 317
= 230 0
imp 319 83
all 320
imp 321 83
= 201 224
imp 323 83
all 324
imp 325 83
imp 326 83
imp 322 327
imp 328 83
imp 329 165
all 330
imp 249 165
all 332
imp 165 333
imp 333 165
hyp
spec 272 1 336
= 5 0
= 196 17
imp 339 83
all 340
imp 341 83
= 151 202
imp 343 83
all 344
imp 345 83
imp 346 83
imp 342 347
imp 348 83
= 25 0
imp 350 83
all 351
imp 352 83
spec 278 5 336
= 151 51
imp 355 83
all 356
imp 357 83
= 293 6
imp 359 83
all 360
imp 361 83
imp 362 115
spec 281 5 336
spec 363 0 364
= 293 5
imp 366 83
all 367
imp 368 83
spec 56 51 336
mp 346 336 336
intro 371
intro 372
mp 348 336 373
intro 374
dne 375
subst 369 202 51 370 376
mp 358 365 377
mp 353 354 378
intro 379
imp 300 165
spec 381 1 336
mp 249 382 336
subst 300 1 0 383 336
mp 349 380 384
mp 338 336 385
intro 386
gen 387
mp 271 337 388
intro 389
dne 390
intro 391
mp 335 336 392
spec 330 1 336
= 284 5
imp 395 83
all 396
imp 397 83
= 7 306
imp 399 83
all 400
imp 401 83
imp 402 83
imp 398 403
imp 404 83
subst 405 5 0 336 336
mp 329 394 406
intro 407
gen 408
intro 409
mp 334 393 410
intro 411
gen 412
intro 413
= 284 0
imp 415 83
all 416
imp 417 83
= 201 306
imp 419 83
all 420
imp 421 83
imp 422 83
imp 418 423
imp 424 83
imp 329 98
imp 425 426
all 427
spec 317 0 336
spec 428 1 429
spec 427 0 430
mp 329 431 336
mp 209 432 336
intro 433
gen 434
mp 331 414 435
intro 436
= 8 106
imp 438 83
all 439
imp 440 83
= 17 1
imp 441 442
imp 115 443
spec 193 5 336
spec 444 1 445
* 106 106
+ 447 1
= 448 121
imp 449 83
all 450
imp 451 83
= 230 121
imp 453 83
all 454
imp 455 83
s 121
+ 457 1
= 458 224
imp 459 83
all 460
imp 461 83
imp 462 83
imp 456 463
imp 464 83
imp 465 115
imp 452 466
v n5
= 284 468
imp 469 83
all 470
imp 471 83
= 230 468
imp 473 83
all 474
imp 475 83
s 468
+ 477 1
= 478 224
imp 479 83
all 480
imp 481 83
imp 482 83
imp 476 483
imp 484 83
imp 485 102
imp 472 486
all 487
spec 304 17 336
spec 488 5 489
spec 467 1 490
mp 288 336 336
intro 492
intro 493
mp 312 336 494
intro 495
dne 496
mp 288 491 497
mp 300 498 336
mp 102 446 499
= 284 121
imp 501 83
all 502
imp 503 83
imp 465 102
imp 504 505
spec 488 1 489
spec 506 5 507
mp 292 336 336
intro 509
intro 510
mp 299 336 511
intro 512
dne 513
mp 292 508 514
mp 313 515 336
mp 178 500 516
intro 517
intro 518
gen 519
gen 520
gen 521
mp 318 437 522
intro 523
imp 213 83
spec 219 1 336
spec 218 5 526
= 293 106
imp 528 83
all 529
imp 530 83
spec 163 17 336
+ 224 1
= 533 106
imp 534 83
all 535
imp 536 83
= 458 306
imp 538 83
all 539
imp 540 83
+ 306 1
= 542 5
imp 543 83
all 544
imp 545 83
= 458 5
imp 547 83
all 548
imp 549 83
imp 546 550
imp 541 551
= 478 17
imp 553 83
all 554
imp 555 83
= 478 5
imp 557 83
all 558
imp 559 83
imp 102 560
imp 556 561
all 562
* 167 167
spec 119 150 336
spec 563 564 565
spec 552 17 566
mp 297 336 336
intro 568
intro 569
mp 299 336 570
intro 571
dne 572
mp 297 567 573
= 533 283
imp 575 83
all 576
imp 577 83
= 542 447
imp 579 83
all 580
imp 581 83
= 448 5
imp 583 83
all 584
imp 585 83
imp 586 546
imp 582 587
* 250 250
+ 589 1
= 590 17
imp 591 83
all 592
imp 593 83
= 590 5
imp 595 83
all 596
imp 597 83
imp 102 598
imp 594 599
all 600
spec 119 564 336
spec 601 221 602
spec 588 17 603
= 151 106
imp 605 83
all 606
imp 607 83
= 542 129
imp 609 83
all 610
imp 611 83
imp 186 612
imp 608 613
= 293 121
imp 615 83
all 616
imp 617 83
* 250 17
+ 619 1
* 121 5
= 620 621
imp 622 83
all 623
imp 624 83
imp 102 625
imp 618 626
all 627
= 458 106
imp 629 83
all 630
imp 631 83
* 457 17
+ 633 1
= 634 129
imp 635 83
all 636
imp 637 83
imp 102 638
imp 632 639
all 640
all 641
spec 138 167 336
spec 642 5 643
spec 628 167 644
spec 614 5 645
mp 213 646 336
mp 213 647 336
mp 578 604 648
mp 288 649 336
mp 537 574 650
mp 531 532 651
intro 652
mp 525 527 653
intro 654
intro 655
gen 656
gen 657
gen 658
mp 305 524 659
intro 660
+ 17 51
+ 662 1
+ 5 51
= 663 664
imp 665 83
all 666
imp 667 83
+ 121 5
+ 669 1
= 670 18
imp 671 83
all 672
imp 673 83
= 122 17
imp 675 83
all 676
imp 677 83
imp 674 678
all 679
spec 148 5 336
spec 680 1 681
spec 146 51 682
= 151 664
imp 684 83
all 685
imp 686 83
= 663 150
imp 688 83
all 689
imp 690 83
+ 106 51
+ 692 1
= 693 250
imp 694 83
all 695
imp 696 83
= 693 5
imp 698 83
all 699
imp 700 83
imp 369 701
imp 697 702
+ 1 51
+ 121 51
+ 705 1
= 706 17
imp 707 83
all 708
imp 709 83
= 706 5
imp 711 83
all 712
imp 713 83
imp 102 714
imp 710 715
all 716
spec 119 664 336
spec 717 6 718
spec 703 704 719
= 664 6
= 662 1
imp 722 701
spec 104 664 336
spec 723 6 724
+ 51 5
= 1 150
= 150 1
= 25 42
spec 15 5 336
spec 729 51 730
= 1 662
+ 5 0
s 733
+ 17 0
s 735
= 736 167
add0 5
law 738
refl 734
law 740
subst 737 733 5 739 741
addS 5 0
law 743
subst 722 734 6 742 744
refl 664
law 746
subst 732 664 6 745 747
subst 728 664 726 731 748
refl 6
law 750
subst 727 6 726 749 751
subst 722 726 6 752 731
mp 721 725 753
mp 691 720 754
= 7 664
imp 756 83
all 757
imp 758 83
= 293 150
imp 760 83
all 761
imp 762 83
imp 186 369
imp 763 764
= 458 17
imp 766 83
all 767
imp 768 83
imp 102 550
imp 769 770
all 771
spec 119 6 336
spec 772 167 773
spec 765 704 774
mp 155 775 336
= 167 704
= 6 1
imp 778 186
spec 104 167 336
spec 779 704 780
= 1 664
spec 15 1 336
spec 14 51 783
refl 704
law 785
subst 782 704 201 784 786
= 664 1
+ 1 0
s 789
= 734 167
add0 1
law 792
refl 790
law 794
subst 791 789 1 793 795
addS 1 0
law 797
subst 788 790 167 796 798
subst 782 704 167 799 786
subst 778 704 201 784 800
subst 778 201 704 787 801
mp 777 781 802
mp 759 776 803
mp 687 755 804
mp 668 683 805
intro 806
gen 807
gen 808
mp 282 661 809
intro 810
spec 193 1 336
spec 192 0 812
mp 277 813 336
spec 91 1 336
mp 91 814 815
intro 816
gen 817
mp 279 811 818
intro 819
= 230 150
imp 821 83
all 822
imp 823 83
s 150
+ 825 1
= 826 224
imp 827 83
all 828
imp 829 83
imp 830 83
imp 824 831
imp 832 83
imp 833 83
all 834
imp 835 83
imp 272 836
all 837
imp 329 83
all 839
imp 840 83
ind 272
spec 839 0 336
mp 209 843 336
intro 844
mp 841 842 845
= 230 457
imp 847 83
all 848
imp 849 83
s 457
+ 851 1
= 852 224
imp 853 83
all 854
imp 855 83
imp 856 83
imp 850 857
imp 858 83
imp 859 83
all 860
imp 861 83
imp 300 862
spec 268 5 336
spec 863 1 864
mp 249 865 336
mp 266 336 866
intro 867
gen 868
mp 271 336 869
intro 870
dne 871
intro 872
gen 873
mp 838 846 874
mp 273 820 875
intro 876
= 533 150
imp 878 83
all 879
imp 880 83
s 6
* 882 882
= 826 883
imp 884 83
all 885
imp 886 83
imp 887 83
imp 881 888
imp 889 83
spec 264 167 336
* 825 825
= 7 892
imp 893 83
all 894
imp 895 83
imp 896 83
imp 546 897
imp 898 83
= 8 306
imp 900 83
all 901
imp 902 83
= 224 1
imp 903 904
imp 546 905
spec 193 564 336
spec 906 6 907
= 256 5
imp 909 83
all 910
imp 911 83
imp 912 83
= 8 250
imp 914 83
all 915
imp 916 83
imp 913 917
spec 219 6 336
spec 918 564 919
mp 831 920 336
mp 881 908 921
mp 246 336 336
intro 923
intro 924
mp 248 336 925
intro 926
dne 927
mp 246 922 928
spec 237 167 336
subst 899 564 6 929 930
mp 890 891 931
intro 932
mp 266 336 933
intro 934
spec 264 1 336
= 25 150
imp 937 83
all 938
imp 939 83
imp 115 398
imp 288 941
= 448 17
imp 943 83
all 944
imp 945 83
imp 102 586
imp 946 947
all 948
* 1 1
spec 119 950 336
spec 949 5 951
spec 942 6 952
mp 242 336 336
intro 954
intro 955
mp 248 336 956
intro 957
dne 958
mp 242 953 959
spec 96 5 336
mp 940 960 961
mp 824 336 962
mp 830 963 336
intro 964
mp 833 936 965
intro 966
mp 266 336 967
intro 968
mp 831 935 969
intro 970
dne 971
intro 972
gen 973
gen 974
mp 269 877 975
intro 976
spec 86 950 336
mp 234 336 978
spec 228 1 336
mp 228 979 980
intro 981
gen 982
mp 238 977 983
intro 984
s 950
+ 1 1
+ 986 987
= 988 564
spec 226 987 336
+ 5 5
+ 222 991
= 992 1
+ 1 950
+ 1 994
+ 51 995
= 1 224
* 201 201
* 726 726
= 999 1
+ 201 994
+ 726 1
+ 51 8
= 1002 1003
all 1004
spec 23 51 336
spec 1005 1 1006
spec 1004 994 1007
* 51 201
* 1 201
+ 1009 1010
* 51 726
* 5 726
+ 1012 1013
= 1014 1
+ 201 1010
+ 726 1013
= 1017 1002
= 1013 1
+ 52 950
* 5 51
+ 1021 221
+ 1 221
= 1022 1023
spec 53 1 336
refl 1020
law 1026
subst 1024 52 1 1025 1027
* 5 201
+ 1021 59
= 1029 1030
spec 74 1 336
spec 73 51 1032
spec 1031 1 1033
subst 1019 1020 994 1028 1034
refl 1016
law 1036
subst 1018 1010 994 1035 1037
+ 1 1013
= 1014 1039
= 1012 1
+ 202 55
* 51 5
+ 202 1043
= 1044 1
+ 51 55
+ 51 1043
= 1047 201
spec 56 1 336
refl 1046
law 1050
subst 1048 55 1 1049 1051
+ 1 1043
= 1044 1053
refl 1042
law 1055
subst 1054 202 51 370 1056
subst 1045 1046 201 1052 1057
= 1009 1042
* 51 8
+ 1043 55
= 1060 1061
all 1062
spec 74 51 336
spec 1063 51 1064
spec 1059 1 1065
subst 1041 1042 201 1058 1066
refl 1011
law 1068
subst 1040 1009 201 1067 1069
subst 1015 1016 1001 1038 1070
* 726 1
+ 55 59
= 1072 1073
all 1074
spec 80 51 336
spec 1075 1 1076
spec 1074 201 1077
subst 1000 1011 1001 1071 1078
subst 1000 1001 996 1008 1079
* 201 167
* 726 6
= 1082 1072
refl 1081
law 1084
subst 1083 167 201 801 1085
* 1 6
= 224 1087
refl 564
law 1089
subst 1088 167 201 801 1090
subst 904 1081 998 1086 1091
subst 904 998 996 1080 1092
subst 997 564 996 1093 1090
+ 51 950
+ 1095 987
+ 51 221
+ 1097 991
= 1098 1
+ 950 987
+ 51 1100
+ 221 991
+ 51 1102
= 1103 201
= 1102 1
+ 950 1
+ 1 1106
+ 221 5
+ 5 1108
= 1109 8
= 230 1023
spec 15 950 336
spec 1111 1 1112
refl 1107
law 1114
subst 1110 1106 994 1113 1115
+ 221 8
+ 5 230
= 1117 1118
+ 283 8
+ 5 284
= 1120 1121
all 1122
spec 34 950 336
spec 1123 1 1124
spec 1119 1 1125
subst 1105 1107 995 1116 1126
refl 1101
law 1128
subst 1104 1100 995 1127 1129
+ 1097 1
+ 51 230
= 1131 1132
spec 1005 950 1006
spec 1133 987 1134
subst 1099 1101 996 1130 1135
+ 1 991
= 992 1137
= 222 1
+ 950 51
spec 1111 51 1112
+ 221 51
= 1 1142
= 1142 1
+ 950 0
s 1145
+ 221 0
s 1147
= 1148 167
add0 950
law 1150
refl 1146
law 1152
subst 1149 1145 950 1151 1153
addS 950 0
law 1155
subst 1144 1146 986 1154 1156
refl 1140
law 1158
subst 1143 1140 986 1157 1159
subst 1139 1140 1095 1141 1160
refl 988
law 1162
subst 1138 986 1095 1161 1163
subst 993 1096 996 1136 1164
subst 993 996 564 1094 1165
mp 989 990 1166
intro 1167
gen 1168
mp 229 985 1169
intro 1170
imp 178 83
spec 215 1 336
spec 214 5 1173
mp 1172 1174 336
mp 186 336 1175
intro 1176
dne 1177
intro 1178
gen 1179
gen 1180
mp 220 1171 1181
intro 1182
= 1 5
imp 1184 83
spec 189 1 336
spec 188 5 1186
imp 115 83
imp 1188 441
spec 180 5 336
spec 1189 1 1190
mp 174 1191 336
mp 178 1187 1192
imp 442 115
spec 104 5 336
spec 1194 1 1195
refl 1
law 1197
subst 1184 1 5 336 1198
mp 98 1196 1199
mp 102 336 1200
intro 1201
mp 1185 1193 1202
intro 1203
gen 1204
gen 1205
mp 216 1183 1206
intro 1207
+ 195 0
= 1209 0
spec 198 0 336
= 1209 1
+ 0 0
add0 0
law 1214
= 1209 789
mul0 0
law 1217
refl 1209
law 1219
subst 1216 195 0 1218 1220
subst 1212 1213 0 1215 1221
mp 1210 1211 1222
intro 1223
mp 200 336 1224
+ 51 0
= 1226 202
spec 204 0 336
= 1226 1
= 1 202
refl 202
law 1231
subst 1230 202 51 370 1232
add0 51
law 1234
subst 1229 51 202 1233 1235
mp 1227 1228 1236
intro 1237
mp 206 1225 1238
intro 1239
mp 209 1208 1240
intro 1241
= 151 17
imp 1243 83
all 1244
imp 1245 83
spec 163 5 336
= 293 17
imp 1248 83
all 1249
imp 1250 83
imp 102 369
imp 1251 1252
spec 772 1 773
spec 1253 5 1254
imp 442 83
imp 1256 369
imp 115 1257
spec 189 5 336
spec 1258 1 1259
mp 102 1260 336
mp 182 1261 336
mp 186 1255 1262
mp 178 1263 336
mp 1246 1247 1264
intro 1265
dne 1266
intro 1267
intro 1268
gen 1269
gen 1270
mp 194 1242 1271
intro 1272
spec 172 1 336
mp 166 1274 336
spec 630 1 336
+ 457 5
= 1277 1
= 1 106
+ 121 17
= 1 1280
refl 140
law 1282
subst 1281 140 17 336 1283
refl 17
law 1285
subst 1279 17 140 1284 1286
= 1277 122
= 1 17
refl 5
law 1290
subst 1289 5 167 336 1291
+ 1 106
+ 51 1293
+ 106 167
+ 121 6
= 1 1296
= 1296 1
+ 106 201
+ 121 726
= 1300 1
+ 51 107
+ 51 669
= 1303 201
+ 1 121
= 122 1305
spec 15 106 336
spec 1306 1 1307
refl 1302
law 1309
subst 1304 107 1293 1308 1310
+ 121 201
+ 51 122
= 1312 1313
+ 468 8
+ 468 1
+ 5 1316
= 1315 1317
all 1318
spec 34 106 336
spec 1319 51 1320
spec 1314 1 1321
subst 1301 1302 1294 1311 1322
= 1296 122
refl 1295
law 1325
subst 1324 167 201 801 1326
subst 1298 1299 1294 1323 1327
subst 1297 1295 1294 1328 1326
+ 51 106
+ 1330 1
+ 51 121
+ 1332 5
= 1333 1
+ 1332 1
= 1335 1313
spec 1005 106 1006
spec 1336 1 1337
subst 1334 1302 1294 1311 1338
= 1277 13
= 457 1
spec 1306 51 1307
= 1 705
= 705 1
+ 106 0
s 1345
+ 121 0
s 1347
= 1348 167
add0 106
law 1350
refl 1346
law 1352
subst 1349 1345 106 1351 1353
addS 106 0
law 1355
subst 1344 1346 250 1354 1356
refl 692
law 1358
subst 1343 692 250 1357 1359
subst 1341 692 1330 1342 1360
refl 293
law 1362
subst 1340 250 1330 1361 1363
subst 1278 1331 1294 1339 1364
subst 1278 1294 1295 1329 1365
subst 1288 167 5 1292 1366
subst 1278 140 17 1287 1367
mp 1248 1276 1368
intro 1369
mp 632 336 1370
intro 1371
gen 1372
mp 170 1275 1373
intro 1374
dne 1375
mp 1251 336 1376
intro 1377
= 106 1
= 106 107
subst 1184 1 0 336 1198
= 1 1345
add0 17
law 1383
refl 735
law 1385
subst 1382 735 17 1384 1386
subst 1380 0 1 1381 1387
subst 1379 25 5 336 1388
mp 37 336 1389
intro 1390
dne 1391
mp 1251 336 1392
intro 1393
mp 166 1378 1394
intro 1395
dne 1396
mp 1251 336 1397
intro 1398
gen 1399
mp 101 336 1400
intro 1401
dne 1402
intro 1403
intro 1404
gen 1405
gen 1406
mp 190 1273 1407
intro 1408
= 8 150
imp 1410 83
all 1411
imp 1412 83
imp 217 1413
all 1414
imp 180 1415
all 1416
imp 91 83
imp 1418 277
all 1419
ind 180
mp 91 336 815
intro 1422
dne 1423
intro 1424
gen 1425
mp 1420 1421 1426
= 25 250
imp 1428 83
all 1429
imp 1430 83
= 8 457
imp 1432 83
all 1433
imp 1434 83
spec 157 1 336
spec 156 17 1436
= 122 5
imp 1438 83
all 1439
imp 1440 83
imp 1441 83
= 8 121
imp 1443 83
all 1444
imp 1445 83
imp 1442 1446
spec 1447 1 336
= 458 6
imp 1449 83
all 1450
imp 1451 83
imp 1441 1452
spec 157 17 336
spec 1453 1 1454
mp 115 1455 336
subst 550 167 5 1292 1456
mp 1251 336 1457
intro 1458
mp 1188 1448 1459
mp 441 1437 1460
subst 1435 167 5 1292 1461
mp 1431 336 1462
intro 1463
gen 1464
mp 170 1275 1465
intro 1466
dne 1467
mp 1413 336 1468
intro 1469
spec 91 6 336
subst 917 0 1 1381 1471
mp 1413 336 1472
intro 1473
mp 166 1470 1474
intro 1475
dne 1476
intro 1477
gen 1478
intro 1479
gen 1480
mp 1417 1427 1481
mp 181 1409 1482
intro 1483
= 167 0
imp 1485 83
= 6 167
imp 1487 83
all 1488
imp 1489 83
imp 1486 1490
imp 172 1491
all 1492
= 0 0
imp 1494 83
= 0 167
imp 1496 83
all 1497
imp 1498 83
imp 1495 1499
ind 172
refl 0
law 1502
mp 1494 336 1503
intro 1504
dne 1505
intro 1506
mp 1500 1501 1507
= 167 167
spec 1488 1 336
refl 167
law 1511
mp 1509 1510 1512
intro 1513
intro 1514
intro 1515
gen 1516
mp 1493 1508 1517
mp 173 1484 1518
intro 1519
nz 1
law 1521
+ 5 167
= 1523 733
+ 1 6
= 1525 789
= 6 0
imp 1526 1527
+ 1 150
= 1529 13
= 150 5
imp 1530 1531
all 1532
spec 46 167 336
spec 1533 0 1534
spec 1528 5 1535
+ 17 6
= 1537 1
+ 150 5
= 1539 1
= 1 735
refl 733
law 1542
subst 1541 733 5 739 1543
subst 1540 5 733 1544 336
+ 51 13
= 1 1539
+ 51 17
+ 1548 5
= 1549 1
+ 51 18
= 1551 201
spec 729 1 730
refl 1003
law 1554
subst 1552 8 13 1553 1555
+ 1548 1
+ 51 25
= 1557 1558
spec 1005 5 1006
spec 1559 1 1560
subst 1550 1003 1546 1556 1561
= 1539 13
refl 7
law 1564
subst 1563 6 726 749 1565
subst 1540 1002 1546 1562 1566
subst 1547 7 1546 1567 1565
+ 5 201
+ 17 726
= 1570 1
+ 17 201
= 1572 1558
+ 106 8
+ 5 107
= 1574 1575
all 1576
spec 34 5 336
spec 1577 51 1578
spec 1573 1 1579
subst 1571 1003 1546 1556 1580
= 1537 25
refl 1523
law 1583
subst 1582 167 201 801 1584
subst 1538 1569 1546 1581 1585
subst 1538 1546 7 1568 1586
subst 1538 7 733 1545 1587
mp 1524 1536 1588
mp 1485 1522 1589
mp 83 336 1590
intro 1591
gen 1592
mp 161 336 1593
intro 1594
dne 1595
intro 1596
gen 1597
mp 164 1520 1598
intro 1599
spec 761 1 336
+ 250 5
= 1602 167
= 1 140
refl 25
law 1605
subst 1604 25 5 336 1606
subst 1289 5 25 1607 1291
= 1602 1
+ 51 42
s 25
s 140
= 1 1612
= 1612 1
+ 42 51
+ 5 106
+ 1616 51
= 1617 1
+ 1 1548
= 1569 1003
spec 34 1 336
spec 33 51 1621
spec 1620 17 1622
+ 1 662
+ 5 692
= 1625 8
= 107 1293
spec 15 17 336
spec 1627 51 1628
refl 1624
law 1630
subst 1626 662 1548 1629 1631
+ 1616 1
= 1633 1575
spec 23 1 336
spec 22 17 1635
spec 1634 51 1636
subst 1618 1624 1619 1632 1637
subst 1618 1619 1610 1623 1638
s 42
= 1 1617
+ 42 0
s 1642
+ 1616 0
s 1644
= 1645 167
add0 42
law 1647
refl 1643
law 1649
subst 1646 1642 42 1648 1650
addS 42 0
law 1652
subst 1618 1643 1640 1651 1653
refl 1615
law 1655
subst 1641 1615 1640 1654 1656
= 1612 167
spec 1627 1 1628
refl 1611
law 1660
subst 1658 25 42 1659 1661
subst 1614 1640 1615 1657 1662
subst 1614 1615 1610 1639 1663
subst 1613 1611 1610 1664 1661
+ 1330 5
= 1666 1
+ 51 140
= 1668 201
refl 1558
law 1670
subst 1669 25 42 1659 1671
= 1331 1302
spec 1005 17 1006
spec 1673 1 1674
subst 1667 1558 1610 1672 1675
= 1602 13
= 250 1
= 1 692
= 692 1
= 1346 167
refl 736
law 1682
subst 1681 735 17 1384 1683
addS 17 0
law 1685
subst 1680 736 150 1684 1686
refl 662
law 1688
subst 1679 662 150 1687 1689
subst 1678 662 1548 1629 1690
refl 151
law 1692
subst 1677 150 1548 1691 1693
subst 1609 1557 1610 1676 1694
subst 1609 1610 1611 1665 1695
subst 1603 25 5 1608 1696
mp 152 1601 1697
intro 1698
mp 763 336 1699
intro 1700
gen 1701
mp 101 336 1702
intro 1703
dne 1704
intro 1705
gen 1706
gen 1707
mp 158 1600 1708
intro 1709
spec 124 1 336
+ 107 5
= 1712 18
= 670 107
= 669 106
imp 1714 1715
+ 468 17
+ 1717 1
= 1718 8
= 1717 5
imp 1719 1720
all 1721
spec 40 107 336
spec 1722 17 1723
spec 1716 5 1724
+ 669 17
= 1726 1
+ 1 1616
+ 1280 5
= 1 1729
= 1729 1
+ 17 121
+ 1732 5
= 1733 1
+ 5 1293
spec 1577 1 1578
spec 32 106 1736
+ 17 669
= 1738 25
refl 1575
law 1740
subst 1739 107 1293 1308 1741
+ 1732 1
+ 17 122
= 1743 1744
= 141 1574
all 1746
spec 23 5 336
spec 1747 106 1748
spec 1745 1 1749
subst 1734 1575 1735 1742 1750
subst 1734 1735 1728 1737 1751
= 1729 13
spec 1306 5 1307
refl 141
law 1755
subst 1753 140 1616 1754 1756
subst 1731 1633 1728 1752 1757
subst 1730 141 1728 1758 1756
+ 1293 5
+ 5 121
+ 1761 17
= 1762 1
+ 1 140
+ 5 1280
= 1765 8
refl 1764
law 1767
subst 1766 140 1616 1754 1768
+ 1761 1
+ 5 122
= 1770 1771
spec 22 106 1635
spec 1772 5 1773
subst 1763 1764 1728 1769 1774
= 1726 42
refl 1712
law 1777
subst 1776 107 1293 1308 1778
subst 1727 1760 1728 1775 1779
subst 1727 1728 141 1759 1780
subst 1727 141 18 336 1781
mp 1713 1725 1782
mp 108 1711 1783
intro 1784
mp 126 336 1785
intro 1786
gen 1787
mp 144 336 1788
intro 1789
dne 1790
intro 1791
gen 1792
gen 1793
gen 1794
mp 149 1710 1795
intro 1796
* 468 106
+ 1798 1
= 1799 127
imp 1800 83
all 1801
imp 1802 83
v n6
* 1804 121
+ 1805 1
= 1806 1798
imp 1807 83
all 1808
imp 1809 83
* 5 106
* 121 1
+ 1811 1812
+ 1798 1813
= 1814 127
spec 1808 1813 336
* 17 121
+ 1817 64
+ 1805 1818
* 1 106
= 1819 1820
+ 468 5
= 1 468
+ 1804 17
= 1 1824
refl 1822
law 1826
subst 1825 1822 121 336 1827
refl 121
law 1829
subst 1823 121 1822 1828 1830
* 1824 5
+ 1817 1832
+ 1805 1833
* 1824 1
= 1834 1835
= 1 669
refl 107
law 1838
subst 1837 107 17 336 1839
subst 1279 17 107 1840 1286
= 1834 1
* 1 468
* 106 468
+ 1811 1844
+ 1843 1845
+ 64 1846
* 1822 107
* 1824 669
= 1 1849
= 1849 1
+ 5 468
* 1852 1293
+ 17 1804
* 1854 1761
= 1855 1
+ 64 1811
+ 1843 1844
+ 1857 1858
* 5 17
+ 1860 1817
* 5 1804
* 121 1804
+ 1862 1863
+ 1861 1864
= 1865 1
+ 1811 1858
+ 64 1867
+ 1817 1864
+ 1860 1869
+ 1860 1
= 1870 1871
+ 1862 1
+ 1817 1873
+ 1817 1
+ 1862 1875
= 1874 1876
+ 1844 8
+ 1844 1
+ 5 1879
= 1878 1880
all 1881
spec 34 1811 336
spec 1882 1843 1883
spec 1877 1844 1884
refl 1868
law 1886
subst 1872 1867 1846 1885 1887
+ 1861 1
+ 1860 1875
= 1889 1890
* 17 106
+ 1892 5
+ 1893 1
+ 1892 8
= 1894 1895
all 1896
spec 23 64 336
spec 1897 1811 1898
spec 1891 1858 1899
subst 1866 1868 1847 1888 1900
* 5 1293
* 468 1293
+ 1902 1903
* 17 1761
* 1804 1761
+ 1905 1906
= 1907 1
+ 1857 1903
+ 1861 1906
= 1910 1889
= 1906 1
* 468 1
+ 1913 1798
* 1804 5
+ 1915 1805
= 1916 1
+ 1843 1798
+ 1862 1805
= 1919 1873
* 1804 1
* 1 1804
= 1921 1922
spec 66 468 336
spec 1923 106 1924
refl 1918
law 1926
subst 1920 1798 1844 1925 1927
+ 1 1805
= 1916 1929
spec 1923 1 1924
refl 1914
law 1932
subst 1930 1913 1843 1931 1933
subst 1917 1918 1858 1928 1934
* 1804 8
+ 1915 1921
= 1936 1937
v n7
* 1939 8
* 1939 5
* 1939 1
+ 1941 1942
= 1940 1943
all 1944
spec 74 468 336
spec 1945 1 1946
spec 1938 106 1947
subst 1912 1914 1858 1935 1948
refl 1909
law 1950
subst 1911 1903 1858 1949 1951
+ 1 1906
= 1907 1953
= 1905 1
+ 59 1811
+ 69 1817
+ 1 1817
= 1957 1958
* 1 17
= 70 1960
spec 66 5 336
spec 1961 1 1962
refl 1956
law 1964
subst 1959 59 64 1963 1965
* 106 8
* 106 1
+ 129 1968
= 1967 1969
all 1970
spec 74 5 336
spec 1971 1 1972
spec 72 106 1973
subst 1955 1956 1857 1966 1974
refl 1904
law 1976
subst 1954 1902 1857 1975 1977
subst 1908 1909 1859 1952 1978
* 1854 1
+ 70 1921
= 1980 1981
* 140 1
+ 1968 59
= 1983 1984
all 1985
spec 80 5 336
spec 1986 468 1987
spec 1982 1293 1988
subst 1856 1904 1859 1979 1989
subst 1856 1859 1847 1901 1990
* 1852 107
* 1854 669
= 1993 1980
refl 1992
law 1995
subst 1994 107 1293 1308 1996
* 1 669
= 1849 1998
+ 1804 1
+ 1 1804
= 2000 2001
spec 15 468 336
spec 2002 5 2003
refl 1848
law 2005
subst 1999 1822 1852 2004 2006
subst 1851 1992 1853 1997 2007
subst 1851 1853 1847 1991 2008
subst 1850 1848 1847 2009 2006
+ 1843 1811
+ 64 2011
+ 1844 2012
+ 1862 1817
+ 1860 2014
+ 1863 2015
= 2016 1
+ 1844 2011
+ 64 2018
+ 1863 2014
+ 1860 2020
= 2021 1871
= 2020 1
+ 1844 1811
+ 1843 2024
+ 1863 1817
+ 1862 2026
= 2027 1873
+ 1863 1
+ 1 1863
= 2029 2030
spec 15 1844 336
spec 2031 1811 2032
refl 2025
law 2034
subst 2028 2024 1845 2033 2035
+ 1863 1873
+ 1862 2029
= 2037 2038
* 468 1939
+ 2040 8
+ 2040 1
+ 5 2042
= 2041 2043
all 2044
spec 34 1844 336
spec 2045 1843 2046
spec 2039 1811 2047
subst 2023 2025 1846 2036 2048
refl 2019
law 2050
subst 2022 2018 1846 2049 2051
+ 1863 1871
+ 1860 2029
= 2053 2054
spec 2045 64 2046
spec 2055 2011 2056
subst 2017 2019 1847 2052 2057
* 1822 1
+ 1811 2059
+ 1844 2060
+ 1863 1833
= 2062 2029
= 1833 1
+ 64 1843
+ 1811 2065
+ 1860 1862
+ 1817 2067
= 2068 1
+ 1811 1843
+ 64 2070
+ 1817 1862
+ 1860 2072
= 2073 1871
= 1875 1958
spec 15 1811 336
spec 2075 1843 2076
refl 2071
law 2078
subst 2074 2070 2011 2077 2079
+ 1817 1871
= 2081 1890
spec 1882 64 1883
spec 2082 1843 2083
subst 2069 2071 2012 2080 2084
= 1833 1875
= 1832 1
* 1852 1
* 1854 5
= 2089 1
+ 59 1913
+ 69 1915
= 2092 1
+ 64 1913
+ 1860 1915
= 2095 1871
refl 2094
law 2097
subst 2096 1913 1843 1931 2098
+ 1 1915
= 2092 2100
refl 2091
law 2102
subst 2101 59 64 1963 2103
subst 2093 2094 2065 2099 2104
spec 1982 1 1988
subst 2090 2091 2065 2105 2106
= 1832 64
refl 2059
law 2109
subst 2108 1822 1852 2004 2110
subst 2087 2088 2065 2107 2111
refl 2060
law 2113
subst 2086 2059 2065 2112 2114
subst 2064 2066 2012 2085 2115
refl 2061
law 2117
subst 2063 2060 2012 2116 2118
+ 1 1833
= 1834 2120
+ 1798 2060
refl 2122
law 2123
subst 2121 1798 1844 1925 2124
subst 1842 2061 2013 2119 2125
subst 1842 2013 1847 2058 2126
subst 1842 1847 1848 2010 2127
subst 1836 107 17 1841 2128
subst 1821 1822 121 1831 2129
mp 1815 1816 2130
intro 2131
mp 1810 336 2132
intro 2133
gen 2134
mp 110 336 2135
intro 2136
dne 2137
mp 1803 336 2138
intro 2139
gen 2140
mp 125 336 2141
intro 2142
dne 2143
intro 2144
intro 2145
gen 2146
gen 2147
gen 2148
gen 2149
mp 139 1797 2150
intro 2151
= 1316 106
imp 2153 83
all 2154
imp 2155 83
+ 121 8
= 2157 17
spec 2154 8 336
+ 468 18
= 2160 1
= 2160 13
= 1 121
= 1 1717
refl 669
law 2165
subst 2164 669 106 336 2166
refl 106
law 2168
subst 2163 106 669 2167 2169
+ 1 1761
+ 1717 5
= 1 2172
= 2172 1
+ 17 468
+ 2175 5
= 2176 1
+ 5 1305
spec 32 121 1736
+ 17 1822
= 2180 25
+ 1 468
= 1316 2182
spec 15 121 336
spec 2183 1 2184
refl 1771
law 2186
subst 2181 122 1305 2185 2187
+ 2175 1
+ 17 1316
= 2189 2190
spec 1747 121 1748
spec 2191 1 2192
subst 2177 1771 2178 2188 2193
subst 2177 2178 2171 2179 2194
= 2172 13
spec 2183 5 2184
refl 670
law 2198
subst 2196 669 1761 2197 2199
subst 2174 1770 2171 2195 2200
subst 2173 670 2171 2201 2199
+ 121 13
+ 5 17
+ 468 2204
= 2205 1
+ 1 669
+ 5 1717
= 2208 8
refl 2207
law 2210
subst 2209 669 1761 2197 2211
+ 1804 8
+ 5 2000
= 2213 2214
all 2215
spec 34 121 336
spec 2216 1 2217
spec 1318 5 2218
subst 2206 2207 2171 2212 2219
= 2160 1316
refl 2157
law 2222
subst 2221 8 13 1553 2223
subst 2161 2203 2171 2220 2224
subst 2161 2171 670 2202 2225
subst 2162 669 106 2170 2226
subst 2161 107 17 1841 2227
mp 2158 2159 2228
intro 2229
mp 2156 336 2230
intro 2231
gen 2232
mp 110 336 2233
intro 2234
dne 2235
mp 678 336 2236
intro 2237
gen 2238
mp 110 336 2239
intro 2240
dne 2241
intro 2242
intro 2243
gen 2244
gen 2245
gen 2246
mp 120 2152 2247
intro 2248
= 733 1
spec 100 0 336
= 735 1
subst 2252 5 1 336 739
mp 2250 2251 2253
intro 2254
intro 2255
gen 2256
gen 2257
mp 105 2249 2258
intro 2259
= 704 167
spec 94 51 336
= 1 6
subst 2263 167 201 801 1512
subst 788 201 167 2264 784
mp 2261 2262 2265
intro 2266
gen 2267
mp 97 2260 2268
intro 2269
spec 89 1 336
spec 3 1 336
mp 3 2271 2272
intro 2273
gen 2274
mp 92 2270 2275
intro 2276
= 789 1
spec 84 0 336
mp 2278 2279 793
intro 2280
gen 2281
mp 87 2277 2282
intro 2283
+ 106 17
* 2285 5
= 2286 1
* 1 18
* 5 2285
= 2289 1
+ 1960 64
+ 1811 1860
= 2292 1
+ 70 64
+ 129 1860
+ 129 1
= 2295 2296
spec 66 1 336
spec 65 5 2298
refl 2294
law 2300
subst 2297 64 59 2299 2301
+ 1 1860
= 2292 2303
spec 65 17 2298
refl 2291
law 2306
subst 2304 1960 70 2305 2307
subst 2293 2294 77 2302 2308
* 5 107
+ 1811 59
= 2310 2311
spec 73 17 1032
spec 2312 5 2313
subst 2290 2291 77 2309 2314
* 2285 1
* 1 2285
= 2316 2317
spec 66 18 336
spec 2318 1 2319
subst 2287 2288 77 2315 2320
gen 2321
gen 2322
gen 2323
mp 81 2284 2324
intro 2325
* 17 1523
* 17 167
+ 69 2328
= 2327 2329
imp 72 2330
all 2331
* 5 789
* 5 0
+ 59 2334
= 2333 2335
ind 72
* 17 733
= 2338 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 2342 2343
* 17 0
= 1 2345
mul0 5
law 2347
refl 2334
law 2349
subst 2346 2334 0 2348 2350
refl 2341
law 2352
subst 2344 0 2334 2351 2353
= 1 2342
add0 59
law 2356
subst 2355 2341 59 2357 2353
subst 2340 2341 2335 2354 2358
= 2338 70
refl 2333
law 2361
subst 2360 789 1 793 2362
subst 2339 59 2335 2359 2363
mp 2336 2337 2364
* 106 1537
= 2366 1
* 17 9
s 18
* 106 2369
= 2370 1
+ 68 17
* 106 18
+ 2373 106
= 2374 1
+ 71 17
* 106 17
+ 2377 129
+ 2378 106
= 2379 1
+ 70 17
+ 69 2381
+ 129 106
+ 2377 2383
+ 2377 1
= 2384 2385
* 106 6
= 1 2387
mulS 17 1
law 2389
refl 2328
law 2391
subst 2388 2328 2381 2390 2392
refl 2382
law 2394
subst 2386 2381 2328 2393 2395
+ 2378 1
+ 2377 2296
= 2397 2398
* 121 106
+ 2400 5
+ 2401 1
+ 2400 8
= 2402 2403
all 2404
spec 23 69 336
spec 2405 70 2406
spec 2399 17 2407
subst 2380 2382 2329 2396 2408
= 2374 1293
refl 2372
law 2411
subst 2410 68 71 336 2412
subst 2375 2376 2329 2409 2413
mulS 17 8
law 2415
subst 2371 2372 2329 2414 2416
= 2366 1968
addS 5 1
law 2419
refl 2327
law 2421
subst 2418 1523 9 2420 2422
subst 2367 2368 2329 2417 2423
intro 2424
gen 2425
mp 2332 2365 2426
gen 2427
gen 2428
mp 75 2326 2429
intro 2430
* 5 167
* 167 5
= 2432 2433
imp 65 2434
all 2435
* 1 0
= 2437 48
ind 65
= 2334 1
* 0 5
= 1 2441
spec 49 1 336
refl 48
law 2444
subst 2442 48 0 2443 2445
mul0 1
law 2447
subst 2440 0 48 2446 2448
mp 2438 2439 2449
* 17 6
= 2451 1
+ 59 5
+ 69 17
= 2454 1
+ 64 5
* 6 17
= 1 2457
spec 62 1 336
spec 61 5 2459
refl 2433
law 2461
subst 2458 2433 2456 2460 2462
= 2454 42
refl 2453
law 2465
subst 2464 59 64 336 2466
subst 2455 2456 2433 2463 2467
mulS 5 1
law 2469
subst 2452 2453 2433 2468 2470
intro 2471
gen 2472
mp 2436 2450 2473
gen 2474
mp 67 2431 2475
intro 2476
* 6 167
+ 2432 167
= 2478 2479
imp 61 2480
all 2481
* 167 0
+ 2437 0
= 2483 2484
ind 61
* 6 0
= 2487 1
= 0 1
+ 2334 0
= 1 2490
add0 2437
law 2492
refl 2484
law 2494
subst 2491 2484 2437 2493 2495
= 1 2334
refl 2437
law 2498
subst 2497 2437 0 2448 2499
subst 2489 2437 2484 2496 2500
mul0 167
law 2502
subst 2488 0 2484 2501 2503
mp 2485 2486 2504
* 150 6
= 2506 1
+ 58 6
* 150 5
+ 2509 150
= 2510 1
+ 60 6
+ 69 5
+ 2513 150
= 2514 1
+ 60 5
s 2516
+ 2513 17
s 2518
= 2519 1
+ 2453 1
s 2521
+ 2454 5
s 2523
= 2524 1
+ 2453 167
+ 2454 6
= 2527 1525
= 1 2451
refl 2432
law 2530
subst 2529 2432 2453 2470 2531
refl 2526
law 2533
subst 2528 2453 2432 2532 2534
= 1 2527
addS 2453 1
law 2537
subst 2536 2526 2522 2538 2534
subst 2525 2526 2479 2535 2539
= 2519 167
+ 2513 1
+ 2343 5
= 2542 2543
+ 2377 5
+ 2545 1
+ 2385 5
= 2546 2547
all 2548
spec 29 59 336
spec 2549 1 2550
spec 2544 5 2551
refl 2517
law 2553
subst 2541 2516 2521 2552 2554
subst 2520 2522 2479 2540 2555
addS 60 5
law 2557
subst 2515 2517 2479 2556 2558
= 2510 1529
refl 2508
law 2561
subst 2560 58 60 336 2562
subst 2511 2512 2479 2559 2563
mulS 6 1
law 2565
subst 2507 2508 2479 2564 2566
intro 2567
gen 2568
mp 2482 2505 2569
gen 2570
mp 63 2477 2571
intro 2572
* 51 167
= 2574 167
imp 56 2575
all 2576
* 51 0
= 2578 0
ind 56
mul0 51
law 2581
mp 2579 2580 2582
* 51 6
= 2584 1
+ 55 51
+ 1043 51
= 2587 1
+ 55 0
s 2589
+ 1043 0
s 2591
= 2592 1
s 55
s 1043
= 2595 167
refl 2594
law 2597
subst 2596 55 1 336 2598
= 2592 167
add0 55
law 2601
refl 2590
law 2603
subst 2600 2589 55 2602 2604
subst 2593 2594 167 2599 2605
addS 55 0
law 2607
subst 2588 2590 167 2606 2608
mulS 51 1
law 2610
subst 2585 2586 167 2609 2611
intro 2612
gen 2613
mp 2577 2583 2614
mp 57 2573 2615
intro 2616
= 1021 1
+ 2437 1
+ 2334 5
= 2620 1
= 2620 13
refl 2619
law 2623
subst 2622 2437 0 2448 2624
subst 2621 2 1 2272 2625
mulS 1 0
law 2627
subst 2618 2619 1 2626 2628
gen 2629
mp 54 2617 2630
intro 2631
* 0 167
= 2633 0
imp 49 2634
all 2635
= 195 0
ind 49
mp 2637 2638 1218
* 0 6
= 2640 1
+ 48 0
+ 2441 0
= 2643 1
add0 48
law 2645
subst 2644 48 0 336 2646
mulS 0 1
law 2648
subst 2641 2642 0 2647 2649
intro 2650
gen 2651
mp 2636 2639 2652
mp 50 2632 2653
intro 2654
= 107 25
= 106 17
imp 2656 2657
= 122 8
= 121 5
imp 2659 2660
all 2661
spec 40 17 336
spec 2662 5 2663
spec 2658 1 2664
= 140 1
= 1616 1
spec 14 5 783
subst 2667 13 8 2668 336
subst 2666 42 8 2669 1659
mp 36 2665 2670
intro 2671
gen 2672
gen 2673
gen 2674
mp 47 2655 2675
intro 2676
+ 17 167
= 2678 1523
imp 2679 37
imp 38 2680
all 2681
= 733 789
imp 2683 98
ind 38
subst 2252 789 1 793 336
subst 442 733 1 2686 1544
intro 2687
mp 2684 2685 2688
= 1611 9
inj 25 8
law 2691
+ 106 6
= 2693 1
subst 2694 1523 9 2420 336
= 1 2693
addS 17 1
law 2697
refl 2678
law 2699
subst 2696 2678 1611 2698 2700
subst 1614 2678 9 2695 2701
mp 2690 2692 2702
mp 36 336 2703
intro 2704
intro 2705
gen 2706
mp 2682 2689 2707
gen 2708
gen 2709
mp 41 2677 2710
intro 2711
+ 106 18
= 2713 1
+ 2285 5
= 2715 1
+ 2204 1
+ 17 106
+ 2718 1
+ 17 107
= 2719 2720
spec 1747 17 1748
spec 2721 1 2722
= 2715 13
spec 1627 5 1628
refl 19
law 2726
subst 2724 18 2204 2725 2727
subst 2716 2717 31 2723 2728
= 1 2715
+ 2285 1
+ 106 25
= 2731 2732
= 670 2157
all 2734
spec 23 17 336
spec 2735 5 2736
spec 2733 1 2737
subst 2730 19 20 2738 2727
subst 2714 19 31 2729 2739
gen 2740
gen 2741
gen 2742
mp 35 2712 2743
intro 2744
+ 17 13
+ 140 17
= 1 2747
spec 2735 1 2736
spec 1746 5 2749
refl 26
law 2751
subst 2748 26 2746 2750 2752
= 2713 107
refl 20
law 2755
subst 2754 8 13 1553 2756
subst 2714 2746 26 2753 2757
subst 2716 20 26 2758 2738
gen 2759
gen 2760
gen 2761
mp 30 2745 2762
intro 2763
+ 18 167
+ 17 1523
= 2765 2766
imp 21 2767
all 2768
+ 8 0
+ 5 789
= 2770 2771
ind 21
+ 18 0
= 2774 1
= 18 25
= 1 733
refl 789
law 2778
subst 2777 789 1 793 2779
refl 8
law 2781
subst 2776 1 789 2780 2782
add0 8
law 2784
subst 2775 8 2771 2783 2785
mp 2772 2773 2786
+ 2285 6
= 2788 1
s 19
s 2715
= 2791 1
s 20
s 2713
= 2794 1
+ 17 9
+ 106 2369
= 2797 107
= 1 1537
subst 2799 1523 9 2420 1584
refl 2796
law 2801
subst 2798 9 1523 2800 2802
= 1 2797
addS 17 8
law 2805
subst 2804 2796 2793 2806 2802
subst 2795 2796 2766 2803 2807
= 2791 167
refl 2790
law 2810
subst 2809 19 20 336 2811
subst 2792 2793 2766 2808 2812
addS 18 1
law 2814
subst 2789 2790 2766 2813 2815
intro 2816
gen 2817
mp 2769 2787 2818
gen 2819
gen 2820
mp 24 2764 2821
intro 2822
+ 167 5
= 1523 2824
imp 14 2825
all 2826
= 789 2
ind 14
+ 0 5
= 1 2830
refl 2
law 2832
subst 2831 2 1 2272 2833
subst 2250 1 2 2834 793
mp 2828 2829 2835
= 2369 1
s 13
+ 6 17
= 1 2839
spec 11 1 336
spec 10 5 2841
refl 2824
law 2843
subst 2840 2824 2838 2842 2844
= 2369 167
refl 9
law 2847
subst 2846 8 13 336 2848
subst 2837 2838 2824 2845 2849
subst 1538 9 2824 2850 2420
intro 2851
gen 2852
mp 2827 2836 2853
gen 2854
mp 16 2823 2855
intro 2856
+ 6 167
s 1523
= 2858 2859
imp 10 2860
all 2861
+ 167 0
= 2863 790
ind 10
+ 6 0
= 2866 1
subst 1487 1 789 2780 1512
add0 167
law 2869
subst 2867 167 790 2868 2870
mp 2864 2865 2871
+ 150 6
= 2873 1
s 7
s 1539
= 2876 1
s 9
s 2369
= 2879 167
refl 2878
law 2881
subst 2880 9 1523 2800 2882
= 2876 167
refl 2875
law 2885
subst 2884 7 9 336 2886
subst 2877 2878 2859 2883 2887
addS 6 1
law 2889
subst 2874 2875 2859 2888 2890
intro 2891
gen 2892
mp 2862 2872 2893
gen 2894
mp 12 2857 2895
intro 2896
+ 0 167
= 2898 167
imp 3 2899
all 2900
= 1213 0
ind 3
mp 2902 2903 1215
+ 0 6
= 2905 1
s 2
s 2830
= 2908 167
refl 2907
law 2910
subst 2909 2 1 336 2911
addS 0 1
law 2913
subst 2906 2907 167 2912 2914
intro 2915
gen 2916
mp 2901 2904 2917
mp 4 2897 2918"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 17
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 17 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, (((((∀ n2 : Nat, ((((n1 * n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → (n1 = 0))) → (n0 = 0)) → (((n0 = 0) → (∀ n1 : Nat, (((((∀ n2 : Nat, ((((n1 * n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → (n1 = 0)))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∀ n1 : Nat, (((∃ n2 : Nat, (((n1 * n1) + n2) = n0)) ∧ (∃ n2 : Nat, (((Nat.succ n0) + n2) = ((Nat.succ n1) * (Nat.succ n1))))) → (n1 = 0))) → (n0 = 0)) ∧ ((n0 = 0) → (∀ n1 : Nat, (((∃ n2 : Nat, (((n1 * n1) + n2) = n0)) ∧ (∃ n2 : Nat, (((Nat.succ n0) + n2) = ((Nat.succ n1) * (Nat.succ n1))))) → (n1 = 0)))))) :=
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
