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
+ 0 2
= 21 4
imp 22 6
all 23
imp 24 6
imp 20 25
all 26
all 27"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
* 18 1
+ 55 44
= 61 62
all 63
all 64
all 65
= 8 5
bot
imp 67 68
all 69
imp 70 68
all 71
= 2 5
imp 73 68
all 74
imp 75 68
all 76
= 5 1
= 25 5
imp 79 68
all 80
imp 81 68
imp 78 82
all 83
all 84
v n3
+ 86 1
= 87 17
imp 88 68
all 89
imp 90 68
= 87 5
imp 92 68
all 93
imp 94 68
imp 82 95
imp 91 96
all 97
all 98
all 99
v n4
+ 101 1
= 102 86
imp 103 68
all 104
imp 105 68
* 101 17
+ 107 1
* 86 5
= 108 109
imp 110 68
all 111
imp 112 68
imp 82 113
imp 106 114
all 115
all 116
all 117
all 118
= 1 0
imp 120 68
s 1
= 5 122
imp 123 68
all 124
imp 125 68
imp 121 126
all 127
imp 78 68
s 17
+ 130 1
= 131 5
imp 132 68
all 133
imp 134 68
imp 129 135
imp 82 136
all 137
all 138
* 5 5
= 8 140
imp 141 68
all 142
imp 143 68
all 144
+ 140 1
= 146 17
imp 147 68
all 148
imp 149 68
* 17 17
= 25 151
imp 152 68
all 153
imp 154 68
+ 151 1
= 156 5
imp 157 68
all 158
imp 159 68
imp 160 82
imp 155 161
* 1 1
hyp
spec 99 1 164
spec 98 163 165
spec 162 5 166
spec 144 1 164
mp 144 167 168
* 6 6
= 131 170
imp 171 68
all 172
imp 173 68
imp 174 68
imp 150 175
mp 150 164 164
intro 177
intro 178
mp 176 164 179
intro 180
dne 181
mp 150 169 182
intro 183
gen 184
gen 185
intro 186
* 5 39
+ 188 1
= 189 140
imp 190 68
all 191
imp 192 68
= 8 188
imp 194 68
all 195
imp 196 68
* 17 39
= 25 198
imp 199 68
all 200
imp 201 68
+ 198 1
= 203 5
imp 204 68
all 205
imp 206 68
imp 207 82
imp 202 208
spec 98 40 165
spec 209 163 210
= 1 40
spec 84 1 164
spec 83 40 213
= 1 188
spec 41 1 164
refl 40
law 217
subst 215 40 1 216 218
mp 212 214 219
mp 197 211 220
= 146 140
imp 222 68
all 223
imp 224 68
= 203 151
imp 226 68
all 227
imp 228 68
imp 160 207
imp 229 230
* 86 39
+ 232 1
= 233 17
imp 234 68
all 235
imp 236 68
= 233 5
imp 238 68
all 239
imp 240 68
imp 82 241
imp 237 242
all 243
spec 99 40 164
spec 244 163 245
spec 231 163 246
+ 39 1
= 248 5
imp 249 68
all 250
imp 251 68
= 25 17
imp 253 68
all 254
imp 255 68
= 203 54
imp 257 68
all 258
imp 259 68
imp 252 260
imp 256 261
= 87 86
imp 263 68
all 264
imp 265 68
* 86 17
+ 267 1
= 268 109
imp 269 68
all 270
imp 271 68
imp 82 272
imp 266 273
all 274
spec 118 1 164
spec 117 1 276
spec 275 39 277
spec 262 1 278
spec 71 1 164
mp 71 279 280
= 0 1
imp 282 68
imp 283 252
imp 76 284
spec 138 0 164
spec 285 1 286
spec 76 1 164
mp 76 287 288
refl 0
law 290
subst 120 0 1 164 291
mp 120 164 292
intro 293
mp 283 289 294
mp 252 281 295
mp 193 247 296
= 163 163
= 140 1
imp 299 160
spec 84 163 164
spec 300 163 301
refl 163
law 303
mp 298 302 304
mp 225 297 305
mp 193 221 306
mp 144 164 307
intro 308
= 1 163
spec 83 163 213
= 1 5
refl 1
law 313
subst 312 1 0 164 314
* 0 0
= 1 316
mul0 0
law 318
refl 316
law 320
subst 317 316 0 319 321
subst 310 0 1 315 322
mp 310 311 323
mp 144 164 324
intro 325
mp 121 309 326
intro 327
dne 328
gen 329
mp 145 187 330
intro 331
s 86
+ 333 1
= 334 17
imp 335 68
all 336
imp 337 68
spec 127 1 164
mp 121 339 164
s 101
+ 341 1
= 342 86
imp 343 68
all 344
imp 345 68
spec 344 1 164
+ 341 5
= 348 1
+ 86 5
= 1 86
+ 101 17
= 1 352
refl 350
law 354
subst 353 350 17 164 355
refl 17
law 357
subst 351 17 350 356 358
= 348 102
= 1 17
refl 5
law 362
subst 361 5 122 164 363
+ 1 86
+ 39 365
+ 86 122
+ 101 6
= 1 368
= 368 1
+ 86 248
+ 39 5
+ 101 372
= 373 1
+ 39 87
+ 101 5
+ 39 376
= 377 248
+ 1 101
= 102 379
spec 15 86 164
spec 380 1 381
refl 375
law 383
subst 378 87 365 382 384
+ 101 248
+ 39 102
= 386 387
v n5
+ 389 8
+ 389 1
+ 5 391
= 390 392
all 393
spec 34 86 164
spec 394 39 395
spec 388 1 396
subst 374 375 366 385 397
= 368 102
= 6 1
+ 1 39
spec 15 1 164
spec 14 39 402
+ 5 39
= 1 404
= 404 1
+ 1 0
s 407
+ 5 0
s 409
= 410 122
add0 1
law 412
refl 408
law 414
subst 411 407 1 413 415
addS 1 0
law 417
subst 406 408 122 416 418
refl 401
law 420
subst 405 401 122 419 421
subst 400 401 248 403 422
refl 367
law 424
subst 399 122 248 423 425
subst 370 371 366 398 426
subst 369 367 366 427 425
+ 39 86
+ 429 1
+ 39 101
+ 431 5
= 432 1
+ 431 1
= 434 387
+ 372 1
+ 39 8
= 436 437
all 438
spec 23 39 164
spec 439 86 440
spec 435 1 441
subst 433 375 366 385 442
= 348 13
= 341 1
+ 86 39
spec 380 39 381
+ 101 39
= 1 448
= 448 1
+ 86 0
s 451
+ 101 0
s 453
= 454 122
add0 86
law 456
refl 452
law 458
subst 455 451 86 457 459
addS 86 0
law 461
subst 450 452 333 460 462
refl 446
law 464
subst 449 446 333 463 465
subst 445 446 429 447 466
refl 334
law 468
subst 444 333 429 467 469
subst 349 430 366 443 470
subst 349 366 367 428 471
subst 360 122 5 364 472
subst 349 350 17 359 473
mp 335 347 474
intro 475
mp 346 164 476
intro 477
gen 478
mp 125 340 479
intro 480
dne 481
mp 338 164 482
intro 483
= 17 5
= 86 1
= 86 87
= 1 451
+ 17 0
add0 17
law 490
refl 489
law 492
subst 488 489 17 491 493
subst 487 0 1 315 494
subst 486 25 5 164 495
mp 485 164 496
intro 497
dne 498
mp 338 164 499
intro 500
mp 121 484 501
intro 502
dne 503
mp 338 164 504
intro 505
gen 506
mp 81 164 507
intro 508
dne 509
intro 510
intro 511
gen 512
gen 513
mp 139 332 514
intro 515
= 122 0
imp 517 68
= 6 122
imp 519 68
all 520
imp 521 68
imp 518 522
imp 127 523
all 524
= 0 0
imp 526 68
= 0 122
imp 528 68
all 529
imp 530 68
imp 527 531
ind 127
mp 526 164 291
intro 534
dne 535
intro 536
mp 532 533 537
= 122 122
spec 520 1 164
refl 122
law 541
mp 539 540 542
intro 543
intro 544
intro 545
gen 546
mp 525 538 547
mp 128 516 548
intro 549
* 389 86
+ 551 1
= 552 107
imp 553 68
all 554
imp 555 68
v n6
* 557 101
+ 558 1
= 559 551
imp 560 68
all 561
imp 562 68
* 5 86
* 101 1
+ 564 565
+ 551 566
= 567 107
spec 561 566 164
* 17 101
+ 570 49
+ 558 571
* 1 86
= 572 573
+ 389 5
= 1 389
+ 557 17
= 1 577
refl 575
law 579
subst 578 575 101 164 580
refl 101
law 582
subst 576 101 575 581 583
* 577 5
+ 570 585
+ 558 586
* 577 1
= 587 588
= 1 376
refl 87
law 591
subst 590 87 17 164 592
subst 351 17 87 593 358
= 587 1
* 1 389
* 86 389
+ 564 597
+ 596 598
+ 49 599
* 575 87
* 577 376
= 1 602
= 602 1
+ 5 389
* 605 365
+ 17 557
+ 5 101
* 607 608
= 609 1
+ 49 564
+ 596 597
+ 611 612
* 5 17
+ 614 570
* 5 557
* 101 557
+ 616 617
+ 615 618
= 619 1
+ 564 612
+ 49 621
+ 570 618
+ 614 623
+ 614 1
= 624 625
+ 616 1
+ 570 627
+ 570 1
+ 616 629
= 628 630
+ 597 8
+ 597 1
+ 5 633
= 632 634
all 635
spec 34 564 164
spec 636 596 637
spec 631 597 638
refl 622
law 640
subst 626 621 599 639 641
+ 615 1
+ 614 629
= 643 644
* 17 86
+ 646 5
+ 647 1
+ 646 8
= 648 649
all 650
spec 23 49 164
spec 651 564 652
spec 645 612 653
subst 620 622 600 642 654
* 5 365
* 389 365
+ 656 657
* 17 608
* 557 608
+ 659 660
= 661 1
+ 611 657
+ 615 660
= 664 643
= 660 1
* 389 1
+ 667 551
* 557 5
+ 669 558
= 670 1
+ 596 551
+ 616 558
= 673 627
* 557 1
* 1 557
= 675 676
spec 51 389 164
spec 677 86 678
refl 672
law 680
subst 674 551 597 679 681
+ 1 558
= 670 683
spec 677 1 678
refl 668
law 686
subst 684 667 596 685 687
subst 671 672 612 682 688
* 557 8
+ 669 675
= 690 691
v n7
* 693 8
* 693 5
* 693 1
+ 695 696
= 694 697
all 698
spec 59 389 164
spec 699 1 700
spec 692 86 701
subst 666 668 612 689 702
refl 663
law 704
subst 665 657 612 703 705
+ 1 660
= 661 707
= 659 1
+ 44 564
+ 54 570
+ 1 570
= 711 712
* 1 17
= 55 714
spec 51 5 164
spec 715 1 716
refl 710
law 718
subst 713 44 49 717 719
* 86 8
* 86 1
+ 109 722
= 721 723
all 724
spec 59 5 164
spec 725 1 726
spec 57 86 727
subst 709 710 611 720 728
refl 658
law 730
subst 708 656 611 729 731
subst 662 663 613 706 732
* 607 1
+ 55 675
= 734 735
* 350 1
+ 722 44
= 737 738
all 739
spec 65 5 164
spec 740 389 741
spec 736 365 742
subst 610 658 613 733 743
subst 610 613 600 655 744
* 605 87
* 607 376
= 747 734
refl 746
law 749
subst 748 87 365 382 750
* 1 376
= 602 752
+ 557 1
+ 1 557
= 754 755
spec 15 389 164
spec 756 5 757
refl 601
law 759
subst 753 575 605 758 760
subst 604 746 606 751 761
subst 604 606 600 745 762
subst 603 601 600 763 760
+ 596 564
+ 49 765
+ 597 766
+ 616 570
+ 614 768
+ 617 769
= 770 1
+ 597 765
+ 49 772
+ 617 768
+ 614 774
= 775 625
= 774 1
+ 597 564
+ 596 778
+ 617 570
+ 616 780
= 781 627
+ 617 1
+ 1 617
= 783 784
spec 15 597 164
spec 785 564 786
refl 779
law 788
subst 782 778 598 787 789
+ 617 627
+ 616 783
= 791 792
* 389 693
+ 794 8
+ 794 1
+ 5 796
= 795 797
all 798
spec 34 597 164
spec 799 596 800
spec 793 564 801
subst 777 779 599 790 802
refl 773
law 804
subst 776 772 599 803 805
+ 617 625
+ 614 783
= 807 808
spec 799 49 800
spec 809 765 810
subst 771 773 600 806 811
* 575 1
+ 564 813
+ 597 814
+ 617 586
= 816 783
= 586 1
+ 49 596
+ 564 819
+ 614 616
+ 570 821
= 822 1
+ 564 596
+ 49 824
+ 570 616
+ 614 826
= 827 625
= 629 712
spec 15 564 164
spec 829 596 830
refl 825
law 832
subst 828 824 765 831 833
+ 570 625
= 835 644
spec 636 49 637
spec 836 596 837
subst 823 825 766 834 838
= 586 629
= 585 1
* 605 1
* 607 5
= 843 1
+ 44 667
+ 54 669
= 846 1
+ 49 667
+ 614 669
= 849 625
refl 848
law 851
subst 850 667 596 685 852
+ 1 669
= 846 854
refl 845
law 856
subst 855 44 49 717 857
subst 847 848 819 853 858
spec 736 1 742
subst 844 845 819 859 860
= 585 49
refl 813
law 863
subst 862 575 605 758 864
subst 841 842 819 861 865
refl 814
law 867
subst 840 813 819 866 868
subst 818 820 766 839 869
refl 815
law 871
subst 817 814 766 870 872
+ 1 586
= 587 874
+ 551 814
refl 876
law 877
subst 875 551 597 679 878
subst 595 815 767 873 879
subst 595 767 600 812 880
subst 595 600 601 764 881
subst 589 87 17 594 882
subst 574 575 101 584 883
mp 568 569 884
intro 885
mp 563 164 886
intro 887
gen 888
mp 90 164 889
intro 890
dne 891
mp 556 164 892
intro 893
gen 894
mp 105 164 895
intro 896
dne 897
intro 898
intro 899
gen 900
gen 901
gen 902
gen 903
mp 119 550 904
intro 905
= 102 17
imp 907 68
all 908
imp 909 68
= 391 86
imp 911 68
all 912
imp 913 68
+ 101 8
= 915 17
spec 912 8 164
+ 389 18
= 918 1
= 918 13
= 1 101
+ 389 17
= 1 922
refl 376
law 924
subst 923 376 86 164 925
refl 86
law 927
subst 921 86 376 926 928
+ 1 608
+ 376 1
+ 922 5
= 1 932
= 932 1
+ 608 1
+ 17 389
+ 936 5
= 937 1
+ 5 379
+ 86 8
+ 5 87
= 940 941
all 942
spec 34 5 164
spec 943 1 944
spec 32 101 945
+ 5 102
+ 17 575
= 948 25
+ 1 389
= 391 950
spec 15 101 164
spec 951 1 952
refl 947
law 954
subst 949 102 379 953 955
+ 936 1
+ 17 391
= 957 958
+ 350 1
= 960 940
all 961
spec 23 5 164
spec 962 101 963
spec 959 1 964
subst 938 947 939 956 965
subst 938 939 930 946 966
= 932 13
spec 951 5 952
refl 931
law 970
subst 968 376 608 969 971
subst 934 935 930 967 972
subst 933 931 930 973 971
+ 101 13
+ 5 17
+ 389 976
= 977 1
+ 1 376
+ 5 922
= 980 8
refl 979
law 982
subst 981 376 608 969 983
+ 557 8
+ 5 754
= 985 986
all 987
spec 34 101 164
spec 988 1 989
spec 393 5 990
subst 978 979 930 984 991
= 918 391
+ 1 17
= 25 994
spec 15 5 164
spec 995 1 996
refl 915
law 998
subst 993 8 13 997 999
subst 919 975 930 992 1000
subst 919 930 931 974 1001
subst 920 376 86 929 1002
subst 919 87 17 594 1003
mp 916 917 1004
intro 1005
mp 914 164 1006
intro 1007
gen 1008
mp 90 164 1009
intro 1010
dne 1011
mp 910 164 1012
intro 1013
gen 1014
mp 90 164 1015
intro 1016
dne 1017
intro 1018
intro 1019
gen 1020
gen 1021
gen 1022
mp 100 906 1023
intro 1024
= 409 1
spec 80 0 164
= 489 1
add0 5
law 1029
subst 1028 5 1 164 1030
mp 1026 1027 1031
intro 1032
intro 1033
gen 1034
gen 1035
mp 85 1025 1036
intro 1037
spec 74 1 164
spec 3 1 164
mp 3 1039 1040
intro 1041
gen 1042
mp 77 1038 1043
intro 1044
= 407 1
spec 69 0 164
mp 1046 1047 413
intro 1048
gen 1049
mp 72 1045 1050
intro 1051
+ 86 17
* 1053 5
= 1054 1
* 1 18
* 5 1053
= 1057 1
+ 714 49
+ 564 614
= 1060 1
+ 55 49
+ 109 614
+ 109 1
= 1063 1064
spec 51 1 164
spec 50 5 1066
refl 1062
law 1068
subst 1065 49 44 1067 1069
+ 1 614
= 1060 1071
spec 50 17 1066
refl 1059
law 1074
subst 1072 714 55 1073 1075
subst 1061 1062 62 1070 1076
* 5 87
+ 564 44
= 1078 1079
spec 59 1 164
spec 58 17 1081
spec 1080 5 1082
subst 1058 1059 62 1077 1083
* 1053 1
* 1 1053
= 1085 1086
spec 51 18 164
spec 1087 1 1088
subst 1055 1056 62 1084 1089
gen 1090
gen 1091
gen 1092
mp 66 1052 1093
intro 1094
+ 5 122
* 17 1096
* 17 122
+ 54 1098
= 1097 1099
imp 57 1100
all 1101
* 5 407
* 5 0
+ 44 1104
= 1103 1105
ind 57
* 17 409
= 1108 1
= 54 1
+ 44 0
+ 54 0
+ 54 1
= 1112 1113
* 17 0
= 1 1115
mul0 5
law 1117
refl 1104
law 1119
subst 1116 1104 0 1118 1120
refl 1111
law 1122
subst 1114 0 1104 1121 1123
= 1 1112
add0 44
law 1126
subst 1125 1111 44 1127 1123
subst 1110 1111 1105 1124 1128
= 1108 55
refl 1103
law 1131
subst 1130 407 1 413 1132
subst 1109 44 1105 1129 1133
mp 1106 1107 1134
+ 17 6
* 86 1136
= 1137 1
* 17 9
s 18
* 86 1140
= 1141 1
+ 53 17
* 86 18
+ 1144 86
= 1145 1
+ 56 17
+ 267 109
+ 1148 86
= 1149 1
+ 55 17
+ 54 1151
+ 109 86
+ 267 1153
= 1154 268
* 86 6
= 1 1156
mulS 17 1
law 1158
refl 1098
law 1160
subst 1157 1098 1151 1159 1161
refl 1152
law 1163
subst 1155 1151 1098 1162 1164
+ 1148 1
+ 267 1064
= 1166 1167
* 101 86
+ 1169 5
+ 1170 1
+ 1169 8
= 1171 1172
all 1173
spec 23 54 164
spec 1174 55 1175
spec 1168 17 1176
subst 1150 1152 1099 1165 1177
= 1145 365
refl 1143
law 1180
subst 1179 53 56 164 1181
subst 1146 1147 1099 1178 1182
mulS 17 8
law 1184
subst 1142 1143 1099 1183 1185
= 1137 722
addS 5 1
law 1188
refl 1097
law 1190
subst 1187 1096 9 1189 1191
subst 1138 1139 1099 1186 1192
intro 1193
gen 1194
mp 1102 1135 1195
gen 1196
gen 1197
mp 60 1095 1198
intro 1199
* 5 122
* 122 5
= 1201 1202
imp 50 1203
all 1204
* 1 0
= 1206 36
ind 50
= 1104 1
* 0 5
= 1 1210
spec 37 1 164
refl 36
law 1213
subst 1211 36 0 1212 1214
mul0 1
law 1216
subst 1209 0 36 1215 1217
mp 1207 1208 1218
* 17 6
= 1220 1
+ 44 5
+ 54 17
= 1223 1
+ 49 5
* 6 17
= 1 1226
spec 47 1 164
spec 46 5 1228
refl 1202
law 1230
subst 1227 1202 1225 1229 1231
= 1223 994
refl 1222
law 1234
subst 1233 44 49 164 1235
subst 1224 1225 1202 1232 1236
mulS 5 1
law 1238
subst 1221 1222 1202 1237 1239
intro 1240
gen 1241
mp 1205 1219 1242
gen 1243
mp 52 1200 1244
intro 1245
* 6 122
+ 1201 122
= 1247 1248
imp 46 1249
all 1250
* 122 0
+ 1206 0
= 1252 1253
ind 46
* 6 0
= 1256 1
+ 1104 0
= 1 1258
add0 1206
law 1260
refl 1253
law 1262
subst 1259 1253 1206 1261 1263
= 1 1104
refl 1206
law 1266
subst 1265 1206 0 1217 1267
subst 282 1206 1253 1264 1268
mul0 122
law 1270
subst 1257 0 1253 1269 1271
mp 1254 1255 1272
* 130 6
= 1274 1
+ 43 6
* 130 5
+ 1277 130
= 1278 1
+ 45 6
+ 54 5
+ 1281 130
= 1282 1
+ 45 5
s 1284
+ 1281 17
s 1286
= 1287 1
+ 1222 1
s 1289
+ 1223 5
s 1291
= 1292 1
+ 1222 122
+ 1223 6
+ 1 6
= 1295 1296
= 1 1220
refl 1201
law 1299
subst 1298 1201 1222 1239 1300
refl 1294
law 1302
subst 1297 1222 1201 1301 1303
= 1 1295
addS 1222 1
law 1306
subst 1305 1294 1290 1307 1303
subst 1293 1294 1248 1304 1308
= 1287 122
+ 1281 1
+ 1113 5
= 1311 1312
+ 267 5
+ 1314 1
+ 268 5
= 1315 1316
all 1317
spec 29 44 164
spec 1318 1 1319
spec 1313 5 1320
refl 1285
law 1322
subst 1310 1284 1289 1321 1323
subst 1288 1290 1248 1309 1324
addS 45 5
law 1326
subst 1283 1285 1248 1325 1327
+ 1 130
= 1278 1329
refl 1276
law 1331
subst 1330 43 45 164 1332
subst 1279 1280 1248 1328 1333
mulS 6 1
law 1335
subst 1275 1276 1248 1334 1336
intro 1337
gen 1338
mp 1251 1273 1339
gen 1340
mp 48 1246 1341
intro 1342
= 188 1
+ 1206 1
+ 1104 5
= 1346 1
= 1346 13
refl 1345
law 1349
subst 1348 1206 0 1217 1350
subst 1347 2 1 1040 1351
mulS 1 0
law 1353
subst 1344 1345 1 1352 1354
gen 1355
mp 42 1343 1356
intro 1357
* 0 122
= 1359 0
imp 37 1360
all 1361
= 316 0
ind 37
mp 1363 1364 319
* 0 6
= 1366 1
+ 36 0
+ 1210 0
= 1369 1
add0 36
law 1371
subst 1370 36 0 164 1372
mulS 0 1
law 1374
subst 1367 1368 0 1373 1375
intro 1376
gen 1377
mp 1362 1365 1378
mp 38 1358 1379
intro 1380
+ 86 18
= 1382 1
+ 1053 5
= 1384 1
+ 976 1
+ 17 86
+ 1387 1
+ 17 87
= 1388 1389
spec 962 17 963
spec 1390 1 1391
= 1384 13
= 87 365
spec 15 17 164
spec 1394 5 1395
refl 19
law 1397
subst 1393 18 976 1396 1398
subst 1385 1386 31 1392 1399
= 1 1384
+ 1053 1
+ 86 25
= 1402 1403
= 931 915
all 1405
spec 23 17 164
spec 1406 5 1407
spec 1404 1 1408
subst 1401 19 20 1409 1398
subst 1383 19 31 1400 1410
gen 1411
gen 1412
gen 1413
mp 35 1381 1414
intro 1415
+ 17 13
+ 350 17
= 1 1418
spec 1406 1 1407
spec 961 5 1420
refl 26
law 1422
subst 1419 26 1417 1421 1423
= 1382 87
refl 20
law 1426
subst 1425 8 13 997 1427
subst 1383 1417 26 1424 1428
subst 1385 20 26 1429 1409
gen 1430
gen 1431
gen 1432
mp 30 1416 1433
intro 1434
+ 18 122
+ 17 1096
= 1436 1437
imp 21 1438
all 1439
+ 8 0
+ 5 407
= 1441 1442
ind 21
+ 18 0
= 1445 1
= 18 25
= 1 409
refl 407
law 1449
subst 1448 407 1 413 1450
refl 8
law 1452
subst 1447 1 407 1451 1453
add0 8
law 1455
subst 1446 8 1442 1454 1456
mp 1443 1444 1457
+ 1053 6
= 1459 1
s 19
s 1384
= 1462 1
s 20
s 1382
= 1465 1
+ 17 9
+ 86 1140
= 1468 87
= 1 1136
refl 1096
law 1471
subst 1470 1096 9 1189 1472
refl 1467
law 1474
subst 1469 9 1096 1473 1475
= 1 1468
addS 17 8
law 1478
subst 1477 1467 1464 1479 1475
subst 1466 1467 1437 1476 1480
= 1462 122
refl 1461
law 1483
subst 1482 19 20 164 1484
subst 1463 1464 1437 1481 1485
addS 18 1
law 1487
subst 1460 1461 1437 1486 1488
intro 1489
gen 1490
mp 1440 1458 1491
gen 1492
gen 1493
mp 24 1435 1494
intro 1495
+ 122 5
= 1096 1497
imp 14 1498
all 1499
= 407 2
ind 14
+ 0 5
= 1 1503
refl 2
law 1505
subst 1504 2 1 1040 1506
subst 1026 1 2 1507 413
mp 1501 1502 1508
= 1136 1
= 1140 1
s 13
+ 6 17
= 1 1513
spec 11 1 164
spec 10 5 1515
refl 1497
law 1517
subst 1514 1497 1512 1516 1518
= 1140 122
refl 9
law 1521
subst 1520 8 13 164 1522
subst 1511 1512 1497 1519 1523
subst 1510 9 1497 1524 1189
intro 1525
gen 1526
mp 1500 1509 1527
gen 1528
mp 16 1496 1529
intro 1530
+ 6 122
s 1096
= 1532 1533
imp 10 1534
all 1535
+ 122 0
= 1537 408
ind 10
+ 6 0
= 1540 1
subst 519 1 407 1451 542
add0 122
law 1543
subst 1541 122 408 1542 1544
mp 1538 1539 1545
+ 130 6
= 1547 1
s 7
+ 130 5
s 1550
= 1551 1
s 9
s 1140
= 1554 122
refl 1553
law 1556
subst 1555 9 1096 1473 1557
= 1551 122
refl 1549
law 1560
subst 1559 7 9 164 1561
subst 1552 1553 1533 1558 1562
addS 6 1
law 1564
subst 1548 1549 1533 1563 1565
intro 1566
gen 1567
mp 1536 1546 1568
gen 1569
mp 12 1531 1570
intro 1571
+ 0 122
= 1573 122
imp 3 1574
all 1575
+ 0 0
= 1577 0
ind 3
add0 0
law 1580
mp 1578 1579 1581
+ 0 6
= 1583 1
s 2
s 1503
= 1586 122
refl 1585
law 1588
subst 1587 2 1 164 1589
addS 0 1
law 1591
subst 1584 1585 122 1590 1592
intro 1593
gen 1594
mp 1576 1582 1595
mp 4 1572 1596"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((n1 * n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((n1 * n1) + n2) = n0)) ∧ (∃ n2 : Nat, (((Nat.succ n0) + n2) = ((Nat.succ n1) * (Nat.succ n1))))) → (∃ n2 : Nat, ((n1 + n2) = n0))))) :=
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
