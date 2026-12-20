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
v n3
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
+ 12 2
v n2
= 21 22
imp 23 6
all 24
imp 25 6
imp 20 26
all 27
z
s 29
s 30
+ 31 2
* 30 0
s 33
= 32 34
imp 35 6
all 36
imp 37 6
* 2 34
+ 39 30
= 22 40
imp 41 6
all 42
imp 43 6
imp 44 6
imp 38 45
imp 46 6
s 22
+ 48 2
= 49 31
imp 50 6
all 51
imp 52 6
* 48 4
s 54
= 21 55
imp 56 6
all 57
imp 58 6
v n4
* 2 55
+ 61 0
= 60 62
imp 63 6
all 64
imp 65 6
imp 66 6
imp 59 67
imp 68 6
v n6
* 0 70
s 71
+ 72 2
s 48
* 74 4
s 75
= 73 76
imp 77 6
all 78
imp 79 6
* 2 76
+ 81 71
= 60 82
imp 83 6
all 84
imp 85 6
imp 86 6
imp 80 87
imp 88 6
imp 69 89
imp 53 90
all 91
all 92
s 31
* 94 0
s 95
= 11 96
imp 97 6
all 98
imp 99 6
* 2 96
+ 101 4
= 22 102
imp 103 6
all 104
imp 105 6
imp 106 6
imp 100 107
imp 108 6
imp 109 6
imp 93 110
imp 111 6
imp 112 6
imp 47 113
imp 114 6
imp 115 6
all 116
imp 117 6
imp 118 6
all 119
imp 120 6
= 11 0
imp 122 6
all 123
imp 124 6
imp 121 125
all 126
imp 28 127
imp 127 28
imp 129 6
imp 128 130
imp 131 6
all 132
all 133"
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
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
s 51
+ 341 1
* 51 5
s 343
= 342 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 51
= 17 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 169 0
imp 358 89
all 359
imp 360 89
v n6
* 5 362
s 363
+ 364 1
s 168
* 366 112
s 367
= 365 368
imp 369 89
all 370
imp 371 89
* 1 368
+ 373 363
= 127 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 372 379
imp 380 89
imp 292 381
imp 361 382
all 383
all 384
+ 246 1
= 386 344
imp 387 89
all 388
imp 389 89
+ 349 112
= 17 391
imp 392 89
all 393
imp 394 89
imp 395 89
imp 390 396
imp 397 89
imp 398 89
imp 385 399
imp 400 89
imp 401 89
imp 357 402
imp 403 89
imp 404 89
all 405
imp 406 89
imp 407 89
all 408
imp 409 89
= 1 51
imp 410 411
all 412
all 413
+ 51 1
= 415 6
imp 416 89
all 417
imp 418 89
all 419
= 264 17
imp 421 89
all 422
imp 423 89
imp 424 89
imp 263 425
imp 426 89
imp 427 89
all 428
imp 429 89
all 430
all 431
imp 301 292
all 433
all 434
all 435
all 436
imp 292 89
all 438
imp 439 89
all 440
all 441
all 442
s 362
= 169 444
imp 445 89
all 446
imp 447 89
v n7
* 5 449
s 450
+ 451 1
= 452 368
imp 453 89
all 454
imp 455 89
+ 373 450
= 127 457
imp 458 89
all 459
imp 460 89
imp 461 89
imp 456 462
imp 463 89
imp 292 464
imp 448 465
all 466
all 467
s 223
* 469 5
s 470
= 386 471
imp 472 89
all 473
imp 474 89
* 1 471
+ 476 112
= 17 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
imp 484 89
imp 468 485
imp 486 89
imp 487 89
imp 357 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 493 89
all 494
imp 495 89
= 169 449
imp 497 89
all 498
imp 499 89
v n8
* 5 501
s 502
+ 503 1
= 504 368
imp 505 89
all 506
imp 507 89
+ 373 502
= 127 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 508 514
imp 515 89
imp 292 516
imp 500 517
all 518
all 519
* 226 5
s 521
= 386 522
imp 523 89
all 524
imp 525 89
* 1 522
+ 527 112
= 17 528
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
imp 535 89
imp 520 536
imp 537 89
imp 538 89
imp 357 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 544 89
all 545
imp 546 89
* 1 112
= 5 548
imp 549 89
imp 547 550
imp 551 89
imp 552 89
all 553
imp 554 89
imp 496 555
all 556
all 557
all 558
= 224 522
imp 560 89
all 561
imp 562 89
+ 527 127
= 17 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 563 569
imp 570 89
imp 571 89
imp 520 572
imp 573 89
imp 574 89
imp 357 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 547 104
imp 583 584
all 585
all 586
all 587
all 588
= 415 17
imp 590 89
all 591
imp 592 89
= 415 5
imp 594 89
all 595
imp 596 89
= 415 69
imp 598 89
all 599
imp 600 89
imp 597 601
imp 593 602
all 603
all 604
* 112 1
= 606 17
imp 607 89
all 608
imp 609 89
= 606 69
imp 611 89
all 612
imp 613 89
imp 610 614
all 615
all 616
all 617
imp 173 108
all 619
all 620
= 25 69
imp 622 89
all 623
imp 624 89
imp 597 625
all 626
all 627
= 8 112
imp 629 89
all 630
imp 631 89
= 59 17
imp 633 89
all 634
imp 635 89
imp 632 636
imp 597 637
all 638
imp 121 89
imp 639 640
imp 641 89
imp 642 89
imp 597 643
imp 644 89
imp 645 89
all 646
imp 647 89
all 648
all 649
imp 597 197
all 651
* 5 5
* 5 653
s 654
= 58 655
imp 656 89
all 657
imp 658 89
imp 597 659
all 660
* 112 17
* 662 59
* 148 70
= 663 664
all 665
all 666
all 667
all 668
= 415 127
imp 670 89
all 671
imp 672 89
= 8 127
imp 674 89
all 675
imp 676 89
= 59 225
imp 678 89
all 679
imp 680 89
imp 677 681
imp 597 682
all 683
= 25 112
imp 685 89
all 686
imp 687 89
* 168 225
s 689
* 690 5
* 246 225
s 692
* 693 1
s 694
= 691 695
imp 696 89
all 697
imp 698 89
imp 699 89
all 700
imp 701 89
imp 219 702
imp 688 703
imp 684 704
imp 673 705
all 706
all 707
all 708
all 709
s 70
* 5 711
+ 712 1
* 17 713
s 714
s 69
* 716 711
= 715 717
all 718
all 719
all 720
= 59 112
imp 722 89
all 723
imp 724 89
imp 204 725
imp 597 726
all 727
= 7 112
imp 729 89
all 730
imp 731 89
* 6 127
s 733
* 734 1
* 308 17
s 736
= 735 737
imp 738 89
all 739
imp 740 89
imp 732 741
all 742
imp 743 89
all 744
imp 745 89
imp 728 746
imp 593 747
all 748
all 749
s 251
+ 662 5
* 751 752
+ 17 753
* 1 752
+ 755 17
* 756 246
+ 757 5
= 754 758
all 759
all 760
all 761
all 762
* 308 1
= 764 5
imp 765 89
all 766
imp 767 89
+ 225 5
= 769 314
imp 770 89
all 771
imp 772 89
imp 773 89
imp 312 774
imp 775 89
imp 768 776
imp 321 777
all 778
all 779
all 780
all 781
all 782
= 415 112
imp 784 89
all 785
imp 786 89
= 59 127
imp 788 89
all 789
imp 790 89
imp 632 791
imp 597 792
all 793
= 5 314
imp 795 89
all 796
imp 797 89
imp 798 89
imp 312 799
imp 800 89
= 169 225
imp 802 89
all 803
imp 804 89
* 168 362
s 806
= 7 807
imp 808 89
all 809
imp 810 89
* 1 807
+ 812 5
= 449 813
imp 814 89
all 815
imp 816 89
imp 817 89
imp 811 818
imp 819 89
= 112 813
imp 821 89
all 822
imp 823 89
imp 824 89
imp 811 825
imp 826 89
imp 820 827
imp 805 828
all 829
all 830
imp 831 89
imp 801 832
imp 833 89
imp 834 89
all 835
imp 836 89
imp 632 837
imp 794 838
imp 787 839
all 840
all 841
all 842
all 843
imp 292 677
all 845
all 846
all 847
all 848
= 128 5
imp 850 89
all 851
imp 852 89
* 168 127
s 854
= 7 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 5
= 112 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
imp 820 868
imp 805 869
all 870
all 871
imp 872 89
all 873
imp 874 89
imp 853 875
imp 639 876
imp 597 877
all 878
all 879
all 880
all 881
s 231
= 386 883
imp 884 89
all 885
imp 886 89
* 1 883
+ 888 112
= 17 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 887 894
imp 895 89
= 169 362
imp 897 89
all 898
imp 899 89
* 168 449
s 901
= 7 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 5
= 501 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 292
imp 900 916
all 917
all 918
imp 919 89
imp 896 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
all 928
all 929
all 930
all 931
* 168 501
s 933
= 7 934
imp 935 89
all 936
imp 937 89
v n9
* 1 934
+ 940 5
= 939 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 938 946
imp 947 89
imp 948 820
imp 805 949
all 950
all 951
= 169 112
imp 953 89
all 954
imp 955 89
= 225 861
imp 957 89
all 958
imp 959 89
imp 960 89
imp 859 961
imp 962 89
imp 963 820
imp 956 964
imp 952 965
all 966
all 967
all 968
all 969
all 970
all 971
all 972
imp 900 465
all 974
all 975
imp 896 89
imp 976 977
imp 978 89
imp 979 89
imp 357 980
imp 981 89
imp 982 89
all 983
imp 984 89
imp 985 89
all 986
imp 987 89
* 112 225
s 989
+ 990 1
= 991 471
imp 992 89
all 993
imp 994 89
+ 476 989
= 17 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 995 1001
imp 1002 89
imp 1003 89
imp 468 1004
imp 1005 89
imp 1006 89
imp 357 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 988 1015
all 1016
all 1017
all 1018
* 5 225
s 1020
+ 1021 1
= 1022 368
imp 1023 89
all 1024
imp 1025 89
+ 373 1020
= 127 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1026 1032
imp 1033 89
imp 292 1034
imp 361 1035
all 1036
all 1037
imp 357 89
imp 1038 1039
imp 1040 89
imp 1041 89
imp 357 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
all 1050
= 169 51
imp 1052 89
all 1053
imp 1054 89
imp 1055 1035
all 1056
all 1057
* 341 5
s 1059
= 386 1060
imp 1061 89
all 1062
imp 1063 89
* 1 1060
+ 1065 112
= 17 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1064 1071
imp 1072 89
imp 1073 89
imp 1058 1074
imp 1075 89
imp 1076 89
imp 357 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
all 1085
= 169 341
imp 1087 89
all 1088
imp 1089 89
imp 1090 1035
all 1091
all 1092
* 112 112
s 1094
+ 1095 1
s 341
* 1097 5
s 1098
= 1096 1099
imp 1100 89
all 1101
imp 1102 89
* 1 1099
+ 1104 1094
= 17 1105
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
imp 1103 1110
imp 1111 89
imp 1112 89
imp 1093 1113
imp 1114 89
imp 1115 89
imp 357 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
all 1124
* 0 0
+ 1126 1
= 1127 0
imp 1128 89
all 1129
imp 1130 89
* 51 51
= 415 1132
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
imp 1131 1137
imp 1138 89
imp 186 89
imp 1140 204
all 1141
all 1142
s 653
+ 1144 1
* 6 6
= 1145 1146
imp 1147 89
all 1148
imp 1149 89
all 1150
+ 653 1
= 1152 653
imp 1153 89
all 1154
imp 1155 89
imp 1150 89
imp 1156 1157
imp 1158 89
all 1159
= 1152 17
imp 1161 89
all 1162
imp 1163 89
= 169 1146
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
imp 1164 1169
imp 1170 89
= 1152 246
imp 1172 89
all 1173
imp 1174 89
s 246
+ 1176 1
= 1177 1146
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
imp 1175 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1171 1187
all 1188
all 1189
imp 1171 89
all 1191
imp 1192 89
all 1193
imp 1090 382
all 1195
all 1196
= 386 1099
imp 1198 89
all 1199
imp 1200 89
+ 1104 112
= 17 1202
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
imp 1201 1207
imp 1208 89
imp 1209 89
imp 1197 1210
imp 1211 89
imp 1212 89
imp 357 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
= 386 5
imp 1222 89
all 1223
imp 1224 89
imp 1221 1225
all 1226
= 1152 112
imp 1228 89
all 1229
imp 1230 89
= 386 1146
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
imp 1231 1236
imp 1237 89
imp 1238 219
all 1239
imp 1227 1240
imp 1240 1227
hyp
= 224 5
imp 1244 89
all 1245
imp 1246 89
= 1 5
* 127 127
s 1249
+ 1250 1
= 1251 1099
imp 1252 89
all 1253
imp 1254 89
+ 1104 1249
= 17 1256
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
imp 1255 1261
imp 1262 89
imp 1263 89
imp 1197 1264
imp 1265 89
imp 1266 89
imp 357 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
imp 1090 465
all 1276
all 1277
= 224 1099
imp 1279 89
all 1280
imp 1281 89
+ 1104 127
= 17 1283
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
imp 1282 1288
imp 1289 89
imp 1290 89
imp 1278 1291
imp 1292 89
imp 1293 89
imp 357 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1278 1210
imp 1303 89
imp 1304 89
imp 357 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
imp 1313 104
imp 1302 1314
imp 1090 517
all 1316
all 1317
imp 1318 1291
imp 1319 89
imp 1320 89
imp 357 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 1318 1210
imp 1330 89
imp 1331 89
imp 357 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
imp 1340 104
imp 1329 1341
all 1342
* 5 939
s 1344
+ 1345 1
= 1346 368
imp 1347 89
all 1348
imp 1349 89
+ 373 1344
= 127 1351
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
imp 1350 1356
imp 1357 89
imp 292 1358
imp 500 1359
all 1360
all 1361
imp 1362 572
imp 1363 89
imp 1364 89
imp 357 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
imp 1362 536
imp 1374 89
imp 1375 89
imp 357 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1384 104
imp 1373 1385
all 1386
all 1387
spec 588 5 1243
spec 1388 341 1389
spec 1343 1 1390
spec 1315 653 1391
mp 1221 1392 1243
spec 1124 5 1243
mp 1275 1393 1394
refl 1
law 1396
subst 1248 1 653 1395 1397
= 1152 127
imp 1399 89
all 1400
imp 1401 89
= 224 1146
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1402 1407
imp 1408 89
imp 1409 89
all 1410
spec 1193 17 1243
= 224 1094
imp 1413 89
all 1414
imp 1415 89
+ 1146 1
= 1417 1094
imp 1418 89
all 1419
imp 1420 89
+ 226 1
* 168 168
= 1422 1423
imp 1424 89
all 1425
imp 1426 89
+ 1423 1
= 1428 5
imp 1429 89
all 1430
imp 1431 89
= 1422 5
imp 1433 89
all 1434
imp 1435 89
imp 1432 1436
imp 1427 1437
* 17 17
+ 444 1
= 1440 17
imp 1441 89
all 1442
imp 1443 89
= 1440 5
imp 1445 89
all 1446
imp 1447 89
imp 108 1448
imp 1444 1449
all 1450
* 193 193
spec 125 246 1243
spec 1451 1452 1453
spec 1438 1439 1454
mp 1406 1243 1243
intro 1456
intro 1457
mp 1408 1243 1458
intro 1459
dne 1460
mp 1406 1455 1461
= 169 127
imp 1463 89
all 1464
imp 1465 89
* 127 5
= 1428 1467
imp 1468 89
all 1469
imp 1470 89
imp 186 1471
imp 1466 1472
= 386 225
imp 1474 89
all 1475
imp 1476 89
* 246 17
+ 1478 1
* 225 5
= 1479 1480
imp 1481 89
all 1482
imp 1483 89
imp 108 1484
imp 1477 1485
all 1486
= 224 112
imp 1488 89
all 1489
imp 1490 89
* 223 17
+ 1492 1
= 1493 148
imp 1494 89
all 1495
imp 1496 89
imp 108 1497
imp 1491 1498
all 1499
all 1500
spec 157 193 1243
spec 1501 17 1502
spec 1487 193 1503
spec 1473 17 1504
= 1152 225
imp 1506 89
all 1507
imp 1508 89
= 1422 1146
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1509 1514
imp 1515 89
= 7 127
imp 1517 89
all 1518
imp 1519 89
imp 1516 1520
spec 1521 1 1243
mp 1409 1522 1243
mp 732 1505 1523
mp 732 1524 1523
mp 1421 1462 1525
mp 1416 1243 1526
intro 1527
gen 1528
mp 1411 1412 1529
intro 1530
dne 1531
subst 1247 653 1 1398 1532
intro 1533
gen 1534
intro 1535
mp 1242 1243 1536
imp 640 732
spec 221 5 1243
spec 1538 1 1539
= 386 112
imp 1541 89
all 1542
imp 1543 89
spec 181 17 1243
+ 1439 1
= 1546 112
imp 1547 89
all 1548
imp 1549 89
= 386 1439
imp 1551 89
all 1552
imp 1553 89
+ 1094 1
= 1555 5
imp 1556 89
all 1557
imp 1558 89
imp 1559 1247
imp 1416 1560
= 1422 17
imp 1562 89
all 1563
imp 1564 89
imp 108 1436
imp 1565 1566
all 1567
spec 125 168 1243
spec 1568 653 1569
spec 1561 17 1570
imp 1313 1247
spec 1572 653 1243
mp 1275 1573 1394
mp 1554 1571 1574
= 1546 653
imp 1576 89
all 1577
imp 1578 89
= 1555 1439
imp 1580 89
all 1581
imp 1582 89
= 1546 5
imp 1584 89
all 1585
imp 1586 89
imp 1587 1559
imp 1583 1588
+ 1249 1
= 1590 17
imp 1591 89
all 1592
imp 1593 89
= 1590 5
imp 1595 89
all 1596
imp 1597 89
imp 108 1598
imp 1594 1599
all 1600
* 1 1
spec 125 653 1243
spec 1601 1602 1603
spec 1589 17 1604
= 1555 69
imp 1606 89
all 1607
imp 1608 89
imp 121 1609
imp 117 1610
+ 225 1
= 1612 112
imp 1613 89
all 1614
imp 1615 89
* 225 17
+ 1617 1
= 1618 148
imp 1619 89
all 1620
imp 1621 89
imp 108 1622
imp 1616 1623
all 1624
all 1625
spec 157 5 1243
spec 1626 1 1627
spec 155 5 1628
spec 1611 1 1629
mp 108 1630 1243
mp 108 1631 1243
mp 1579 1605 1632
mp 1231 1243 1243
intro 1634
intro 1635
mp 1237 1243 1636
intro 1637
dne 1638
mp 1231 1633 1639
mp 1550 1575 1640
mp 1544 1545 1641
intro 1642
mp 200 1540 1643
intro 1644
gen 1645
intro 1646
mp 1241 1537 1647
intro 1648
gen 1649
gen 1650
intro 1651
= 1152 168
imp 1653 89
all 1654
imp 1655 89
+ 366 1
= 1657 1146
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1656 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
imp 1193 1667
all 1668
= 1152 0
imp 1670 89
all 1671
imp 1672 89
= 415 1146
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
imp 1673 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
ind 1193
spec 1681 0 1243
mp 1139 1685 1243
intro 1686
mp 1683 1684 1687
= 1152 223
imp 1689 89
all 1690
imp 1691 89
+ 469 1
= 1693 1146
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
imp 1692 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1238 1703
spec 1189 5 1243
spec 1704 1 1705
mp 1171 1706 1243
mp 1187 1243 1707
intro 1708
gen 1709
mp 1192 1243 1710
intro 1711
dne 1712
intro 1713
gen 1714
mp 1669 1688 1715
mp 1194 1652 1716
intro 1717
= 1417 168
imp 1719 89
all 1720
imp 1721 89
s 6
* 1723 1723
= 1657 1724
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
imp 1722 1729
imp 1730 89
spec 1185 193 1243
* 366 366
= 7 1733
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
imp 1432 1738
imp 1739 89
= 8 1423
imp 1741 89
all 1742
imp 1743 89
= 1146 1
imp 1744 1745
imp 1432 1746
spec 214 1452 1243
spec 1747 6 1748
= 1177 5
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
= 8 246
imp 1755 89
all 1756
imp 1757 89
imp 1754 1758
spec 1142 6 1243
spec 1759 1452 1760
mp 1662 1761 1243
mp 1722 1749 1762
mp 1168 1243 1243
intro 1764
intro 1765
mp 1170 1243 1766
intro 1767
dne 1768
mp 1168 1763 1769
spec 1159 193 1243
subst 1740 1452 6 1770 1771
mp 1731 1732 1772
intro 1773
mp 1187 1243 1774
intro 1775
spec 1185 1 1243
= 25 168
imp 1778 89
all 1779
imp 1780 89
imp 121 1587
imp 1550 1782
= 1555 17
imp 1784 89
all 1785
imp 1786 89
imp 108 1559
imp 1787 1788
all 1789
spec 125 1602 1243
spec 1790 5 1791
spec 1783 6 1792
mp 1164 1243 1243
intro 1794
intro 1795
mp 1170 1243 1796
intro 1797
dne 1798
mp 1164 1793 1799
spec 102 5 1243
mp 1781 1800 1801
mp 1656 1243 1802
mp 1661 1803 1243
intro 1804
mp 1664 1777 1805
intro 1806
mp 1187 1243 1807
intro 1808
mp 1662 1776 1809
intro 1810
dne 1811
intro 1812
gen 1813
gen 1814
mp 1190 1718 1815
intro 1816
spec 92 1602 1243
mp 1156 1243 1818
spec 1150 1 1243
mp 1150 1819 1820
intro 1821
gen 1822
mp 1160 1817 1823
intro 1824
s 1602
+ 1 1
+ 1826 1827
= 1828 1452
spec 1148 1827 1243
+ 5 5
+ 1144 1831
= 1832 1
+ 1 1602
+ 1 1834
+ 51 1835
= 1 1146
* 415 415
+ 51 5
* 1839 1839
= 1840 1
+ 415 1834
+ 1839 1
+ 51 8
= 1843 1844
all 1845
spec 23 51 1243
spec 1846 1 1847
spec 1845 1834 1848
* 51 415
* 1 415
+ 1850 1851
* 51 1839
* 5 1839
+ 1853 1854
= 1855 1
+ 415 1851
+ 1839 1854
= 1858 1843
= 1854 1
+ 52 1602
* 5 51
+ 1862 653
+ 1 653
= 1863 1864
spec 53 1 1243
refl 1861
law 1867
subst 1865 52 1 1866 1868
* 5 415
+ 1862 59
= 1870 1871
spec 74 1 1243
spec 73 51 1873
spec 1872 1 1874
subst 1860 1861 1834 1869 1875
refl 1857
law 1877
subst 1859 1851 1834 1876 1878
+ 1 1854
= 1855 1880
= 1853 1
+ 1132 55
+ 1132 343
= 1884 1
+ 51 55
+ 51 343
= 1887 415
spec 56 1 1243
refl 1886
law 1890
subst 1888 55 1 1889 1891
+ 1 343
= 1884 1893
spec 56 51 1243
refl 1883
law 1896
subst 1894 1132 51 1895 1897
subst 1885 1886 415 1892 1898
= 1850 1883
* 51 8
+ 343 55
= 1901 1902
all 1903
spec 74 51 1243
spec 1904 51 1905
spec 1900 1 1906
subst 1882 1883 415 1899 1907
refl 1852
law 1909
subst 1881 1850 415 1908 1910
subst 1856 1857 1842 1879 1911
* 1839 1
+ 55 59
= 1913 1914
all 1915
spec 80 51 1243
spec 1916 1 1917
spec 1915 415 1918
subst 1841 1852 1842 1912 1919
subst 1841 1842 1836 1849 1920
* 415 193
* 1839 6
= 1923 1913
= 6 1
+ 1 51
spec 15 1 1243
spec 14 51 1927
+ 5 51
= 1 1929
= 1929 1
+ 1 0
s 1932
+ 5 0
s 1934
= 1935 193
add0 1
law 1937
refl 1933
law 1939
subst 1936 1932 1 1938 1940
addS 1 0
law 1942
subst 1931 1933 193 1941 1943
refl 1926
law 1945
subst 1930 1926 193 1944 1946
subst 1925 1926 415 1928 1947
refl 1922
law 1949
subst 1924 193 415 1948 1950
* 1 6
= 1146 1952
refl 1452
law 1954
subst 1953 193 415 1948 1955
subst 1745 1922 1838 1951 1956
subst 1745 1838 1836 1921 1957
subst 1837 1452 1836 1958 1955
+ 51 1602
+ 1960 1827
+ 51 653
+ 1962 1831
= 1963 1
+ 1602 1827
+ 51 1965
+ 653 1831
+ 51 1967
= 1968 415
= 1967 1
+ 1602 1
+ 1 1971
+ 653 5
+ 5 1973
= 1974 8
= 1152 1864
spec 15 1602 1243
spec 1976 1 1977
refl 1972
law 1979
subst 1975 1971 1834 1978 1980
+ 653 8
+ 5 1152
= 1982 1983
+ 1439 8
+ 5 1546
= 1985 1986
all 1987
spec 34 1602 1243
spec 1988 1 1989
spec 1984 1 1990
subst 1970 1972 1835 1981 1991
refl 1966
law 1993
subst 1969 1965 1835 1992 1994
+ 1962 1
+ 51 1152
= 1996 1997
spec 1846 1602 1847
spec 1998 1827 1999
subst 1964 1966 1836 1995 2000
+ 1 1831
= 1832 2002
= 1144 1
+ 1602 51
spec 1976 51 1977
+ 653 51
= 1 2007
= 2007 1
+ 1602 0
s 2010
+ 653 0
s 2012
= 2013 193
add0 1602
law 2015
refl 2011
law 2017
subst 2014 2010 1602 2016 2018
addS 1602 0
law 2020
subst 2009 2011 1826 2019 2021
refl 2005
law 2023
subst 2008 2005 1826 2022 2024
subst 2004 2005 1960 2006 2025
refl 1828
law 2027
subst 2003 1826 1960 2026 2028
subst 1833 1961 1836 2001 2029
subst 1833 1836 1452 1959 2030
mp 1829 1830 2031
intro 2032
gen 2033
mp 1151 1825 2034
intro 2035
imp 204 89
spec 221 1 1243
spec 220 5 2038
mp 2037 2039 1243
mp 186 1243 2040
intro 2041
dne 2042
intro 2043
gen 2044
gen 2045
mp 1143 2036 2046
intro 2047
+ 1126 0
= 2049 0
spec 1129 0 1243
= 2049 1
+ 0 0
add0 0
law 2054
= 2049 1932
mul0 0
law 2057
refl 2049
law 2059
subst 2056 1126 0 2058 2060
subst 2052 2053 0 2055 2061
mp 2050 2051 2062
intro 2063
mp 1131 1243 2064
+ 51 0
= 2066 1132
spec 1134 0 1243
= 2066 1
= 1 1132
refl 1132
law 2071
subst 2070 1132 51 1895 2072
add0 51
law 2074
subst 2069 51 1132 2073 2075
mp 2067 2068 2076
intro 2077
mp 1136 2065 2078
intro 2079
mp 1139 2048 2080
intro 2081
imp 1055 382
all 2083
all 2084
imp 2085 1074
imp 2086 89
imp 2087 89
imp 357 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
* 112 127
s 2097
+ 2098 1
= 2099 1099
imp 2100 89
all 2101
imp 2102 89
+ 1104 2097
= 17 2104
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
imp 2103 2109
imp 2110 89
imp 2111 89
imp 1197 2112
imp 2113 89
imp 2114 89
imp 357 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2096 2123
spec 1018 1 1243
spec 1017 51 2125
spec 2124 1 2126
spec 1085 1 1243
mp 1085 2127 2128
gen 2129
mp 1125 2082 2130
intro 2131
= 2099 1060
imp 2133 89
all 2134
imp 2135 89
+ 1065 2097
= 17 2137
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
imp 2136 2142
imp 2143 89
imp 2144 89
imp 2085 2145
imp 2146 89
imp 2147 89
imp 357 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 410 2156
spec 1017 0 2125
spec 2157 51 2158
spec 1050 1 1243
mp 1050 2159 2160
subst 2096 55 1 1889 2161
gen 2162
mp 1086 2132 2163
intro 2164
= 51 350
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
imp 348 2170
imp 2171 89
= 51 285
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
imp 283 2177
imp 2178 89
* 5 127
s 2180
+ 2181 1
= 2182 368
imp 2183 89
all 2184
imp 2185 89
+ 373 2180
= 51 2187
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 2186 2192
imp 2193 89
imp 2179 2194
imp 361 2195
all 2196
all 2197
imp 2172 89
imp 2198 2199
imp 2200 89
imp 2201 89
imp 2172 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
spec 1048 51 1243
s 1132
= 342 2209
imp 2210 89
all 2211
imp 2212 89
* 1 2209
+ 2214 51
= 51 2215
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
imp 2213 2220
imp 2221 89
* 168 51
s 2223
= 7 2224
imp 2225 89
all 2226
imp 2227 89
* 1 2224
+ 2229 5
= 51 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 2228 2235
imp 2236 89
* 5 112
s 2238
+ 2239 1
* 366 51
s 2241
= 2240 2242
imp 2243 89
all 2244
imp 2245 89
* 1 2242
+ 2247 2238
= 51 2248
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 2246 2253
imp 2254 89
imp 2237 2255
imp 361 2256
all 2257
all 2258
imp 2222 89
imp 2259 2260
imp 2261 89
imp 2262 89
imp 2222 2263
imp 2264 89
spec 2205 51 1243
+ 341 0
= 2267 2209
spec 2211 0 1243
= 2267 1
+ 51 51
= 1 2209
= 2209 1
= 1 2271
= 2271 1
s 2066
= 2276 193
refl 2276
law 2278
subst 2277 2066 51 2075 2279
addS 51 0
law 2281
subst 2275 2276 341 2280 2282
refl 2271
law 2284
subst 2274 2271 341 2283 2285
= 2209 193
refl 2209
law 2288
subst 2287 1132 51 1895 2289
subst 2273 341 2271 2286 2290
subst 2272 2209 2271 2291 2289
+ 2271 0
add0 2271
law 2294
= 2267 1932
refl 2267
law 2297
subst 2296 341 2271 2286 2298
subst 2270 2293 2271 2295 2299
subst 2270 2271 2209 2292 2300
mp 2268 2269 2301
intro 2302
mp 2213 1243 2303
* 0 2209
+ 2305 51
= 51 2306
spec 2217 0 1243
= 1 2306
= 2306 1
+ 0 51
spec 3 51 1243
= 2306 1926
= 2305 1
* 0 2271
spec 49 2271 1243
= 2305 48
refl 2305
law 2318
subst 2317 2209 2271 2291 2319
subst 2314 2315 0 2316 2320
refl 2306
law 2322
subst 2313 2305 0 2321 2323
subst 2310 2311 51 2312 2324
subst 2309 2306 51 2325 2323
mp 2307 2308 2326
intro 2327
mp 2219 2304 2328
intro 2329
mp 2222 1243 2330
= 169 17
imp 2332 89
all 2333
imp 2334 89
spec 181 5 1243
= 2 17
imp 2337 89
all 2338
imp 2339 89
= 386 0
imp 2341 89
all 2342
imp 2343 89
imp 97 1225
imp 2344 2345
= 224 17
imp 2347 89
all 2348
imp 2349 89
imp 108 1247
imp 2350 2351
all 2352
spec 125 6 1243
spec 2353 0 2354
spec 2346 5 2355
mp 361 2356 1243
spec 97 5 1243
mp 2340 2357 2358
mp 2335 2336 2359
intro 2360
dne 2361
intro 2362
intro 2363
gen 2364
gen 2365
mp 2259 1243 2366
mp 2222 2367 2330
intro 2368
mp 2262 2331 2369
intro 2370
mp 2265 2266 2371
intro 2372
mp 2207 2208 2373
intro 2374
gen 2375
mp 1051 2165 2376
intro 2377
s 449
= 169 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 517
all 2384
all 2385
* 127 362
s 2387
+ 2388 1
s 226
* 2390 5
s 2391
= 2389 2392
imp 2393 89
all 2394
imp 2395 89
* 1 2392
+ 2397 2387
= 17 2398
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
imp 2396 2403
imp 2404 89
imp 2405 89
imp 2386 2406
imp 2407 89
imp 2408 89
imp 357 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
s 501
= 169 2418
imp 2419 89
all 2420
imp 2421 89
imp 2422 1359
all 2423
all 2424
* 225 449
s 2426
+ 2427 1
s 444
* 2429 5
s 2430
= 2428 2431
imp 2432 89
all 2433
imp 2434 89
* 1 2431
+ 2436 2426
= 17 2437
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
imp 2435 2442
imp 2443 89
imp 2444 89
imp 2425 2445
imp 2446 89
imp 2447 89
imp 357 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
= 7 690
imp 2457 89
all 2458
imp 2459 89
* 1 690
+ 2461 5
= 362 2462
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
imp 2460 2467
imp 2468 89
imp 2469 292
imp 2422 2470
all 2471
all 2472
imp 2473 89
imp 2444 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
s 2379
* 2482 5
s 2483
= 386 2484
imp 2485 89
all 2486
imp 2487 89
* 1 2484
+ 2489 112
= 17 2490
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
imp 2488 2495
imp 2496 89
s 939
= 169 2498
imp 2499 89
all 2500
imp 2501 89
imp 820 292
imp 2502 2503
all 2504
all 2505
imp 2506 89
imp 2497 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
* 17 127
= 939 908
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
imp 906 2521
imp 2522 89
imp 2523 292
imp 900 2524
all 2525
all 2526
imp 2527 89
imp 896 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
all 2536
all 2537
spec 931 5 1243
spec 2538 1 2539
spec 929 246 2540
spec 2515 2516 2541
v n10
* 5 2543
s 2544
+ 2545 1
= 2546 368
imp 2547 89
all 2548
imp 2549 89
+ 373 2544
= 127 2551
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 2550 2556
imp 2557 89
imp 292 2558
imp 2502 2559
all 2560
all 2561
* 362 501
s 2563
+ 2564 1
= 2565 2484
imp 2566 89
all 2567
imp 2568 89
+ 2489 2563
= 17 2570
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
imp 2569 2575
imp 2576 89
imp 2577 89
imp 2562 2578
imp 2579 89
imp 2580 89
imp 357 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
s 2543
= 169 2590
imp 2591 89
all 2592
imp 2593 89
v n11
* 5 2595
s 2596
+ 2597 1
= 2598 368
imp 2599 89
all 2600
imp 2601 89
+ 373 2596
= 127 2603
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
imp 2602 2608
imp 2609 89
imp 292 2610
imp 2594 2611
all 2612
all 2613
* 449 939
s 2615
+ 2616 1
s 2418
* 2618 5
s 2619
= 2617 2620
imp 2621 89
all 2622
imp 2623 89
* 1 2620
+ 2625 2615
= 17 2626
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
imp 2624 2631
imp 2632 89
imp 2633 89
imp 2614 2634
imp 2635 89
imp 2636 89
imp 357 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
= 112 350
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
imp 348 2650
imp 2651 89
= 225 285
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
imp 283 2657
imp 2658 89
= 225 2551
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
imp 2550 2664
imp 2665 89
imp 2659 2666
imp 2502 2667
all 2668
all 2669
= 112 2570
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 2569 2675
imp 2676 89
imp 2677 89
imp 2670 2678
imp 2679 89
imp 2680 89
imp 2652 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
spec 2643 5 1243
spec 2684 1 1243
* 51 112
s 2689
= 342 2690
imp 2691 89
all 2692
imp 2693 89
* 1 2690
+ 2695 51
= 127 2696
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
imp 2694 2701
imp 2702 89
= 415 444
imp 2704 89
all 2705
imp 2706 89
= 415 2379
imp 2708 89
all 2709
imp 2710 89
* 51 127
s 2712
= 7 2713
imp 2714 89
all 2715
imp 2716 89
* 1 2713
+ 2718 5
= 225 2719
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
imp 2717 2724
imp 2725 89
* 51 17
s 2727
= 7 2728
imp 2729 89
all 2730
imp 2731 89
* 1 2728
+ 2733 5
= 112 2734
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
imp 2732 2739
imp 2740 89
imp 2726 2741
imp 2711 2742
spec 2472 0 1243
spec 2743 51 2744
spec 419 225 1243
mp 2707 2745 2746
mp 2703 2747 1243
mp 357 1243 2748
= 5 449
imp 2750 89
= 169 501
imp 2752 89
all 2753
imp 2754 89
* 366 225
s 2756
= 1346 2757
imp 2758 89
all 2759
imp 2760 89
* 1 2757
+ 2762 1344
= 362 2763
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
imp 2761 2768
imp 2769 89
= 1657 2418
imp 2771 89
all 2772
imp 2773 89
= 1177 2498
imp 2775 89
all 2776
imp 2777 89
* 1176 362
s 2779
= 7 2780
imp 2781 89
all 2782
imp 2783 89
* 1 2780
+ 2785 5
= 449 2786
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
imp 2784 2791
imp 2792 89
* 1176 127
s 2794
= 7 2795
imp 2796 89
all 2797
imp 2798 89
* 1 2795
+ 2800 5
= 225 2801
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
imp 2799 2806
imp 2807 89
imp 2793 2808
imp 2778 2809
* 1 501
imp 915 2469
imp 2594 2812
all 2813
spec 2814 6 1243
spec 2810 2811 2815
= 1177 6
imp 2817 89
all 2818
imp 2819 89
imp 1225 2820
spec 175 6 1243
spec 2821 449 2822
mp 2755 2823 1243
mp 2774 2816 2824
= 386 939
imp 2826 89
all 2827
imp 2828 89
* 246 362
s 2830
= 7 2831
imp 2832 89
all 2833
imp 2834 89
* 1 2831
+ 2836 5
= 449 2837
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
imp 2835 2842
imp 2843 89
= 2546 2780
imp 2845 89
all 2846
imp 2847 89
+ 2785 2544
= 449 2849
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
imp 2848 2854
imp 2855 89
imp 2844 2856
imp 2829 2857
= 169 2543
imp 2859 89
all 2860
imp 2861 89
* 366 449
s 2863
= 2598 2864
imp 2865 89
all 2866
imp 2867 89
* 1 2864
+ 2869 2596
= 501 2870
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
imp 2868 2875
imp 2876 89
imp 915 2877
imp 2862 2878
all 2879
spec 2880 5 1243
spec 2858 1 2881
mp 2755 2882 1243
all 2814
s 2595
= 169 2885
imp 2886 89
all 2887
imp 2888 89
imp 2889 949
all 2890
all 2891
= 386 2498
imp 2893 89
all 2894
imp 2895 89
imp 333 2844
imp 2896 2897
imp 2892 2898
v n12
s 2900
= 169 2901
imp 2902 89
all 2903
imp 2904 89
* 168 939
s 2906
= 7 2907
imp 2908 89
all 2909
imp 2910 89
* 1 2907
+ 2912 5
= 2543 2913
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
imp 2911 2918
imp 2919 89
imp 2920 915
imp 2905 2921
all 2922
all 2923
imp 2469 915
imp 2594 2925
imp 2924 2926
all 2927
* 168 2543
s 2929
= 7 2930
imp 2931 89
all 2932
imp 2933 89
* 1 2930
+ 2935 5
= 2595 2936
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
imp 2934 2941
imp 2942 89
imp 2943 948
imp 805 2944
all 2945
all 2946
imp 820 948
imp 956 2948
imp 2947 2949
all 2950
all 2951
* 168 2595
s 2953
= 7 2954
imp 2955 89
all 2956
imp 2957 89
* 1 2954
+ 2959 5
= 2900 2960
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
imp 2958 2965
imp 2966 89
= 2543 813
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
imp 811 2972
imp 2973 89
imp 2967 2974
imp 805 2975
all 2976
all 2977
= 501 861
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 859 2983
imp 2984 89
imp 2985 2920
imp 956 2986
imp 2978 2987
all 2988
all 2989
all 2990
* 168 2900
s 2992
= 7 2993
imp 2994 89
all 2995
imp 2996 89
v n13
* 1 2993
+ 2999 5
= 2998 3000
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
imp 2997 3005
imp 3006 89
imp 3007 820
imp 805 3008
all 3009
all 3010
imp 963 2943
imp 956 3012
imp 3011 3013
all 3014
all 3015
all 3016
all 3017
v n14
= 3019 941
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
imp 938 3024
imp 3025 89
imp 3026 820
imp 805 3027
all 3028
all 3029
= 2900 813
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
imp 811 3035
imp 3036 89
imp 963 3037
imp 956 3038
imp 3030 3039
all 3040
all 3041
all 3042
all 3043
all 3044
spec 972 225 1243
spec 3045 127 3046
spec 3018 112 3047
spec 2991 17 3048
spec 2952 2379 3049
spec 2928 5 3050
spec 2899 1 3051
mp 2884 3052 1243
mp 2422 3053 1243
mp 292 3054 1243
mp 2469 2883 3055
mp 2770 2825 3056
intro 3057
= 25 501
imp 3059 89
all 3060
imp 3061 89
= 17 1
imp 3063 89
imp 3064 1225
imp 121 3065
spec 210 5 1243
spec 3066 449 3067
= 386 6
imp 3069 89
all 3070
imp 3071 89
imp 3072 121
spec 620 5 1243
spec 3073 449 3074
mp 2422 3075 1243
mp 3062 3068 3076
mp 2751 3077 1243
mp 2755 3058 3078
mp 1358 1243 3079
intro 3080
* 17 2543
s 3082
+ 3083 1
* 1723 127
s 3085
= 3084 3086
imp 3087 89
all 3088
imp 3089 89
* 1 3086
+ 3091 3082
= 225 3092
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
imp 3090 3097
imp 3098 89
= 1 17
refl 5
law 3101
subst 3100 5 449 1243 3102
s 2498
* 3104 127
s 3105
= 2546 3106
imp 3107 89
all 3108
imp 3109 89
* 1 3106
+ 3111 2544
= 225 3112
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
imp 3110 3117
imp 3118 89
* 2418 112
s 3120
= 7 3121
imp 3122 89
all 3123
imp 3124 89
* 1 3121
+ 3126 5
= 127 3127
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
imp 3125 3132
imp 3133 89
+ 2379 1
= 3135 3121
imp 3136 89
all 3137
imp 3138 89
+ 3126 449
= 127 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
imp 3139 3145
imp 3146 89
+ 2418 1
* 2498 127
s 3149
= 3148 3150
imp 3151 89
all 3152
imp 3153 89
* 1 3150
+ 3155 501
= 225 3156
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
imp 3154 3161
imp 3162 89
= 7 3150
imp 3164 89
all 3165
imp 3166 89
+ 3155 5
= 225 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 3167 3173
imp 3174 89
= 449 1
imp 3175 3176
imp 3163 3177
* 2590 225
s 3179
= 169 3180
imp 3181 89
all 3182
imp 3183 89
* 1 3180
+ 3185 17
= 362 3186
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
imp 3184 3191
imp 3192 89
= 7 3180
imp 3194 89
all 3195
imp 3196 89
+ 3185 5
= 362 3198
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
imp 3197 3203
imp 3204 89
imp 3205 104
imp 3193 3206
all 3207
= 169 2831
imp 3209 89
all 3210
imp 3211 89
+ 2836 17
= 449 3213
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 3212 3218
imp 3219 89
imp 2844 104
imp 3220 3221
all 3222
all 3223
= 501 314
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
imp 312 3229
imp 3230 89
= 501 326
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 325 3236
imp 3237 89
imp 3238 104
imp 3231 3239
all 3240
all 3241
all 3242
spec 339 112 1243
spec 3243 17 3244
spec 3224 449 3245
spec 3208 362 3246
spec 3178 1 3247
* 2418 225
s 3249
= 3135 3250
imp 3251 89
all 3252
imp 3253 89
* 1 3250
+ 3255 449
= 362 3256
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 3254 3261
imp 3262 89
= 3148 2418
imp 3264 89
all 3265
imp 3266 89
+ 2498 1
= 3268 2498
imp 3269 89
all 3270
imp 3271 89
* 2498 362
s 3273
= 7 3274
imp 3275 89
all 3276
imp 3277 89
* 1 3274
+ 3279 5
= 449 3280
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
imp 3278 3285
imp 3286 89
imp 3287 3175
imp 3272 3288
spec 2814 449 1243
spec 3289 362 3290
spec 92 2379 1243
mp 3267 3291 3292
mp 3263 3293 1243
mp 3147 3248 3294
= 169 734
imp 3296 89
all 3297
imp 3298 89
* 1 734
+ 3300 17
= 225 3301
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 3299 3306
imp 3307 89
subst 3308 5 449 1243 1243
mp 3134 3295 3309
subst 3119 362 1 3310 1243
subst 3099 449 5 3103 3311
mp 1358 1243 3312
intro 3313
mp 2751 3081 3314
intro 3315
dne 3316
intro 3317
intro 3318
gen 3319
gen 3320
mp 2425 1243 3321
mp 2444 3322 1243
intro 3323
mp 2447 2749 3324
intro 3325
mp 2450 2688 3326
intro 3327
mp 2686 2687 3328
intro 3329
intro 3330
mp 2473 1243 1243
intro 3332
intro 3333
mp 2475 1243 3334
intro 3335
dne 3336
mp 2473 3331 3337
intro 3338
mp 2444 1243 1243
intro 3340
intro 3341
mp 2475 1243 3342
intro 3343
dne 3344
mp 2444 3339 3345
intro 3346
mp 2476 3347 1243
mp 2645 1243 3348
intro 3349
gen 3350
mp 2478 1243 3351
intro 3352
dne 3353
mp 2589 1243 3354
intro 3355
gen 3356
mp 2481 2542 3357
intro 3358
dne 3359
intro 3360
mp 896 1243 1243
intro 3362
intro 3363
mp 978 1243 3364
intro 3365
dne 3366
mp 896 3361 3367
intro 3368
mp 976 1243 1243
intro 3370
intro 3371
mp 978 1243 3372
intro 3373
dne 3374
mp 976 3369 3375
intro 3376
mp 979 1243 1243
intro 3378
intro 3379
mp 981 1243 3380
intro 3381
dne 3382
mp 979 3377 3383
intro 3384
mp 357 1243 1243
intro 3386
intro 3387
mp 981 1243 3388
intro 3389
dne 3390
mp 357 3385 3391
intro 3392
mp 982 3393 1243
mp 2456 1243 3394
intro 3395
gen 3396
mp 984 1243 3397
intro 3398
dne 3399
mp 2417 1243 3400
intro 3401
gen 3402
mp 987 1243 3403
intro 3404
dne 3405
intro 3406
gen 3407
gen 3408
gen 3409
mp 1019 2378 3410
intro 3411
* 246 449
s 3413
= 7 3414
imp 3415 89
all 3416
imp 3417 89
* 1 3414
+ 3419 5
= 501 3420
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
imp 3418 3425
imp 3426 89
imp 3427 89
all 3428
imp 948 89
all 3430
imp 3431 89
= 2543 285
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
imp 283 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
all 3442
spec 442 362 1243
spec 3443 225 3444
spec 3432 5 3445
= 169 3414
imp 3447 89
all 3448
imp 3449 89
+ 3419 17
= 501 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
imp 3450 3456
imp 3457 89
* 223 501
s 3459
= 7 3460
imp 3461 89
all 3462
imp 3463 89
* 1 3460
+ 3465 5
= 939 3466
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
imp 3464 3471
imp 3472 89
= 169 693
imp 3474 89
all 3475
imp 3476 89
* 1 693
+ 3478 17
= 362 3479
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
imp 3477 3484
imp 3485 89
= 7 693
imp 3487 89
all 3488
imp 3489 89
+ 3478 5
= 362 3491
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
imp 3490 3496
imp 3497 89
* 223 362
s 3499
= 169 3500
imp 3501 89
all 3502
imp 3503 89
* 1 3500
+ 3505 17
= 449 3506
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
imp 3504 3511
imp 3512 89
= 7 3500
imp 3514 89
all 3515
imp 3516 89
+ 3505 5
= 449 3518
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
imp 3517 3523
imp 3524 89
imp 3525 104
imp 3513 3526
* 226 449
s 3528
= 169 3529
imp 3530 89
all 3531
imp 3532 89
* 1 3529
+ 3534 17
= 501 3535
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
imp 3533 3540
imp 3541 89
= 7 3529
imp 3543 89
all 3544
imp 3545 89
+ 3534 5
= 501 3547
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
imp 3546 3552
imp 3553 89
imp 3554 104
imp 3542 3555
all 3556
* 246 501
s 3558
= 169 3559
imp 3560 89
all 3561
imp 3562 89
* 1 3559
+ 3564 17
= 939 3565
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
imp 3563 3570
imp 3571 89
= 7 3559
imp 3573 89
all 3574
imp 3575 89
+ 3564 5
= 939 3577
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
imp 3576 3582
imp 3583 89
imp 3584 104
imp 3572 3585
all 3586
all 3587
= 2543 314
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
imp 312 3593
imp 3594 89
= 2543 326
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
imp 325 3600
imp 3601 89
imp 3602 104
imp 3595 3603
all 3604
all 3605
all 3606
spec 339 225 1243
spec 3607 127 3608
spec 3588 17 3609
spec 3557 1 3610
spec 3527 5 3611
= 386 127
imp 3613 89
all 3614
imp 3615 89
= 224 225
imp 3617 89
all 3618
imp 3619 89
imp 3473 3525
imp 3620 3621
imp 900 2921
all 3623
spec 3624 17 1243
spec 3622 1 3625
mp 3616 3626 1243
mp 3427 3627 1243
mp 3498 3612 3628
mp 3486 3629 1243
subst 3473 1 5 3630 1243
mp 3458 1243 3631
intro 3632
gen 3633
mp 3429 3446 3634
intro 3635
dne 3636
intro 3637
intro 3638
intro 3639
gen 3640
gen 3641
gen 3642
gen 3643
gen 3644
gen 3645
gen 3646
mp 973 3412 3647
intro 3648
imp 677 636
imp 597 3650
all 3651
+ 225 17
+ 3653 1
= 3654 5
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 3652 3659
imp 3660 89
imp 3661 89
imp 597 3662
imp 3663 89
imp 3664 89
all 3665
+ 362 112
+ 3667 1
= 3668 5
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 639 3673
imp 3674 89
imp 3675 89
imp 597 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
spec 649 113 1243
spec 3681 5 3682
imp 948 292
imp 500 3684
all 3685
all 3686
imp 3687 89
imp 571 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 915 868
imp 900 3697
all 3698
all 3699
imp 3700 89
all 3701
= 1612 5
imp 3703 89
all 3704
imp 3705 89
= 8 225
imp 3707 89
all 3708
imp 3709 89
imp 3710 636
imp 597 3711
all 3712
+ 362 1
= 3714 5
imp 3715 89
all 3716
imp 3717 89
imp 948 868
imp 500 3719
all 3720
all 3721
imp 3722 89
all 3723
imp 3724 89
imp 3718 3725
imp 3713 3726
imp 597 3727
+ 449 1
= 3729 5
imp 3730 89
all 3731
imp 3732 89
imp 2920 868
imp 805 3734
all 3735
all 3736
imp 3737 89
all 3738
imp 3739 89
imp 3733 3740
imp 639 3741
imp 597 3742
all 3743
+ 501 1
= 3745 5
imp 3746 89
all 3747
imp 3748 89
= 2595 813
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
imp 811 3754
imp 3755 89
imp 3756 868
imp 805 3757
all 3758
all 3759
imp 3760 89
all 3761
imp 3762 89
imp 3749 3763
imp 639 3764
imp 597 3765
all 3766
all 3767
spec 881 127 1243
spec 3768 112 3769
spec 3744 17 3770
spec 3728 1 3771
mp 597 3772 1243
mp 3652 3773 1243
= 1612 3653
imp 3775 89
all 3776
imp 3777 89
= 3714 3667
imp 3779 89
all 3780
imp 3781 89
imp 3672 3718
imp 3782 3783
= 3729 17
imp 3785 89
all 3786
imp 3787 89
imp 108 3733
imp 3788 3789
all 3790
+ 127 5
spec 125 127 1243
spec 3791 3792 3793
spec 3784 1 3794
= 3792 3792
spec 3776 5 1243
refl 3792
law 3798
mp 3796 3797 3799
intro 3800
mp 3778 3795 3801
mp 3658 3802 1243
mp 3706 3774 3803
* 444 5
s 3805
= 1422 3806
imp 3807 89
all 3808
imp 3809 89
* 1 3806
+ 3811 225
= 17 3812
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
imp 3810 3817
imp 3818 89
imp 2920 292
imp 2755 3820
all 3821
all 3822
imp 3823 89
imp 3819 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
* 226 112
s 3833
= 224 3834
imp 3835 89
all 3836
imp 3837 89
* 1 3834
+ 3839 127
= 5 3840
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
imp 3838 3845
imp 3846 89
= 127 2462
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 2460 3852
imp 3853 89
= 112 2462
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
imp 2460 3859
imp 3860 89
imp 3854 3861
imp 500 3862
all 3863
all 3864
imp 3865 89
imp 3847 3866
imp 3867 89
imp 3868 89
all 3869
imp 3710 725
imp 597 3871
all 3872
= 8 362
imp 3874 89
all 3875
imp 3876 89
imp 3877 791
imp 597 3878
all 3879
* 444 127
s 3881
= 169 3882
imp 3883 89
all 3884
imp 3885 89
* 1 3882
+ 3887 17
= 5 3888
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
imp 3886 3893
imp 3894 89
= 225 813
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
imp 811 3900
imp 3901 89
imp 3902 827
imp 2755 3903
all 3904
all 3905
imp 3906 89
imp 3895 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 632 3912
imp 3880 3913
imp 787 3914
imp 632 681
imp 597 3916
all 3917
= 5 3479
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
imp 3477 3923
imp 3924 89
= 362 908
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
imp 906 3930
imp 3931 89
= 112 908
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
imp 906 3937
imp 3938 89
imp 3932 3939
imp 805 3940
all 3941
all 3942
imp 3943 89
imp 3925 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 677 3949
imp 3918 3950
imp 673 3951
all 3952
spec 843 1 1243
spec 842 5 3954
spec 3953 112 3955
spec 3915 17 3956
mp 593 3957 1243
mp 3873 3958 1243
= 3668 17
imp 3960 89
all 3961
imp 3962 89
= 113 3667
imp 3964 89
all 3965
imp 3966 89
+ 449 127
= 128 3968
imp 3969 89
all 3970
imp 3971 89
+ 3968 1
= 3973 5
imp 3974 89
all 3975
imp 3976 89
imp 3977 853
imp 3972 3978
= 1612 17
imp 3980 89
all 3981
imp 3982 89
imp 108 3706
imp 3983 3984
all 3985
spec 125 17 1243
spec 3986 3653 3987
spec 3979 5 3988
+ 17 225
= 3990 3653
spec 3965 225 1243
+ 1 112
= 113 3993
spec 15 17 1243
spec 3994 225 3995
mp 3991 3992 3996
intro 3997
mp 3967 3989 3998
mp 3963 3999 1243
mp 117 3959 4000
* 2379 5
s 4002
= 1440 4003
imp 4004 89
all 4005
imp 4006 89
* 1 4003
+ 4008 362
= 17 4009
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
imp 4007 4014
imp 4015 89
= 169 939
imp 4017 89
all 4018
imp 4019 89
imp 2943 292
imp 4020 4021
all 4022
all 4023
imp 4024 89
imp 4016 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
spec 4031 1 1243
imp 948 3861
imp 500 4035
all 4036
all 4037
imp 4038 89
imp 3847 4039
imp 4040 89
spec 3827 17 1243
mp 3847 1243 1243
= 386 501
imp 4044 89
all 4045
imp 4046 89
= 225 2837
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
imp 2835 4052
imp 4053 89
= 127 2837
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
imp 2835 4059
imp 4060 89
imp 4054 4061
imp 4047 4062
= 225 908
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
imp 906 4068
imp 4069 89
imp 3932 4070
imp 4020 4071
all 4072
spec 4073 5 1243
spec 4063 1 4074
mp 500 4075 1243
* 246 939
s 4077
= 7 4078
imp 4079 89
all 4080
imp 4081 89
* 1 4078
+ 4083 5
= 2543 4084
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
imp 4082 4089
imp 4090 89
imp 4091 4054
imp 4047 4092
imp 2943 3932
imp 4020 4094
all 4095
spec 4096 5 1243
spec 4093 1 4097
mp 500 4098 1243
mp 948 4099 1243
mp 3854 4076 4100
intro 4101
intro 4102
gen 4103
gen 4104
mp 4038 4043 4105
intro 4106
mp 4041 4042 4107
intro 4108
mp 3829 4034 4109
intro 4110
intro 4111
mp 3865 1243 1243
intro 4113
intro 4114
mp 3867 1243 4115
intro 4116
dne 4117
mp 3865 4112 4118
intro 4119
intro 4043
intro 4121
mp 3867 1243 4122
intro 4123
dne 4124
mp 3847 4120 4125
intro 4126
mp 3868 4127 1243
mp 4033 1243 4128
intro 4129
gen 4130
mp 3870 4001 4131
intro 4132
dne 4133
mp 3832 1243 4134
intro 4135
gen 4136
mp 3702 3804 4137
intro 4138
dne 4139
intro 4140
mp 3658 1243 1243
intro 4142
intro 4143
mp 3660 1243 4144
intro 4145
dne 4146
mp 3658 4141 4147
intro 4148
mp 3652 1243 1243
intro 4150
intro 4151
mp 3660 1243 4152
intro 4153
dne 4154
mp 3652 4149 4155
intro 4156
mp 3661 1243 1243
intro 4158
intro 4159
mp 3663 1243 4160
intro 4161
dne 4162
mp 3661 4157 4163
intro 4164
mp 597 1243 1243
intro 4166
intro 4167
mp 3663 1243 4168
intro 4169
dne 4170
mp 597 4165 4171
intro 4172
mp 3664 4173 1243
mp 3696 1243 4174
intro 4175
gen 4176
mp 3666 3683 4177
intro 4178
dne 4179
gen 4180
gen 4181
gen 4182
gen 4183
mp 932 3649 4184
intro 4185
imp 915 3861
imp 1466 4187
all 4188
all 4189
imp 4190 89
all 4191
imp 4192 89
imp 632 4193
all 4194
= 25 17
imp 4196 89
all 4197
imp 4198 89
spec 4194 5 1243
spec 92 5 1243
mp 4199 4200 4201
intro 4202
= 169 223
imp 4204 89
all 4205
imp 4206 89
imp 4207 4187
all 4208
all 4209
imp 4210 89
all 4211
imp 4212 89
imp 732 4213
imp 4194 4214
all 4215
imp 361 869
all 4217
all 4218
imp 4219 89
all 4220
imp 4221 89
imp 2340 4222
ind 4194
= 0 285
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
imp 283 4229
imp 4230 89
imp 2469 4231
imp 361 4232
all 4233
all 4234
spec 4220 0 1243
mp 4235 4236 2366
intro 4237
intro 4238
mp 4223 4224 4239
mp 632 1243 1243
= 169 226
imp 4242 89
all 4243
imp 4244 89
imp 948 827
imp 4245 4246
all 4247
all 4248
imp 4249 89
all 4250
imp 4251 89
imp 2844 89
all 4253
imp 915 89
all 4255
imp 4256 89
= 939 285
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
imp 283 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
all 4267
spec 442 225 1243
spec 4268 127 4269
spec 4257 5 4270
imp 2920 3939
imp 448 4272
all 4273
all 4274
imp 4275 89
all 4276
imp 4277 89
* 223 225
s 4279
= 169 4280
imp 4281 89
all 4282
imp 4283 89
* 1 4280
+ 4285 17
= 5 4286
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
imp 4284 4291
imp 4292 89
imp 4070 3939
imp 900 4294
all 4295
all 4296
imp 4297 89
imp 4293 4298
imp 4299 89
imp 4300 89
all 4301
= 415 225
imp 4303 89
all 4304
imp 4305 89
= 59 362
imp 4307 89
all 4308
imp 4309 89
imp 3710 4310
imp 597 4311
all 4312
* 226 362
s 4314
= 169 4315
imp 4316 89
all 4317
imp 4318 89
* 1 4315
+ 4320 17
= 5 4321
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
imp 4319 4326
imp 4327 89
= 362 941
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
imp 938 4333
imp 4334 89
= 112 941
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
imp 938 4340
imp 4341 89
imp 4335 4342
imp 500 4343
all 4344
all 4345
imp 4346 89
imp 4328 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 3710 4352
imp 4313 4353
imp 4306 4354
= 415 362
imp 4356 89
all 4357
imp 4358 89
= 59 449
imp 4360 89
all 4361
imp 4362 89
imp 632 4363
imp 597 4364
all 4365
= 5 3451
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
imp 3450 4371
imp 4372 89
= 449 2913
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
imp 2911 4378
imp 4379 89
= 112 2913
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
imp 2911 4385
imp 4386 89
imp 4380 4387
imp 805 4388
all 4389
all 4390
imp 4391 89
imp 4373 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 3877 4397
imp 4366 4398
imp 4359 4399
all 4400
= 501 813
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
imp 811 4406
imp 4407 89
imp 4408 827
imp 805 4409
all 4410
all 4411
imp 4412 89
imp 801 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 632 4418
imp 794 4419
imp 787 4420
all 4421
all 4422
spec 843 5 1243
spec 4423 112 4424
spec 4401 17 4425
spec 4355 1 4426
mp 673 4427 1243
= 8 449
imp 4429 89
all 4430
imp 4431 89
imp 4432 4310
imp 597 4433
spec 4434 1 1243
mp 597 4435 1243
= 128 362
imp 4437 89
all 4438
imp 4439 89
= 25 225
imp 4441 89
all 4442
imp 4443 89
imp 3706 108
imp 4444 4445
spec 125 1 1243
spec 124 112 4447
spec 4446 225 4448
mp 677 4449 1243
mp 4440 4450 1243
mp 3877 4436 4451
intro 4452
intro 4453
gen 4454
mp 684 4428 4455
= 3729 127
imp 4457 89
all 4458
imp 4459 89
imp 3749 108
imp 3062 4461
spec 124 362 4447
spec 4462 112 4463
* 223 449
s 4465
= 7 4466
imp 4467 89
all 4468
imp 4469 89
* 1 4466
+ 4471 5
= 501 4472
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
imp 4470 4477
imp 4478 89
= 8 501
imp 4480 89
all 4481
imp 4482 89
imp 4479 4483
= 8 939
imp 4485 89
all 4486
imp 4487 89
imp 948 4488
all 4489
= 8 2543
imp 4491 89
all 4492
imp 4493 89
imp 3439 4494
all 4495
all 4496
spec 848 362 1243
spec 4497 225 4498
spec 4490 17 4499
spec 4484 1 4500
mp 2844 4501 1243
mp 4432 4464 4502
mp 4460 4503 1243
mp 677 4456 4504
imp 2943 4342
imp 2383 4506
all 4507
all 4508
imp 4509 89
all 4510
imp 4511 89
spec 4510 1 1243
= 5 225
imp 4514 89
= 386 449
imp 4516 89
all 4517
imp 4518 89
= 362 3577
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
imp 3576 4524
imp 4525 89
= 127 3577
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
imp 3576 4531
imp 4532 89
imp 4526 4533
imp 4519 4534
= 225 2913
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
imp 2911 4540
imp 4541 89
imp 4380 4542
imp 2755 4543
all 4544
spec 4545 5 1243
spec 4535 1 4546
mp 900 4547 1243
* 246 2543
s 4549
= 7 4550
imp 4551 89
all 4552
imp 4553 89
* 1 4550
+ 4555 5
= 2595 4556
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
imp 4554 4561
imp 4562 89
imp 4563 4526
imp 4519 4564
imp 2967 4380
imp 2755 4566
all 4567
spec 4568 5 1243
spec 4565 1 4569
mp 900 4570 1243
mp 2920 4571 1243
mp 4070 4548 4572
intro 4573
= 25 362
imp 4575 89
all 4576
imp 4577 89
spec 3066 225 3067
spec 3073 225 3074
mp 448 4580 1243
mp 4578 4579 4581
mp 4515 4582 1243
mp 900 4574 4583
mp 3939 1243 4584
intro 4585
* 6 501
s 4587
= 169 4588
imp 4589 89
all 4590
imp 4591 89
* 1 4588
+ 4593 17
= 127 4594
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
imp 4592 4599
imp 4600 89
subst 3100 5 225 1243 3102
* 444 939
s 4603
= 7 4604
imp 4605 89
all 4606
imp 4607 89
* 1 4604
+ 4609 5
= 2543 4610
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
imp 4608 4615
imp 4616 89
* 2379 501
s 4618
= 7 4619
imp 4620 89
all 4621
imp 4622 89
* 1 4619
+ 4624 5
= 127 4625
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 4623 4630
imp 4631 89
= 224 4604
imp 4633 89
all 4634
imp 4635 89
+ 4609 127
= 2543 4637
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
imp 4636 4642
imp 4643 89
* 2379 2543
s 4645
= 1422 4646
imp 4647 89
all 4648
imp 4649 89
* 1 4646
+ 4651 225
= 2595 4652
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
imp 4650 4657
imp 4658 89
= 7 4646
imp 4660 89
all 4661
imp 4662 89
+ 4651 5
= 2595 4664
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
imp 4663 4669
imp 4670 89
= 127 1
imp 4671 4672
imp 4659 4673
* 2418 2595
s 4675
= 169 4676
imp 4677 89
all 4678
imp 4679 89
* 1 4676
+ 4681 17
= 2900 4682
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
imp 4680 4687
imp 4688 89
= 7 4676
imp 4690 89
all 4691
imp 4692 89
+ 4681 5
= 2900 4694
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
imp 4693 4699
imp 4700 89
imp 4701 104
imp 4689 4702
all 4703
* 246 2900
s 4705
= 169 4706
imp 4707 89
all 4708
imp 4709 89
* 1 4706
+ 4711 17
= 2998 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
imp 4710 4717
imp 4718 89
= 7 4706
imp 4720 89
all 4721
imp 4722 89
+ 4711 5
= 2998 4724
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
imp 4723 4729
imp 4730 89
imp 4731 104
imp 4719 4732
all 4733
all 4734
= 3019 314
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
imp 312 4740
imp 4741 89
= 3019 326
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
imp 325 4747
imp 4748 89
imp 4749 104
imp 4742 4750
all 4751
all 4752
all 4753
spec 339 939 1243
spec 4754 501 4755
spec 4735 225 4756
spec 4704 112 4757
spec 4674 1 4758
mp 4644 4759 1243
mp 4617 4760 1243
subst 4632 112 1 4761 1243
intro 4762
* 6 2543
s 4764
= 169 4765
imp 4766 89
all 4767
imp 4768 89
* 1 4765
+ 4770 17
= 2595 4771
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
imp 4769 4776
imp 4777 89
= 1 362
refl 225
law 4780
subst 4779 225 5 4602 4781
subst 4778 5 225 4782 1243
mp 4617 4763 4783
subst 4601 225 5 4602 4784
mp 3939 1243 4785
intro 4786
mp 4515 4586 4787
intro 4788
dne 4789
intro 4790
intro 4791
gen 4792
gen 4793
mp 4275 4513 4794
intro 4795
intro 4796
mp 4297 1243 1243
intro 4798
intro 4799
mp 4299 1243 4800
intro 4801
dne 4802
mp 4297 4797 4803
intro 4804
mp 4293 1243 1243
intro 4806
intro 4807
mp 4299 1243 4808
intro 4809
dne 4810
mp 4293 4805 4811
intro 4812
mp 4300 4813 1243
mp 4512 1243 4814
intro 4815
gen 4816
mp 4302 4505 4817
intro 4818
dne 4819
mp 4278 1243 4820
intro 4821
gen 4822
mp 4254 4271 4823
intro 4824
dne 4825
mp 4252 1243 4826
intro 4827
gen 4828
mp 4192 4241 4829
intro 4830
dne 4831
intro 4832
imp 186 108
imp 1781 4834
spec 124 193 4447
spec 4835 17 4836
spec 102 1 1243
mp 102 4837 4838
mp 732 4839 1243
mp 632 4833 4840
intro 4841
intro 4842
gen 4843
mp 4216 4240 4844
mp 4195 4203 4845
intro 4846
intro 4847
intro 4848
gen 4849
gen 4850
gen 4851
gen 4852
mp 882 4186 4853
intro 4854
mp 289 1243 1243
intro 4856
intro 4857
mp 291 1243 4858
intro 4859
dne 4860
+ 5 284
= 4862 127
spec 4442 284 1243
* 5 308
+ 17 4865
= 4866 1
= 1 225
refl 127
law 4869
subst 4868 127 285 1243 4870
= 25 42
spec 15 5 1243
spec 4872 284 4873
subst 4867 285 127 4871 4874
mp 4863 4864 4875
intro 4876
mp 4444 1243 4877
intro 4878
gen 4879
mp 288 4861 4880
intro 4881
dne 4882
intro 4883
gen 4884
gen 4885
gen 4886
gen 4887
mp 849 4855 4888
intro 4889
* 6 225
s 4891
* 4892 1
* 4280 17
s 4894
= 4893 4895
imp 4896 89
all 4897
imp 4898 89
imp 1520 4899
all 4900
imp 4901 89
all 4902
imp 204 681
imp 597 4904
all 4905
* 6 362
s 4907
* 4908 1
* 2831 17
s 4910
= 4909 4911
imp 4912 89
all 4913
imp 4914 89
imp 732 4915
all 4916
imp 4917 89
all 4918
imp 4919 89
imp 4906 4920
imp 673 4921
spec 749 17 1243
spec 4922 5 4923
mp 787 4924 1243
mp 794 4925 1243
= 386 4280
imp 4927 89
all 4928
imp 4929 89
+ 4285 112
= 5 4931
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
imp 4930 4936
imp 4937 89
imp 915 3939
imp 900 4939
all 4940
all 4941
imp 4942 89
imp 4938 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
* 308 5
s 4949
* 307 225
+ 4951 17
* 4950 4952
+ 225 4953
= 4954 314
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
imp 312 4959
imp 4960 89
* 4315 112
s 4962
* 4314 449
+ 4964 127
* 4963 4965
+ 449 4966
= 4967 813
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
imp 811 4972
imp 4973 89
imp 820 4974
imp 805 4975
all 4976
all 4977
imp 4978 89
imp 4961 4979
imp 4980 89
s 293
* 278 127
+ 4983 5
* 4982 4984
+ 127 4985
spec 4946 4986 1243
= 25 307
imp 4988 89
all 4989
imp 4990 89
imp 121 3072
spec 175 5 1243
spec 4992 278 4993
= 128 307
imp 4995 89
all 4996
imp 4997 89
= 25 127
imp 4999 89
all 5000
imp 5001 89
= 113 225
imp 5003 89
all 5004
imp 5005 89
imp 3706 121
imp 5006 5007
= 128 17
imp 5009 89
all 5010
imp 5011 89
imp 108 853
imp 5012 5013
all 5014
spec 125 5 1243
spec 5015 112 5016
spec 5008 278 5017
mp 5002 5018 1243
+ 2712 1
= 5020 307
imp 5021 89
all 5022
imp 5023 89
= 128 2712
imp 5025 89
all 5026
imp 5027 89
* 51 225
= 1612 5029
imp 5030 89
all 5031
imp 5032 89
+ 5029 1
= 5034 5
imp 5035 89
all 5036
imp 5037 89
imp 5038 3706
imp 5033 5039
= 3714 17
imp 5041 89
all 5042
imp 5043 89
imp 108 3718
imp 5044 5045
all 5046
spec 125 112 1243
spec 5047 2689 5048
spec 5040 278 5049
= 112 2689
imp 4672 3706
spec 110 112 1243
spec 5052 2689 5053
= 1 2712
spec 56 112 1243
refl 2689
law 5057
subst 5055 2689 112 5056 5058
mp 5051 5054 5059
mp 5028 5050 5060
= 128 127
imp 5062 89
all 5063
imp 5064 89
= 415 246
imp 5066 89
all 5067
imp 5068 89
= 415 223
imp 5070 89
all 5071
imp 5072 89
= 5034 231
imp 5074 89
all 5075
imp 5076 89
imp 3706 5077
imp 5073 5078
= 415 226
imp 5080 89
all 5081
imp 5082 89
+ 2727 1
= 5084 521
imp 5085 89
all 5086
imp 5087 89
imp 108 5088
imp 5083 5089
all 5090
= 5084 148
imp 5092 89
all 5093
imp 5094 89
imp 108 5095
imp 787 5096
all 5097
all 5098
spec 157 51 1243
spec 5099 168 5100
spec 5091 112 5101
spec 5079 112 5102
spec 419 17 1243
mp 5069 5103 5104
spec 92 112 1243
mp 5065 5105 5106
mp 5024 5061 5107
mp 4998 5019 5108
mp 4991 4994 5109
mp 312 1243 5110
* 1 4984
+ 5112 127
* 5113 279
+ 5114 5
= 4986 5115
spec 4956 5113 1243
s 764
* 5118 4952
+ 225 5119
* 1 4952
+ 5121 225
* 5122 308
+ 5123 17
= 5120 5124
* 4280 1
s 5126
* 4279 362
+ 5128 5
* 5127 5129
+ 362 5130
* 1 5129
+ 5132 362
* 5133 4280
+ 5134 5
= 5131 5135
all 5136
* 4315 1
s 5138
* 4314 17
+ 5140 5
* 5139 5141
+ 17 5142
* 1 5141
+ 5144 17
* 5145 4315
+ 5146 5
= 5143 5147
all 5148
all 5149
spec 762 278 1243
spec 5150 127 5151
spec 5137 5 5152
spec 5125 1 5153
mp 5116 5117 5154
intro 5155
mp 4958 5111 5156
intro 5157
mp 4961 1243 5158
* 807 1
= 5160 4966
imp 5161 89
all 5162
imp 5163 89
* 3414 1
= 5165 5
imp 5166 89
all 5167
imp 5168 89
+ 501 5
= 5170 3451
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
imp 3450 5175
imp 5176 89
imp 5169 5177
imp 3458 5178
+ 5128 112
* 4895 5180
= 169 3460
imp 5182 89
all 5183
imp 5184 89
+ 3465 17
= 939 5186
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
imp 5185 5191
imp 5192 89
* 3460 1
= 5194 5
imp 5195 89
all 5196
imp 5197 89
+ 939 5
= 5199 5186
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
imp 5185 5204
imp 5205 89
imp 5198 5206
imp 5193 5207
all 5208
= 169 4078
imp 5210 89
all 5211
imp 5212 89
+ 4083 17
= 2543 5214
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 5213 5219
imp 5220 89
* 4078 1
= 5222 5
imp 5223 89
all 5224
imp 5225 89
+ 2543 5
= 5227 5214
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
imp 5213 5232
imp 5233 89
imp 5226 5234
imp 5221 5235
all 5236
all 5237
= 2595 314
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
imp 312 5243
imp 5244 89
+ 2595 5
= 5246 314
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
imp 312 5251
imp 5252 89
imp 768 5253
imp 5245 5254
all 5255
all 5256
all 5257
spec 782 362 1243
spec 5258 225 5259
spec 5238 5 5260
spec 5209 1 5261
spec 5179 5181 5262
mp 820 5263 1243
= 5160 4963
imp 5265 89
all 5266
imp 5267 89
* 444 449
s 5269
* 5270 127
s 5271
= 5165 5272
imp 5273 89
all 5274
imp 5275 89
* 5272 5
= 5165 5277
imp 5278 89
all 5279
imp 5280 89
imp 5276 5281
= 5194 17
imp 5283 89
all 5284
imp 5285 89
= 5194 69
imp 5287 89
all 5288
imp 5289 89
imp 5286 5290
all 5291
spec 617 4892 1243
spec 5292 4895 5293
spec 5282 5180 5294
= 7 362
imp 5296 89
all 5297
imp 5298 89
* 6 449
s 5300
* 5301 1
= 5302 5272
imp 5303 89
all 5304
imp 5305 89
imp 5299 5306
spec 5307 5 1243
mp 805 5308 1243
mp 5268 5295 5309
mp 5164 5264 5310
intro 5311
intro 5312
gen 5313
gen 5314
mp 4978 5159 5315
intro 5316
mp 4981 4987 5317
intro 5318
mp 4948 1243 5319
intro 5320
gen 5321
mp 4903 4926 5322
intro 5323
dne 5324
intro 5325
intro 5326
intro 5327
gen 5328
gen 5329
gen 5330
gen 5331
mp 844 4890 5332
intro 5333
mp 312 1243 1243
intro 5335
intro 5336
mp 320 1243 5337
intro 5338
dne 5339
mp 312 1243 5340
mp 318 1243 1243
intro 5342
intro 5343
mp 320 1243 5344
intro 5345
dne 5346
+ 362 17
= 5348 4931
imp 5349 89
all 5350
imp 5351 89
= 5126 17
imp 5353 89
all 5354
+ 449 112
+ 4320 127
= 5356 5357
imp 5358 89
all 5359
imp 5360 89
* 8 4280
+ 5362 112
= 5348 5363
spec 5359 8 1243
* 18 4315
+ 5366 127
= 3993 5367
* 5 4280
+ 5369 112
= 1 449
refl 362
law 5372
subst 5371 362 5370 1243 5373
* 17 4315
+ 5375 127
+ 5376 1
= 5377 5367
= 1 112
* 4315 5
= 1 5380
refl 5126
law 5382
subst 5381 5126 17 1243 5383
refl 17
law 5385
subst 5379 17 5126 5384 5386
+ 5376 5380
= 5388 1
* 127 225
* 1 5390
* 1 225
* 5 5390
+ 1020 112
+ 5393 5394
+ 5 5395
+ 5392 5396
+ 5391 5397
+ 1 5398
= 1 5367
= 5367 1
+ 5393 1020
+ 5 5402
+ 5392 5403
+ 5391 5404
+ 1 5405
+ 5406 112
* 225 362
* 5 5408
* 17 5408
* 17 362
+ 5410 5411
+ 17 5412
+ 363 5413
+ 5409 5414
+ 5 5415
+ 5416 127
= 5417 1
+ 5405 112
+ 1 5419
+ 5415 127
+ 5 5421
= 5422 8
= 5421 1
+ 5404 112
+ 5391 5425
+ 5414 127
+ 5409 5427
+ 5409 1
= 5428 5429
= 5427 1
+ 5403 112
+ 5392 5432
+ 5413 127
+ 363 5434
+ 363 1
= 5435 5436
= 5434 1
+ 5402 112
+ 5 5439
+ 5412 127
+ 17 5441
= 5442 25
+ 5412 1
+ 5411 1
+ 5410 5445
= 5444 5446
* 362 449
* 112 5448
+ 5449 5
+ 5450 1
+ 5449 8
= 5451 5452
all 5453
spec 23 5393 1243
spec 5454 1020 5455
spec 5447 112 5456
refl 5440
law 5458
subst 5443 5439 5395 5457 5459
+ 5413 1
+ 17 5444
= 5461 5462
+ 112 8
= 159 5464
all 5465
spec 23 5 1243
spec 5466 5402 5467
spec 5463 112 5468
subst 5438 5440 5396 5460 5469
refl 5433
law 5471
subst 5437 5432 5396 5470 5472
+ 5414 1
+ 363 5461
= 5474 5475
* 17 449
+ 5477 5
+ 5478 1
+ 5477 8
= 5479 5480
all 5481
spec 23 5392 1243
spec 5482 5403 5483
spec 5476 112 5484
subst 5431 5433 5397 5473 5485
refl 5426
law 5487
subst 5430 5425 5397 5486 5488
+ 5415 1
+ 5409 5474
= 5490 5491
* 17 5448
+ 5493 5
+ 5494 1
+ 5493 8
= 5495 5496
all 5497
spec 23 5391 1243
spec 5498 5404 5499
spec 5492 112 5500
subst 5424 5426 5398 5489 5501
refl 5420
law 5503
subst 5423 5419 5398 5502 5504
+ 5416 1
+ 5 5490
= 5506 5507
spec 23 1 1243
spec 22 5405 5509
spec 5508 112 5510
subst 5418 5420 5399 5505 5511
+ 1 127
= 5367 5513
= 5366 1
+ 5390 225
+ 51 5516
* 13 5517
+ 5 17
+ 5408 362
+ 51 5520
* 5519 5521
= 5522 1
+ 5391 5392
+ 1 5524
+ 5525 5403
+ 5409 363
+ 5 5527
+ 5528 5413
= 5529 1
+ 5524 5403
+ 1 5531
+ 5527 5413
+ 5 5533
= 5534 8
+ 5527 1
+ 5409 5436
= 5536 5537
spec 5498 5392 5499
spec 5538 5403 5539
refl 5532
law 5541
subst 5535 5531 5405 5540 5542
+ 5528 1
+ 5 5536
= 5544 5545
spec 22 5524 5509
spec 5546 5403 5547
subst 5530 5532 5406 5543 5548
* 1 5517
* 5 5517
+ 5550 5551
* 5 5521
* 17 5521
+ 5553 5554
= 5555 1
+ 5525 5551
+ 5528 5554
= 5558 5544
= 5554 1
* 5 5516
+ 1862 5561
* 17 51
* 17 5520
+ 5563 5564
= 5565 1
+ 5 5561
+ 17 5564
= 5568 25
+ 5408 1
* 17 5570
+ 5410 70
= 5571 5572
* 112 8
+ 148 606
= 5574 5575
all 5576
spec 74 5 1243
spec 5577 5390 5578
spec 5573 225 5579
refl 5567
law 5581
subst 5569 5561 5402 5580 5582
+ 1 5564
= 5565 5584
spec 53 5 1243
refl 5562
law 5587
subst 5585 1862 5 5586 5588
subst 5566 5567 5403 5583 5589
* 17 415
+ 5563 70
= 5591 5592
spec 5577 51 5578
spec 5593 5516 5594
subst 5560 5562 5403 5590 5595
refl 5557
law 5597
subst 5559 5551 5403 5596 5598
+ 1 5554
= 5555 5600
= 5553 1
* 1 5516
+ 52 5603
* 5 5520
+ 1862 5605
= 5606 1
+ 1 5603
+ 5 5605
= 5609 8
* 5 5570
+ 5409 59
= 5611 5612
spec 73 5390 1873
spec 5613 225 5614
refl 5608
law 5616
subst 5610 5603 5524 5615 5617
+ 1 5605
= 5606 5619
refl 5604
law 5621
subst 5620 52 1 1866 5622
subst 5607 5608 5525 5618 5623
spec 1872 5516 1874
subst 5602 5604 5525 5624 5625
refl 5552
law 5627
subst 5601 5550 5525 5626 5628
subst 5556 5557 5526 5599 5629
* 5519 1
+ 59 70
= 5631 5632
spec 80 1 1243
spec 79 5 5634
spec 5633 5517 5635
subst 5523 5552 5526 5630 5636
subst 5523 5526 5406 5549 5637
* 13 4280
* 5519 4315
= 5640 5631
= 4315 1
+ 5516 51
+ 5520 51
= 5644 1
+ 51 225
+ 5390 5646
+ 5408 415
+ 51 5570
= 5648 5649
+ 5448 8
+ 5448 1
+ 5 5652
= 5651 5653
all 5654
spec 34 5390 1243
spec 5655 51 5656
spec 5650 225 5657
+ 225 51
+ 5390 5659
+ 362 51
+ 5408 5661
= 5662 5570
+ 1 362
= 3714 5664
spec 15 225 1243
spec 5665 51 5666
refl 5660
law 5668
subst 5663 5659 5646 5667 5669
+ 5520 1
+ 5408 3714
= 5671 5672
+ 5448 5
+ 5674 1
= 5675 5651
all 5676
spec 23 5390 1243
spec 5677 225 5678
spec 5673 51 5679
subst 5645 5660 5647 5670 5680
subst 5645 5647 5517 5658 5681
s 5516
= 1 5644
+ 5516 0
s 5685
+ 5520 0
s 5687
= 5688 193
add0 5516
law 5690
refl 5686
law 5692
subst 5689 5685 5516 5691 5693
addS 5516 0
law 5695
subst 5645 5686 5683 5694 5696
refl 5643
law 5698
subst 5684 5643 5683 5697 5699
= 4315 193
= 4314 1
+ 51 127
* 5703 225
* 5646 362
= 5705 1
+ 225 5390
spec 5665 5390 5666
+ 5029 5390
* 51 362
+ 5710 5408
+ 1 5408
= 5711 5712
spec 56 225 1243
refl 5709
law 5715
subst 5713 5029 225 5714 5716
* 5646 1
* 225 1
+ 55 5719
= 5718 5720
spec 1916 127 1917
spec 5721 225 5722
subst 5706 5709 5707 5717 5723
subst 5706 5707 5516 5708 5724
* 1 362
= 4314 5726
= 226 1
+ 127 51
+ 1 225
= 1612 5730
spec 15 127 1243
spec 5731 51 5732
= 1 5659
= 5659 1
+ 127 0
s 5736
+ 225 0
s 5738
= 5739 193
add0 127
law 5741
refl 5737
law 5743
subst 5740 5736 127 5742 5744
addS 127 0
law 5746
subst 5735 5737 223 5745 5747
refl 5729
law 5749
subst 5734 5729 223 5748 5750
subst 5728 5729 5703 5733 5751
refl 4279
law 5753
subst 5727 223 5703 5752 5754
subst 5702 5704 5516 5725 5755
refl 4280
law 5757
subst 5701 4279 5516 5756 5758
subst 5642 5683 5643 5700 5759
subst 5642 5643 5517 5682 5760
refl 5639
law 5762
subst 5641 4280 5517 5761 5763
= 5366 4320
spec 4872 1 4873
refl 5362
law 5767
subst 5765 8 13 5766 5768
subst 5515 5639 5518 5764 5769
subst 5515 5518 5406 5638 5770
refl 5363
law 5772
subst 5514 5362 5406 5771 5773
subst 5401 5407 5399 5512 5774
subst 5400 5363 5399 5775 5773
+ 5396 5525
+ 5411 127
+ 5410 5778
+ 17 5779
+ 5780 5528
= 5781 1
+ 5392 5395
+ 5391 5783
+ 1 5784
+ 5 5785
+ 363 5779
+ 5409 5787
+ 5 5788
+ 17 5789
= 5790 1
+ 5 5784
+ 1 5792
+ 17 5788
+ 5 5794
= 5795 8
= 5794 1
+ 5 5783
+ 5391 5798
+ 17 5787
+ 5409 5800
= 5801 5429
+ 17 5436
+ 363 25
= 5803 5804
+ 5 113
= 5464 5806
all 5807
spec 34 5 1243
spec 5808 5392 5809
spec 5805 5395 5810
refl 5799
law 5812
subst 5802 5798 5397 5811 5813
+ 17 5429
+ 5409 25
= 5815 5816
spec 5808 5391 5809
spec 5817 5783 5818
subst 5797 5799 5398 5814 5819
refl 5793
law 5821
subst 5796 5792 5398 5820 5822
spec 5808 1 5809
spec 32 5784 5824
subst 5791 5793 5399 5823 5825
+ 5395 5525
+ 5 5827
+ 5779 5528
+ 17 5829
= 5830 25
= 5829 1
+ 5392 5394
+ 5391 5833
+ 1 5834
+ 5393 5835
+ 363 5778
+ 5409 5837
+ 5 5838
+ 5410 5839
= 5840 1
+ 5393 5834
+ 1 5842
+ 5410 5838
+ 5 5844
= 5845 8
= 5844 1
+ 5393 5833
+ 5391 5848
+ 5410 5837
+ 5409 5850
= 5851 5429
+ 5410 5436
+ 5410 1
+ 363 5854
= 5853 5855
+ 5449 1
+ 5 5857
= 5452 5858
all 5859
spec 34 5393 1243
spec 5860 5392 5861
spec 5856 5394 5862
refl 5849
law 5864
subst 5852 5848 5783 5863 5865
+ 5410 5429
+ 5409 5854
= 5867 5868
spec 5860 5391 5861
spec 5869 5833 5870
subst 5847 5849 5784 5866 5871
refl 5843
law 5873
subst 5846 5842 5784 5872 5874
+ 5410 8
+ 5 5854
= 5876 5877
spec 5860 1 5861
spec 5878 5834 5879
subst 5841 5843 5785 5875 5880
+ 5394 5525
+ 5393 5882
+ 5778 5528
+ 5410 5884
= 5885 5854
= 5884 1
+ 5392 112
+ 5391 5888
+ 1 5889
+ 1020 5890
+ 363 127
+ 5409 5892
+ 5 5893
+ 5411 5894
= 5895 1
+ 1020 5889
+ 1 5897
+ 5411 5893
+ 5 5899
= 5900 8
= 5899 1
+ 1020 5888
+ 5391 5903
+ 5411 5892
+ 5409 5905
= 5906 5429
+ 5411 5436
+ 363 5445
= 5908 5909
* 112 449
+ 5911 8
+ 5911 1
+ 5 5913
= 5912 5914
all 5915
spec 34 1020 1243
spec 5916 5392 5917
spec 5910 112 5918
refl 5904
law 5920
subst 5907 5903 5833 5919 5921
+ 5411 5429
+ 5409 5445
= 5923 5924
spec 5916 5391 5917
spec 5925 5888 5926
subst 5902 5904 5834 5922 5927
refl 5898
law 5929
subst 5901 5897 5834 5928 5930
+ 5411 8
+ 5 5445
= 5932 5933
spec 5916 1 5917
spec 5934 5889 5935
subst 5896 5898 5835 5931 5936
+ 112 5525
+ 1020 5938
+ 127 5528
+ 5411 5940
= 5941 5445
= 5940 1
+ 112 5524
+ 1 5944
+ 127 5527
+ 5 5946
= 5947 8
= 5946 1
+ 112 5392
+ 5391 5950
+ 127 363
+ 5409 5952
= 5953 5429
= 128 5513
spec 15 112 1243
spec 5955 5392 5956
refl 5951
law 5958
subst 5954 5950 5888 5957 5959
+ 127 5429
+ 5409 128
= 5961 5962
+ 225 8
+ 5 1612
= 5964 5965
all 5966
spec 34 112 1243
spec 5967 5391 5968
spec 5963 5392 5969
subst 5949 5951 5889 5960 5970
refl 5945
law 5972
subst 5948 5944 5889 5971 5973
+ 127 8
+ 5 128
= 5975 5976
spec 5967 1 5968
spec 5977 5524 5978
subst 5943 5945 5890 5974 5979
refl 5939
law 5981
subst 5942 5938 5890 5980 5982
+ 5778 1
+ 5411 128
= 5984 5985
+ 5911 5
+ 5987 1
= 5988 5912
all 5989
spec 23 1020 1243
spec 5990 112 5991
spec 5986 5525 5992
subst 5887 5939 5891 5983 5993
subst 5887 5891 5835 5937 5994
refl 5883
law 5996
subst 5886 5882 5835 5995 5997
+ 5779 1
+ 5410 5984
= 5999 6000
spec 5454 5394 5455
spec 6001 5525 6002
subst 5832 5883 5836 5998 6003
subst 5832 5836 5785 5881 6004
refl 5828
law 6006
subst 5831 5827 5785 6005 6007
+ 5780 1
+ 17 5999
= 6009 6010
spec 5466 5395 5467
spec 6011 5525 6012
subst 5782 5828 5786 6008 6013
subst 5782 5786 5399 5826 6014
+ 5396 5126
+ 5780 5380
= 6017 6009
= 5380 1
* 5517 1
* 5521 5
= 6021 1
* 5516 1
+ 55 6023
* 5520 5
+ 343 6025
= 6026 1
+ 1 6023
+ 5 6025
= 6029 8
= 6025 1
* 5390 1
+ 6032 5719
* 5408 5
* 362 5
+ 6034 6035
= 6036 1
+ 5391 5719
+ 5409 6035
= 6039 5429
* 362 1
= 6041 5726
spec 66 225 1243
spec 6042 1 6043
refl 6038
law 6045
subst 6040 5719 5392 6044 6046
+ 1 6035
= 6036 6048
= 6034 1
* 127 5392
* 225 363
= 6052 1
* 1 127
* 6054 225
* 1020 1
* 5 5719
= 6056 6057
spec 86 1 1243
spec 85 127 6059
spec 6058 225 6060
* 127 1
* 6062 225
* 1480 362
= 6064 5726
= 5719 5392
spec 66 127 1243
spec 6066 1 6067
refl 6063
law 6069
subst 6065 6062 6054 6068 6070
= 1 6064
* 1480 1
* 225 59
= 6073 6074
* 6035 1
* 362 59
= 6076 6077
all 6078
spec 86 127 1243
spec 6079 1 6080
spec 6075 225 6081
subst 6072 6063 6051 6082 6070
subst 6053 6063 6055 6071 6083
subst 6053 6055 5391 6061 6084
* 127 5719
* 225 6035
= 6087 5719
refl 6086
law 6089
subst 6088 5719 5392 6044 6090
* 5408 1
* 225 6041
= 6092 6093
spec 6079 225 6080
spec 6094 1 6095
subst 6050 6086 6051 6091 6096
subst 6050 6051 5391 6085 6097
refl 6033
law 6099
subst 6049 6032 5391 6098 6100
subst 6037 6038 5524 6047 6101
* 5520 1
+ 6092 6041
= 6103 6104
* 5674 1
* 5448 1
+ 6107 59
= 6106 6108
all 6109
spec 80 5390 1243
spec 6110 225 6111
spec 6105 1 6112
subst 6031 6033 5524 6102 6113
refl 6028
law 6115
subst 6030 6023 5524 6114 6116
+ 1 6025
= 6026 6118
refl 6024
law 6120
subst 6119 55 1 1889 6121
subst 6027 6028 5525 6117 6122
* 5521 1
+ 55 6103
= 6124 6125
spec 1916 5516 1917
spec 6126 1 6127
subst 6022 6024 5525 6123 6128
= 5380 64
subst 6130 4280 5517 5761 5383
subst 6019 6020 5525 6129 6131
refl 6016
law 6133
subst 6018 5126 5525 6132 6134
+ 1 5380
= 5388 6136
= 5376 1
= 5376 5513
= 5375 1
= 5375 70
refl 5369
law 6142
subst 6141 4280 5517 5761 6143
subst 6140 5551 5403 5596 6144
refl 5370
law 6146
subst 6139 5369 5403 6145 6147
subst 6138 5432 5396 5470 6148
+ 5370 5126
refl 6150
law 6151
subst 6137 5370 5396 6149 6152
subst 5389 6016 5777 6135 6153
subst 5389 5777 5399 6015 6154
subst 5389 5399 5363 5776 6155
subst 5378 5126 17 5387 6156
subst 5368 5370 362 5374 6157
mp 5364 5365 6158
intro 6159
mp 5361 1243 6160
intro 6161
gen 6162
mp 5355 1243 6163
intro 6164
dne 6165
mp 5352 1243 6166
intro 6167
gen 6168
mp 317 5347 6169
intro 6170
dne 6171
mp 773 5341 6172
intro 6173
intro 6174
intro 6175
gen 6176
gen 6177
gen 6178
gen 6179
gen 6180
mp 783 5334 6181
intro 6182
* 127 112
+ 6184 17
* 883 6185
+ 112 6186
= 6187 1
* 1 2238
* 17 112
* 1 6190
* 17 1094
* 1 6192
+ 17 6190
+ 5 6194
+ 6193 6195
+ 6191 6196
+ 6189 6197
+ 64 6198
* 5 6185
+ 6200 112
* 6201 223
+ 6202 17
= 1 6203
= 6203 1
+ 6193 6194
+ 6191 6206
+ 6189 6207
+ 64 6208
+ 6209 5
* 5 17
* 5 2516
* 5 2097
* 112 1249
* 5 6214
+ 112 2097
+ 6215 6216
+ 6213 6217
+ 6212 6218
+ 6211 6219
+ 6220 17
= 6221 1
+ 6208 5
+ 64 6223
+ 6219 17
+ 6211 6225
+ 6211 1
= 6226 6227
= 6225 1
+ 6207 5
+ 6189 6230
+ 6218 17
+ 6212 6232
+ 6212 1
= 6233 6234
= 6232 1
+ 6206 5
+ 6191 6237
+ 6217 17
+ 6213 6239
+ 6213 1
= 6240 6241
= 6239 1
+ 6194 5
+ 6193 6244
+ 6216 17
+ 6215 6246
+ 6215 1
= 6247 6248
= 6246 1
+ 5 6190
+ 17 6251
+ 112 25
+ 17 113
= 6253 6254
all 5977
spec 34 17 1243
spec 6256 5 6257
spec 6255 6190 6258
+ 6190 5
+ 17 6260
+ 2097 17
+ 112 6262
= 6263 113
+ 2097 1
+ 1 2097
= 6265 6266
spec 15 6190 1243
spec 6267 5 6268
refl 6261
law 6270
subst 6264 6260 6251 6269 6271
+ 6216 1
+ 112 6265
= 6273 6274
+ 3792 1
= 6276 5975
all 6277
spec 23 17 1243
spec 6278 6190 6279
spec 6275 5 6280
subst 6250 6261 6252 6272 6281
subst 6250 6252 6195 6259 6282
refl 6245
law 6284
subst 6249 6244 6195 6283 6285
+ 6217 1
+ 6215 6273
= 6287 6288
* 225 225
* 127 6290
* 17 6291
+ 6292 5
+ 6293 1
+ 6292 8
= 6294 6295
all 6296
spec 23 6193 1243
spec 6297 6194 6298
spec 6289 5 6299
subst 6243 6245 6196 6286 6300
refl 6238
law 6302
subst 6242 6237 6196 6301 6303
+ 6218 1
+ 6213 6287
= 6305 6306
* 17 5390
+ 6308 5
+ 6309 1
+ 6308 8
= 6310 6311
all 6312
spec 23 6191 1243
spec 6313 6206 6314
spec 6307 5 6315
subst 6236 6238 6197 6304 6316
refl 6231
law 6318
subst 6235 6230 6197 6317 6319
+ 6219 1
+ 6212 6305
= 6321 6322
* 17 989
+ 6324 5
+ 6325 1
+ 6324 8
= 6326 6327
all 6328
spec 23 6189 1243
spec 6329 6207 6330
spec 6323 5 6331
subst 6229 6231 6198 6320 6332
refl 6224
law 6334
subst 6228 6223 6198 6333 6335
+ 6220 1
+ 6211 6321
= 6337 6338
+ 6260 1
+ 6190 8
= 6340 6341
all 6342
spec 23 64 1243
spec 6343 6208 6344
spec 6339 5 6345
subst 6222 6224 6199 6336 6346
= 6203 42
= 6202 1
+ 6191 17
+ 64 6350
+ 51 112
* 6351 6352
+ 6213 112
+ 6211 6354
* 6355 5703
= 6356 1
+ 64 6189
+ 6358 6207
+ 6211 6212
+ 6360 1
+ 6211 6234
= 6361 6362
spec 6343 6189 6344
spec 6363 6207 6364
* 64 6352
* 6350 6352
+ 6366 6367
* 6211 5703
* 6354 5703
+ 6369 6370
= 6371 1
+ 6358 6367
+ 6360 6370
= 6374 6361
= 6370 1
+ 6191 6193
+ 6377 6194
+ 6213 6215
+ 6379 1
+ 6213 6248
= 6380 6381
spec 6313 6193 6314
spec 6382 6194 6383
* 6191 6352
* 17 6352
+ 6385 6386
* 6213 5703
* 112 5703
+ 6388 6389
= 6390 1
+ 6377 6386
+ 6379 6389
= 6393 6380
= 6389 1
+ 5563 6190
* 112 51
+ 6397 2097
= 6398 6266
spec 53 17 1243
refl 6396
law 6401
subst 6399 5563 17 6400 6402
* 112 415
+ 6397 606
= 6404 6405
* 127 8
+ 1467 6062
= 6407 6408
all 6409
spec 74 17 1243
spec 6410 51 6411
spec 6406 112 6412
subst 6395 6396 6194 6403 6413
refl 6392
law 6415
subst 6394 6386 6194 6414 6416
+ 1 6389
= 6390 6418
= 6388 1
* 6191 51
* 6191 112
+ 6421 6422
* 6213 51
* 6213 127
+ 6424 6425
= 6426 1
+ 6191 6422
+ 6213 6425
= 6429 6241
= 6425 1
* 6190 112
* 1 6432
* 2097 127
* 5 6434
= 6435 59
* 2097 1
* 112 6062
= 6437 6438
* 1467 1
* 127 59
= 6440 6441
all 6442
spec 86 17 1243
spec 6443 112 6444
spec 6439 112 6445
refl 6433
law 6447
subst 6436 6432 6192 6446 6448
* 6213 1
* 5 6437
= 6450 6451
spec 85 6190 6059
spec 6452 112 6453
subst 6431 6433 6193 6449 6454
refl 6428
law 6456
subst 6430 6422 6193 6455 6457
+ 1 6425
= 6426 6459
spec 53 6191 1243
refl 6423
law 6462
subst 6460 6421 6191 6461 6463
subst 6427 6428 6377 6458 6464
* 6213 415
+ 6424 6450
= 6466 6467
* 6308 8
* 6308 5
* 6308 1
+ 6470 6471
= 6469 6472
all 6473
spec 74 6191 1243
spec 6474 51 6475
spec 6468 112 6476
subst 6420 6423 6377 6465 6477
refl 6387
law 6479
subst 6419 6385 6377 6478 6480
subst 6391 6392 6378 6417 6481
* 6354 1
+ 6450 606
= 6483 6484
* 6309 1
+ 6471 59
= 6486 6487
all 6488
spec 80 6191 1243
spec 6489 17 6490
spec 6485 6352 6491
subst 6376 6387 6378 6482 6492
subst 6376 6378 6207 6384 6493
refl 6373
law 6495
subst 6375 6367 6207 6494 6496
+ 1 6370
= 6371 6498
= 6369 1
* 64 51
* 64 112
+ 6501 6502
* 6211 51
* 6211 127
+ 6504 6505
= 6506 1
+ 64 6502
+ 6211 6505
= 6509 6227
* 6211 1
* 5 70
= 6511 6512
spec 85 5 6059
spec 6513 112 6514
refl 6508
law 6516
subst 6510 6502 6189 6515 6517
+ 1 6505
= 6506 6519
spec 53 64 1243
refl 6503
law 6522
subst 6520 6501 64 6521 6523
subst 6507 6508 6358 6518 6524
* 6211 415
+ 6504 6511
= 6526 6527
* 6190 8
* 6190 5
* 6190 1
+ 6530 6531
= 6529 6532
all 6533
spec 74 64 1243
spec 6534 51 6535
spec 6528 112 6536
subst 6500 6503 6358 6525 6537
refl 6368
law 6539
subst 6499 6366 6358 6538 6540
subst 6372 6373 6359 6497 6541
* 6355 1
+ 6511 6483
= 6543 6544
* 6260 1
+ 6531 59
= 6546 6547
all 6548
spec 80 64 1243
spec 6549 6350 6550
spec 6545 6352 6551
subst 6357 6368 6359 6542 6552
subst 6357 6359 6209 6365 6553
* 6351 246
* 6355 223
= 6556 6543
= 223 1
+ 112 51
spec 5955 51 5956
= 1 5729
= 5729 1
+ 112 0
s 6563
= 5737 193
add0 112
law 6566
refl 6564
law 6568
subst 6565 6563 112 6567 6569
addS 112 0
law 6571
subst 6562 6564 246 6570 6572
refl 6559
law 6574
subst 6561 6559 246 6573 6575
subst 6558 6559 6352 6560 6576
refl 6555
law 6578
subst 6557 246 6352 6577 6579
* 1 223
= 6202 6581
= 6201 1
+ 64 6191
+ 6584 17
+ 6211 6213
+ 6586 1
+ 6211 6241
= 6587 6588
spec 6343 6191 6344
spec 6589 17 6590
= 6201 3993
= 6200 1
* 1 6251
* 5 25
+ 6211 59
= 6595 6596
spec 73 5 1873
spec 6597 6190 6598
= 6200 59
= 6185 1
= 6185 42
= 6062 6054
spec 66 112 1243
spec 6603 17 6604
refl 752
law 6606
subst 6602 662 6190 6605 6607
subst 6601 6260 6251 6269 6608
refl 755
law 6610
subst 6600 752 6251 6609 6611
subst 6593 6594 6584 6599 6612
refl 756
law 6614
subst 6592 755 6584 6613 6615
subst 6583 6585 6351 6591 6616
refl 757
law 6618
subst 6582 756 6351 6617 6619
subst 6349 6555 6353 6580 6620
subst 6349 6353 6209 6554 6621
refl 758
law 6623
subst 6348 757 6209 6622 6624
subst 6205 6210 6199 6347 6625
subst 6204 758 6199 6626 6624
+ 6193 6251
+ 6191 6628
+ 6189 6629
+ 64 6630
+ 17 6631
+ 17 2097
+ 6215 6633
+ 6213 6634
+ 6212 6635
+ 6211 6636
+ 112 6637
= 6638 1
+ 17 6630
+ 64 6640
+ 112 6636
+ 6211 6642
= 6643 6227
= 6642 1
+ 17 6629
+ 6189 6646
+ 112 6635
+ 6212 6648
= 6649 6234
= 6648 1
+ 17 6628
+ 6191 6652
+ 112 6634
+ 6213 6654
= 6655 6241
= 6654 1
+ 6193 6252
+ 112 6633
+ 6215 6659
= 6660 6248
refl 6658
law 6662
subst 6661 6252 6195 6259 6663
+ 112 6248
+ 6215 113
= 6665 6666
spec 6256 6193 6257
spec 6667 6251 6668
subst 6657 6658 6196 6664 6669
refl 6653
law 6671
subst 6656 6652 6196 6670 6672
+ 112 6241
+ 6213 113
= 6674 6675
spec 6256 6191 6257
spec 6676 6628 6677
subst 6651 6653 6197 6673 6678
refl 6647
law 6680
subst 6650 6646 6197 6679 6681
+ 112 6234
+ 6212 113
= 6683 6684
spec 6256 6189 6257
spec 6685 6629 6686
subst 6645 6647 6198 6682 6687
refl 6641
law 6689
subst 6644 6640 6198 6688 6690
+ 112 6227
+ 6211 113
= 6692 6693
spec 6256 64 6257
spec 6694 6630 6695
subst 6639 6641 6199 6691 6696
= 6187 113
= 6186 1
+ 1 548
+ 51 6700
* 6701 6251
+ 5 2180
+ 51 6703
* 6704 6633
= 6705 1
+ 6189 6377
+ 64 6707
+ 6251 6708
+ 6212 6379
+ 6211 6710
+ 6633 6711
= 6712 1
+ 6193 6190
+ 6191 6714
+ 6189 6715
+ 64 6716
+ 5 6717
+ 6215 2097
+ 6213 6719
+ 6212 6720
+ 6211 6721
+ 17 6722
= 6723 1
+ 5 6716
+ 64 6725
+ 17 6721
+ 6211 6727
= 6728 6227
= 6727 1
+ 5 6715
+ 6189 6731
+ 17 6720
+ 6212 6733
= 6734 6234
= 6733 1
+ 5 6714
+ 6191 6737
+ 17 6719
+ 6213 6739
= 6740 6241
+ 17 6248
+ 6215 25
= 6742 6743
spec 5808 6193 5809
spec 6744 6190 6745
refl 6738
law 6747
subst 6741 6737 6628 6746 6748
+ 17 6241
+ 6213 25
= 6750 6751
spec 5808 6191 5809
spec 6752 6714 6753
subst 6736 6738 6629 6749 6754
refl 6732
law 6756
subst 6735 6731 6629 6755 6757
+ 17 6234
+ 6212 25
= 6759 6760
spec 5808 6189 5809
spec 6761 6715 6762
subst 6730 6732 6630 6758 6763
refl 6726
law 6765
subst 6729 6725 6630 6764 6766
+ 17 6227
+ 6211 25
= 6768 6769
spec 5808 64 5809
spec 6770 6716 6771
subst 6724 6726 6631 6767 6772
+ 6190 6708
+ 5 6774
+ 2097 6711
+ 17 6776
= 6777 25
= 6776 1
+ 6190 6707
+ 64 6780
+ 2097 6710
+ 6211 6782
= 6783 6227
= 6782 1
+ 6190 6377
+ 6189 6786
+ 2097 6379
+ 6212 6788
= 6789 6234
= 6788 1
+ 6190 6193
+ 6191 6792
+ 2097 6215
+ 6213 6794
= 6795 6241
spec 6267 6193 6268
refl 6793
law 6798
subst 6796 6792 6714 6797 6799
+ 2097 6241
+ 6213 6265
= 6801 6802
+ 5390 8
+ 5390 1
+ 5 6805
= 6804 6806
all 6807
spec 34 6190 1243
spec 6808 6191 6809
spec 6803 6193 6810
subst 6791 6793 6715 6800 6811
refl 6787
law 6813
subst 6790 6786 6715 6812 6814
+ 2097 6234
+ 6212 6265
= 6816 6817
spec 6808 6189 6809
spec 6818 6377 6819
subst 6785 6787 6716 6815 6820
refl 6781
law 6822
subst 6784 6780 6716 6821 6823
+ 2097 6227
+ 6211 6265
= 6825 6826
spec 6808 64 6809
spec 6827 6707 6828
subst 6779 6781 6717 6824 6829
refl 6775
law 6831
subst 6778 6774 6717 6830 6832
+ 6633 1
+ 17 6265
= 6834 6835
spec 5466 6190 5467
spec 6836 6708 6837
subst 6713 6775 6718 6833 6838
subst 6713 6718 6631 6773 6839
* 51 6251
* 6700 6251
+ 6841 6842
* 51 6633
* 6703 6633
+ 6844 6845
= 6846 1
+ 6251 6842
+ 6633 6845
= 6849 6834
= 6845 1
+ 6189 6193
+ 6584 6852
+ 6212 6215
+ 6586 6854
= 6855 1
+ 6191 6852
+ 64 6857
+ 6213 6854
+ 6211 6859
= 6860 6227
+ 6213 6234
+ 6212 6241
= 6862 6863
+ 6308 1
+ 5 6865
= 6311 6866
all 6867
spec 34 6191 1243
spec 6868 6189 6869
spec 6864 6193 6870
refl 6858
law 6872
subst 6861 6857 6707 6871 6873
spec 6589 6852 6590
subst 6856 6858 6708 6874 6875
* 548 6251
+ 6594 6877
* 5 6633
* 2180 6633
+ 6879 6880
= 6881 1
+ 6584 6877
+ 6586 6880
= 6884 6587
= 6880 1
* 548 5
* 548 6190
+ 6887 6888
* 2180 17
* 2180 2097
+ 6890 6891
= 6892 1
+ 6189 6888
+ 6212 6891
= 6895 6234
= 6891 1
* 112 6190
* 1 6898
* 127 2097
* 5 6900
= 6901 59
= 6900 1
* 662 112
* 6184 127
= 6905 6054
refl 6904
law 6907
subst 6906 662 6190 6605 6908
= 1 6905
* 6184 1
* 127 606
= 6911 6912
all 6075
spec 86 112 1243
spec 6914 17 6915
spec 6913 112 6916
subst 6910 6904 6898 6917 6908
subst 6903 6904 6432 6909 6918
subst 6903 6432 6192 6446 6919
refl 6899
law 6921
subst 6902 6898 6192 6920 6922
* 2180 1
* 5 6062
= 6924 6925
spec 85 112 6059
spec 6926 6190 6927
subst 6897 6899 6193 6923 6928
refl 6894
law 6930
subst 6896 6888 6193 6929 6931
+ 1 6891
= 6892 6933
= 6890 1
* 1 148
* 5 146
= 6937 59
spec 6603 5 6604
refl 6936
law 6940
subst 6938 148 2238 6939 6941
spec 6926 5 6927
subst 6935 6936 6189 6942 6943
refl 6889
law 6945
subst 6934 6887 6189 6944 6946
subst 6893 6894 6852 6932 6947
* 2180 25
+ 6890 6924
= 6949 6950
* 17 225
* 6952 8
* 6952 5
* 6952 1
+ 6954 6955
= 6953 6956
all 6957
spec 74 548 1243
spec 6958 5 6959
spec 6951 6190 6960
subst 6886 6889 6852 6948 6961
refl 6883
law 6963
subst 6885 6877 6852 6962 6964
+ 1 6880
= 6881 6966
refl 6878
law 6968
subst 6967 6594 6584 6599 6969
subst 6882 6883 6853 6965 6970
* 6703 1
+ 59 6924
= 6972 6973
spec 79 548 5634
spec 6974 6251 6975
subst 6851 6878 6853 6971 6976
subst 6851 6853 6708 6876 6977
refl 6848
law 6979
subst 6850 6842 6708 6978 6980
+ 1 6845
= 6846 6982
= 6844 1
* 51 6190
+ 343 6985
* 51 2097
+ 2727 6987
= 6988 1
+ 5 6985
+ 17 6987
= 6991 25
spec 56 6190 1243
refl 6990
law 6994
subst 6992 6985 6190 6993 6995
+ 1 6987
= 6988 6997
spec 56 5 1243
refl 6986
law 7000
subst 6998 343 5 6999 7001
subst 6989 6990 6251 6996 7002
* 51 25
+ 2727 55
= 7004 7005
spec 1904 5 1905
spec 7006 6190 7007
subst 6984 6986 6251 7003 7008
refl 6843
law 7010
subst 6983 6841 6251 7009 7011
subst 6847 6848 6709 6981 7012
* 6704 1
+ 55 6972
= 7014 7015
spec 1916 6700 1917
spec 7016 6251 7017
subst 6706 6843 6709 7013 7018
subst 6706 6709 6631 6840 7019
* 6701 752
* 6704 6185
= 7022 7014
refl 7021
law 7024
subst 7023 752 6251 6609 7025
* 1 6185
= 6186 7027
= 883 1
+ 6700 51
+ 6703 51
= 7031 1
+ 51 548
+ 1 7033
+ 5 415
= 7035 1844
spec 34 1 1243
spec 33 51 7037
spec 7036 548 7038
+ 548 51
+ 1 7040
+ 2180 51
+ 5 7042
= 7043 8
+ 2180 1
+ 1 2180
= 7045 7046
spec 15 548 1243
spec 7047 51 7048
refl 7041
law 7050
subst 7044 7040 7033 7049 7051
+ 6703 1
+ 5 7045
= 7053 7054
spec 22 548 5509
spec 7055 51 7056
subst 7032 7041 7034 7052 7057
subst 7032 7034 6701 7039 7058
s 6700
= 1 7031
+ 6700 0
s 7062
+ 6703 0
s 7064
= 7065 193
add0 6700
law 7067
refl 7063
law 7069
subst 7066 7062 6700 7068 7070
addS 6700 0
law 7072
subst 7032 7063 7060 7071 7073
refl 7030
law 7075
subst 7061 7030 7060 7074 7076
= 883 193
= 231 1
* 6352 1
* 5703 5
= 7081 1
+ 55 606
+ 343 1467
= 7084 1
+ 1 606
+ 5 1467
= 7087 8
spec 6603 1 6604
refl 7086
law 7090
subst 7088 606 548 7089 7091
+ 1 1467
= 7084 7093
refl 7083
law 7095
subst 7094 55 1 1889 7096
subst 7085 7086 6700 7092 7097
* 5703 1
+ 55 6062
= 7099 7100
spec 1916 112 1917
spec 7101 1 7102
subst 7082 7083 6700 7098 7103
= 231 64
refl 251
law 7106
subst 7105 246 6352 6577 7107
subst 7079 7080 6700 7104 7108
refl 751
law 7110
subst 7078 251 6700 7109 7111
subst 7029 7060 7030 7077 7112
subst 7029 7030 6701 7059 7113
refl 753
law 7115
subst 7028 751 6701 7114 7116
subst 6699 7021 6702 7026 7117
subst 6699 6702 6631 7020 7118
refl 754
law 7120
subst 6698 753 6631 7119 7121
subst 6188 6632 6199 6697 7122
subst 6188 6199 758 6627 7123
gen 7124
gen 7125
gen 7126
gen 7127
mp 763 6183 7128
intro 7129
imp 732 4899
all 7131
imp 7132 89
all 7133
imp 7134 89
imp 204 7135
all 7136
spec 7136 1 1243
spec 92 1 1243
mp 92 7138 7139
intro 7140
imp 263 4899
all 7142
imp 7143 89
all 7144
imp 7145 89
imp 219 7146
imp 7136 7147
all 7148
= 7 0
imp 7150 89
all 7151
imp 7152 89
imp 7153 741
all 7154
imp 7155 89
all 7156
imp 7157 89
imp 97 7158
ind 7136
* 6 112
s 7161
* 7162 1
* 279 0
s 7164
= 7163 7165
imp 7166 89
all 7167
imp 7168 89
imp 7153 7169
all 7170
spec 7156 0 1243
spec 181 1 1243
imp 97 186
imp 361 7174
= 386 17
imp 7176 89
all 7177
imp 7178 89
imp 108 1225
imp 7179 7180
all 7181
spec 125 193 1243
spec 7182 0 7183
spec 7175 1 7184
mp 7153 7185 1243
spec 97 1 1243
mp 97 7186 7187
mp 180 7173 7188
intro 7189
dne 7190
intro 7191
gen 7192
mp 7171 7172 7193
intro 7194
intro 7195
mp 7159 7160 7196
spec 4835 5 4836
mp 102 7198 4838
mp 219 7199 1243
mp 204 1243 7200
= 7 223
imp 7202 89
all 7203
imp 7204 89
* 4315 17
s 7206
= 4909 7207
imp 7208 89
all 7209
imp 7210 89
imp 7205 7211
all 7212
imp 7213 89
all 7214
imp 7215 89
* 693 5
= 7217 5127
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
all 7222
= 113 112
imp 7224 89
all 7225
imp 7226 89
* 807 5
= 7228 5139
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 1520 7235
imp 5065 7236
imp 4313 7237
imp 4306 7238
imp 3877 4363
imp 597 7240
all 7241
* 902 5
s 5165
= 7243 7244
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
imp 219 7251
imp 4444 7252
imp 7242 7253
imp 4359 7254
all 7255
= 415 449
imp 7257 89
all 7258
imp 7259 89
= 59 501
imp 7261 89
all 7262
imp 7263 89
imp 677 7264
imp 597 7265
all 7266
* 934 5
* 3559 1
s 7269
= 7268 7270
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 219 7277
imp 688 7278
imp 7267 7279
imp 7260 7280
all 7281
all 7282
spec 709 112 1243
spec 7283 17 7284
spec 7256 17 7285
spec 7239 5 7286
mp 673 7287 1243
mp 684 7288 1243
spec 92 17 1243
mp 7227 7289 7290
mp 956 7291 1243
= 7 226
imp 7293 89
all 7294
imp 7295 89
* 5270 17
s 7297
= 5302 7298
imp 7299 89
all 7300
imp 7301 89
imp 7296 7302
all 7303
imp 7304 89
all 7305
imp 7306 89
= 7 444
imp 7308 89
all 7309
imp 7310 89
* 4588 1
* 4619 17
s 7313
= 7312 7314
imp 7315 89
all 7316
imp 7317 89
imp 7311 7318
all 7319
imp 7320 89
all 7321
imp 7322 89
* 127 7298
+ 7324 17
* 5270 7325
s 7326
= 5302 7327
imp 7328 89
all 7329
imp 7330 89
imp 7296 7331
all 7332
* 17 5127
+ 7334 1
spec 7321 7335 1243
* 934 1
= 7337 5
imp 7338 89
all 7339
imp 7340 89
s 5380
* 4963 7342
* 112 7342
+ 7344 5
* 4315 7345
s 7346
= 1 7327
* 5270 1
s 7349
* 127 7350
+ 7351 1
* 5270 7352
s 7353
* 5272 7350
= 7354 7355
* 4619 1
s 7357
* 5 7358
+ 7359 1
* 4619 7360
s 7361
* 4619 5
s 7363
* 7364 7358
= 7362 7365
all 7366
spec 720 4315 1243
spec 7367 112 7368
spec 7356 5 7369
refl 7347
law 7371
subst 7348 7347 7343 7370 7372
= 1 127
imp 7374 89
* 5272 7298
= 5302 7376
imp 7377 89
all 7378
imp 7379 89
* 4619 225
s 7381
= 7337 7382
imp 7383 89
all 7384
imp 7385 89
* 7382 5
= 7337 7387
imp 7388 89
all 7389
imp 7390 89
imp 7386 7391
= 5222 17
imp 7393 89
all 7394
imp 7395 89
= 5222 69
imp 7397 89
all 7398
imp 7399 89
imp 7396 7400
all 7401
* 193 362
s 7403
spec 617 7404 1243
spec 7402 4963 7405
spec 7392 7342 7406
= 7 225
imp 7408 89
all 7409
imp 7410 89
= 7312 7382
imp 7412 89
all 7413
imp 7414 89
imp 5299 7415
spec 7416 1 1243
spec 210 1 1243
spec 209 127 7418
spec 620 1 1243
spec 619 127 7420
mp 7296 7421 1243
mp 3710 7419 7422
mp 7375 7423 1243
mp 7411 7417 7424
mp 5306 7407 7425
mp 7380 1243 7426
intro 7427
* 4619 112
s 7429
* 7382 7430
= 7312 7431
imp 7432 89
all 7433
imp 7434 89
subst 1248 1 127 1243 1397
* 444 501
s 7437
* 7438 1
= 7439 5
imp 7440 89
all 7441
imp 7442 89
* 7342 4963
= 1 7376
* 5272 1
* 1 5272
= 7446 7447
spec 66 4963 1243
spec 7448 7342 7449
refl 7343
law 7451
subst 7445 7343 7444 7450 7452
* 3529 1
= 7454 7298
imp 7455 89
all 7456
imp 7457 89
= 7439 7430
imp 7459 89
all 7460
imp 7461 89
* 7430 5
= 7439 7463
imp 7464 89
all 7465
imp 7466 89
imp 7462 7467
* 2379 939
s 7469
* 7470 1
= 7471 17
imp 7472 89
all 7473
imp 7474 89
= 7471 69
imp 7476 89
all 7477
imp 7478 89
imp 7475 7479
all 7480
spec 617 3500 1243
spec 7481 7342 7482
spec 7468 4963 7483
* 3500 17
= 7485 7342
spec 7456 17 1243
mp 7486 7487 1243
intro 7488
mp 7458 7484 7489
subst 7443 7444 7343 7453 7490
subst 7435 127 1 7436 7491
mp 7380 1243 7492
intro 7493
mp 7375 7428 7494
intro 7495
dne 7496
subst 7341 7343 7347 7373 7497
intro 7498
gen 7499
mp 7333 7336 7500
intro 7501
mp 7323 1243 7502
intro 7503
gen 7504
mp 7220 1243 7505
intro 7506
dne 7507
mp 7307 1243 7508
intro 7509
gen 7510
mp 7223 7292 7511
intro 7512
dne 7513
mp 7216 1243 7514
intro 7515
gen 7516
mp 7134 7201 7517
intro 7518
dne 7519
intro 7520
intro 7521
gen 7522
mp 7149 7197 7523
mp 7137 7141 7524
intro 7525
intro 7526
gen 7527
gen 7528
mp 750 7130 7529
intro 7530
s 148
* 17 7532
+ 7533 5
* 112 7534
s 7535
= 7536 1
* 5 1439
* 1 7538
* 1 17
+ 7540 6211
+ 7539 7541
+ 51 7542
s 662
* 7544 7532
= 1 7545
= 7545 1
+ 51 6211
+ 51 7540
* 7548 7549
+ 51 6190
+ 51 2238
* 7551 7552
= 7553 1
+ 7539 6211
+ 7549 7555
* 5 6192
+ 7557 6190
+ 7552 7558
= 7559 1
+ 7540 7555
+ 51 7561
+ 2238 7558
+ 51 7563
= 7564 415
+ 7557 1
+ 2238 7566
+ 2238 1
+ 7557 7568
= 7567 7569
+ 2516 8
+ 2516 1
+ 5 7572
= 7571 7573
all 7574
spec 34 7540 1243
spec 7575 7539 7576
spec 7570 6211 7577
refl 7562
law 7579
subst 7565 7561 7542 7578 7580
+ 7552 1
+ 51 7568
= 7582 7583
spec 1846 7540 1847
spec 7584 7555 7585
subst 7560 7562 7543 7581 7586
* 51 7549
* 6211 7549
+ 7588 7589
* 51 7552
* 6190 7552
+ 7591 7592
= 7593 1
+ 7549 7589
+ 7552 7592
= 7596 7582
= 7592 1
+ 6211 7539
+ 6190 1
+ 1 6190
= 7600 7601
spec 15 6211 1243
spec 7602 7539 7603
* 6211 7540
+ 6504 7605
* 6190 51
* 6190 2238
+ 7607 7608
= 7609 1
+ 6211 7605
+ 6190 7608
= 7612 7600
= 7608 1
* 1 1439
* 5 7615
* 5 1094
* 17 7617
= 7618 1
* 64 1439
spec 6513 1439 6514
* 59 1439
* 69 1094
* 1 1094
= 7623 7624
= 70 7540
spec 66 5 1243
spec 7626 1 7627
refl 7622
law 7629
subst 7625 59 64 7628 7630
= 1 7623
* 148 1
* 112 59
= 7633 7634
all 7635
spec 86 5 1243
spec 7636 1 7637
spec 84 1439 7638
subst 7632 7622 7616 7639 7630
subst 7619 7622 7620 7631 7640
subst 7619 7620 7539 7621 7641
* 17 7540
* 5 7643
* 112 2238
* 17 7645
= 7646 70
= 7645 1
* 7540 17
* 2238 1
* 5 606
= 7650 7651
spec 85 17 6059
spec 7652 17 7653
* 70 17
* 148 112
= 7656 548
= 606 548
spec 66 17 1243
spec 7658 1 7659
refl 7655
law 7661
subst 7657 70 7540 7660 7662
= 1 7656
spec 6443 1 6444
spec 7635 17 7665
subst 7664 7655 7643 7666 7662
subst 7648 7655 7649 7663 7667
subst 7648 7649 7615 7654 7668
refl 7644
law 7670
subst 7647 7643 7615 7669 7671
* 17 606
= 6531 7673
spec 7636 17 7637
spec 7674 7540 7675
subst 7614 7644 7616 7672 7676
subst 7614 7616 7539 7642 7677
refl 7611
law 7679
subst 7613 7605 7539 7678 7680
+ 1 7608
= 7609 7682
spec 53 6211 1243
refl 7606
law 7685
subst 7683 6504 6211 7684 7686
subst 7610 7611 7599 7681 7687
* 6190 415
+ 7607 6531
= 7689 7690
* 2097 8
* 2097 5
+ 7693 6437
= 7692 7694
all 7695
spec 74 6211 1243
spec 7696 51 7697
spec 7691 7540 7698
subst 7598 7606 7599 7688 7699
subst 7598 7599 7555 7604 7700
refl 7595
law 7702
subst 7597 7589 7555 7701 7703
+ 1 7592
= 7593 7705
= 7591 1
* 51 7540
+ 1132 7708
* 51 2238
+ 1132 7710
= 7711 1
+ 51 7708
+ 51 7710
= 7714 415
spec 56 7540 1243
refl 7713
law 7717
subst 7715 7708 7540 7716 7718
+ 1 7710
= 7711 7720
refl 7709
law 7722
subst 7721 1132 51 1895 7723
subst 7712 7713 7549 7719 7724
spec 1900 7540 1906
subst 7707 7709 7549 7725 7726
refl 7590
law 7728
subst 7706 7588 7549 7727 7729
subst 7594 7595 7556 7704 7730
* 7551 1
+ 55 6531
= 7732 7733
spec 1916 6211 1917
spec 7734 7549 7735
subst 7554 7590 7556 7731 7736
subst 7554 7556 7543 7587 7737
* 7548 711
* 7551 7532
= 7740 7732
= 7532 1
+ 7540 51
+ 1 2238
= 7568 7744
spec 15 7540 1243
spec 7745 51 7746
s 7540
+ 2238 51
= 1 7749
= 7749 1
+ 7540 0
s 7752
+ 2238 0
s 7754
= 7755 193
add0 7540
law 7757
refl 7753
law 7759
subst 7756 7752 7540 7758 7760
addS 7540 0
law 7762
subst 7751 7753 7748 7761 7763
refl 7743
law 7765
subst 7750 7743 7748 7764 7766
= 7532 193
refl 711
law 7769
subst 7768 70 7540 7660 7770
subst 7742 7748 7743 7767 7771
subst 7742 7743 7549 7747 7772
refl 7739
law 7774
subst 7741 711 7549 7773 7775
* 1 7532
= 7545 7777
= 7544 1
+ 6211 51
spec 7602 51 7603
s 6211
+ 6190 51
= 1 7783
= 7783 1
+ 6211 0
s 7786
+ 6190 0
s 7788
= 7789 193
add0 6211
law 7791
refl 7787
law 7793
subst 7790 7786 6211 7792 7794
addS 6211 0
law 7796
subst 7785 7787 7782 7795 7797
refl 7780
law 7799
subst 7784 7780 7782 7798 7800
= 7544 193
spec 7658 5 7659
refl 716
law 7804
subst 7802 69 6211 7803 7805
subst 7779 7782 7780 7801 7806
subst 7779 7780 7548 7781 7807
refl 717
law 7809
subst 7778 716 7548 7808 7810
subst 7547 7739 7550 7776 7811
subst 7547 7550 7543 7738 7812
subst 7546 717 7543 7813 7810
+ 7542 51
+ 2238 6190
+ 7557 7816
+ 7817 51
= 7818 1
+ 51 7541
+ 7539 7820
+ 7557 415
+ 51 7566
= 7822 7823
* 17 6214
+ 7825 8
+ 7825 1
+ 5 7827
= 7826 7828
all 7829
spec 34 7539 1243
spec 7830 51 7831
spec 7824 7541 7832
+ 7541 51
+ 7539 7834
+ 7816 51
+ 7557 7836
= 7837 7566
= 7836 1
+ 7540 7548
+ 2238 415
= 7841 7583
spec 7575 51 7576
spec 7842 6211 7843
+ 7540 7780
+ 2238 7783
= 7846 7568
refl 7845
law 7848
subst 7847 7780 7548 7781 7849
+ 7816 1
+ 2238 7600
= 7851 7852
+ 2516 5
+ 7854 1
= 7855 7571
all 7856
spec 23 7540 1243
spec 7857 6211 7858
spec 7853 51 7859
subst 7839 7845 7840 7850 7860
subst 7839 7840 7820 7844 7861
refl 7835
law 7863
subst 7838 7834 7820 7862 7864
+ 7817 1
+ 7557 7851
= 7866 7867
+ 7825 5
+ 7869 1
= 7870 7826
all 7871
spec 23 7539 1243
spec 7872 7541 7873
spec 7868 51 7874
subst 7819 7835 7821 7865 7875
subst 7819 7821 7543 7833 7876
s 7542
= 1 7818
+ 7542 0
s 7880
+ 7817 0
s 7882
= 7883 193
add0 7542
law 7885
refl 7881
law 7887
subst 7884 7880 7542 7886 7888
addS 7542 0
law 7890
subst 7819 7881 7878 7889 7891
refl 7815
law 7893
subst 7879 7815 7878 7892 7894
= 7536 193
= 7535 1
* 1 6211
+ 7898 5
+ 1 7899
* 17 7900
* 5 6190
+ 7902 17
+ 5 7903
* 112 7904
= 7905 1
* 17 7899
+ 70 7907
* 112 7903
+ 148 7909
= 7910 1
+ 7540 7907
+ 2238 7909
= 7913 7568
= 7909 1
* 17 7898
+ 7916 69
* 112 7902
+ 7918 662
= 7919 1
+ 7539 69
+ 7557 662
= 7922 7566
refl 7921
law 7924
subst 7923 69 6211 7803 7925
+ 1 662
= 7919 7927
= 7918 1
* 17 6211
* 1 7930
* 5 6898
= 7932 59
= 6898 1
* 6211 17
spec 7674 17 7675
* 69 17
= 6904 548
refl 7937
law 7939
subst 7938 69 6211 7803 7940
= 1 6904
* 662 1
* 112 70
= 7943 7944
spec 6443 5 6444
spec 7945 17 7946
subst 7942 7937 7930 7947 7940
subst 7934 7937 7935 7941 7948
subst 7934 7935 7538 7936 7949
refl 7931
law 7951
subst 7933 7930 7538 7950 7952
* 7540 6211
spec 7652 6211 7653
* 70 6211
* 148 6190
= 7957 6191
refl 7956
law 7959
subst 7958 70 7540 7660 7960
= 1 7957
spec 7635 6211 7665
subst 7962 7956 7916 7963 7960
subst 7929 7956 7954 7961 7964
subst 7929 7954 7931 7955 7965
subst 7929 7931 7539 7953 7966
refl 7917
law 7968
subst 7928 7916 7539 7967 7969
subst 7920 7921 7555 7926 7970
+ 7902 1
* 112 7972
+ 7918 606
= 7973 7974
spec 6410 7898 6411
spec 7975 5 7976
subst 7915 7917 7555 7971 7977
refl 7912
law 7979
subst 7914 7907 7555 7978 7980
+ 1 7909
= 7910 7982
refl 7908
law 7984
subst 7983 70 7540 7660 7985
subst 7911 7912 7561 7981 7986
spec 6410 1 6411
spec 5576 7899 7988
subst 7906 7908 7561 7987 7989
subst 7906 7561 7542 7578 7990
= 7535 606
= 7534 1
+ 7899 1
+ 7903 5
= 7995 1
+ 7898 13
+ 7902 8
+ 5 7972
= 7998 7999
* 17 2097
+ 8001 8
+ 8001 1
+ 5 8003
= 8002 8004
all 8005
spec 34 7898 1243
spec 8006 1 8007
spec 8000 5 8008
+ 7898 8
+ 7902 18
= 8011 7972
refl 8010
law 8013
subst 8012 8 13 5766 8014
+ 7903 1
+ 7902 25
= 8016 8017
+ 8001 5
+ 8019 1
= 8020 8002
all 8021
spec 23 7898 1243
spec 8022 5 8023
spec 8018 1 8024
subst 7996 8010 7997 8015 8025
subst 7996 7997 7900 8009 8026
= 7534 13
= 7533 1
* 5 7549
* 17 7552
= 8031 1
+ 5 7898
spec 4872 7898 4873
* 5 7540
+ 1862 8035
* 17 2238
+ 5563 8037
= 8038 1
+ 5 8035
+ 17 8037
= 8041 25
= 8037 1
* 64 17
spec 6513 17 6514
* 59 17
* 69 112
= 8047 548
refl 8046
law 8049
subst 8048 59 64 7628 8050
= 1 8047
spec 84 17 7638
subst 8052 8046 8035 8053 8050
subst 8043 8046 8044 8051 8054
subst 8043 8044 7898 8045 8055
refl 8040
law 8057
subst 8042 8035 7898 8056 8058
+ 1 8037
= 8038 8060
refl 8036
law 8062
subst 8061 1862 5 5586 8063
subst 8039 8040 8033 8059 8064
spec 5593 7540 5594
subst 8032 8036 8033 8065 8066
subst 8032 8033 7899 8034 8067
= 7533 70
refl 712
law 8070
subst 8069 711 7549 7773 8071
subst 8029 8030 7899 8068 8072
refl 713
law 8074
subst 8028 712 7899 8073 8075
subst 7993 7994 7900 8027 8076
refl 714
law 8078
subst 7992 713 7900 8077 8079
subst 7897 7901 7542 7991 8080
refl 715
law 8082
subst 7896 714 7542 8081 8083
subst 7537 7878 7815 7895 8084
subst 7537 7815 7543 7877 8085
subst 7537 7543 717 7814 8086
gen 8087
gen 8088
gen 8089
mp 721 7531 8090
intro 8091
* 2831 5
* 3500 1
s 8094
= 8093 8095
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
= 58 225
imp 8103 89
all 8104
spec 4312 193 1243
spec 419 1 1243
mp 419 8106 8107
= 113 127
imp 8109 89
all 8110
imp 8111 89
imp 853 186
imp 1466 8113
spec 7182 17 7183
spec 8114 112 8115
+ 193 5
= 8117 17
spec 730 5 1243
+ 6 17
= 8120 1
+ 51 13
+ 168 5
= 1 8123
= 8123 1
+ 51 17
+ 8126 5
= 8127 1
+ 51 18
= 8129 415
refl 1844
law 8131
subst 8130 8 13 5766 8132
+ 8126 1
+ 51 25
= 8134 8135
spec 1846 5 1847
spec 8136 1 8137
subst 8128 1844 8122 8133 8138
= 8123 13
= 168 1
spec 4872 51 4873
+ 17 51
= 1 8143
= 8143 1
+ 17 0
s 8146
= 8147 193
add0 5
law 8149
refl 1935
law 8151
subst 8148 1934 5 8150 8152
addS 5 0
law 8154
subst 8145 1935 6 8153 8155
refl 1929
law 8157
subst 8144 1929 6 8156 8158
subst 8141 1929 1839 8142 8159
refl 7
law 8161
subst 8140 6 1839 8160 8162
subst 8125 1843 8122 8139 8163
subst 8124 7 8122 8164 8162
+ 415 5
spec 1845 5 1848
= 8120 42
refl 8117
law 8169
subst 8168 193 415 1948 8170
subst 8121 8166 8122 8167 8171
subst 8121 8122 7 8165 8172
subst 8121 7 17 1243 8173
mp 8118 8119 8174
intro 8175
mp 732 8116 8176
mp 8112 8177 1243
mp 1520 8108 8178
* 4466 5
s 7454
= 8180 8181
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
* 2831 1
* 2830 2830
* 2830 8190
s 8191
= 8189 8192
imp 8193 89
all 8194
= 415 2830
imp 8196 89
all 8197
imp 8198 89
spec 660 689 1243
= 415 231
imp 8201 89
all 8202
imp 8203 89
imp 597 8204
imp 5073 8205
spec 604 168 1243
spec 8206 225 8207
mp 5069 8208 5104
mp 4359 8209 1243
mp 8199 8200 8210
* 226 501
s 8212
* 8213 5
s 7439
= 8214 8215
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
all 8220
imp 8221 89
* 223 4465
* 1492 8223
+ 8224 5
* 4466 8225
= 8226 8181
imp 8227 89
all 8228
imp 8229 89
* 246 5
* 246 2830
* 8231 8232
+ 8233 1
spec 8220 8234 1243
* 2831 8234
* 3500 8233
s 8237
= 8236 8238
spec 8228 8233 1243
= 8226 1
* 2831 8233
+ 8242 8189
* 4466 8224
+ 8244 8180
= 8245 1
+ 8242 8192
* 4465 4465
* 4465 8248
s 8249
+ 8244 8250
= 8251 1
* 806 8233
s 8253
+ 8242 8254
* 3413 8224
s 8256
+ 8244 8257
= 8258 1
+ 2831 806
* 8260 8233
s 8261
+ 4466 3413
* 8263 8224
s 8264
* 1 8224
s 8266
= 8265 8267
= 1 3529
= 3529 1
+ 246 168
* 8271 362
s 8272
+ 223 246
* 8274 449
s 8275
= 8276 1
+ 2830 806
s 8278
= 1 8263
+ 4466 1
+ 4465 1
s 8282
= 8281 8283
spec 11 2830 1243
spec 8284 806 8285
refl 8260
law 8287
subst 8280 8260 8279 8286 8288
= 8276 193
* 8274 1
+ 234 251
= 8291 8292
+ 226 5
* 8294 1
* 226 1
+ 8296 59
= 8295 8297
all 8298
spec 80 246 1243
spec 8299 168 8300
spec 8293 362 8301
refl 8273
law 8303
subst 8290 8272 8278 8302 8304
subst 8277 8279 8260 8289 8305
* 1 449
s 8307
= 3529 8308
+ 246 17
s 8310
= 1 8274
addS 246 17
law 8313
refl 8271
law 8315
subst 8312 8271 8311 8314 8316
= 226 193
+ 223 112
= 1 8319
refl 8310
law 8321
subst 8320 8310 127 1243 8322
refl 223
law 8324
subst 8318 127 8310 8323 8325
subst 5728 8311 8271 8317 8326
refl 3500
law 8328
subst 8309 223 8271 8327 8329
subst 8270 8273 8260 8306 8330
subst 8269 3500 8260 8331 8329
refl 8262
law 8333
subst 8268 8260 3500 8332 8334
+ 8242 8253
s 8336
+ 8244 8256
s 8338
= 8339 193
= 1 8264
* 8263 1
* 4466 1
* 3413 1
+ 8343 8344
= 8342 8345
+ 8213 5
* 8347 1
* 8213 1
+ 8349 59
= 8348 8350
all 8351
spec 80 2831 1243
spec 8352 806 8353
spec 8346 8233 8354
refl 8261
law 8356
subst 8341 8261 8336 8355 8357
refl 8337
law 8359
subst 8340 8336 8261 8358 8360
addS 8242 8253
law 8362
subst 8259 8337 8262 8361 8363
subst 8259 8262 8238 8335 8364
+ 8244 193
= 8251 8366
= 1 8256
= 8256 1
* 168 8231
* 362 8232
* 8370 8371
* 449 8223
* 1 8373
= 8374 8249
* 246 1492
= 1 8376
= 8376 1
* 168 5
* 246 8379
* 223 1478
= 8381 234
refl 8380
law 8383
subst 8382 8379 362 1243 8384
+ 7902 2238
+ 6211 8386
+ 5 8387
= 1 8381
= 8381 1
+ 5 6211
* 6352 8391
* 5703 6194
= 8393 1
+ 8391 8386
+ 6194 1
+ 17 7600
= 8396 8397
spec 5466 6211 5467
spec 8398 8386 8399
* 51 8391
* 112 8391
+ 8401 8402
* 51 6194
* 127 6194
+ 8404 8405
= 8406 1
+ 8391 8402
+ 6194 8405
= 8409 8396
= 8405 1
+ 2238 7902
+ 1 2516
= 7572 8413
spec 15 2238 1243
spec 8414 7902 8415
* 112 6211
+ 148 8417
* 127 6190
+ 146 8419
= 8420 1
+ 2238 8417
+ 2516 8419
= 8423 7572
= 8419 1
* 5 662
* 17 6184
= 8427 70
refl 8426
law 8429
subst 8428 662 6190 6605 8430
* 2238 17
* 2516 1
* 17 6062
= 8433 8434
spec 7636 112 7637
spec 8435 17 8436
* 148 17
* 146 112
= 8439 548
refl 8438
law 8441
subst 8440 148 2238 6939 8442
= 1 8439
* 146 1
* 127 70
= 8445 8446
spec 6914 5 6915
spec 8447 17 8448
subst 8444 8438 8417 8449 8442
subst 8425 8438 8432 8443 8450
subst 8425 8432 8426 8437 8451
subst 8425 8426 7902 8431 8452
refl 8422
law 8454
subst 8424 8417 7902 8453 8455
+ 1 8419
= 8420 8457
refl 8418
law 8459
subst 8458 148 2238 6939 8460
subst 8421 8422 8412 8456 8461
* 127 25
+ 146 6062
= 8463 8464
* 225 8
+ 1480 5719
= 8466 8467
all 8468
spec 74 112 1243
spec 8469 5 8470
spec 8465 6211 8471
subst 8411 8418 8412 8462 8472
subst 8411 8412 8386 8416 8473
refl 8408
law 8475
subst 8410 8402 8386 8474 8476
+ 1 8405
= 8406 8478
= 8404 1
* 51 6211
+ 343 8481
+ 2727 6985
= 8483 1
+ 5 8481
+ 17 6985
= 8486 25
spec 56 6211 1243
refl 8485
law 8489
subst 8487 8481 6211 8488 8490
+ 1 6985
= 8483 8492
refl 8482
law 8494
subst 8493 343 5 6999 8495
subst 8484 8485 8391 8491 8496
spec 7006 6211 7007
subst 8480 8482 8391 8497 8498
refl 8403
law 8500
subst 8479 8401 8391 8499 8501
subst 8407 8408 8395 8477 8502
spec 7101 8391 7102
subst 8394 8403 8395 8503 8504
subst 8394 8395 8388 8400 8505
* 6352 8379
* 5703 1478
= 8508 7099
= 1478 1
* 8126 5
* 6352 17
= 8512 1
+ 343 69
+ 2727 662
= 8515 1
+ 5 69
+ 17 662
= 8518 25
refl 8517
law 8520
subst 8519 69 6211 7803 8521
= 8515 7927
refl 8514
law 8524
subst 8523 343 5 6999 8525
subst 8516 8517 8391 8522 8526
= 7080 7083
spec 1916 17 1917
spec 8528 5 8529
subst 8513 8514 8391 8527 8530
= 1478 7540
= 246 1
spec 3994 51 3995
= 1 6559
= 6559 1
= 6564 193
add0 17
law 8538
refl 8147
law 8540
subst 8537 8146 17 8539 8541
addS 17 0
law 8543
subst 8536 8147 168 8542 8544
refl 8143
law 8546
subst 8535 8143 168 8545 8547
subst 8533 8143 8126 8534 8548
refl 8379
law 8550
subst 8532 168 8126 8549 8551
subst 8510 8511 8391 8531 8552
refl 8507
law 8554
subst 8509 8379 8391 8553 8555
* 1 1478
= 8381 8557
subst 8558 246 6352 6577 8384
subst 8390 8507 8392 8556 8559
subst 8390 8392 8388 8506 8560
subst 8389 8380 8388 8561 8384
+ 5 2238
* 8126 8563
+ 17 2516
* 6352 8565
= 8566 1
+ 6211 7902
+ 8563 8568
+ 6190 8001
+ 8565 8570
= 8571 1
+ 2238 8568
+ 5 8573
+ 2516 8570
+ 17 8575
= 8576 25
= 8575 1
+ 6211 8412
+ 2516 8001
+ 6190 8580
= 8581 7600
refl 8579
law 8583
subst 8582 8412 8386 8416 8584
+ 2516 7600
+ 6190 7572
= 8586 8587
+ 989 8
+ 989 1
+ 5 8590
= 8589 8591
all 8592
spec 34 2238 1243
spec 8593 6211 8594
spec 8588 7902 8595
subst 8578 8579 8387 8585 8596
refl 8574
law 8598
subst 8577 8573 8387 8597 8599
+ 8565 1
+ 17 7572
= 8601 8602
spec 5466 2238 5467
spec 8603 8568 8604
subst 8572 8574 8388 8600 8605
* 51 8563
* 17 8563
+ 8607 8608
* 51 8565
* 112 8565
+ 8610 8611
= 8612 1
+ 8563 8608
+ 8565 8611
= 8615 8601
= 8611 1
+ 69 8037
* 112 2516
+ 662 8619
= 8620 1
+ 6211 8037
+ 6190 8619
= 8623 7600
= 8619 1
* 6211 112
spec 7674 112 7675
* 662 127
= 8628 6054
refl 8047
law 8630
subst 8629 69 6211 7803 8631
= 1 8628
spec 7945 112 7946
subst 8633 8047 8037 8634 8631
subst 8625 8047 8626 8632 8635
subst 8625 8626 7902 8627 8636
refl 8622
law 8638
subst 8624 8037 7902 8637 8639
+ 1 8619
= 8620 8641
refl 8618
law 8643
subst 8642 69 6211 7803 8644
subst 8621 8622 8568 8640 8645
* 112 25
+ 662 606
= 8647 8648
spec 6410 5 6411
spec 8649 2238 8650
subst 8617 8618 8568 8646 8651
refl 8614
law 8653
subst 8616 8608 8568 8652 8654
+ 1 8611
= 8612 8656
= 8610 1
+ 343 7710
* 51 2516
+ 2727 8660
= 8661 1
+ 5 7710
+ 17 8660
= 8664 25
spec 56 2238 1243
refl 8663
law 8667
subst 8665 7710 2238 8666 8668
+ 1 8660
= 8661 8670
refl 8659
law 8672
subst 8671 343 5 6999 8673
subst 8662 8663 8563 8669 8674
spec 7006 2238 7007
subst 8658 8659 8563 8675 8676
refl 8609
law 8678
subst 8657 8607 8563 8677 8679
subst 8613 8614 8569 8655 8680
spec 8528 8563 8529
subst 8567 8609 8569 8681 8682
subst 8567 8569 8388 8606 8683
* 8126 8231
* 6352 1492
= 8686 7080
= 1492 1
* 6352 5
* 5703 17
= 8690 1
+ 343 148
+ 2727 146
= 8693 1
+ 5 148
+ 17 146
= 8696 25
refl 8695
law 8698
subst 8697 148 2238 6939 8699
+ 1 146
= 8693 8701
refl 8692
law 8703
subst 8702 343 5 6999 8704
subst 8694 8695 8563 8700 8705
spec 7101 5 7102
subst 8691 8692 8563 8706 8707
= 1492 7540
refl 8231
law 8710
subst 8709 246 6352 6577 8711
subst 8688 8689 8563 8708 8712
refl 8685
law 8714
subst 8687 8231 8563 8713 8715
* 1 1492
= 8376 8717
refl 8370
law 8719
subst 8718 168 8126 8549 8720
subst 8378 8685 8564 8716 8721
subst 8378 8564 8388 8684 8722
subst 8378 8388 8380 8562 8723
subst 8378 8380 2830 8385 8724
subst 8377 8370 2830 8725 8720
* 4465 1
= 8727 8249
= 1 8373
= 8373 1
* 362 246
* 8731 2830
* 449 223
* 8733 4465
* 1 4465
= 8734 8735
* 449 1
= 8737 8307
spec 66 362 1243
spec 8738 246 8739
refl 8732
law 8741
subst 8736 8731 2830 8740 8742
= 1 8734
* 8733 1
* 449 234
= 8745 8746
* 501 5
* 8748 1
* 501 59
= 8749 8750
all 8751
spec 86 362 1243
spec 8752 246 8753
spec 8747 2830 8754
subst 8744 8732 8371 8755 8742
subst 8730 8732 8190 8743 8756
refl 8371
law 8758
subst 8729 8371 8190 8757 8759
refl 8191
law 8761
subst 8728 8190 8371 8760 8762
subst 8375 2830 8370 8726 8763
* 1492 1
* 3413 8765
* 8376 8737
= 8766 8767
* 3459 59
* 501 1
* 231 8770
= 8769 8771
all 8772
* 226 17
* 8774 59
* 521 70
= 8775 8776
all 8777
all 8778
spec 668 168 1243
spec 8779 362 8780
spec 8773 8231 8781
spec 8768 8232 8782
subst 8369 8372 8191 8764 8783
refl 8253
law 8785
subst 8368 8253 8191 8784 8786
refl 8247
law 8788
subst 8367 8191 8253 8787 8789
subst 8252 8255 8238 8365 8790
+ 8244 1
= 8245 8792
refl 8243
law 8794
subst 8793 8189 8192 1243 8795
subst 8246 8247 8238 8791 8796
+ 8224 1
* 4466 8798
+ 8244 8343
= 8799 8800
* 8213 8
+ 8214 8349
= 8802 8803
all 8804
spec 74 2831 1243
spec 8805 8233 8806
spec 8801 1 8807
subst 8241 8243 8238 8797 8808
mp 8239 8240 8809
intro 8810
mp 8230 8235 8811
intro 8812
mp 8222 1243 8813
intro 8814
gen 8815
mp 8195 8211 8816
intro 8817
dne 8818
mp 8188 1243 8819
intro 8820
gen 8821
mp 8105 8179 8822
intro 8823
dne 8824
mp 8102 1243 8825
intro 8826
gen 8827
mp 218 1243 8828
intro 8829
dne 8830
intro 8831
intro 8832
intro 8833
intro 8834
gen 8835
gen 8836
gen 8837
gen 8838
mp 710 8092 8839
intro 8840
* 6184 69
= 8842 1
* 112 83
* 112 69
* 127 8845
= 8846 1
* 112 6512
* 146 148
= 1 8849
spec 8447 70 8448
refl 664
law 8852
subst 8850 664 8848 8851 8853
= 8846 6062
= 8845 1
* 17 148
= 1 8857
= 8857 1
= 8857 70
refl 6512
law 8861
subst 8860 70 7540 7660 8862
subst 8859 8035 7898 8056 8863
subst 8858 6512 7898 8864 8862
* 17 64
= 8417 1
* 1 69
= 8426 59
refl 8868
law 8870
subst 8869 69 6211 7803 8871
* 7540 5
spec 7652 5 7653
* 70 5
= 8438 7540
refl 8875
law 8877
subst 8876 70 7540 7660 8878
= 1 8438
spec 7635 5 7665
subst 8880 8875 8866 8881 8878
subst 8867 8875 8873 8879 8882
subst 8867 8873 8868 8874 8883
subst 8867 8868 7898 8872 8884
= 8845 606
refl 83
law 8887
subst 8886 59 64 7628 8888
subst 8856 8866 7898 8885 8889
subst 8856 7898 6512 8865 8890
refl 8844
law 8892
subst 8855 83 6512 8891 8893
subst 8847 8848 664 8854 8894
spec 6913 59 6916
subst 8843 8844 664 8895 8896
gen 8897
gen 8898
gen 8899
gen 8900
mp 669 8841 8901
intro 8902
spec 651 1 1243
mp 597 8904 1243
* 168 1
* 17 1439
s 8907
= 8906 8908
imp 8909 89
all 8910
imp 8911 89
s 59
* 6 8913
= 8914 655
spec 8910 8913 1243
s 64
* 193 8917
* 1 1602
s 8919
= 8918 8920
subst 3100 5 193 1243 3102
* 6 5
s 8923
* 1723 8924
= 8925 1
+ 1602 8919
+ 1602 8927
+ 1602 8928
+ 1 8929
+ 1 8930
+ 1 8931
+ 51 8932
+ 51 8933
* 193 1452
s 8935
* 6 1146
s 8937
= 1 8938
= 8938 1
+ 8933 51
+ 653 654
+ 653 8942
+ 653 8943
+ 5 8944
+ 5 8945
+ 5 8946
+ 51 8947
+ 8948 51
= 8949 1
+ 8932 51
+ 51 8951
+ 8947 51
+ 51 8953
= 8954 415
= 8953 1
+ 51 8931
+ 1 8957
spec 7036 8931 7038
+ 8931 51
+ 1 8960
+ 8946 51
+ 5 8962
= 8963 8
= 8962 1
+ 51 8930
+ 1 8966
spec 7036 8930 7038
+ 8930 51
+ 1 8969
+ 8945 51
+ 5 8971
= 8972 8
= 8971 1
+ 51 8929
+ 1 8975
spec 7036 8929 7038
+ 8929 51
+ 1 8978
+ 8944 51
+ 5 8980
= 8981 8
= 8980 1
+ 51 8928
+ 1602 8984
+ 653 415
= 8986 1997
spec 1988 51 1989
spec 8987 8928 8988
+ 8928 51
+ 1602 8990
+ 8943 51
+ 653 8992
= 8993 1152
= 8992 1
+ 51 8927
+ 1602 8996
spec 8987 8927 8988
+ 8927 51
+ 1602 8999
+ 8942 51
+ 653 9001
= 9002 1152
= 9001 1
+ 51 8919
+ 1602 9005
spec 8987 8919 8988
+ 8919 51
+ 1602 9008
+ 654 51
+ 653 9010
= 9011 1152
+ 654 1
+ 1 654
= 9013 9014
spec 15 8919 1243
spec 9015 51 9016
refl 9009
law 9018
subst 9012 9008 9005 9017 9019
+ 8942 1
+ 653 9013
= 9021 9022
+ 1439 5
+ 9024 1
= 9025 1985
all 9026
spec 23 1602 1243
spec 9027 8919 9028
spec 9023 51 9029
subst 9004 9009 9006 9020 9030
subst 9004 9006 8996 9007 9031
refl 9000
law 9033
subst 9003 8999 8996 9032 9034
+ 8943 1
+ 653 9021
= 9036 9037
spec 9027 8927 9028
spec 9038 51 9039
subst 8995 9000 8997 9035 9040
subst 8995 8997 8984 8998 9041
refl 8991
law 9043
subst 8994 8990 8984 9042 9044
+ 8944 1
+ 653 9036
= 9046 9047
spec 9027 8928 9028
spec 9048 51 9049
subst 8983 8991 8985 9045 9050
subst 8983 8985 8975 8989 9051
refl 8979
law 9053
subst 8982 8978 8975 9052 9054
+ 8945 1
+ 5 9046
= 9056 9057
spec 22 8929 5509
spec 9058 51 9059
subst 8974 8979 8976 9055 9060
subst 8974 8976 8966 8977 9061
refl 8970
law 9063
subst 8973 8969 8966 9062 9064
+ 8946 1
+ 5 9056
= 9066 9067
spec 22 8930 5509
spec 9068 51 9069
subst 8965 8970 8967 9065 9070
subst 8965 8967 8957 8968 9071
refl 8961
law 9073
subst 8964 8960 8957 9072 9074
+ 8947 1
+ 5 9066
= 9076 9077
spec 22 8931 5509
spec 9078 51 9079
subst 8956 8961 8958 9075 9080
subst 8956 8958 8933 8959 9081
refl 8952
law 9083
subst 8955 8951 8933 9082 9084
+ 8948 1
+ 51 9076
= 9086 9087
spec 1846 8932 1847
spec 9088 51 9089
subst 8950 8952 8934 9085 9090
s 8933
= 1 8949
+ 8933 0
s 9094
+ 8948 0
s 9096
= 9097 193
add0 8933
law 9099
refl 9095
law 9101
subst 9098 9094 8933 9100 9102
addS 8933 0
law 9104
subst 8950 9095 9092 9103 9105
refl 8941
law 9107
subst 9093 8941 9092 9106 9108
= 8938 193
= 8937 1
* 415 1836
+ 5 653
+ 5 9113
+ 51 9114
* 1839 9115
= 9116 1
+ 1 8928
+ 1836 9118
+ 5 8943
+ 9115 9120
= 9121 1
+ 1835 9118
+ 51 9123
+ 9114 9120
+ 51 9125
= 9126 415
= 9125 1
+ 1834 9118
+ 1 9129
+ 9113 9120
+ 5 9131
= 9132 8
= 9131 1
+ 1602 9118
+ 1 9135
+ 653 9120
+ 5 9137
= 9138 8
spec 1984 8928 1990
refl 9136
law 9141
subst 9139 9135 8930 9140 9142
+ 9113 1
= 9144 1983
spec 22 1602 5509
spec 9145 9118 9146
subst 9134 9136 8931 9143 9147
refl 9130
law 9149
subst 9133 9129 8931 9148 9150
+ 9114 1
+ 5 9144
= 9152 9153
spec 22 1834 5509
spec 9154 9118 9155
subst 9128 9130 8932 9151 9156
refl 9124
law 9158
subst 9127 9123 8932 9157 9159
+ 9115 1
+ 51 9152
= 9161 9162
spec 1846 1835 1847
spec 9163 9118 9164
subst 9122 9124 8933 9160 9165
* 51 1836
* 1 1836
+ 9167 9168
* 51 9115
* 5 9115
+ 9170 9171
= 9172 1
+ 1836 9168
+ 9115 9171
= 9175 9161
= 9171 1
* 1 1835
+ 52 9178
* 5 9114
+ 1862 9180
= 9181 1
+ 1 9178
+ 5 9180
= 9184 8
= 9180 1
* 1 1834
+ 1602 9187
* 5 9113
+ 653 9189
= 9190 1152
* 5 8
+ 653 59
= 9192 9193
spec 73 1 1873
spec 9194 1602 9195
refl 9188
law 9197
subst 9191 9187 8927 9196 9198
spec 9194 1834 9195
subst 9186 9188 8928 9199 9200
refl 9183
law 9202
subst 9185 9178 8928 9201 9203
+ 1 9180
= 9181 9205
refl 9179
law 9207
subst 9206 52 1 1866 9208
subst 9182 9183 9118 9204 9209
spec 1872 1835 1874
subst 9177 9179 9118 9210 9211
refl 9174
law 9213
subst 9176 9168 9118 9212 9214
+ 1 9171
= 9172 9216
= 9170 1
* 51 1835
+ 1132 9219
* 51 9114
+ 1132 9221
= 9222 1
+ 51 9219
+ 51 9221
= 9225 415
= 9221 1
* 51 1834
+ 55 9228
* 51 9113
+ 343 9230
= 9231 1
+ 1 9228
+ 5 9230
= 9234 8
= 9230 1
* 51 1602
+ 55 9237
* 51 653
+ 343 9239
= 9240 1
+ 1 9237
+ 5 9239
= 9243 8
spec 56 1602 1243
refl 9242
law 9246
subst 9244 9237 1602 9245 9247
+ 1 9239
= 9240 9249
refl 9238
law 9251
subst 9250 55 1 1889 9252
subst 9241 9242 1834 9248 9253
spec 1904 1 1905
spec 1903 1602 9255
subst 9236 9238 1834 9254 9256
refl 9233
law 9258
subst 9235 9228 1834 9257 9259
+ 1 9230
= 9231 9261
refl 9229
law 9263
subst 9262 55 1 1889 9264
subst 9232 9233 1835 9260 9265
spec 1903 1834 9255
subst 9227 9229 1835 9266 9267
refl 9224
law 9269
subst 9226 9219 1835 9268 9270
+ 1 9221
= 9222 9272
refl 9220
law 9274
subst 9273 1132 51 1895 9275
subst 9223 9224 1836 9271 9276
spec 1900 1835 1906
subst 9218 9220 1836 9277 9278
refl 9169
law 9280
subst 9217 9167 1836 9279 9281
subst 9173 9174 9119 9215 9282
spec 1915 1836 1918
subst 9117 9169 9119 9283 9284
subst 9117 9119 8933 9166 9285
* 415 1452
* 1839 1146
= 9288 1913
refl 9287
law 9290
subst 9289 1452 1836 1958 9291
* 1 1146
= 8937 9293
refl 8935
law 9295
subst 9294 193 415 1948 9296
subst 9111 9287 9112 9292 9297
subst 9111 9112 8933 9286 9298
refl 8936
law 9300
subst 9110 8935 8933 9299 9301
subst 8940 9092 8941 9109 9302
subst 8940 8941 8934 9091 9303
subst 8939 8936 8934 9304 9301
+ 51 415
+ 51 1834
* 9306 9307
+ 51 1839
+ 51 9113
* 9309 9310
= 9311 1
+ 1 9118
+ 51 9313
+ 9307 9314
+ 5 9120
+ 51 9316
+ 9310 9317
= 9318 1
+ 1834 9314
+ 51 9320
+ 9113 9317
+ 51 9322
= 9323 415
= 9322 1
+ 1602 9314
+ 1 9326
+ 653 9317
+ 5 9328
= 9329 8
= 9328 1
+ 1602 9313
+ 51 9332
+ 653 9316
+ 51 9334
= 9335 415
= 9334 1
spec 1984 9118 1990
subst 9337 9136 8931 9143 9338
refl 9333
law 9340
subst 9336 9332 8931 9339 9341
spec 8987 9313 8988
subst 9331 9333 8957 9342 9343
refl 9327
law 9345
subst 9330 9326 8957 9344 9346
spec 9145 9314 9146
subst 9325 9327 8958 9347 9348
subst 9325 8958 8933 8959 9349
refl 9321
law 9351
subst 9324 9320 8933 9350 9352
+ 9310 1
+ 51 9144
= 9354 9355
spec 1846 1834 1847
spec 9356 9314 9357
subst 9319 9321 8934 9353 9358
* 51 9307
* 415 9307
+ 9360 9361
* 51 9310
* 1839 9310
+ 9363 9364
= 9365 1
+ 9307 9361
+ 9310 9364
= 9368 9354
= 9364 1
+ 1 8927
+ 9307 9371
+ 5 8942
+ 9310 9373
= 9374 1
+ 1834 9371
+ 51 9376
+ 9113 9373
+ 51 9378
= 9379 415
= 9378 1
+ 1602 9371
+ 1 9382
+ 653 9373
+ 5 9384
= 9385 8
spec 1984 8927 1990
refl 9383
law 9388
subst 9386 9382 9118 9387 9389
spec 9145 9371 9146
subst 9381 9383 9313 9390 9391
refl 9377
law 9393
subst 9380 9376 9313 9392 9394
spec 9356 9371 9357
subst 9375 9377 9314 9395 9396
* 1 9307
+ 9360 9398
* 5 9310
+ 9363 9400
= 9401 1
+ 9307 9398
+ 9310 9400
= 9404 9354
= 9400 1
+ 52 9187
+ 1862 9189
= 9408 1
+ 1 9187
+ 5 9189
= 9411 8
refl 9410
law 9413
subst 9412 9187 8927 9196 9414
+ 1 9189
= 9408 9416
refl 9407
law 9418
subst 9417 52 1 1866 9419
subst 9409 9410 9371 9415 9420
spec 1872 1834 1874
subst 9406 9407 9371 9421 9422
refl 9403
law 9424
subst 9405 9398 9371 9423 9425
+ 1 9400
= 9401 9427
= 9363 1
+ 1132 9228
+ 1132 9230
= 9431 1
+ 51 9228
+ 51 9230
= 9434 415
refl 9433
law 9436
subst 9435 9228 1834 9257 9437
= 9431 9261
refl 9430
law 9440
subst 9439 1132 51 1895 9441
subst 9432 9433 9307 9438 9442
spec 1900 1834 1906
subst 9429 9430 9307 9443 9444
refl 9399
law 9446
subst 9428 9360 9307 9445 9447
subst 9402 9403 9372 9426 9448
spec 1915 9307 1918
subst 9370 9399 9372 9449 9450
subst 9370 9372 9314 9397 9451
refl 9367
law 9453
subst 9369 9361 9314 9452 9454
+ 1 9364
= 9365 9456
refl 9362
law 9458
subst 9457 9360 9307 9445 9459
subst 9366 9367 9315 9455 9460
* 9309 1
+ 55 1913
= 9462 9463
spec 1916 415 1917
spec 9464 9307 9465
subst 9312 9362 9315 9461 9466
subst 9312 9315 8934 9359 9467
* 193 1
s 9469
* 9306 9470
* 9309 8924
= 9472 9462
= 8924 1
+ 1834 51
+ 9113 51
= 9476 1
+ 1 1960
spec 7036 1602 7038
+ 1 2005
+ 5 2007
= 9481 8
refl 9480
law 9483
subst 9482 2005 1960 2006 9484
spec 9145 51 9146
subst 9477 9480 9478 9485 9486
subst 9477 9478 9307 9479 9487
s 1834
= 1 9476
+ 1834 0
s 9491
+ 9113 0
s 9493
= 9494 193
add0 1834
law 9496
refl 9492
law 9498
subst 9495 9491 1834 9497 9499
addS 1834 0
law 9501
subst 9477 9492 9489 9500 9502
refl 9475
law 9504
subst 9490 9475 9489 9503 9505
= 8924 193
= 8923 1
* 415 1
* 1839 5
= 9510 1
+ 55 1602
+ 343 653
= 9513 1864
refl 9512
law 9515
subst 9514 55 1 1889 9516
spec 1915 1 1918
subst 9511 9512 1834 9517 9518
= 8923 64
refl 9469
law 9521
subst 9520 193 415 1948 9522
subst 9508 9509 1834 9519 9523
refl 9470
law 9525
subst 9507 9469 1834 9524 9526
subst 9474 9489 9475 9506 9527
subst 9474 9475 9307 9488 9528
refl 9471
law 9530
subst 9473 9470 9307 9529 9531
* 1 8924
= 8925 9533
s 193
= 1723 1
+ 415 51
+ 1839 51
= 9538 1
+ 51 1926
+ 51 1929
= 9541 415
refl 9540
law 9543
subst 9542 1926 415 1928 9544
spec 1845 51 1848
subst 9539 9540 9306 9545 9546
s 415
= 1 9538
+ 415 0
s 9550
+ 1839 0
s 9552
= 9553 193
add0 415
law 9555
refl 9551
law 9557
subst 9554 9550 415 9556 9558
addS 415 0
law 9560
subst 9539 9551 9548 9559 9561
refl 9537
law 9563
subst 9549 9537 9548 9562 9564
= 1723 193
refl 9535
law 9567
subst 9566 193 415 1948 9568
subst 9536 9548 9537 9565 9569
subst 9536 9537 9306 9547 9570
* 9535 9470
refl 9572
law 9573
subst 9534 9535 9306 9571 9574
subst 8926 9471 9308 9532 9575
subst 8926 9308 8934 9468 9576
subst 8926 8934 8936 9305 9577
subst 8921 193 5 8922 9578
mp 8915 8916 9579
intro 9580
mp 8912 1243 9581
intro 9582
gen 9583
mp 196 8905 9584
intro 9585
dne 9586
intro 9587
gen 9588
mp 661 8903 9589
intro 9590
spec 198 1 1243
= 0 1
imp 9593 89
imp 597 9594
spec 189 0 1243
spec 9595 1 9596
mp 597 9597 1243
subst 1248 1 0 1243 1397
mp 9593 9598 9599
intro 9600
mp 192 9592 9601
intro 9602
gen 9603
mp 652 9591 9604
intro 9605
imp 1758 636
imp 597 9607
all 9608
imp 9609 640
imp 9610 89
imp 9611 89
imp 597 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
imp 648 9617
all 9618
= 8 0
imp 9620 89
all 9621
imp 9622 89
imp 9623 636
imp 597 9624
all 9625
imp 9626 200
imp 9627 89
imp 9628 89
imp 597 9629
imp 9630 89
imp 9631 89
all 9632
imp 9633 89
ind 648
= 59 168
imp 9636 89
all 9637
imp 9638 89
imp 9623 9639
imp 597 9640
all 9641
imp 102 89
imp 9642 9643
imp 9644 89
imp 9645 89
imp 419 9646
imp 9647 89
spec 9632 193 1243
mp 419 1243 8107
= 415 0
imp 9651 89
all 9652
imp 9653 89
spec 181 0 1243
imp 108 597
imp 593 9656
all 9657
spec 125 51 1243
spec 9658 1 9659
spec 9657 0 9660
mp 597 9661 1243
mp 9623 9662 1243
mp 9654 9655 9663
intro 9664
dne 9665
intro 9666
intro 9667
gen 9668
mp 9642 1243 9669
mp 102 9670 4838
intro 9671
mp 9645 9650 9672
intro 9673
mp 9648 9649 9674
intro 9675
mp 9634 9635 9676
= 8 223
imp 9678 89
all 9679
imp 9680 89
imp 9681 636
imp 597 9682
all 9683
imp 853 89
imp 9684 9685
imp 9686 89
imp 9687 89
imp 597 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
* 5 168
= 415 9694
imp 9695 89
all 9696
imp 9697 89
* 17 246
= 59 9699
imp 9700 89
all 9701
imp 9702 89
imp 1758 9703
imp 597 9704
all 9705
= 113 9694
imp 9707 89
all 9708
imp 9709 89
imp 9710 89
imp 9706 9711
imp 9712 89
imp 9713 89
imp 9698 9714
imp 9715 89
spec 9691 1952 1243
= 415 168
imp 9718 89
all 9719
imp 9720 89
spec 604 1 1243
spec 603 6 9722
mp 597 9723 1243
spec 419 5 1243
mp 9721 9724 9725
mp 9698 1243 9726
= 1 168
imp 9728 89
= 70 112
imp 9730 89
all 9731
imp 9732 89
= 70 148
imp 9734 89
all 9735
imp 9736 89
imp 9733 9737
spec 617 1 1243
spec 616 5 9739
spec 9738 168 9740
imp 677 725
imp 597 9742
spec 9743 1 1243
mp 597 9744 1243
spec 619 17 7420
spec 209 168 7418
mp 1758 9747 1243
mp 9729 9748 1243
mp 263 9746 9749
mp 632 9745 9750
mp 636 9741 9751
mp 9703 1243 9752
intro 9753
= 64 9694
spec 9701 5 1243
= 7540 9699
subst 1248 1 168 1243 1397
* 1 246
= 251 9759
spec 66 168 1243
spec 9760 5 9761
subst 9757 168 1 9758 9762
mp 9755 9756 9763
intro 9764
mp 9703 1243 9765
intro 9766
mp 9729 9754 9767
intro 9768
dne 9769
intro 9770
intro 9771
gen 9772
mp 9706 1243 9773
= 8 9694
imp 9775 89
all 9776
imp 9777 89
spec 3986 1 3987
spec 5014 1952 9779
mp 121 9780 1243
spec 627 1 1243
spec 626 6 9782
mp 9721 9783 9725
mp 9778 9781 9784
mp 9710 9774 9785
intro 9786
mp 9713 9727 9787
intro 9788
mp 9716 9717 9789
intro 9790
intro 9791
mp 121 1243 1243
intro 9793
intro 9794
mp 641 1243 9795
intro 9796
dne 9797
mp 121 9792 9798
intro 9799
mp 639 1243 1243
intro 9801
intro 9802
mp 641 1243 9803
intro 9804
dne 9805
mp 639 9800 9806
intro 9807
mp 642 1243 1243
intro 9809
intro 9810
mp 644 1243 9811
intro 9812
dne 9813
mp 642 9808 9814
intro 9815
mp 644 1243 4168
intro 9817
dne 9818
mp 597 9816 9819
intro 9820
mp 645 9821 1243
mp 9693 1243 9822
intro 9823
gen 9824
mp 647 1243 9825
intro 9826
dne 9827
intro 9828
gen 9829
mp 9619 9677 9830
gen 9831
mp 650 9606 9832
intro 9833
+ 5563 1
= 9835 69
imp 9836 89
all 9837
imp 9838 89
= 25 5563
imp 9840 89
all 9841
imp 9842 89
= 113 6397
imp 9844 89
all 9845
imp 9846 89
+ 6397 1
= 9848 5
imp 9849 89
all 9850
imp 9851 89
imp 9852 121
imp 9847 9853
spec 5015 1862 5016
spec 9854 59 9855
= 5 1862
imp 3063 121
spec 110 5 1243
spec 9858 1862 9859
= 1 5563
refl 1862
law 9862
subst 9861 1862 5 5586 9863
mp 9857 9860 9864
mp 9843 9856 9865
= 9848 148
imp 9867 89
all 9868
imp 9869 89
imp 597 9870
imp 7227 9871
= 147 1467
imp 9873 89
all 9874
imp 9875 89
imp 108 9876
imp 5065 9877
all 9878
spec 1626 5 1627
spec 9879 51 9880
spec 9872 1 9881
mp 4199 9882 4201
mp 597 9883 1243
mp 9839 9866 9884
intro 9885
gen 9886
gen 9887
mp 628 9834 9888
intro 9889
+ 8143 1
= 9891 1929
imp 9892 89
all 9893
imp 9894 89
= 6276 18
imp 9896 89
all 9897
imp 9898 89
imp 9899 5012
all 9900
spec 166 5 1243
spec 9901 1 9902
spec 164 51 9903
= 169 1929
imp 9905 89
all 9906
imp 9907 89
= 9891 168
imp 9909 89
all 9910
imp 9911 89
+ 6559 1
= 9913 246
imp 9914 89
all 9915
imp 9916 89
= 9913 5
imp 9918 89
all 9919
imp 9920 89
imp 1225 9921
imp 9917 9922
+ 5729 1
= 9924 17
imp 9925 89
all 9926
imp 9927 89
= 9924 5
imp 9929 89
all 9930
imp 9931 89
imp 108 9932
imp 9928 9933
all 9934
spec 125 1929 1243
spec 9935 6 9936
spec 9923 1926 9937
= 1929 6
imp 8145 9921
spec 110 1929 1243
spec 9940 6 9941
refl 6
law 9943
subst 9728 6 1839 8160 9944
subst 8145 1839 6 9945 8142
mp 9939 9942 9946
mp 9912 9938 9947
= 7 1929
imp 9949 89
all 9950
imp 9951 89
= 386 168
imp 9953 89
all 9954
imp 9955 89
imp 186 1225
imp 9956 9957
spec 2353 193 2354
spec 9958 1926 9959
mp 173 9960 1243
= 193 1926
imp 1925 186
spec 110 193 1243
spec 9963 1926 9964
subst 1930 1926 415 1928 1946
subst 1925 415 1926 9966 1948
mp 9962 9965 9967
mp 9952 9961 9968
mp 9908 9948 9969
mp 9895 9904 9970
intro 9971
gen 9972
gen 9973
mp 621 9890 9974
intro 9975
= 6062 662
imp 9977 89
all 9978
imp 9979 89
* 112 64
= 9981 69
spec 9978 64 1243
* 127 6211
= 9984 1
* 606 5
* 1467 17
= 9987 7540
refl 9986
law 9989
subst 9988 606 17 1243 9990
= 1 9987
spec 6914 1 6915
spec 6442 5 9993
subst 9992 9986 9981 9994 9990
subst 9985 9986 69 9991 9995
mp 9982 9983 9996
intro 9997
mp 9980 1243 9998
intro 9999
gen 10000
mp 609 1243 10001
intro 10002
dne 10003
intro 10004
gen 10005
gen 10006
gen 10007
mp 618 9976 10008
intro 10009
+ 1132 1
= 10011 69
imp 10012 89
all 10013
imp 10014 89
= 10011 5
imp 10016 89
all 10017
imp 10018 89
imp 10019 597
imp 1136 10020
spec 9658 1132 9659
spec 10021 59 10022
= 51 1132
= 51 1
imp 10025 597
spec 110 51 1243
spec 10026 1132 10027
mp 10024 10028 2073
mp 1136 10023 10029
= 10011 148
imp 10031 89
all 10032
imp 10033 89
imp 597 10034
imp 787 10035
= 5084 1467
imp 10037 89
all 10038
imp 10039 89
imp 108 10040
imp 673 10041
all 10042
spec 5099 5 5100
spec 10043 51 10044
spec 10036 1 10045
mp 593 10046 1243
mp 597 10047 1243
mp 10015 10030 10048
intro 10049
intro 10050
gen 10051
gen 10052
mp 605 10010 10053
intro 10054
= 224 2392
imp 10056 89
all 10057
imp 10058 89
+ 2397 127
= 17 10060
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
imp 10059 10065
imp 10066 89
imp 10067 89
imp 2386 10068
imp 10069 89
imp 10070 89
imp 357 10071
imp 10072 89
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
all 10077
imp 10078 89
= 386 2392
imp 10080 89
all 10081
imp 10082 89
+ 2397 112
= 17 10084
imp 10085 89
all 10086
imp 10087 89
imp 10088 89
imp 10083 10089
imp 10090 89
imp 10091 89
imp 2386 10092
imp 10093 89
imp 10094 89
imp 357 10095
imp 10096 89
imp 10097 89
all 10098
imp 10099 89
imp 10100 89
all 10101
imp 10102 89
imp 10103 104
imp 10079 10104
all 10105
all 10106
imp 587 10107
all 10108
imp 361 465
all 10110
all 10111
= 224 344
imp 10113 89
all 10114
imp 10115 89
+ 349 127
= 17 10117
imp 10118 89
all 10119
imp 10120 89
imp 10121 89
imp 10116 10122
imp 10123 89
imp 10124 89
imp 10112 10125
imp 10126 89
imp 10127 89
imp 357 10128
imp 10129 89
imp 10130 89
all 10131
imp 10132 89
imp 10133 89
all 10134
imp 10135 89
imp 10112 399
imp 10137 89
imp 10138 89
imp 357 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
imp 10147 104
imp 10136 10148
all 10149
all 10150
ind 587
imp 361 517
all 10153
all 10154
imp 10155 399
imp 10156 89
imp 10157 89
imp 357 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
imp 10163 89
all 10164
imp 10165 89
imp 10166 411
spec 413 17 1243
spec 10167 1 10168
mp 10147 10169 1243
subst 1248 1 51 10170 1397
spec 10167 5 10168
mp 10136 10172 1243
subst 3063 51 1 10171 10173
intro 10174
intro 10175
gen 10176
gen 10177
mp 10151 10152 10178
imp 2755 1359
all 10180
all 10181
= 386 3806
imp 10183 89
all 10184
imp 10185 89
+ 3811 112
= 17 10187
imp 10188 89
all 10189
imp 10190 89
imp 10191 89
imp 10186 10192
imp 10193 89
imp 10194 89
imp 10182 10195
imp 10196 89
imp 10197 89
imp 357 10198
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
= 17 6054
imp 10207 89
imp 10206 10208
imp 10209 89
imp 10210 89
all 10211
= 386 2431
imp 10213 89
all 10214
imp 10215 89
+ 2436 112
= 17 10217
imp 10218 89
all 10219
imp 10220 89
imp 10221 89
imp 10216 10222
imp 10223 89
imp 10224 89
imp 2425 10225
imp 10226 89
imp 10227 89
imp 357 10228
imp 10229 89
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
imp 4020 2559
all 10237
all 10238
= 386 4003
imp 10240 89
all 10241
imp 10242 89
+ 4008 112
= 17 10244
imp 10245 89
all 10246
imp 10247 89
imp 10248 89
imp 10243 10249
imp 10250 89
imp 10251 89
imp 10239 10252
imp 10253 89
imp 10254 89
imp 357 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
= 5 5392
imp 10264 89
imp 10263 10265
imp 10266 89
imp 10267 89
all 10268
imp 10269 89
imp 10236 10270
imp 448 2559
all 10272
all 10273
imp 10274 485
imp 10275 89
imp 10276 89
imp 357 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
all 10283
imp 10284 89
imp 500 2611
all 10286
all 10287
imp 10288 536
imp 10289 89
imp 10290 89
imp 357 10291
imp 10292 89
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
= 5 5726
imp 10300 89
imp 10299 10301
imp 10302 89
imp 10303 89
all 10304
imp 10305 89
imp 10285 10306
all 10307
spec 558 112 1243
spec 10308 17 10309
spec 10271 5 10310
mp 10079 10311 1243
= 17 5392
imp 10313 89
imp 10263 10314
imp 10315 89
imp 10316 89
all 10317
= 224 2431
imp 10319 89
all 10320
imp 10321 89
+ 2436 127
= 17 10323
imp 10324 89
all 10325
imp 10326 89
imp 10327 89
imp 10322 10328
imp 10329 89
imp 10330 89
imp 2425 10331
imp 10332 89
imp 10333 89
imp 357 10334
imp 10335 89
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
all 10340
imp 10341 89
imp 2497 89
imp 2562 10343
imp 10344 89
imp 10345 89
imp 357 10346
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
imp 2862 2611
all 10355
all 10356
* 2418 5
s 10358
= 386 10359
imp 10360 89
all 10361
imp 10362 89
* 1 10359
+ 10364 112
= 17 10365
imp 10366 89
all 10367
imp 10368 89
imp 10369 89
imp 10363 10370
imp 10371 89
imp 10372 89
imp 10357 10373
imp 10374 89
imp 10375 89
imp 357 10376
imp 10377 89
imp 10378 89
all 10379
imp 10380 89
imp 10381 89
all 10382
imp 10383 89
imp 10384 10301
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
imp 10354 10389
imp 448 2611
all 10391
all 10392
imp 10393 485
imp 10394 89
imp 10395 89
imp 357 10396
imp 10397 89
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
all 10402
imp 10403 89
* 5 2900
s 10405
+ 10406 1
= 10407 368
imp 10408 89
all 10409
imp 10410 89
+ 373 10405
= 127 10412
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
imp 10411 10417
imp 10418 89
imp 292 10419
imp 500 10420
all 10421
all 10422
imp 10423 536
imp 10424 89
imp 10425 89
imp 357 10426
imp 10427 89
imp 10428 89
all 10429
imp 10430 89
imp 10431 89
all 10432
imp 10433 89
= 5 8307
imp 10435 89
imp 10434 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 10404 10441
all 10442
spec 558 127 1243
spec 10443 112 10444
spec 10390 5 10445
mp 10342 10446 1243
= 112 17
= 5411 1
mp 10313 1243 1243
intro 10450
intro 10451
mp 10315 1243 10452
intro 10453
dne 10454
subst 5379 17 5392 10455 5386
= 5411 5726
= 224 4003
imp 10458 89
all 10459
imp 10460 89
+ 4008 127
= 17 10462
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
imp 10461 10467
imp 10468 89
imp 10469 89
imp 10239 10470
imp 10471 89
imp 10472 89
imp 357 10473
imp 10474 89
imp 10475 89
all 10476
imp 10477 89
imp 10478 89
all 10479
imp 10480 89
= 1422 10359
imp 10482 89
all 10483
imp 10484 89
+ 10364 225
= 17 10486
imp 10487 89
all 10488
imp 10489 89
imp 10490 89
imp 10485 10491
imp 10492 89
imp 10493 89
imp 10357 10494
imp 10495 89
imp 10496 89
imp 357 10497
imp 10498 89
imp 10499 89
all 10500
imp 10501 89
imp 10502 89
all 10503
imp 10504 89
imp 10384 3063
imp 10505 10506
= 169 2595
imp 10508 89
all 10509
imp 10510 89
imp 10511 10420
all 10512
all 10513
* 2498 5
s 10515
= 224 10516
imp 10517 89
all 10518
imp 10519 89
* 1 10516
+ 10521 127
= 17 10522
imp 10523 89
all 10524
imp 10525 89
imp 10526 89
imp 10520 10527
imp 10528 89
imp 10529 89
imp 10514 10530
imp 10531 89
imp 10532 89
imp 357 10533
imp 10534 89
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
all 10539
imp 10540 89
= 386 10516
imp 10542 89
all 10543
imp 10544 89
+ 10521 112
= 17 10546
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
imp 10545 10551
imp 10552 89
imp 10553 89
imp 10514 10554
imp 10555 89
imp 10556 89
imp 357 10557
imp 10558 89
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
imp 10565 104
imp 10541 10566
all 10567
spec 10568 5 1243
spec 10507 1 10569
= 112 1020
imp 10571 89
imp 10481 10572
mp 10481 1243 1243
intro 10574
intro 10575
mp 10573 1243 10576
intro 10577
dne 10578
mp 10481 10570 10579
mp 10263 1243 1243
intro 10581
intro 10582
mp 10315 1243 10583
intro 10584
dne 10585
mp 10263 10580 10586
refl 1020
law 10588
subst 10457 5 1 10587 10589
subst 10449 5392 17 10456 10590
mp 10571 1243 1243
intro 10592
intro 10593
mp 10573 1243 10594
intro 10595
dne 10596
subst 4672 1020 17 10591 10597
mp 10448 1243 10598
intro 10599
gen 10600
mp 10318 10447 10601
intro 10602
dne 10603
mp 37 1243 10604
intro 10605
gen 10606
mp 10212 10312 10607
intro 10608
dne 10609
intro 10610
intro 10611
gen 10612
gen 10613
intro 10614
gen 10615
mp 10109 10179 10616
gen 10617
mp 589 10055 10618
intro 10619
imp 10212 89
= 112 5392
imp 10622 89
imp 10263 10623
imp 10624 89
imp 10625 89
all 10626
imp 10627 89
s 8774
= 7 10629
imp 10630 89
all 10631
imp 10632 89
* 1 10629
+ 10634 5
= 112 10635
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
imp 10633 10640
imp 10641 89
imp 10642 89
all 10643
imp 2659 89
all 10645
imp 10646 89
all 10647
spec 442 5 1243
spec 10648 1 10649
spec 440 112 10650
= 127 5726
imp 10652 89
imp 10384 10653
imp 10654 89
imp 10655 89
all 10656
imp 10657 89
spec 10656 1 1243
= 127 350
imp 10660 89
all 10661
imp 10662 89
imp 10663 89
imp 348 10664
imp 10665 89
= 362 285
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
imp 283 10671
imp 10672 89
= 362 1351
imp 10674 89
all 10675
imp 10676 89
imp 10677 89
imp 1350 10678
imp 10679 89
imp 10673 10680
imp 2755 10681
all 10682
all 10683
= 169 3806
imp 10685 89
all 10686
imp 10687 89
+ 3811 17
= 127 10689
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
imp 10688 10694
imp 10695 89
imp 10696 89
imp 10684 10697
imp 10698 89
imp 10699 89
imp 10666 10700
imp 10701 89
imp 10702 89
all 10703
imp 10704 89
spec 10261 17 1243
= 342 2728
imp 10707 89
all 10708
imp 10709 89
+ 2733 51
= 112 10711
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
imp 10710 10716
imp 10717 89
* 366 127
s 10719
= 504 10720
imp 10721 89
all 10722
imp 10723 89
* 1 10720
+ 10725 502
= 225 10726
imp 10727 89
all 10728
imp 10729 89
imp 10730 89
imp 10724 10731
imp 10732 89
imp 963 10733
imp 500 10734
all 10735
all 10736
imp 10737 10643
imp 10738 89
imp 10739 89
imp 10718 10740
imp 10741 89
spec 10703 5 1243
mp 10718 1243 1243
= 386 2418
imp 10745 89
all 10746
imp 10747 89
* 1176 225
s 10749
= 1346 10750
imp 10751 89
all 10752
imp 10753 89
* 1 10750
+ 10755 1344
= 362 10756
imp 10757 89
all 10758
imp 10759 89
imp 10760 89
imp 10754 10761
imp 10762 89
imp 3498 10763
imp 10748 10764
* 366 362
s 10766
= 2546 10767
imp 10768 89
all 10769
imp 10770 89
* 1 10767
+ 10772 2544
= 449 10773
imp 10774 89
all 10775
imp 10776 89
imp 10777 89
imp 10771 10778
imp 10779 89
imp 820 10780
imp 2502 10781
all 10782
spec 10783 5 1243
spec 10765 1 10784
= 3729 2379
imp 10786 89
all 10787
imp 10788 89
imp 3749 1225
imp 4047 10790
spec 2353 362 2354
spec 10791 444 10792
mp 500 10793 1243
spec 102 362 1243
mp 10789 10794 10795
mp 2383 10785 10796
mp 963 10797 1243
intro 10798
intro 10799
gen 10800
gen 10801
mp 10737 1243 10802
mp 10642 10803 1243
intro 10804
mp 10739 10744 10805
intro 10806
mp 10742 10743 10807
intro 10808
mp 10705 10706 10809
intro 10810
mp 10263 1243 10811
* 2390 17
s 10813
= 365 10814
imp 10815 89
all 10816
imp 10817 89
* 1 10814
+ 10819 363
= 112 10820
imp 10821 89
all 10822
imp 10823 89
imp 10824 89
imp 10818 10825
imp 10826 89
= 224 10814
imp 10828 89
all 10829
imp 10830 89
+ 10819 127
= 112 10832
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
imp 10831 10837
imp 10838 89
* 2429 112
s 10840
= 1422 10841
imp 10842 89
all 10843
imp 10844 89
* 1 10841
+ 10846 225
= 127 10847
imp 10848 89
all 10849
imp 10850 89
imp 10851 89
imp 10845 10852
imp 10853 89
= 7 10841
imp 10855 89
all 10856
imp 10857 89
+ 10846 5
= 127 10859
imp 10860 89
all 10861
imp 10862 89
imp 10863 89
imp 10858 10864
imp 10865 89
imp 10866 4672
imp 10854 10867
* 2482 127
s 10869
= 169 10870
imp 10871 89
all 10872
imp 10873 89
* 1 10870
+ 10875 17
= 225 10876
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
imp 10874 10881
imp 10882 89
= 7 10870
imp 10884 89
all 10885
imp 10886 89
+ 10875 5
= 225 10888
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
imp 10887 10893
imp 10894 89
imp 10895 104
imp 10883 10896
all 10897
imp 3498 104
imp 3486 10899
all 10900
all 10901
= 449 314
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
imp 312 10907
imp 10908 89
= 449 326
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
imp 325 10914
imp 10915 89
imp 10916 104
imp 10909 10917
all 10918
all 10919
all 10920
spec 339 17 1243
spec 10921 5 10922
spec 10902 223 10923
spec 10898 112 10924
spec 10868 5392 10925
mp 10839 10926 1243
= 1422 226
imp 10928 89
all 10929
imp 10930 89
= 1440 444
imp 10932 89
all 10933
imp 10934 89
* 444 112
s 10936
= 7 10937
imp 10938 89
all 10939
imp 10940 89
* 1 10937
+ 10942 5
= 127 10943
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
imp 10941 10948
imp 10949 89
= 452 10841
imp 10951 89
all 10952
imp 10953 89
+ 10846 450
= 127 10955
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
imp 10954 10960
imp 10961 89
imp 10950 10962
imp 10935 10963
imp 2383 10734
all 10965
spec 10966 127 1243
spec 10964 1 10967
spec 92 223 1243
mp 10931 10968 10969
mp 10642 10970 1243
mp 10827 10927 10971
mp 10622 10812 10972
intro 10973
mp 10625 10659 10974
intro 10975
mp 10658 1243 10976
intro 10977
gen 10978
mp 10644 10651 10979
intro 10980
dne 10981
intro 10982
mp 484 1243 1243
intro 10984
intro 10985
mp 486 1243 10986
intro 10987
dne 10988
mp 484 10983 10989
intro 10990
mp 468 1243 1243
intro 10992
intro 10993
mp 486 1243 10994
intro 10995
dne 10996
mp 468 10991 10997
intro 10998
mp 487 1243 1243
intro 11000
intro 11001
mp 489 1243 11002
intro 11003
dne 11004
mp 487 10999 11005
intro 11006
mp 489 1243 3388
intro 11008
dne 11009
mp 357 11007 11010
intro 11011
mp 490 11012 1243
mp 10628 1243 11013
intro 11014
gen 11015
mp 492 1243 11016
intro 11017
dne 11018
mp 10621 1243 11019
intro 11020
gen 11021
mp 495 1243 11022
intro 11023
dne 11024
intro 11025
gen 11026
gen 11027
gen 11028
mp 559 10620 11029
intro 11030
imp 301 89
all 11032
+ 764 5
= 11034 17
imp 11035 89
all 11036
imp 11037 89
imp 11038 89
imp 325 11039
imp 11040 89
imp 11041 89
all 11042
imp 11043 89
* 193 5
spec 431 11045 1243
spec 11044 17 11046
imp 333 89
all 11048
imp 11049 89
spec 11048 1 1243
= 11034 225
imp 11052 89
all 11053
imp 11054 89
imp 11055 89
imp 325 11056
imp 11057 89
imp 11058 333
* 690 1
+ 11060 5
= 11061 362
imp 11062 89
all 11063
imp 11064 89
imp 11065 89
imp 2460 11066
imp 11067 89
imp 11068 2469
all 11069
= 294 449
imp 11071 89
all 11072
imp 11073 89
imp 11074 89
imp 283 11075
imp 11076 89
= 449 285
imp 11078 89
all 11079
imp 11080 89
imp 11081 89
imp 283 11082
imp 11083 89
imp 11077 11084
all 11085
all 11086
spec 436 112 1243
spec 11087 17 11088
spec 11070 5 11089
spec 11059 1 11090
mp 301 11091 1243
mp 292 11051 11092
intro 11093
mp 11050 1243 11094
intro 11095
gen 11096
mp 11033 11047 11097
intro 11098
dne 11099
gen 11100
gen 11101
gen 11102
mp 443 11031 11103
intro 11104
mp 283 1243 1243
intro 11106
intro 11107
mp 300 1243 11108
intro 11109
dne 11110
mp 283 1243 11111
mp 298 1243 1243
intro 11113
intro 11114
mp 300 1243 11115
intro 11116
dne 11117
spec 316 1 1243
= 225 1
+ 4949 17
= 11121 42
= 764 313
spec 66 279 1243
spec 11123 1 11124
refl 294
law 11126
subst 11122 293 284 11125 11127
= 1 11121
subst 11129 294 127 1243 11127
subst 11120 294 285 11128 11130
mp 286 11119 11131
intro 11132
mp 318 1243 11133
intro 11134
gen 11135
mp 297 11118 11136
intro 11137
dne 11138
mp 289 11112 11139
intro 11140
intro 11141
gen 11142
gen 11143
gen 11144
gen 11145
mp 437 11105 11146
intro 11147
= 264 168
imp 11149 89
all 11150
imp 11151 89
imp 11152 89
imp 263 11153
imp 11154 89
imp 11155 89
all 11156
imp 11157 89
imp 430 11158
all 11159
= 7 168
imp 11161 89
all 11162
imp 11163 89
+ 8906 5
= 11165 0
imp 11166 89
all 11167
imp 11168 89
imp 11169 89
imp 11164 11170
imp 11171 89
imp 11172 89
all 11173
imp 11174 89
ind 430
+ 58 0
= 11177 0
imp 11178 89
all 11179
imp 11180 89
imp 11181 89
imp 419 11182
imp 11183 89
spec 11173 0 1243
* 193 0
+ 11186 0
= 11187 0
spec 11179 0 1243
* 6 0
+ 11190 0
= 11191 1
mul0 193
law 11193
add0 11186
law 11195
subst 11192 11186 0 11194 11196
mp 11188 11189 11197
intro 11198
mp 11181 9650 11199
intro 11200
mp 11184 11185 11201
intro 11202
mp 11175 11176 11203
+ 234 5
= 11205 246
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
imp 7205 11210
imp 11211 89
imp 11212 89
all 11213
imp 11214 89
mp 424 1243 1243
intro 11216
intro 11217
mp 426 1243 11218
intro 11219
dne 11220
+ 8296 5
= 11222 223
imp 11223 89
all 11224
imp 11225 89
imp 11226 89
imp 7296 11227
imp 11228 89
imp 11229 89
all 11230
imp 11231 89
= 6 246
imp 11233 89
= 1657 223
imp 11235 89
all 11236
imp 11237 89
+ 234 168
= 11239 246
imp 11240 89
all 11241
imp 11242 89
imp 11243 89
imp 11238 11244
imp 11245 89
spec 11230 6 1243
imp 8141 89
imp 11248 1753
imp 1225 11249
spec 210 6 1243
spec 11250 246 11251
mp 4207 11252 1243
mp 11234 11253 1243
mp 11238 1243 11254
+ 251 6
= 11256 168
spec 11241 1 1243
+ 231 168
= 11259 1
s 264
+ 231 17
s 11262
= 11263 193
refl 11261
law 11265
subst 11264 264 17 1243 11266
addS 251 5
law 11268
subst 11260 11261 168 11267 11269
mp 11257 11258 11270
intro 11271
mp 11243 11255 11272
intro 11273
mp 11246 11247 11274
intro 11275
mp 11232 1243 11276
intro 11277
+ 234 0
= 11279 246
imp 11280 89
all 11281
imp 11282 89
imp 11283 89
imp 5073 11284
imp 11285 89
spec 11230 0 1243
spec 419 112 1243
mp 5073 1243 11288
* 246 193
+ 11290 0
= 11291 168
spec 11281 193 1243
* 223 6
+ 11294 0
= 11295 1
+ 251 246
+ 231 223
= 11298 1
+ 64 1
+ 64 168
= 11300 11301
= 1 223
subst 9728 6 246 1243 9944
refl 246
law 11305
subst 11303 246 6 11304 11306
+ 58 6
refl 11308
law 11309
subst 11302 6 246 11307 11310
subst 11299 11256 168 11270 11311
mulS 246 1
law 11313
add0 11290
law 11315
subst 11296 11290 11297 11314 11316
subst 11296 11297 168 11312 11317
mp 11292 11293 11318
intro 11319
mp 11283 11289 11320
intro 11321
mp 11286 11287 11322
intro 11323
mp 11232 1243 11324
intro 11325
mp 11234 11278 11326
intro 11327
dne 11328
mp 11232 1243 11329
intro 11330
gen 11331
mp 423 11221 11332
intro 11333
dne 11334
intro 11335
mp 263 1243 1243
intro 11337
intro 11338
mp 426 1243 11339
intro 11340
dne 11341
mp 263 11336 11342
mp 11215 1243 11343
intro 11344
gen 11345
mp 429 1243 11346
intro 11347
dne 11348
intro 11349
gen 11350
mp 11160 11204 11351
gen 11352
mp 432 11148 11353
intro 11354
imp 97 419
spec 175 0 1243
spec 11356 1 11357
mp 97 11358 7187
gen 11359
mp 420 11355 11360
intro 11361
= 5 51
= 17 51
= 224 2728
imp 11365 89
all 11366
imp 11367 89
+ 2733 127
= 112 11369
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
imp 11368 11374
imp 11375 89
= 112 1
imp 2741 11377
imp 11376 11378
= 169 2690
imp 11380 89
all 11381
imp 11382 89
+ 2695 17
= 127 11384
imp 11385 89
all 11386
imp 11387 89
imp 11388 89
imp 11383 11389
imp 11390 89
= 7 2690
imp 11392 89
all 11393
imp 11394 89
+ 2695 5
= 127 11396
imp 11397 89
all 11398
imp 11399 89
imp 11400 89
imp 11395 11401
imp 11402 89
imp 11403 104
imp 11391 11404
all 11405
= 362 314
imp 11407 89
all 11408
imp 11409 89
imp 11410 89
imp 312 11411
imp 11412 89
= 362 326
imp 11414 89
all 11415
imp 11416 89
imp 11417 89
imp 325 11418
imp 11419 89
imp 11420 104
imp 11413 11421
all 11422
all 11423
all 11424
spec 339 5 1243
spec 11425 1 11426
spec 337 0 11427
spec 11406 17 11428
spec 11379 51 11429
mp 398 11430 1243
mp 357 11431 1243
intro 11432
mp 398 1243 1243
intro 11434
intro 11435
mp 400 1243 11436
intro 11437
dne 11438
mp 398 11433 11439
intro 11440
mp 385 1243 1243
intro 11442
intro 11443
mp 400 1243 11444
intro 11445
dne 11446
mp 385 11441 11447
intro 11448
mp 401 1243 1243
intro 11450
intro 11451
mp 403 1243 11452
intro 11453
dne 11454
mp 401 11449 11455
intro 11456
mp 403 1243 3388
intro 11458
dne 11459
mp 357 11457 11460
intro 11461
mp 404 11462 1243
mp 11364 1243 11463
intro 11464
gen 11465
mp 406 1243 11466
intro 11467
dne 11468
mp 11363 1243 11469
intro 11470
gen 11471
mp 409 1243 11472
intro 11473
dne 11474
intro 11475
gen 11476
gen 11477
mp 414 11362 11478
intro 11479
+ 764 17
= 11481 225
imp 11482 89
all 11483
imp 11484 89
imp 11485 89
imp 312 11486
imp 11487 89
+ 5126 112
= 11489 362
imp 11490 89
all 11491
imp 11492 89
imp 11493 89
imp 4930 11494
imp 11495 89
= 7 4280
imp 11497 89
all 11498
imp 11499 89
+ 5126 5
= 11501 362
imp 11502 89
all 11503
imp 11504 89
imp 11505 89
imp 11500 11506
imp 11507 89
imp 11508 3063
imp 11496 11509
+ 5138 17
= 11511 449
imp 11512 89
all 11513
imp 11514 89
imp 11515 89
imp 4319 11516
imp 11517 89
= 7 4315
imp 11519 89
all 11520
imp 11521 89
+ 5138 5
= 11523 449
imp 11524 89
all 11525
imp 11526 89
imp 11527 89
imp 11522 11528
imp 11529 89
imp 11530 104
imp 11518 11531
all 11532
= 252 501
imp 11534 89
all 11535
imp 11536 89
imp 11537 89
imp 250 11538
imp 11539 89
= 264 501
imp 11541 89
all 11542
imp 11543 89
imp 11544 89
imp 263 11545
imp 11546 89
imp 11547 104
imp 11540 11548
all 11549
all 11550
spec 276 127 1243
spec 11551 278 11552
spec 11533 5 11553
spec 11510 1 11554
+ 4285 5
= 362 11556
imp 11557 89
all 11558
imp 11559 89
imp 11560 89
imp 11500 11561
imp 11562 89
imp 11563 11508
+ 5160 5
= 11565 449
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
imp 811 11570
imp 11571 89
imp 820 11572
all 11573
= 501 285
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
imp 283 11579
imp 11580 89
= 294 501
imp 11582 89
all 11583
imp 11584 89
imp 11585 89
imp 283 11586
imp 11587 89
imp 11581 11588
all 11589
all 11590
spec 305 127 1243
spec 11591 112 11592
spec 11574 17 11593
spec 11564 5 11594
mp 321 11595 1243
mp 11488 11555 11596
spec 11564 1 11594
mp 333 11598 1243
mp 11058 11597 11599
intro 11600
intro 11601
gen 11602
gen 11603
gen 11604
gen 11605
gen 11606
mp 340 11480 11607
intro 11608
mp 291 1243 11108
intro 11610
dne 11611
mp 283 1243 11612
spec 11483 1 1243
= 11121 1
subst 11615 285 127 4871 11128
mp 295 11614 11616
intro 11617
mp 11485 1243 11618
intro 11619
gen 11620
mp 288 4861 11621
intro 11622
dne 11623
mp 298 11613 11624
intro 11625
intro 11626
gen 11627
gen 11628
gen 11629
gen 11630
mp 306 11609 11631
intro 11632
imp 236 89
all 11634
= 232 11262
= 5513 3993
= 127 112
imp 11637 11638
= 5730 13
= 225 5
imp 11640 11641
all 11642
spec 46 112 1243
spec 11643 17 11644
spec 11639 231 11645
+ 8774 127
= 11647 1
= 362 1
+ 8296 112
+ 8774 112
= 11650 11651
imp 632 3063
imp 121 11653
spec 214 5 1243
spec 11654 1 11655
= 386 226
imp 11657 89
all 11658
imp 11659 89
= 224 444
imp 11661 89
all 11662
imp 11663 89
+ 521 112
= 11665 362
+ 8296 127
= 11667 362
imp 11668 204
imp 11666 11669
imp 11664 11670
= 1422 2379
imp 11672 89
all 11673
imp 11674 89
+ 3805 127
= 11676 449
* 444 1
+ 11678 225
= 11679 449
imp 11680 204
imp 11677 11681
imp 11675 11682
all 11683
= 1440 2418
imp 11685 89
all 11686
imp 11687 89
+ 4002 225
= 11689 501
* 2379 1
+ 11691 17
= 11692 501
imp 11693 204
imp 11690 11694
imp 11688 11695
all 11696
all 11697
= 224 2498
imp 11699 89
all 11700
imp 11701 89
+ 10358 112
= 11703 939
* 2418 1
+ 11705 17
= 11706 939
imp 11707 204
imp 11704 11708
imp 11702 11709
all 11710
all 11711
all 11712
= 232 2543
= 235 2543
imp 11715 204
imp 11714 11716
imp 230 11717
all 11718
all 11719
all 11720
all 11721
spec 244 225 1243
spec 11722 127 11723
spec 11713 17 11724
spec 11698 112 11725
spec 11684 1 11726
spec 11671 5 11727
mp 11660 11728 1243
mp 236 11729 1243
mp 233 11730 1243
mp 108 11656 11731
= 1422 444
imp 11733 89
all 11734
imp 11735 89
= 11647 362
= 11650 362
imp 11738 632
imp 11737 11739
imp 11736 11740
= 1440 2379
imp 11742 89
all 11743
imp 11744 89
+ 3805 225
= 11746 449
+ 11678 127
= 11748 449
imp 11749 204
imp 11747 11750
imp 11745 11751
all 11752
= 3135 2418
imp 11754 89
all 11755
imp 11756 89
+ 4002 362
= 11758 501
imp 11759 11694
imp 11757 11760
all 11761
all 11762
spec 11713 112 11724
spec 11763 17 11764
spec 11753 5 11765
spec 11741 1 11766
mp 230 11767 1243
mp 233 11768 1243
mp 236 11769 1243
mp 204 11732 11770
subst 3100 5 1 11771 3102
subst 1248 1 5 11772 1397
refl 11262
law 11774
subst 11652 5 1 11773 11775
= 1 11665
refl 235
law 11778
subst 11777 235 225 1243 11779
subst 11649 235 11262 11776 11780
subst 11648 225 11262 11781 1243
mp 11636 11646 11782
mp 10448 1243 11783
intro 11784
gen 11785
mp 11635 1243 11786
intro 11787
dne 11788
mp 37 1243 11789
intro 11790
gen 11791
mp 255 1243 11792
intro 11793
dne 11794
intro 11795
mp 268 1243 1243
intro 11797
intro 11798
mp 270 1243 11799
intro 11800
dne 11801
mp 268 11796 11802
intro 11803
mp 270 1243 11339
intro 11805
dne 11806
mp 263 11804 11807
intro 11808
mp 271 11809 1243
intro 11810
mp 256 1243 1243
intro 11812
intro 11813
mp 258 1243 11814
intro 11815
dne 11816
mp 256 11811 11817
intro 11818
mp 250 1243 1243
intro 11820
intro 11821
mp 258 1243 11822
intro 11823
dne 11824
mp 250 11819 11825
intro 11826
mp 259 11827 1243
intro 11828
intro 11829
gen 11830
gen 11831
gen 11832
gen 11833
mp 277 11633 11834
intro 11835
s 11647
+ 11837 1
= 11838 11647
imp 11839 89
all 11840
imp 11841 89
spec 181 232 1243
+ 11665 1
= 11844 11647
imp 11845 89
all 11846
imp 11847 89
= 11838 11665
imp 11849 89
all 11850
imp 11851 89
+ 10936 225
s 11853
+ 11854 1
* 444 17
+ 11856 127
= 11855 11857
imp 11858 89
all 11859
imp 11860 89
+ 11857 1
= 11862 5
imp 11863 89
all 11864
imp 11865 89
= 11855 5
imp 11867 89
all 11868
imp 11869 89
imp 11866 11870
imp 11861 11871
* 2379 127
+ 11873 362
s 11874
+ 11875 1
= 11876 17
imp 11877 89
all 11878
imp 11879 89
= 11876 5
imp 11881 89
all 11882
imp 11883 89
imp 108 11884
imp 11880 11885
all 11886
s 232
spec 125 11888 1243
spec 11887 235 11889
spec 11872 232 11890
+ 8774 226
+ 11892 1
= 11893 11665
imp 11894 89
all 11895
imp 11896 89
= 11838 11892
imp 11898 89
all 11899
imp 11900 89
+ 10936 444
= 11855 11902
imp 11903 89
all 11904
imp 11905 89
+ 11902 1
= 11907 5
imp 11908 89
all 11909
imp 11910 89
imp 11911 11870
imp 11906 11912
spec 11887 11298 11889
spec 11913 235 11914
+ 8774 223
+ 11916 1
= 11917 11892
imp 11918 89
all 11919
imp 11920 89
= 11838 11916
imp 11922 89
all 11923
imp 11924 89
+ 10936 226
= 11855 11926
imp 11927 89
all 11928
imp 11929 89
+ 11926 1
= 11931 5
imp 11932 89
all 11933
imp 11934 89
imp 11935 11870
imp 11930 11936
+ 231 246
spec 11887 11938 11889
spec 11937 11298 11939
= 11888 11938
= 11837 1
imp 11942 11870
spec 110 11888 1243
spec 11943 11938 11944
= 1 11916
addS 231 112
law 11947
refl 11938
law 11949
subst 11946 11938 11888 11948 11950
mp 11941 11945 11951
mp 11925 11940 11952
+ 8774 1
= 11954 8774
imp 11955 89
all 11956
imp 11957 89
+ 10936 1
= 11959 10936
imp 11960 89
all 11961
imp 11962 89
+ 10936 5
= 11931 11964
imp 11965 89
all 11966
imp 11967 89
imp 1436 11968
imp 11963 11969
+ 11873 1
= 11971 11873
imp 11972 89
all 11973
imp 11974 89
+ 11873 17
+ 11976 1
+ 11873 5
= 11977 11978
imp 11979 89
all 11980
imp 11981 89
imp 108 11982
imp 11975 11983
all 11984
+ 3249 1
= 11986 112
imp 11987 89
all 11988
imp 11989 89
+ 3249 17
+ 11991 1
= 11992 135
imp 11993 89
all 11994
imp 11995 89
imp 108 11996
imp 11990 11997
all 11998
all 11999
spec 144 231 1243
spec 12000 231 12001
spec 11985 246 12002
spec 11970 223 12003
spec 92 231 1243
mp 11958 12004 12005
mp 230 12006 1243
mp 11921 11953 12007
mp 11901 11915 12008
+ 521 1
= 12010 11665
imp 12011 89
all 12012
imp 12013 89
= 11893 521
imp 12015 89
all 12016
imp 12017 89
= 11907 11856
imp 12019 89
all 12020
imp 12021 89
+ 11856 1
= 12023 5
imp 12024 89
all 12025
imp 12026 89
imp 12027 11911
imp 12022 12028
+ 11873 2379
+ 12030 1
= 12031 17
imp 12032 89
all 12033
imp 12034 89
= 12031 5
imp 12036 89
all 12037
imp 12038 89
imp 108 12039
imp 12035 12040
all 12041
spec 125 11298 1243
spec 12042 234 12043
spec 12029 235 12044
* 226 168
+ 12046 1
= 12047 521
imp 12048 89
all 12049
imp 12050 89
= 11893 12046
imp 12052 89
all 12053
imp 12054 89
* 444 246
= 11907 12056
imp 12057 89
all 12058
imp 12059 89
+ 12056 1
= 12061 5
imp 12062 89
all 12063
imp 12064 89
imp 12065 11911
imp 12060 12066
spec 12042 11294 12043
spec 12067 234 12068
= 11298 11294
= 11892 1
imp 12071 11911
spec 110 11298 1243
spec 12072 11294 12073
= 1 12046
mulS 223 5
law 12076
refl 11294
law 12078
subst 12075 11294 11298 12077 12079
mp 12070 12074 12080
mp 12055 12069 12081
= 12061 3805
imp 12083 89
all 12084
imp 12085 89
imp 1225 12086
imp 10935 12087
= 3135 2379
imp 12089 89
all 12090
imp 12091 89
* 2379 17
+ 12093 1
= 12094 4002
imp 12095 89
all 12096
imp 12097 89
imp 108 12098
imp 12092 12099
all 12100
= 3148 112
imp 12102 89
all 12103
imp 12104 89
* 2418 17
+ 12106 1
= 12107 148
imp 12108 89
all 12109
imp 12110 89
imp 108 12111
imp 12105 12112
all 12113
all 12114
spec 157 223 1243
spec 12115 223 12116
spec 12101 6 12117
spec 12088 1 12118
mp 10931 12119 10969
mp 186 12120 1243
mp 12051 12082 12121
mp 12018 12045 12122
= 235 235
spec 12012 17 1243
mp 12124 12125 11779
intro 12126
mp 12014 12123 12127
mp 11897 12009 12128
mp 11852 11891 12129
= 235 232
= 11665 1
imp 12132 11866
spec 110 235 1243
spec 12133 232 12134
= 1 11647
refl 232
law 12137
subst 12136 232 225 1243 12138
subst 12132 225 232 12139 1243
mp 12131 12135 12140
mp 11848 12130 12141
mp 11842 11843 12142
intro 12143
mp 186 12144 2040
intro 12145
dne 12146
intro 12147
intro 12148
intro 12149
gen 12150
gen 12151
gen 12152
gen 12153
gen 12154
gen 12155
mp 245 11836 12156
intro 12157
imp 1248 89
spec 209 5 7418
imp 640 632
spec 206 5 1243
spec 12161 1 12162
mp 200 12163 1243
mp 204 12160 12164
spec 9858 1 9859
subst 1248 1 5 1243 1397
mp 104 12166 12167
mp 108 1243 12168
intro 12169
mp 12159 12165 12170
intro 12171
gen 12172
gen 12173
mp 222 12158 12174
intro 12175
spec 2353 1 2354
spec 7181 5 12177
spec 3066 1 3067
mp 108 12179 1243
mp 187 12180 1243
mp 186 12178 12181
mp 204 12182 1243
mp 2335 2336 12183
intro 12184
dne 12185
intro 12186
intro 12187
gen 12188
gen 12189
mp 215 12176 12190
intro 12191
mp 192 9592 1243
spec 1489 1 1243
+ 223 5
= 12195 1
= 1 133
refl 135
law 12198
subst 12197 135 17 1243 12199
subst 5379 17 135 12200 5386
= 12195 128
+ 51 3993
+ 112 193
+ 127 6
= 1 12205
= 12205 1
+ 112 415
+ 127 1839
= 12209 1
+ 51 113
+ 51 3792
= 12212 415
spec 5955 1 5956
refl 12211
law 12215
subst 12213 113 3993 12214 12216
+ 127 415
+ 51 128
= 12218 12219
spec 5967 51 5968
spec 12220 1 12221
subst 12210 12211 12203 12217 12222
= 12205 128
refl 12204
law 12225
subst 12224 193 415 1948 12226
subst 12207 12208 12203 12223 12227
subst 12206 12204 12203 12228 12226
+ 6352 1
+ 5703 5
= 12231 1
+ 5703 1
= 12233 12219
spec 1846 112 1847
spec 12234 1 12235
subst 12232 12211 12203 12217 12236
= 12195 13
refl 386
law 12239
subst 12238 246 6352 6577 12240
subst 12196 12230 12203 12237 12241
subst 12196 12203 12204 12229 12242
subst 12202 193 5 8922 12243
subst 12196 135 17 12201 12244
mp 7176 12194 12245
intro 12246
mp 1491 1243 12247
intro 12248
gen 12249
mp 196 12193 12250
intro 12251
dne 12252
mp 7179 1243 12253
intro 12254
= 112 113
= 1 6563
refl 8146
law 12258
subst 12257 8146 17 8539 12259
subst 12256 0 1 9599 12260
subst 11377 25 5 1243 12261
mp 37 1243 12262
intro 12263
dne 12264
mp 7179 1243 12265
intro 12266
mp 192 12255 12267
intro 12268
dne 12269
mp 7179 1243 12270
intro 12271
gen 12272
mp 107 1243 12273
intro 12274
dne 12275
intro 12276
intro 12277
gen 12278
gen 12279
mp 211 12192 12280
intro 12281
= 8 168
imp 12283 89
all 12284
imp 12285 89
imp 1140 12286
all 12287
imp 206 12288
all 12289
imp 97 89
imp 12291 9623
all 12292
ind 206
mp 97 1243 7187
intro 12295
dne 12296
intro 12297
gen 12298
mp 12293 12294 12299
= 25 246
imp 12301 89
all 12302
imp 12303 89
spec 175 1 1243
spec 174 17 12305
imp 9685 677
spec 12307 1 1243
= 224 6
imp 12309 89
all 12310
imp 12311 89
imp 853 12312
spec 175 17 1243
spec 12313 1 12314
mp 121 12315 1243
subst 1247 193 5 8922 12316
mp 7179 1243 12317
intro 12318
mp 640 12308 12319
mp 632 12306 12320
subst 9681 193 5 8922 12321
mp 12304 1243 12322
intro 12323
gen 12324
mp 196 12193 12325
intro 12326
dne 12327
mp 12286 1243 12328
intro 12329
spec 97 6 1243
subst 1758 0 1 9599 12331
mp 12286 1243 12332
intro 12333
mp 192 12330 12334
intro 12335
dne 12336
intro 12337
gen 12338
intro 12339
gen 12340
mp 12290 12300 12341
mp 207 12282 12342
intro 12343
= 193 0
imp 12345 89
= 6 193
imp 12347 89
all 12348
imp 12349 89
imp 12346 12350
imp 198 12351
all 12352
= 0 0
imp 12354 89
= 0 193
imp 12356 89
all 12357
imp 12358 89
imp 12355 12359
ind 198
refl 0
law 12362
mp 12354 1243 12363
intro 12364
dne 12365
intro 12366
mp 12360 12361 12367
= 193 193
spec 12348 1 1243
refl 193
law 12371
mp 12369 12370 12372
intro 12373
intro 12374
intro 12375
gen 12376
mp 12353 12368 12377
mp 199 12344 12378
intro 12379
mp 186 12178 1243
spec 110 1 1243
spec 109 5 12382
subst 3100 5 1 1243 3102
mp 1248 12383 12384
mp 204 12381 12385
mp 2335 2336 12386
intro 12387
intro 12388
gen 12389
gen 12390
mp 190 12380 12391
intro 12392
nz 1
law 12394
+ 5 193
= 12396 1934
+ 1 6
= 12398 1932
= 6 0
imp 12399 12400
+ 1 168
= 12402 13
= 168 5
imp 12403 12404
all 12405
spec 46 193 1243
spec 12406 0 12407
spec 12401 5 12408
+ 17 6
= 12410 1
= 1 8146
refl 1934
law 12413
subst 12412 1934 5 8150 12414
subst 8125 5 1934 12415 1243
+ 17 1839
= 12417 1
+ 17 415
= 12419 8135
spec 5808 51 5809
spec 12420 1 12421
subst 12418 1844 8122 8133 12422
= 12410 25
refl 12396
law 12425
subst 12424 193 415 1948 12426
subst 12411 7035 8122 12423 12427
subst 12411 8122 7 8165 12428
subst 12411 7 1934 12416 12429
mp 12397 12409 12430
mp 12345 12395 12431
mp 89 1243 12432
intro 12433
gen 12434
mp 179 1243 12435
intro 12436
dne 12437
intro 12438
gen 12439
mp 182 12393 12440
intro 12441
spec 9954 1 1243
+ 246 5
= 12444 193
= 1 135
refl 25
law 12447
subst 12446 25 5 1243 12448
subst 3100 5 25 12449 3102
= 12444 1
+ 51 42
s 25
s 135
= 1 12454
= 12454 1
+ 42 51
+ 5 112
+ 12458 51
= 12459 1
+ 1 8126
spec 7036 17 7038
+ 1 8143
+ 5 6559
= 12464 8
refl 12463
law 12466
subst 12465 8143 8126 8534 12467
+ 12458 1
= 12469 5806
spec 22 17 5509
spec 12470 51 12471
subst 12460 12463 12461 12468 12472
subst 12460 12461 12452 12462 12473
s 42
= 1 12459
+ 42 0
s 12477
+ 12458 0
s 12479
= 12480 193
add0 42
law 12482
refl 12478
law 12484
subst 12481 12477 42 12483 12485
addS 42 0
law 12487
subst 12460 12478 12475 12486 12488
refl 12457
law 12490
subst 12476 12457 12475 12489 12491
= 12454 193
spec 3994 1 3995
refl 12453
law 12495
subst 12493 25 42 12494 12496
subst 12456 12475 12457 12492 12497
subst 12456 12457 12452 12474 12498
subst 12455 12453 12452 12499 12496
+ 6352 5
= 12501 1
+ 51 135
= 12503 415
refl 8135
law 12505
subst 12504 25 42 12494 12506
= 12230 12211
spec 1846 17 1847
spec 12508 1 12509
subst 12502 8135 12452 12507 12510
= 12444 13
refl 169
law 12513
subst 12512 168 8126 8549 12514
subst 12451 8134 12452 12511 12515
subst 12451 12452 12453 12500 12516
subst 12445 25 5 12450 12517
mp 170 12443 12518
intro 12519
mp 9956 1243 12520
intro 12521
gen 12522
mp 107 1243 12523
intro 12524
dne 12525
intro 12526
gen 12527
gen 12528
mp 176 12442 12529
intro 12530
spec 130 1 1243
+ 113 5
= 12533 18
= 6276 113
= 3792 112
imp 12535 12536
= 3654 8
= 3653 5
imp 12538 12539
all 12540
spec 40 113 1243
spec 12541 17 12542
spec 12537 5 12543
+ 3792 17
= 12545 1
+ 1 12458
+ 133 5
= 1 12548
= 12548 1
+ 17 127
+ 12551 5
= 12552 1
+ 5 3993
spec 32 112 5824
+ 17 3792
= 12556 25
refl 5806
law 12558
subst 12557 113 3993 12214 12559
+ 12551 1
+ 17 128
= 12561 12562
spec 5466 112 5467
spec 12563 1 12564
subst 12553 5806 12554 12560 12565
subst 12553 12554 12547 12555 12566
= 12548 13
spec 5955 5 5956
refl 159
law 12570
subst 12568 135 12458 12569 12571
subst 12550 12469 12547 12567 12572
subst 12549 159 12547 12573 12571
+ 3993 5
+ 5 127
+ 12576 17
= 12577 1
+ 1 135
+ 5 133
= 12580 8
refl 12579
law 12582
subst 12581 135 12458 12569 12583
+ 12576 1
= 12585 5976
spec 22 112 5509
spec 12586 5 12587
subst 12578 12579 12547 12584 12588
= 12545 42
refl 12533
law 12591
subst 12590 113 3993 12214 12592
subst 12546 12575 12547 12589 12593
subst 12546 12547 159 12574 12594
subst 12546 159 18 1243 12595
mp 12534 12544 12596
mp 114 12532 12597
intro 12598
mp 132 1243 12599
intro 12600
gen 12601
mp 162 1243 12602
intro 12603
dne 12604
intro 12605
gen 12606
gen 12607
gen 12608
mp 167 12531 12609
intro 12610
* 225 112
+ 12612 1
= 12613 146
imp 12614 89
all 12615
imp 12616 89
* 362 127
+ 12618 1
= 12619 12612
imp 12620 89
all 12621
imp 12622 89
+ 2238 6062
+ 12612 12624
= 12625 146
spec 12621 12624 1243
+ 2516 64
+ 12618 12628
= 12629 548
= 1 5348
refl 769
law 12632
subst 12631 769 127 1243 12633
subst 4868 127 769 12634 4870
* 5348 5
+ 2516 12636
+ 12618 12637
* 5348 1
= 12638 12639
= 1 3792
refl 113
law 12642
subst 12641 113 17 1243 12643
subst 5379 17 113 12644 5386
= 12638 1
+ 2238 989
+ 5392 12647
+ 64 12648
* 769 113
* 5348 3792
= 1 12651
= 12651 1
+ 5 225
* 12654 3993
+ 17 362
* 12656 12576
= 12657 1
+ 64 2238
+ 5392 989
+ 12659 12660
+ 6211 2516
+ 363 2387
+ 12662 12663
= 12664 1
+ 2238 12660
+ 64 12666
+ 2516 12663
+ 6211 12668
= 12669 6227
+ 2516 5436
+ 363 7572
= 12671 12672
spec 8593 5392 8594
spec 12673 989 12674
refl 12667
law 12676
subst 12670 12666 12648 12675 12677
+ 12662 1
+ 6211 7572
= 12679 12680
spec 6343 2238 6344
spec 12681 12660 12682
subst 12665 12667 12649 12678 12683
* 5 3993
* 225 3993
+ 12685 12686
* 17 12576
* 362 12576
+ 12688 12689
= 12690 1
+ 12659 12686
+ 12662 12689
= 12693 12679
= 12689 1
+ 5719 12612
+ 6035 12618
= 12697 1
+ 5392 12612
+ 363 12618
= 12700 5436
spec 6042 112 6043
refl 12699
law 12703
subst 12701 12612 989 12702 12704
+ 1 12618
= 12697 12706
refl 12696
law 12708
subst 12707 5719 5392 6044 12709
subst 12698 12699 12660 12705 12710
* 362 8
+ 6035 6041
= 12712 12713
* 449 8
* 449 5
+ 12716 8737
= 12715 12717
all 12718
spec 74 225 1243
spec 12719 1 12720
spec 12714 112 12721
subst 12695 12696 12660 12711 12722
refl 12692
law 12724
subst 12694 12686 12660 12723 12725
+ 1 12689
= 12690 12727
= 12688 1
+ 59 2238
+ 69 2516
= 12731 8413
refl 12730
law 12733
subst 12732 59 64 7628 12734
spec 5577 1 5578
spec 72 112 12736
subst 12729 12730 12659 12735 12737
refl 12687
law 12739
subst 12728 12685 12659 12738 12740
subst 12691 12692 12661 12726 12741
* 12656 1
+ 70 6041
= 12743 12744
* 135 1
+ 606 59
= 12746 12747
all 12748
spec 80 5 1243
spec 12749 225 12750
spec 12745 3993 12751
subst 12658 12687 12661 12742 12752
subst 12658 12661 12649 12684 12753
* 12654 113
* 12656 3792
= 12756 12743
refl 12755
law 12758
subst 12757 113 3993 12214 12759
* 1 3792
= 12651 12761
spec 5665 5 5666
refl 12650
law 12764
subst 12762 769 12654 12763 12765
subst 12653 12755 12655 12760 12766
subst 12653 12655 12649 12754 12767
subst 12652 12650 12649 12768 12765
+ 5392 2238
+ 64 12770
+ 989 12771
+ 363 2516
+ 6211 12773
+ 2387 12774
= 12775 1
+ 989 12770
+ 64 12777
+ 2387 12773
+ 6211 12779
= 12780 6227
= 12779 1
+ 989 2238
+ 5392 12783
+ 2387 2516
+ 363 12785
= 12786 5436
+ 2387 1
+ 1 2387
= 12788 12789
spec 15 989 1243
spec 12790 2238 12791
refl 12784
law 12793
subst 12787 12783 12647 12792 12794
+ 2387 5436
+ 363 12788
= 12796 12797
+ 2426 8
+ 2426 1
+ 5 12800
= 12799 12801
all 12802
spec 34 989 1243
spec 12803 5392 12804
spec 12798 2238 12805
subst 12782 12784 12648 12795 12806
refl 12778
law 12808
subst 12781 12777 12648 12807 12809
+ 2387 6227
+ 6211 12788
= 12811 12812
spec 12803 64 12804
spec 12813 12770 12814
subst 12776 12778 12649 12810 12815
* 769 1
+ 2238 12817
+ 989 12818
+ 2387 12637
= 12820 12788
= 12637 1
+ 64 5392
+ 2238 12823
+ 6211 363
+ 2516 12825
= 12826 1
+ 2238 5392
+ 64 12828
+ 2516 363
+ 6211 12830
= 12831 6227
spec 8414 5392 8415
refl 12829
law 12834
subst 12832 12828 12770 12833 12835
+ 2516 6227
= 12837 12680
spec 8593 64 8594
spec 12838 5392 12839
subst 12827 12829 12771 12836 12840
= 12637 7572
= 12636 1
* 12654 1
* 12656 5
= 12845 1
+ 59 5719
+ 69 6035
= 12848 1
+ 64 5719
+ 6211 6035
= 12851 6227
refl 12850
law 12853
subst 12852 5719 5392 6044 12854
= 12848 6048
refl 12847
law 12857
subst 12856 59 64 7628 12858
subst 12849 12850 12823 12855 12859
spec 12745 1 12751
subst 12846 12847 12823 12860 12861
= 12636 64
refl 12817
law 12864
subst 12863 769 12654 12763 12865
subst 12843 12844 12823 12862 12866
refl 12818
law 12868
subst 12842 12817 12823 12867 12869
subst 12822 12824 12771 12841 12870
refl 12819
law 12872
subst 12821 12818 12771 12871 12873
+ 1 12637
= 12638 12875
+ 12612 12818
refl 12877
law 12878
subst 12876 12612 989 12702 12879
subst 12646 12819 12772 12874 12880
subst 12646 12772 12649 12816 12881
subst 12646 12649 12650 12769 12882
subst 12640 113 17 12645 12883
subst 12630 769 127 12635 12884
mp 12626 12627 12885
intro 12886
mp 12623 1243 12887
intro 12888
gen 12889
mp 116 1243 12890
intro 12891
dne 12892
mp 12617 1243 12893
intro 12894
gen 12895
mp 131 1243 12896
intro 12897
dne 12898
intro 12899
intro 12900
gen 12901
gen 12902
gen 12903
gen 12904
mp 158 12611 12905
intro 12906
+ 225 112
+ 12908 1
= 12909 133
imp 12910 89
all 12911
imp 12912 89
+ 362 127
+ 12914 1
= 12915 12908
imp 12916 89
all 12917
imp 12918 89
+ 12908 8
= 12920 133
spec 12917 8 1243
+ 12914 18
= 12923 3993
+ 5348 1
= 12923 12925
= 12923 1
+ 112 225
+ 5 12928
+ 1 12929
+ 769 113
+ 5348 3792
= 1 12932
= 12932 1
+ 12654 3993
+ 12656 12576
= 12936 1
+ 1 12928
+ 5 12938
spec 32 12928 5824
+ 225 3993
+ 5 12941
+ 362 12576
+ 17 12943
= 12944 25
= 12943 1
+ 1 12908
+ 5 12914
= 12948 8
spec 5665 112 5666
refl 12947
law 12951
subst 12949 12908 12928 12950 12952
+ 362 8
+ 5 3714
= 12954 12955
+ 449 8
+ 5 3729
= 12957 12958
all 12959
spec 34 225 1243
spec 12960 1 12961
spec 12956 112 12962
subst 12946 12947 12938 12953 12963
refl 12942
law 12965
subst 12945 12941 12938 12964 12966
+ 12656 1
+ 17 3714
= 12968 12969
spec 5466 225 5467
spec 12970 3993 12971
subst 12937 12942 12939 12967 12972
subst 12937 12939 12930 12940 12973
+ 12654 113
+ 12656 3792
= 12976 12968
refl 12975
law 12978
subst 12977 113 3993 12214 12979
+ 1 3792
= 12932 12981
refl 12931
law 12983
subst 12982 769 12654 12763 12984
subst 12934 12975 12935 12980 12985
subst 12934 12935 12930 12974 12986
subst 12933 12931 12930 12987 12984
+ 12928 13
+ 127 362
+ 12990 5519
= 12991 1
+ 1 12654
+ 112 12993
+ 5 12656
+ 127 12995
= 12996 1
+ 112 12654
+ 1 12998
+ 127 12656
+ 5 13000
= 13001 8
+ 127 25
= 13003 12562
spec 5967 5 5968
spec 13004 225 13005
refl 12999
law 13007
subst 13002 12998 12929 13006 13008
spec 5977 12654 5978
subst 12997 12999 12930 13009 13010
+ 225 13
+ 112 13012
+ 362 5519
+ 127 13014
= 13015 128
= 13014 1
+ 1 769
+ 5 5348
= 13019 8
refl 13018
law 13021
subst 13020 769 12654 12763 13022
spec 12956 5 12962
subst 13017 13018 12993 13023 13024
refl 13013
law 13026
subst 13016 13012 12993 13025 13027
+ 12990 1
+ 127 3714
= 13029 13030
+ 769 1
= 13032 5964
all 13033
spec 23 112 1243
spec 13034 225 13035
spec 13031 13 13036
subst 12992 13013 12994 13028 13037
subst 12992 12994 12930 13011 13038
+ 12928 8
+ 12990 18
= 13041 13029
refl 13040
law 13043
subst 13042 8 13 5766 13044
+ 1 18
= 12923 13046
refl 12920
law 13048
subst 13047 12908 12928 12950 13049
subst 12927 13040 12989 13045 13050
subst 12927 12989 12930 13039 13051
subst 12927 12930 12931 12988 13052
subst 12926 113 17 12645 13053
subst 12924 769 127 12635 13054
mp 12921 12922 13055
intro 13056
mp 12919 1243 13057
intro 13058
gen 13059
mp 116 1243 13060
intro 13061
dne 13062
mp 12913 1243 13063
intro 13064
gen 13065
mp 131 1243 13066
intro 13067
dne 13068
intro 13069
intro 13070
gen 13071
gen 13072
gen 13073
gen 13074
mp 145 12907 13075
intro 13076
= 5975 17
spec 1614 8 1243
+ 225 18
= 13080 1
= 13080 13
= 1 3653
subst 13083 3792 112 1243 3799
refl 112
law 13085
subst 7374 112 3792 13084 13086
+ 1 12576
+ 3653 5
= 1 13089
= 13089 1
+ 3990 5
= 13092 1
+ 5 5513
spec 32 127 5824
+ 17 769
= 13096 25
spec 5731 1 5732
refl 5976
law 13099
subst 13097 128 5513 13098 13100
+ 3990 1
+ 17 1612
= 13102 13103
spec 5466 127 5467
spec 13104 1 13105
subst 13093 5976 13094 13101 13106
subst 13093 13094 13088 13095 13107
= 13089 13
spec 5731 5 5732
refl 6276
law 13111
subst 13109 3792 12576 13110 13112
subst 13091 12585 13088 13108 13113
subst 13090 6276 13088 13114 13112
+ 127 13
+ 225 5519
= 13117 1
+ 5 3653
= 13119 8
refl 12981
law 13121
subst 13120 3792 12576 13110 13122
all 12956
spec 34 127 1243
spec 13124 1 13125
spec 5966 5 13126
subst 13118 12981 13088 13123 13127
= 13080 1612
refl 5975
law 13130
subst 13129 8 13 5766 13131
subst 13081 13116 13088 13128 13132
subst 13081 13088 6276 13115 13133
subst 13082 3792 112 13087 13134
subst 13081 113 17 12645 13135
mp 13078 13079 13136
intro 13137
mp 1616 1243 13138
intro 13139
gen 13140
mp 116 1243 13141
intro 13142
dne 13143
mp 5012 1243 13144
intro 13145
gen 13146
mp 116 1243 13147
intro 13148
dne 13149
intro 13150
intro 13151
gen 13152
gen 13153
gen 13154
mp 126 13077 13155
intro 13156
= 1934 1
spec 106 0 1243
= 8146 1
subst 13160 5 1 1243 8150
mp 13158 13159 13161
intro 13162
intro 13163
gen 13164
gen 13165
mp 111 13157 13166
intro 13167
= 1926 193
spec 100 51 1243
= 1 6
subst 13171 193 415 1948 12372
subst 1931 415 193 13172 1928
mp 13169 13170 13173
intro 13174
gen 13175
mp 103 13168 13176
intro 13177
spec 95 1 1243
spec 3 1 1243
mp 3 13179 13180
intro 13181
gen 13182
mp 98 13178 13183
intro 13184
= 1932 1
spec 90 0 1243
mp 13186 13187 1938
intro 13188
gen 13189
mp 93 13185 13190
intro 13191
* 69 193
* 5 193
* 17 13194
= 13193 13195
imp 84 13196
all 13197
* 59 0
* 1 0
* 5 13200
= 13199 13201
ind 84
* 69 0
= 13204 1
* 5 0
* 17 0
= 13207 70
= 1 13206
mul0 1
law 13210
refl 13200
law 13212
subst 13209 13200 0 13211 13213
refl 13206
law 13215
subst 13208 0 13200 13214 13216
= 1 13207
mul0 5
law 13219
subst 13218 13206 0 13220 13216
subst 9593 13206 13201 13217 13221
mul0 59
law 13223
subst 13205 0 13201 13222 13224
mp 13202 13203 13225
* 662 6
= 13227 1
+ 82 69
* 662 5
+ 13230 662
= 13231 1
+ 83 69
+ 8845 662
= 13234 1
+ 59 5
* 17 13236
+ 69 17
* 112 13238
= 13239 606
* 17 6
= 1 13241
mulS 5 1
law 13243
refl 13194
law 13245
subst 13242 13194 13236 13244 13246
refl 13237
law 13248
subst 13240 13236 13194 13247 13249
= 1 13239
+ 69 1
* 112 13252
+ 8845 606
= 13253 13254
spec 6410 59 6411
spec 13255 5 13256
subst 13251 13237 13233 13257 13249
subst 13235 13237 13195 13250 13258
= 13231 7927
refl 13229
law 13261
subst 13260 82 83 1243 13262
subst 13232 13233 13195 13259 13263
mulS 69 1
law 13265
subst 13228 13229 13195 13264 13266
intro 13267
gen 13268
mp 13198 13226 13269
gen 13270
gen 13271
mp 87 13192 13272
intro 13273
+ 112 17
* 13275 5
= 13276 1
* 1 18
* 5 13275
= 13279 1
+ 7540 64
+ 2238 6211
= 13282 1
+ 70 64
+ 148 6211
+ 148 1
= 13285 13286
spec 66 1 1243
spec 65 5 13288
refl 13284
law 13290
subst 13287 64 59 13289 13291
+ 1 6211
= 13282 13293
spec 65 17 13288
refl 13281
law 13296
subst 13294 7540 70 13295 13297
subst 13283 13284 77 13292 13298
* 5 113
+ 2238 59
= 13300 13301
spec 73 17 1873
spec 13302 5 13303
subst 13280 13281 77 13299 13304
* 13275 1
* 1 13275
= 13306 13307
spec 66 18 1243
spec 13308 1 13309
subst 13277 13278 77 13305 13310
gen 13311
gen 13312
gen 13313
mp 81 13274 13314
intro 13315
* 17 12396
* 17 193
+ 69 13318
= 13317 13319
imp 72 13320
all 13321
* 5 1932
+ 59 13206
= 13323 13324
ind 72
* 17 1934
= 13327 1
= 69 1
+ 59 0
+ 69 0
= 13331 13252
refl 13330
law 13333
subst 13332 0 13206 13221 13334
= 1 13331
add0 59
law 13337
subst 13336 13330 59 13338 13334
subst 13329 13330 13324 13335 13339
= 13327 70
refl 13323
law 13342
subst 13341 1932 1 1938 13343
subst 13328 59 13324 13340 13344
mp 13325 13326 13345
* 112 12410
= 13347 1
* 17 9
s 18
* 112 13350
= 13351 1
+ 68 17
* 112 18
+ 13354 112
= 13355 1
+ 71 17
+ 662 148
+ 13358 112
= 13359 1
+ 70 17
+ 69 13361
+ 148 112
+ 662 13363
+ 662 1
= 13364 13365
* 112 6
= 1 13367
mulS 17 1
law 13369
refl 13318
law 13371
subst 13368 13318 13361 13370 13372
refl 13362
law 13374
subst 13366 13361 13318 13373 13375
+ 13358 1
+ 662 13286
= 13377 13378
+ 6184 5
+ 13380 1
+ 6184 8
= 13381 13382
all 13383
spec 23 69 1243
spec 13384 70 13385
spec 13379 17 13386
subst 13360 13362 13319 13376 13387
= 13355 3993
refl 13353
law 13390
subst 13389 68 71 1243 13391
subst 13356 13357 13319 13388 13392
mulS 17 8
law 13394
subst 13352 13353 13319 13393 13395
= 13347 606
addS 5 1
law 13398
refl 13317
law 13400
subst 13397 12396 9 13399 13401
subst 13348 13349 13319 13396 13402
intro 13403
gen 13404
mp 13322 13346 13405
gen 13406
gen 13407
mp 75 13316 13408
intro 13409
= 13194 11045
imp 65 13411
all 13412
= 13200 48
ind 65
= 13206 1
* 0 5
= 1 13417
spec 49 1 1243
refl 48
law 13420
subst 13418 48 0 13419 13421
subst 13416 0 48 13422 13211
mp 13414 13415 13423
= 13241 1
= 13238 1
+ 64 5
* 6 17
= 1 13428
spec 62 1 1243
spec 61 5 13430
refl 11045
law 13432
subst 13429 11045 13427 13431 13433
= 13238 42
refl 13236
law 13436
subst 13435 59 64 1243 13437
subst 13426 13427 11045 13434 13438
subst 13425 13236 11045 13439 13244
intro 13440
gen 13441
mp 13413 13424 13442
gen 13443
mp 67 13410 13444
intro 13445
* 6 193
+ 13194 193
= 13447 13448
imp 61 13449
all 13450
+ 13200 0
= 11186 13452
ind 61
= 11190 1
+ 13206 0
= 1 13456
add0 13200
law 13458
refl 13452
law 13460
subst 13457 13452 13200 13459 13461
subst 9593 13200 13452 13462 13214
subst 13455 0 13452 13463 11194
mp 13453 13454 13464
* 168 6
= 13466 1
+ 8379 168
= 13468 1
+ 60 6
+ 69 5
+ 13471 168
= 13472 1
+ 60 5
s 13474
+ 13471 17
s 13476
= 13477 1
+ 13236 1
s 13479
+ 13238 5
s 13481
= 13482 1
+ 13236 193
+ 13238 6
= 13485 12398
refl 13484
law 13487
subst 13486 13236 13194 13247 13488
= 1 13485
addS 13236 1
law 13491
subst 13490 13484 13480 13492 13488
subst 13483 13484 13448 13489 13493
= 13477 193
+ 13471 1
+ 13252 5
= 13496 13497
+ 752 1
+ 13365 5
= 13499 13500
all 13501
spec 29 59 1243
spec 13502 1 13503
spec 13498 5 13504
refl 13475
law 13506
subst 13495 13474 13479 13505 13507
subst 13478 13480 13448 13494 13508
addS 60 5
law 13510
subst 13473 13475 13448 13509 13511
= 13468 12402
subst 13513 58 60 1243 11310
subst 13469 13470 13448 13512 13514
mulS 6 1
law 13516
subst 13467 11308 13448 13515 13517
intro 13518
gen 13519
mp 13451 13465 13520
gen 13521
mp 63 13446 13522
intro 13523
* 51 193
= 13525 193
imp 56 13526
all 13527
* 51 0
= 13529 0
ind 56
mul0 51
law 13532
mp 13530 13531 13533
* 51 6
= 13535 1
+ 55 51
+ 343 51
= 13538 1
+ 55 0
s 13540
+ 343 0
s 13542
= 13543 1
s 55
= 344 193
refl 13545
law 13547
subst 13546 55 1 1243 13548
= 13543 193
add0 55
law 13551
refl 13541
law 13553
subst 13550 13540 55 13552 13554
subst 13544 13545 193 13549 13555
addS 55 0
law 13557
subst 13539 13541 193 13556 13558
mulS 51 1
law 13560
subst 13536 13537 193 13559 13561
intro 13562
gen 13563
mp 13528 13534 13564
mp 57 13524 13565
intro 13566
= 1862 1
+ 13200 1
+ 13206 5
= 13570 1
= 13570 13
refl 13569
law 13573
subst 13572 13200 0 13211 13574
subst 13571 2 1 13180 13575
mulS 1 0
law 13577
subst 13568 13569 1 13576 13578
gen 13579
mp 54 13567 13580
intro 13581
* 0 193
= 13583 0
imp 49 13584
all 13585
= 1126 0
ind 49
mp 13587 13588 2058
* 0 6
= 13590 1
+ 48 0
+ 13417 0
= 13593 1
add0 48
law 13595
subst 13594 48 0 1243 13596
mulS 0 1
law 13598
subst 13591 13592 0 13597 13599
intro 13600
gen 13601
mp 13586 13589 13602
mp 50 13582 13603
intro 13604
= 113 25
imp 13606 10448
= 128 8
= 127 5
imp 13608 13609
all 13610
spec 40 17 1243
spec 13611 5 13612
spec 13607 1 13613
= 135 1
= 12458 1
spec 14 5 1927
subst 13616 13 8 13617 1243
subst 13615 42 8 13618 12494
mp 36 13614 13619
intro 13620
gen 13621
gen 13622
gen 13623
mp 47 13605 13624
intro 13625
+ 17 193
= 13627 12396
imp 13628 37
imp 38 13629
all 13630
= 1934 1932
imp 13632 104
ind 38
subst 13160 1932 1 1938 1243
subst 3063 1934 1 13635 12415
intro 13636
mp 13633 13634 13637
= 12453 9
inj 25 8
law 13640
+ 112 6
= 13642 1
subst 13643 12396 9 13399 1243
= 1 13642
addS 17 1
law 13646
refl 13627
law 13648
subst 13645 13627 12453 13647 13649
subst 12456 13627 9 13644 13650
mp 13639 13641 13651
mp 36 1243 13652
intro 13653
intro 13654
gen 13655
mp 13631 13638 13656
gen 13657
gen 13658
mp 41 13626 13659
intro 13660
+ 112 18
= 13662 1
+ 13275 5
= 13664 1
+ 5519 1
+ 17 112
+ 13667 1
= 13668 6254
spec 5466 17 5467
spec 13669 1 13670
= 13664 13
spec 3994 5 3995
refl 19
law 13674
subst 13672 18 5519 13673 13675
subst 13665 13666 31 13671 13676
= 1 13664
+ 13275 1
= 13679 6253
spec 6278 5 6279
spec 13680 1 13681
subst 13678 19 20 13682 13675
subst 13663 19 31 13677 13683
gen 13684
gen 13685
gen 13686
mp 35 13661 13687
intro 13688
+ 17 13
+ 135 17
= 1 13691
spec 6278 1 6279
spec 5465 5 13693
refl 26
law 13695
subst 13692 26 13690 13694 13696
= 13662 113
refl 20
law 13699
subst 13698 8 13 5766 13700
subst 13663 13690 26 13697 13701
subst 13665 20 26 13702 13682
gen 13703
gen 13704
gen 13705
mp 30 13689 13706
intro 13707
+ 18 193
+ 17 12396
= 13709 13710
imp 21 13711
all 13712
+ 8 0
+ 5 1932
= 13714 13715
ind 21
+ 18 0
= 13718 1
= 18 25
= 1 1934
refl 1932
law 13722
subst 13721 1932 1 1938 13723
refl 8
law 13725
subst 13720 1 1932 13724 13726
add0 8
law 13728
subst 13719 8 13715 13727 13729
mp 13716 13717 13730
+ 13275 6
= 13732 1
s 19
s 13664
= 13735 1
s 20
s 13662
= 13738 1
+ 17 9
+ 112 13350
= 13741 113
= 1 12410
subst 13743 12396 9 13399 12426
refl 13740
law 13745
subst 13742 9 12396 13744 13746
= 1 13741
addS 17 8
law 13749
subst 13748 13740 13737 13750 13746
subst 13739 13740 13710 13747 13751
= 13735 193
refl 13734
law 13754
subst 13753 19 20 1243 13755
subst 13736 13737 13710 13752 13756
addS 18 1
law 13758
subst 13733 13734 13710 13757 13759
intro 13760
gen 13761
mp 13713 13731 13762
gen 13763
gen 13764
mp 24 13708 13765
intro 13766
= 12396 8117
imp 14 13768
all 13769
= 1932 2
ind 14
+ 0 5
= 1 13773
refl 2
law 13775
subst 13774 2 1 13180 13776
subst 13158 1 2 13777 1938
mp 13771 13772 13778
= 13350 1
s 13
= 1 8120
spec 11 1 1243
spec 10 5 13783
subst 13782 8117 13781 13784 8170
= 13350 193
refl 9
law 13787
subst 13786 8 13 1243 13788
subst 13780 13781 8117 13785 13789
subst 12411 9 8117 13790 13399
intro 13791
gen 13792
mp 13770 13779 13793
gen 13794
mp 16 13767 13795
intro 13796
+ 6 193
s 12396
= 13798 13799
imp 10 13800
all 13801
+ 193 0
= 13803 1933
ind 10
+ 6 0
= 13806 1
subst 12347 1 1932 13724 12372
add0 193
law 13809
subst 13807 193 1933 13808 13810
mp 13804 13805 13811
+ 168 6
= 13813 1
s 7
s 8123
= 13816 1
s 9
s 13350
= 13819 193
refl 13818
law 13821
subst 13820 9 12396 13744 13822
= 13816 193
refl 13815
law 13825
subst 13824 7 9 1243 13826
subst 13817 13818 13799 13823 13827
addS 6 1
law 13829
subst 13814 13815 13799 13828 13830
intro 13831
gen 13832
mp 13802 13812 13833
gen 13834
mp 12 13797 13835
intro 13836
+ 0 193
= 13838 193
imp 3 13839
all 13840
= 2053 0
ind 3
mp 13842 13843 2055
+ 0 6
= 13845 1
s 2
s 13773
= 13848 193
refl 13847
law 13850
subst 13849 2 1 1243 13851
addS 0 1
law 13853
subst 13846 13847 193 13852 13854
intro 13855
gen 13856
mp 13841 13844 13857
mp 4 13837 13858"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 9 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((((∀ n3 : Nat, ((((n2 * n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False)))) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False))) → (∀ n2 : Nat, (((((∀ n3 : Nat, ((((n2 * n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False)))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∃ n3 : Nat, (((n2 * n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))))) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)))) → (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)))))))) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n2))))) ∧ ((∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)))))))) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n2)))) → (∀ n2 : Nat, (((∃ n3 : Nat, (((n2 * n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))))) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)))))))) :=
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
