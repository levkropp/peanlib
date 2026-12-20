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
z
s 21
s 22
+ 23 2
v n1
* 22 25
s 26
= 24 27
imp 28 6
all 29
imp 30 6
* 2 27
+ 32 22
= 0 33
imp 34 6
all 35
imp 36 6
imp 37 6
imp 31 38
imp 39 6
+ 12 2
= 41 23
imp 42 6
all 43
imp 44 6
s 25
+ 46 2
* 12 4
s 48
= 47 49
imp 50 6
all 51
imp 52 6
v n4
* 2 49
+ 55 25
= 54 56
imp 57 6
all 58
imp 59 6
imp 60 6
imp 53 61
imp 62 6
v n6
* 25 64
s 65
+ 66 2
s 12
* 68 4
s 69
= 67 70
imp 71 6
all 72
imp 73 6
* 2 70
+ 75 65
= 54 76
imp 77 6
all 78
imp 79 6
imp 80 6
imp 74 81
imp 82 6
imp 63 83
imp 45 84
all 85
all 86
s 23
* 88 25
s 89
= 11 90
imp 91 6
all 92
imp 93 6
* 2 90
+ 95 4
= 0 96
imp 97 6
all 98
imp 99 6
imp 100 6
imp 94 101
imp 102 6
imp 103 6
imp 87 104
imp 105 6
imp 106 6
imp 40 107
imp 108 6
imp 109 6
all 110
imp 111 6
imp 112 6
all 113
imp 114 6
+ 4 22
= 47 116
imp 117 6
all 118
imp 119 6
imp 115 120
imp 20 121
all 122
all 123
all 124"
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
+ 127 51
= 7 1126
imp 1127 89
all 1128
imp 1129 89
= 1 5
imp 1090 382
all 1132
all 1133
* 127 127
s 1135
+ 1136 1
= 1137 1099
imp 1138 89
all 1139
imp 1140 89
+ 1104 1135
= 17 1142
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
imp 1141 1147
imp 1148 89
imp 1149 89
imp 1134 1150
imp 1151 89
imp 1152 89
imp 357 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
= 386 1099
imp 1162 89
all 1163
imp 1164 89
+ 1104 112
= 17 1166
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 1165 1171
imp 1172 89
imp 1173 89
imp 1134 1174
imp 1175 89
imp 1176 89
imp 357 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
imp 1090 465
all 1186
all 1187
= 224 1099
imp 1189 89
all 1190
imp 1191 89
+ 1104 127
= 17 1193
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
imp 1192 1198
imp 1199 89
imp 1200 89
imp 1188 1201
imp 1202 89
imp 1203 89
imp 357 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 1188 1174
imp 1213 89
imp 1214 89
imp 357 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1223 104
imp 1212 1224
imp 1090 517
all 1226
all 1227
imp 1228 1201
imp 1229 89
imp 1230 89
imp 357 1231
imp 1232 89
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1228 1174
imp 1240 89
imp 1241 89
imp 357 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
all 1248
imp 1249 89
imp 1250 104
imp 1239 1251
all 1252
* 5 939
s 1254
+ 1255 1
= 1256 368
imp 1257 89
all 1258
imp 1259 89
+ 373 1254
= 127 1261
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1260 1266
imp 1267 89
imp 292 1268
imp 500 1269
all 1270
all 1271
imp 1272 572
imp 1273 89
imp 1274 89
imp 357 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1272 536
imp 1284 89
imp 1285 89
imp 357 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
imp 1294 104
imp 1283 1295
all 1296
all 1297
hyp
spec 588 5 1299
spec 1298 341 1300
spec 1253 1 1301
spec 1225 653 1302
mp 1185 1303 1299
spec 1124 5 1299
mp 1161 1304 1305
refl 1
law 1307
subst 1131 1 653 1306 1308
* 17 17
s 1310
+ 1311 1
+ 112 51
= 1312 1313
imp 1314 89
all 1315
imp 1316 89
= 1312 1311
imp 1318 89
all 1319
imp 1320 89
= 1096 1095
imp 1322 89
all 1323
imp 1324 89
= 1096 5
imp 1326 89
all 1327
imp 1328 89
imp 1329 1329
imp 1325 1330
+ 17 51
= 1137 17
imp 1333 89
all 1334
imp 1335 89
= 1137 5
imp 1337 89
all 1338
imp 1339 89
imp 108 1340
imp 1336 1341
all 1342
s 653
spec 125 1344 1299
spec 1343 1344 1345
spec 1331 1332 1346
= 1344 1344
= 1311 1
imp 1349 1329
spec 110 1344 1299
spec 1350 1344 1351
refl 1344
law 1353
mp 1348 1352 1354
mp 1321 1347 1355
= 386 1313
imp 1357 89
all 1358
imp 1359 89
= 1312 246
imp 1361 89
all 1362
imp 1363 89
= 1096 223
imp 1365 89
all 1366
imp 1367 89
= 224 5
imp 1369 89
all 1370
imp 1371 89
imp 1372 1329
imp 1368 1373
spec 1343 168 1345
spec 1374 1332 1375
+ 1310 1
= 1377 112
imp 1378 89
all 1379
imp 1380 89
+ 1094 1
= 1382 5
imp 1383 89
all 1384
imp 1385 89
= 1096 6
imp 1387 89
all 1388
imp 1389 89
imp 1386 1390
spec 175 653 1299
spec 1391 17 1392
* 168 168
= 386 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1381 1399
mp 1381 1299 1299
intro 1401
intro 1402
mp 1400 1299 1403
intro 1404
dne 1405
mp 1381 1393 1406
mp 1364 1376 1407
= 168 1332
= 246 1
imp 1410 1372
spec 110 168 1299
spec 1411 1332 1412
+ 51 17
= 1 1313
+ 1 112
= 113 1416
spec 15 17 1299
spec 1417 51 1418
refl 1332
law 1420
subst 1415 1332 1414 1419 1421
= 1313 1
+ 17 0
s 1424
+ 112 0
s 1426
= 1427 193
add0 17
law 1429
refl 1425
law 1431
subst 1428 1424 17 1430 1432
addS 17 0
law 1434
subst 1423 1425 168 1433 1435
subst 1415 1332 168 1436 1421
subst 1410 1332 1414 1419 1437
subst 1410 1414 1332 1422 1438
mp 1409 1413 1439
mp 1360 1408 1440
mp 1317 1356 1441
subst 1130 653 1 1309 1442
intro 1443
intro 1444
gen 1445
gen 1446
gen 1447
intro 1448
imp 1055 382
all 1450
all 1451
imp 1452 1074
imp 1453 89
imp 1454 89
imp 357 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
* 112 127
s 1464
+ 1465 1
= 1466 1099
imp 1467 89
all 1468
imp 1469 89
+ 1104 1464
= 17 1471
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
imp 1470 1476
imp 1477 89
imp 1478 89
imp 1134 1479
imp 1480 89
imp 1481 89
imp 357 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
imp 1463 1490
spec 1018 1 1299
spec 1017 51 1492
spec 1491 1 1493
spec 1085 1 1299
mp 1085 1494 1495
gen 1496
mp 1125 1449 1497
intro 1498
spec 56 1 1299
= 1466 1060
imp 1501 89
all 1502
imp 1503 89
+ 1065 1464
= 17 1505
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
imp 1504 1510
imp 1511 89
imp 1512 89
imp 1452 1513
imp 1514 89
imp 1515 89
imp 357 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
imp 410 1524
spec 1017 0 1492
spec 1525 51 1526
spec 1050 1 1299
mp 1050 1527 1528
subst 1463 55 1 1500 1529
gen 1530
mp 1086 1499 1531
intro 1532
= 51 350
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
imp 348 1538
imp 1539 89
= 51 285
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
imp 283 1545
imp 1546 89
* 5 127
s 1548
+ 1549 1
= 1550 368
imp 1551 89
all 1552
imp 1553 89
+ 373 1548
= 51 1555
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
imp 1554 1560
imp 1561 89
imp 1547 1562
imp 361 1563
all 1564
all 1565
imp 1540 89
imp 1566 1567
imp 1568 89
imp 1569 89
imp 1540 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
spec 1048 51 1299
* 51 51
s 1577
= 342 1578
imp 1579 89
all 1580
imp 1581 89
* 1 1578
+ 1583 51
= 51 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 1582 1589
imp 1590 89
* 168 51
s 1592
= 7 1593
imp 1594 89
all 1595
imp 1596 89
* 1 1593
+ 1598 5
= 51 1599
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
imp 1597 1604
imp 1605 89
* 5 112
s 1607
+ 1608 1
* 366 51
s 1610
= 1609 1611
imp 1612 89
all 1613
imp 1614 89
* 1 1611
+ 1616 1607
= 51 1617
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
imp 1615 1622
imp 1623 89
imp 1606 1624
imp 361 1625
all 1626
all 1627
imp 1591 89
imp 1628 1629
imp 1630 89
imp 1631 89
imp 1591 1632
imp 1633 89
spec 1573 51 1299
+ 341 0
= 1636 1578
spec 1580 0 1299
= 1636 1
+ 51 51
= 1 1578
= 1578 1
= 1 1640
= 1640 1
+ 51 0
s 1645
= 1646 193
add0 51
law 1648
refl 1646
law 1650
subst 1647 1645 51 1649 1651
addS 51 0
law 1653
subst 1644 1646 341 1652 1654
refl 1640
law 1656
subst 1643 1640 341 1655 1657
= 1578 193
spec 56 51 1299
refl 1578
law 1661
subst 1659 1577 51 1660 1662
subst 1642 341 1640 1658 1663
subst 1641 1578 1640 1664 1662
+ 1640 0
add0 1640
law 1667
+ 1 0
= 1636 1669
refl 1636
law 1671
subst 1670 341 1640 1658 1672
subst 1639 1666 1640 1668 1673
subst 1639 1640 1578 1665 1674
mp 1637 1638 1675
intro 1676
mp 1582 1299 1677
* 0 1578
+ 1679 51
= 51 1680
spec 1586 0 1299
= 1 1680
= 1680 1
+ 0 51
spec 3 51 1299
+ 1 51
= 1680 1687
= 1679 1
* 0 1640
spec 49 1640 1299
= 1679 48
refl 1679
law 1693
subst 1692 1578 1640 1664 1694
subst 1689 1690 0 1691 1695
refl 1680
law 1697
subst 1688 1679 0 1696 1698
subst 1684 1685 51 1686 1699
subst 1683 1680 51 1700 1698
mp 1681 1682 1701
intro 1702
mp 1588 1678 1703
intro 1704
mp 1591 1299 1705
= 169 17
imp 1707 89
all 1708
imp 1709 89
spec 181 5 1299
= 2 17
imp 1712 89
all 1713
imp 1714 89
= 386 0
imp 1716 89
all 1717
imp 1718 89
= 386 5
imp 1720 89
all 1721
imp 1722 89
imp 97 1723
imp 1719 1724
= 224 17
imp 1726 89
all 1727
imp 1728 89
imp 108 1372
imp 1729 1730
all 1731
spec 125 6 1299
spec 1732 0 1733
spec 1725 5 1734
mp 361 1735 1299
spec 97 5 1299
mp 1715 1736 1737
mp 1710 1711 1738
intro 1739
dne 1740
intro 1741
intro 1742
gen 1743
gen 1744
mp 1628 1299 1745
mp 1591 1746 1705
intro 1747
mp 1631 1706 1748
intro 1749
mp 1634 1635 1750
intro 1751
mp 1575 1576 1752
intro 1753
gen 1754
mp 1051 1533 1755
intro 1756
s 449
= 169 1758
imp 1759 89
all 1760
imp 1761 89
imp 1762 517
all 1763
all 1764
* 127 362
s 1766
+ 1767 1
s 226
* 1769 5
s 1770
= 1768 1771
imp 1772 89
all 1773
imp 1774 89
* 1 1771
+ 1776 1766
= 17 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1775 1782
imp 1783 89
imp 1784 89
imp 1765 1785
imp 1786 89
imp 1787 89
imp 357 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
s 501
= 169 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 1269
all 1802
all 1803
* 225 449
s 1805
+ 1806 1
s 444
* 1808 5
s 1809
= 1807 1810
imp 1811 89
all 1812
imp 1813 89
* 1 1810
+ 1815 1805
= 17 1816
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
imp 1814 1821
imp 1822 89
imp 1823 89
imp 1804 1824
imp 1825 89
imp 1826 89
imp 357 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
= 7 690
imp 1836 89
all 1837
imp 1838 89
* 1 690
+ 1840 5
= 362 1841
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
imp 1839 1846
imp 1847 89
imp 1848 292
imp 1801 1849
all 1850
all 1851
imp 1852 89
imp 1823 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
all 1859
s 1758
* 1861 5
s 1862
= 386 1863
imp 1864 89
all 1865
imp 1866 89
* 1 1863
+ 1868 112
= 17 1869
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
imp 1867 1874
imp 1875 89
s 939
= 169 1877
imp 1878 89
all 1879
imp 1880 89
imp 820 292
imp 1881 1882
all 1883
all 1884
imp 1885 89
imp 1876 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
* 17 127
= 939 908
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
imp 906 1900
imp 1901 89
imp 1902 292
imp 900 1903
all 1904
all 1905
imp 1906 89
imp 896 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
all 1915
all 1916
spec 931 5 1299
spec 1917 1 1918
spec 929 246 1919
spec 1894 1895 1920
v n10
* 5 1922
s 1923
+ 1924 1
= 1925 368
imp 1926 89
all 1927
imp 1928 89
+ 373 1923
= 127 1930
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
imp 1929 1935
imp 1936 89
imp 292 1937
imp 1881 1938
all 1939
all 1940
* 362 501
s 1942
+ 1943 1
= 1944 1863
imp 1945 89
all 1946
imp 1947 89
+ 1868 1942
= 17 1949
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
imp 1948 1954
imp 1955 89
imp 1956 89
imp 1941 1957
imp 1958 89
imp 1959 89
imp 357 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
s 1922
= 169 1969
imp 1970 89
all 1971
imp 1972 89
v n11
* 5 1974
s 1975
+ 1976 1
= 1977 368
imp 1978 89
all 1979
imp 1980 89
+ 373 1975
= 127 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1981 1987
imp 1988 89
imp 292 1989
imp 1973 1990
all 1991
all 1992
* 449 939
s 1994
+ 1995 1
s 1797
* 1997 5
s 1998
= 1996 1999
imp 2000 89
all 2001
imp 2002 89
* 1 1999
+ 2004 1994
= 17 2005
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
imp 2003 2010
imp 2011 89
imp 2012 89
imp 1993 2013
imp 2014 89
imp 2015 89
imp 357 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
= 112 350
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
imp 348 2029
imp 2030 89
= 225 285
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 283 2036
imp 2037 89
= 225 1930
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
imp 1929 2043
imp 2044 89
imp 2038 2045
imp 1881 2046
all 2047
all 2048
= 112 1949
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
imp 1948 2054
imp 2055 89
imp 2056 89
imp 2049 2057
imp 2058 89
imp 2059 89
imp 2031 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
spec 2022 5 1299
spec 2063 1 1299
* 51 112
s 2068
= 342 2069
imp 2070 89
all 2071
imp 2072 89
* 1 2069
+ 2074 51
= 127 2075
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
imp 2073 2080
imp 2081 89
= 415 444
imp 2083 89
all 2084
imp 2085 89
= 415 1758
imp 2087 89
all 2088
imp 2089 89
* 51 127
s 2091
= 7 2092
imp 2093 89
all 2094
imp 2095 89
* 1 2092
+ 2097 5
= 225 2098
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
imp 2096 2103
imp 2104 89
* 51 17
s 2106
= 7 2107
imp 2108 89
all 2109
imp 2110 89
* 1 2107
+ 2112 5
= 112 2113
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
imp 2111 2118
imp 2119 89
imp 2105 2120
imp 2090 2121
spec 1851 0 1299
spec 2122 51 2123
spec 419 225 1299
mp 2086 2124 2125
mp 2082 2126 1299
mp 357 1299 2127
= 5 449
imp 2129 89
= 169 501
imp 2131 89
all 2132
imp 2133 89
* 366 225
s 2135
= 1256 2136
imp 2137 89
all 2138
imp 2139 89
* 1 2136
+ 2141 1254
= 362 2142
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
imp 2140 2147
imp 2148 89
+ 366 1
= 2150 1797
imp 2151 89
all 2152
imp 2153 89
s 246
+ 2155 1
= 2156 1877
imp 2157 89
all 2158
imp 2159 89
* 2155 362
s 2161
= 7 2162
imp 2163 89
all 2164
imp 2165 89
* 1 2162
+ 2167 5
= 449 2168
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
imp 2166 2173
imp 2174 89
* 2155 127
s 2176
= 7 2177
imp 2178 89
all 2179
imp 2180 89
* 1 2177
+ 2182 5
= 225 2183
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
imp 2181 2188
imp 2189 89
imp 2175 2190
imp 2160 2191
* 1 501
imp 915 1848
imp 1973 2194
all 2195
spec 2196 6 1299
spec 2192 2193 2197
= 2156 6
imp 2199 89
all 2200
imp 2201 89
imp 1723 2202
spec 175 6 1299
spec 2203 449 2204
mp 2134 2205 1299
mp 2154 2198 2206
= 386 939
imp 2208 89
all 2209
imp 2210 89
* 246 362
s 2212
= 7 2213
imp 2214 89
all 2215
imp 2216 89
* 1 2213
+ 2218 5
= 449 2219
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 2217 2224
imp 2225 89
= 1925 2162
imp 2227 89
all 2228
imp 2229 89
+ 2167 1923
= 449 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 2230 2236
imp 2237 89
imp 2226 2238
imp 2211 2239
= 169 1922
imp 2241 89
all 2242
imp 2243 89
* 366 449
s 2245
= 1977 2246
imp 2247 89
all 2248
imp 2249 89
* 1 2246
+ 2251 1975
= 501 2252
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
imp 2250 2257
imp 2258 89
imp 915 2259
imp 2244 2260
all 2261
spec 2262 5 1299
spec 2240 1 2263
mp 2134 2264 1299
all 2196
s 1974
= 169 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 949
all 2272
all 2273
= 386 1877
imp 2275 89
all 2276
imp 2277 89
imp 333 2226
imp 2278 2279
imp 2274 2280
v n12
s 2282
= 169 2283
imp 2284 89
all 2285
imp 2286 89
* 168 939
s 2288
= 7 2289
imp 2290 89
all 2291
imp 2292 89
* 1 2289
+ 2294 5
= 1922 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2293 2300
imp 2301 89
imp 2302 915
imp 2287 2303
all 2304
all 2305
imp 1848 915
imp 1973 2307
imp 2306 2308
all 2309
* 168 1922
s 2311
= 7 2312
imp 2313 89
all 2314
imp 2315 89
* 1 2312
+ 2317 5
= 1974 2318
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 2316 2323
imp 2324 89
imp 2325 948
imp 805 2326
all 2327
all 2328
imp 820 948
imp 956 2330
imp 2329 2331
all 2332
all 2333
* 168 1974
s 2335
= 7 2336
imp 2337 89
all 2338
imp 2339 89
* 1 2336
+ 2341 5
= 2282 2342
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
imp 2340 2347
imp 2348 89
= 1922 813
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
imp 811 2354
imp 2355 89
imp 2349 2356
imp 805 2357
all 2358
all 2359
= 501 861
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
imp 859 2365
imp 2366 89
imp 2367 2302
imp 956 2368
imp 2360 2369
all 2370
all 2371
all 2372
* 168 2282
s 2374
= 7 2375
imp 2376 89
all 2377
imp 2378 89
v n13
* 1 2375
+ 2381 5
= 2380 2382
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 2379 2387
imp 2388 89
imp 2389 820
imp 805 2390
all 2391
all 2392
imp 963 2325
imp 956 2394
imp 2393 2395
all 2396
all 2397
all 2398
all 2399
v n14
= 2401 941
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
imp 938 2406
imp 2407 89
imp 2408 820
imp 805 2409
all 2410
all 2411
= 2282 813
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
imp 811 2417
imp 2418 89
imp 963 2419
imp 956 2420
imp 2412 2421
all 2422
all 2423
all 2424
all 2425
all 2426
spec 972 225 1299
spec 2427 127 2428
spec 2400 112 2429
spec 2373 17 2430
spec 2334 1758 2431
spec 2310 5 2432
spec 2281 1 2433
mp 2266 2434 1299
mp 1801 2435 1299
mp 292 2436 1299
mp 1848 2265 2437
mp 2149 2207 2438
intro 2439
= 25 501
imp 2441 89
all 2442
imp 2443 89
= 17 1
imp 2445 89
imp 2446 1723
imp 121 2447
spec 210 5 1299
spec 2448 449 2449
= 386 6
imp 2451 89
all 2452
imp 2453 89
imp 2454 121
spec 620 5 1299
spec 2455 449 2456
mp 1801 2457 1299
mp 2444 2450 2458
mp 2130 2459 1299
mp 2134 2440 2460
mp 1268 1299 2461
intro 2462
* 17 1922
s 2464
+ 2465 1
s 6
* 2467 127
s 2468
= 2466 2469
imp 2470 89
all 2471
imp 2472 89
* 1 2469
+ 2474 2464
= 225 2475
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
imp 2473 2480
imp 2481 89
= 1 17
refl 5
law 2484
subst 2483 5 449 1299 2485
s 1877
* 2487 127
s 2488
= 1925 2489
imp 2490 89
all 2491
imp 2492 89
* 1 2489
+ 2494 1923
= 225 2495
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
imp 2493 2500
imp 2501 89
* 1797 112
s 2503
= 7 2504
imp 2505 89
all 2506
imp 2507 89
* 1 2504
+ 2509 5
= 127 2510
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
imp 2508 2515
imp 2516 89
+ 1758 1
= 2518 2504
imp 2519 89
all 2520
imp 2521 89
+ 2509 449
= 127 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2522 2528
imp 2529 89
+ 1797 1
* 1877 127
s 2532
= 2531 2533
imp 2534 89
all 2535
imp 2536 89
* 1 2533
+ 2538 501
= 225 2539
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
imp 2537 2544
imp 2545 89
= 7 2533
imp 2547 89
all 2548
imp 2549 89
+ 2538 5
= 225 2551
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 2550 2556
imp 2557 89
= 449 1
imp 2558 2559
imp 2546 2560
* 1969 225
s 2562
= 169 2563
imp 2564 89
all 2565
imp 2566 89
* 1 2563
+ 2568 17
= 362 2569
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
imp 2567 2574
imp 2575 89
= 7 2563
imp 2577 89
all 2578
imp 2579 89
+ 2568 5
= 362 2581
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
imp 2580 2586
imp 2587 89
imp 2588 104
imp 2576 2589
all 2590
= 169 2213
imp 2592 89
all 2593
imp 2594 89
+ 2218 17
= 449 2596
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
imp 2595 2601
imp 2602 89
imp 2226 104
imp 2603 2604
all 2605
all 2606
= 501 314
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
imp 312 2612
imp 2613 89
= 501 326
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
imp 325 2619
imp 2620 89
imp 2621 104
imp 2614 2622
all 2623
all 2624
all 2625
spec 339 112 1299
spec 2626 17 2627
spec 2607 449 2628
spec 2591 362 2629
spec 2561 1 2630
* 1797 225
s 2632
= 2518 2633
imp 2634 89
all 2635
imp 2636 89
* 1 2633
+ 2638 449
= 362 2639
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
imp 2637 2644
imp 2645 89
= 2531 1797
imp 2647 89
all 2648
imp 2649 89
+ 1877 1
= 2651 1877
imp 2652 89
all 2653
imp 2654 89
* 1877 362
s 2656
= 7 2657
imp 2658 89
all 2659
imp 2660 89
* 1 2657
+ 2662 5
= 449 2663
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
imp 2661 2668
imp 2669 89
imp 2670 2558
imp 2655 2671
spec 2196 449 1299
spec 2672 362 2673
spec 92 1758 1299
mp 2650 2674 2675
mp 2646 2676 1299
mp 2530 2631 2677
= 169 734
imp 2679 89
all 2680
imp 2681 89
* 1 734
+ 2683 17
= 225 2684
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 2682 2689
imp 2690 89
subst 2691 5 449 1299 1299
mp 2517 2678 2692
subst 2502 362 1 2693 1299
subst 2482 449 5 2486 2694
mp 1268 1299 2695
intro 2696
mp 2130 2463 2697
intro 2698
dne 2699
intro 2700
intro 2701
gen 2702
gen 2703
mp 1804 1299 2704
mp 1823 2705 1299
intro 2706
mp 1826 2128 2707
intro 2708
mp 1829 2067 2709
intro 2710
mp 2065 2066 2711
intro 2712
intro 2713
mp 1852 1299 1299
intro 2715
intro 2716
mp 1854 1299 2717
intro 2718
dne 2719
mp 1852 2714 2720
intro 2721
mp 1823 1299 1299
intro 2723
intro 2724
mp 1854 1299 2725
intro 2726
dne 2727
mp 1823 2722 2728
intro 2729
mp 1855 2730 1299
mp 2024 1299 2731
intro 2732
gen 2733
mp 1857 1299 2734
intro 2735
dne 2736
mp 1968 1299 2737
intro 2738
gen 2739
mp 1860 1921 2740
intro 2741
dne 2742
intro 2743
mp 896 1299 1299
intro 2745
intro 2746
mp 978 1299 2747
intro 2748
dne 2749
mp 896 2744 2750
intro 2751
mp 976 1299 1299
intro 2753
intro 2754
mp 978 1299 2755
intro 2756
dne 2757
mp 976 2752 2758
intro 2759
mp 979 1299 1299
intro 2761
intro 2762
mp 981 1299 2763
intro 2764
dne 2765
mp 979 2760 2766
intro 2767
mp 357 1299 1299
intro 2769
intro 2770
mp 981 1299 2771
intro 2772
dne 2773
mp 357 2768 2774
intro 2775
mp 982 2776 1299
mp 1835 1299 2777
intro 2778
gen 2779
mp 984 1299 2780
intro 2781
dne 2782
mp 1796 1299 2783
intro 2784
gen 2785
mp 987 1299 2786
intro 2787
dne 2788
intro 2789
gen 2790
gen 2791
gen 2792
mp 1019 1757 2793
intro 2794
* 246 449
s 2796
= 7 2797
imp 2798 89
all 2799
imp 2800 89
* 1 2797
+ 2802 5
= 501 2803
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
imp 2801 2808
imp 2809 89
imp 2810 89
all 2811
imp 948 89
all 2813
imp 2814 89
= 1922 285
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
imp 283 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
all 2825
spec 442 362 1299
spec 2826 225 2827
spec 2815 5 2828
= 169 2797
imp 2830 89
all 2831
imp 2832 89
+ 2802 17
= 501 2834
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
imp 2833 2839
imp 2840 89
* 223 501
s 2842
= 7 2843
imp 2844 89
all 2845
imp 2846 89
* 1 2843
+ 2848 5
= 939 2849
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
imp 2847 2854
imp 2855 89
= 169 693
imp 2857 89
all 2858
imp 2859 89
* 1 693
+ 2861 17
= 362 2862
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
imp 2860 2867
imp 2868 89
= 7 693
imp 2870 89
all 2871
imp 2872 89
+ 2861 5
= 362 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
imp 2873 2879
imp 2880 89
* 223 362
s 2882
= 169 2883
imp 2884 89
all 2885
imp 2886 89
* 1 2883
+ 2888 17
= 449 2889
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 2887 2894
imp 2895 89
= 7 2883
imp 2897 89
all 2898
imp 2899 89
+ 2888 5
= 449 2901
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
imp 2900 2906
imp 2907 89
imp 2908 104
imp 2896 2909
* 226 449
s 2911
= 169 2912
imp 2913 89
all 2914
imp 2915 89
* 1 2912
+ 2917 17
= 501 2918
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
imp 2916 2923
imp 2924 89
= 7 2912
imp 2926 89
all 2927
imp 2928 89
+ 2917 5
= 501 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 2929 2935
imp 2936 89
imp 2937 104
imp 2925 2938
all 2939
* 246 501
s 2941
= 169 2942
imp 2943 89
all 2944
imp 2945 89
* 1 2942
+ 2947 17
= 939 2948
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
imp 2946 2953
imp 2954 89
= 7 2942
imp 2956 89
all 2957
imp 2958 89
+ 2947 5
= 939 2960
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
imp 2959 2965
imp 2966 89
imp 2967 104
imp 2955 2968
all 2969
all 2970
= 1922 314
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
imp 312 2976
imp 2977 89
= 1922 326
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 325 2983
imp 2984 89
imp 2985 104
imp 2978 2986
all 2987
all 2988
all 2989
spec 339 225 1299
spec 2990 127 2991
spec 2971 17 2992
spec 2940 1 2993
spec 2910 5 2994
= 386 127
imp 2996 89
all 2997
imp 2998 89
= 224 225
imp 3000 89
all 3001
imp 3002 89
imp 2856 2908
imp 3003 3004
imp 900 2303
all 3006
spec 3007 17 1299
spec 3005 1 3008
mp 2999 3009 1299
mp 2810 3010 1299
mp 2881 2995 3011
mp 2869 3012 1299
subst 2856 1 5 3013 1299
mp 2841 1299 3014
intro 3015
gen 3016
mp 2812 2829 3017
intro 3018
dne 3019
intro 3020
intro 3021
intro 3022
gen 3023
gen 3024
gen 3025
gen 3026
gen 3027
gen 3028
gen 3029
mp 973 2795 3030
intro 3031
imp 677 636
imp 597 3033
all 3034
+ 225 17
+ 3036 1
= 3037 5
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 3035 3042
imp 3043 89
imp 3044 89
imp 597 3045
imp 3046 89
imp 3047 89
all 3048
+ 362 112
+ 3050 1
= 3051 5
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 639 3056
imp 3057 89
imp 3058 89
imp 597 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
spec 649 113 1299
spec 3064 5 3065
imp 948 292
imp 500 3067
all 3068
all 3069
imp 3070 89
imp 571 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 915 868
imp 900 3080
all 3081
all 3082
imp 3083 89
all 3084
+ 225 1
= 3086 5
imp 3087 89
all 3088
imp 3089 89
= 8 225
imp 3091 89
all 3092
imp 3093 89
imp 3094 636
imp 597 3095
all 3096
+ 362 1
= 3098 5
imp 3099 89
all 3100
imp 3101 89
imp 948 868
imp 500 3103
all 3104
all 3105
imp 3106 89
all 3107
imp 3108 89
imp 3102 3109
imp 3097 3110
imp 597 3111
+ 449 1
= 3113 5
imp 3114 89
all 3115
imp 3116 89
imp 2302 868
imp 805 3118
all 3119
all 3120
imp 3121 89
all 3122
imp 3123 89
imp 3117 3124
imp 639 3125
imp 597 3126
all 3127
+ 501 1
= 3129 5
imp 3130 89
all 3131
imp 3132 89
= 1974 813
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 811 3138
imp 3139 89
imp 3140 868
imp 805 3141
all 3142
all 3143
imp 3144 89
all 3145
imp 3146 89
imp 3133 3147
imp 639 3148
imp 597 3149
all 3150
all 3151
spec 881 127 1299
spec 3152 112 3153
spec 3128 17 3154
spec 3112 1 3155
mp 597 3156 1299
mp 3035 3157 1299
= 3086 3036
imp 3159 89
all 3160
imp 3161 89
= 3098 3050
imp 3163 89
all 3164
imp 3165 89
imp 3055 3102
imp 3166 3167
= 3113 17
imp 3169 89
all 3170
imp 3171 89
imp 108 3117
imp 3172 3173
all 3174
+ 127 5
spec 125 127 1299
spec 3175 3176 3177
spec 3168 1 3178
= 3176 3176
spec 3160 5 1299
refl 3176
law 3182
mp 3180 3181 3183
intro 3184
mp 3162 3179 3185
mp 3041 3186 1299
mp 3090 3158 3187
+ 226 1
* 444 5
s 3190
= 3189 3191
imp 3192 89
all 3193
imp 3194 89
* 1 3191
+ 3196 225
= 17 3197
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
imp 3195 3202
imp 3203 89
imp 2302 292
imp 2134 3205
all 3206
all 3207
imp 3208 89
imp 3204 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
* 226 112
s 3218
= 224 3219
imp 3220 89
all 3221
imp 3222 89
* 1 3219
+ 3224 127
= 5 3225
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
imp 3223 3230
imp 3231 89
= 127 1841
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
imp 1839 3237
imp 3238 89
= 112 1841
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
imp 1839 3244
imp 3245 89
imp 3239 3246
imp 500 3247
all 3248
all 3249
imp 3250 89
imp 3232 3251
imp 3252 89
imp 3253 89
all 3254
imp 3094 725
imp 597 3256
all 3257
= 8 362
imp 3259 89
all 3260
imp 3261 89
imp 3262 791
imp 597 3263
all 3264
* 444 127
s 3266
= 169 3267
imp 3268 89
all 3269
imp 3270 89
* 1 3267
+ 3272 17
= 5 3273
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
imp 3271 3278
imp 3279 89
= 225 813
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
imp 811 3285
imp 3286 89
imp 3287 827
imp 2134 3288
all 3289
all 3290
imp 3291 89
imp 3280 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 632 3297
imp 3265 3298
imp 787 3299
imp 632 681
imp 597 3301
all 3302
= 5 2862
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
imp 2860 3308
imp 3309 89
= 362 908
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
imp 906 3315
imp 3316 89
= 112 908
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
imp 906 3322
imp 3323 89
imp 3317 3324
imp 805 3325
all 3326
all 3327
imp 3328 89
imp 3310 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 677 3334
imp 3303 3335
imp 673 3336
all 3337
spec 843 1 1299
spec 842 5 3339
spec 3338 112 3340
spec 3300 17 3341
mp 593 3342 1299
mp 3258 3343 1299
= 3051 17
imp 3345 89
all 3346
imp 3347 89
= 113 3050
imp 3349 89
all 3350
imp 3351 89
+ 449 127
= 128 3353
imp 3354 89
all 3355
imp 3356 89
+ 3353 1
= 3358 5
imp 3359 89
all 3360
imp 3361 89
imp 3362 853
imp 3357 3363
= 3086 17
imp 3365 89
all 3366
imp 3367 89
imp 108 3090
imp 3368 3369
all 3370
spec 125 17 1299
spec 3371 3036 3372
spec 3364 5 3373
+ 17 225
= 3375 3036
spec 3350 225 1299
spec 1417 225 1418
mp 3376 3377 3378
intro 3379
mp 3352 3374 3380
mp 3348 3381 1299
mp 117 3344 3382
+ 444 1
* 1758 5
s 3385
= 3384 3386
imp 3387 89
all 3388
imp 3389 89
* 1 3386
+ 3391 362
= 17 3392
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
imp 3390 3397
imp 3398 89
= 169 939
imp 3400 89
all 3401
imp 3402 89
imp 2325 292
imp 3403 3404
all 3405
all 3406
imp 3407 89
imp 3399 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
spec 3414 1 1299
imp 948 3246
imp 500 3418
all 3419
all 3420
imp 3421 89
imp 3232 3422
imp 3423 89
spec 3212 17 1299
mp 3232 1299 1299
= 386 501
imp 3427 89
all 3428
imp 3429 89
= 225 2219
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
imp 2217 3435
imp 3436 89
= 127 2219
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
imp 2217 3442
imp 3443 89
imp 3437 3444
imp 3430 3445
= 225 908
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 906 3451
imp 3452 89
imp 3317 3453
imp 3403 3454
all 3455
spec 3456 5 1299
spec 3446 1 3457
mp 500 3458 1299
* 246 939
s 3460
= 7 3461
imp 3462 89
all 3463
imp 3464 89
* 1 3461
+ 3466 5
= 1922 3467
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
imp 3465 3472
imp 3473 89
imp 3474 3437
imp 3430 3475
imp 2325 3317
imp 3403 3477
all 3478
spec 3479 5 1299
spec 3476 1 3480
mp 500 3481 1299
mp 948 3482 1299
mp 3239 3459 3483
intro 3484
intro 3485
gen 3486
gen 3487
mp 3421 3426 3488
intro 3489
mp 3424 3425 3490
intro 3491
mp 3214 3417 3492
intro 3493
intro 3494
mp 3250 1299 1299
intro 3496
intro 3497
mp 3252 1299 3498
intro 3499
dne 3500
mp 3250 3495 3501
intro 3502
intro 3426
intro 3504
mp 3252 1299 3505
intro 3506
dne 3507
mp 3232 3503 3508
intro 3509
mp 3253 3510 1299
mp 3416 1299 3511
intro 3512
gen 3513
mp 3255 3383 3514
intro 3515
dne 3516
mp 3217 1299 3517
intro 3518
gen 3519
mp 3085 3188 3520
intro 3521
dne 3522
intro 3523
mp 3041 1299 1299
intro 3525
intro 3526
mp 3043 1299 3527
intro 3528
dne 3529
mp 3041 3524 3530
intro 3531
mp 3035 1299 1299
intro 3533
intro 3534
mp 3043 1299 3535
intro 3536
dne 3537
mp 3035 3532 3538
intro 3539
mp 3044 1299 1299
intro 3541
intro 3542
mp 3046 1299 3543
intro 3544
dne 3545
mp 3044 3540 3546
intro 3547
mp 597 1299 1299
intro 3549
intro 3550
mp 3046 1299 3551
intro 3552
dne 3553
mp 597 3548 3554
intro 3555
mp 3047 3556 1299
mp 3079 1299 3557
intro 3558
gen 3559
mp 3049 3066 3560
intro 3561
dne 3562
gen 3563
gen 3564
gen 3565
gen 3566
mp 932 3032 3567
intro 3568
= 169 127
imp 3570 89
all 3571
imp 3572 89
imp 915 3246
imp 3573 3574
all 3575
all 3576
imp 3577 89
all 3578
imp 3579 89
imp 632 3580
all 3581
= 25 17
imp 3583 89
all 3584
imp 3585 89
spec 3581 5 1299
spec 92 5 1299
mp 3586 3587 3588
intro 3589
= 169 223
imp 3591 89
all 3592
imp 3593 89
imp 3594 3574
all 3595
all 3596
imp 3597 89
all 3598
imp 3599 89
imp 732 3600
imp 3581 3601
all 3602
imp 361 869
all 3604
all 3605
imp 3606 89
all 3607
imp 3608 89
imp 1715 3609
ind 3581
= 0 285
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
imp 283 3616
imp 3617 89
imp 1848 3618
imp 361 3619
all 3620
all 3621
spec 3607 0 1299
mp 3622 3623 1745
intro 3624
intro 3625
mp 3610 3611 3626
mp 632 1299 1299
= 169 226
imp 3629 89
all 3630
imp 3631 89
imp 948 827
imp 3632 3633
all 3634
all 3635
imp 3636 89
all 3637
imp 3638 89
imp 2226 89
all 3640
imp 915 89
all 3642
imp 3643 89
= 939 285
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
imp 283 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
all 3654
spec 442 225 1299
spec 3655 127 3656
spec 3644 5 3657
imp 2302 3324
imp 448 3659
all 3660
all 3661
imp 3662 89
all 3663
imp 3664 89
* 223 225
s 3666
= 169 3667
imp 3668 89
all 3669
imp 3670 89
* 1 3667
+ 3672 17
= 5 3673
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
imp 3671 3678
imp 3679 89
imp 3453 3324
imp 900 3681
all 3682
all 3683
imp 3684 89
imp 3680 3685
imp 3686 89
imp 3687 89
all 3688
= 415 225
imp 3690 89
all 3691
imp 3692 89
= 59 362
imp 3694 89
all 3695
imp 3696 89
imp 3094 3697
imp 597 3698
all 3699
* 226 362
s 3701
= 169 3702
imp 3703 89
all 3704
imp 3705 89
* 1 3702
+ 3707 17
= 5 3708
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
imp 3706 3713
imp 3714 89
= 362 941
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 938 3720
imp 3721 89
= 112 941
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 938 3727
imp 3728 89
imp 3722 3729
imp 500 3730
all 3731
all 3732
imp 3733 89
imp 3715 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3094 3739
imp 3700 3740
imp 3693 3741
= 415 362
imp 3743 89
all 3744
imp 3745 89
= 59 449
imp 3747 89
all 3748
imp 3749 89
imp 632 3750
imp 597 3751
all 3752
= 5 2834
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
imp 2833 3758
imp 3759 89
= 449 2295
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
imp 2293 3765
imp 3766 89
= 112 2295
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
imp 2293 3772
imp 3773 89
imp 3767 3774
imp 805 3775
all 3776
all 3777
imp 3778 89
imp 3760 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3262 3784
imp 3753 3785
imp 3746 3786
all 3787
= 501 813
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
imp 811 3793
imp 3794 89
imp 3795 827
imp 805 3796
all 3797
all 3798
imp 3799 89
imp 801 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 632 3805
imp 794 3806
imp 787 3807
all 3808
all 3809
spec 843 5 1299
spec 3810 112 3811
spec 3788 17 3812
spec 3742 1 3813
mp 673 3814 1299
= 8 449
imp 3816 89
all 3817
imp 3818 89
imp 3819 3697
imp 597 3820
spec 3821 1 1299
mp 597 3822 1299
= 128 362
imp 3824 89
all 3825
imp 3826 89
= 25 225
imp 3828 89
all 3829
imp 3830 89
imp 3090 108
imp 3831 3832
spec 125 1 1299
spec 124 112 3834
spec 3833 225 3835
mp 677 3836 1299
mp 3827 3837 1299
mp 3262 3823 3838
intro 3839
intro 3840
gen 3841
mp 684 3815 3842
= 3113 127
imp 3844 89
all 3845
imp 3846 89
imp 3133 108
imp 2444 3848
spec 124 362 3834
spec 3849 112 3850
* 223 449
s 3852
= 7 3853
imp 3854 89
all 3855
imp 3856 89
* 1 3853
+ 3858 5
= 501 3859
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
imp 3857 3864
imp 3865 89
= 8 501
imp 3867 89
all 3868
imp 3869 89
imp 3866 3870
= 8 939
imp 3872 89
all 3873
imp 3874 89
imp 948 3875
all 3876
= 8 1922
imp 3878 89
all 3879
imp 3880 89
imp 2822 3881
all 3882
all 3883
spec 848 362 1299
spec 3884 225 3885
spec 3877 17 3886
spec 3871 1 3887
mp 2226 3888 1299
mp 3819 3851 3889
mp 3847 3890 1299
mp 677 3843 3891
imp 2325 3729
imp 1762 3893
all 3894
all 3895
imp 3896 89
all 3897
imp 3898 89
spec 3897 1 1299
= 5 225
imp 3901 89
= 386 449
imp 3903 89
all 3904
imp 3905 89
= 362 2960
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 2959 3911
imp 3912 89
= 127 2960
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
imp 2959 3918
imp 3919 89
imp 3913 3920
imp 3906 3921
= 225 2295
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
imp 2293 3927
imp 3928 89
imp 3767 3929
imp 2134 3930
all 3931
spec 3932 5 1299
spec 3922 1 3933
mp 900 3934 1299
* 246 1922
s 3936
= 7 3937
imp 3938 89
all 3939
imp 3940 89
* 1 3937
+ 3942 5
= 1974 3943
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
imp 3941 3948
imp 3949 89
imp 3950 3913
imp 3906 3951
imp 2349 3767
imp 2134 3953
all 3954
spec 3955 5 1299
spec 3952 1 3956
mp 900 3957 1299
mp 2302 3958 1299
mp 3453 3935 3959
intro 3960
= 25 362
imp 3962 89
all 3963
imp 3964 89
spec 2448 225 2449
spec 2455 225 2456
mp 448 3967 1299
mp 3965 3966 3968
mp 3902 3969 1299
mp 900 3961 3970
mp 3324 1299 3971
intro 3972
* 6 501
s 3974
= 169 3975
imp 3976 89
all 3977
imp 3978 89
* 1 3975
+ 3980 17
= 127 3981
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 3979 3986
imp 3987 89
subst 2483 5 225 1299 2485
* 444 939
s 3990
= 7 3991
imp 3992 89
all 3993
imp 3994 89
* 1 3991
+ 3996 5
= 1922 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
imp 3995 4002
imp 4003 89
* 1758 501
s 4005
= 7 4006
imp 4007 89
all 4008
imp 4009 89
* 1 4006
+ 4011 5
= 127 4012
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
imp 4010 4017
imp 4018 89
= 224 3991
imp 4020 89
all 4021
imp 4022 89
+ 3996 127
= 1922 4024
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 4023 4029
imp 4030 89
* 1758 1922
s 4032
= 3189 4033
imp 4034 89
all 4035
imp 4036 89
* 1 4033
+ 4038 225
= 1974 4039
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
imp 4037 4044
imp 4045 89
= 7 4033
imp 4047 89
all 4048
imp 4049 89
+ 4038 5
= 1974 4051
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
imp 4050 4056
imp 4057 89
= 127 1
imp 4058 4059
imp 4046 4060
* 1797 1974
s 4062
= 169 4063
imp 4064 89
all 4065
imp 4066 89
* 1 4063
+ 4068 17
= 2282 4069
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
imp 4067 4074
imp 4075 89
= 7 4063
imp 4077 89
all 4078
imp 4079 89
+ 4068 5
= 2282 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4080 4086
imp 4087 89
imp 4088 104
imp 4076 4089
all 4090
* 246 2282
s 4092
= 169 4093
imp 4094 89
all 4095
imp 4096 89
* 1 4093
+ 4098 17
= 2380 4099
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
imp 4097 4104
imp 4105 89
= 7 4093
imp 4107 89
all 4108
imp 4109 89
+ 4098 5
= 2380 4111
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
imp 4110 4116
imp 4117 89
imp 4118 104
imp 4106 4119
all 4120
all 4121
= 2401 314
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
imp 312 4127
imp 4128 89
= 2401 326
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
imp 325 4134
imp 4135 89
imp 4136 104
imp 4129 4137
all 4138
all 4139
all 4140
spec 339 939 1299
spec 4141 501 4142
spec 4122 225 4143
spec 4091 112 4144
spec 4061 1 4145
mp 4031 4146 1299
mp 4004 4147 1299
subst 4019 112 1 4148 1299
intro 4149
* 6 1922
s 4151
= 169 4152
imp 4153 89
all 4154
imp 4155 89
* 1 4152
+ 4157 17
= 1974 4158
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
imp 4156 4163
imp 4164 89
= 1 362
refl 225
law 4167
subst 4166 225 5 3989 4168
subst 4165 5 225 4169 1299
mp 4004 4150 4170
subst 3988 225 5 3989 4171
mp 3324 1299 4172
intro 4173
mp 3902 3973 4174
intro 4175
dne 4176
intro 4177
intro 4178
gen 4179
gen 4180
mp 3662 3900 4181
intro 4182
intro 4183
mp 3684 1299 1299
intro 4185
intro 4186
mp 3686 1299 4187
intro 4188
dne 4189
mp 3684 4184 4190
intro 4191
mp 3680 1299 1299
intro 4193
intro 4194
mp 3686 1299 4195
intro 4196
dne 4197
mp 3680 4192 4198
intro 4199
mp 3687 4200 1299
mp 3899 1299 4201
intro 4202
gen 4203
mp 3689 3892 4204
intro 4205
dne 4206
mp 3665 1299 4207
intro 4208
gen 4209
mp 3641 3658 4210
intro 4211
dne 4212
mp 3639 1299 4213
intro 4214
gen 4215
mp 3579 3628 4216
intro 4217
dne 4218
intro 4219
= 25 168
imp 4221 89
all 4222
imp 4223 89
imp 186 108
imp 4224 4225
spec 124 193 3834
spec 4226 17 4227
spec 102 1 1299
mp 102 4228 4229
mp 732 4230 1299
mp 632 4220 4231
intro 4232
intro 4233
gen 4234
mp 3603 3627 4235
mp 3582 3590 4236
intro 4237
intro 4238
intro 4239
gen 4240
gen 4241
gen 4242
gen 4243
mp 882 3569 4244
intro 4245
mp 289 1299 1299
intro 4247
intro 4248
mp 291 1299 4249
intro 4250
dne 4251
+ 5 284
= 4253 127
spec 3829 284 1299
* 5 308
+ 17 4256
= 4257 1
= 1 225
refl 127
law 4260
subst 4259 127 285 1299 4261
= 25 42
spec 15 5 1299
spec 4263 284 4264
subst 4258 285 127 4262 4265
mp 4254 4255 4266
intro 4267
mp 3831 1299 4268
intro 4269
gen 4270
mp 288 4252 4271
intro 4272
dne 4273
intro 4274
gen 4275
gen 4276
gen 4277
gen 4278
mp 849 4246 4279
intro 4280
= 7 127
imp 4282 89
all 4283
imp 4284 89
* 6 225
s 4286
* 4287 1
* 3667 17
s 4289
= 4288 4290
imp 4291 89
all 4292
imp 4293 89
imp 4285 4294
all 4295
imp 4296 89
all 4297
imp 204 681
imp 597 4299
all 4300
* 6 362
s 4302
* 4303 1
* 2213 17
s 4305
= 4304 4306
imp 4307 89
all 4308
imp 4309 89
imp 732 4310
all 4311
imp 4312 89
all 4313
imp 4314 89
imp 4301 4315
imp 673 4316
spec 749 17 1299
spec 4317 5 4318
mp 787 4319 1299
mp 794 4320 1299
= 386 3667
imp 4322 89
all 4323
imp 4324 89
+ 3672 112
= 5 4326
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
imp 4325 4331
imp 4332 89
imp 915 3324
imp 900 4334
all 4335
all 4336
imp 4337 89
imp 4333 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
* 308 5
s 4344
* 307 225
+ 4346 17
* 4345 4347
+ 225 4348
= 4349 314
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
imp 312 4354
imp 4355 89
* 3702 112
s 4357
* 3701 449
+ 4359 127
* 4358 4360
+ 449 4361
= 4362 813
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
imp 811 4367
imp 4368 89
imp 820 4369
imp 805 4370
all 4371
all 4372
imp 4373 89
imp 4356 4374
imp 4375 89
s 293
* 278 127
+ 4378 5
* 4377 4379
+ 127 4380
spec 4341 4381 1299
= 25 307
imp 4383 89
all 4384
imp 4385 89
imp 121 2454
spec 175 5 1299
spec 4387 278 4388
= 128 307
imp 4390 89
all 4391
imp 4392 89
= 25 127
imp 4394 89
all 4395
imp 4396 89
= 113 225
imp 4398 89
all 4399
imp 4400 89
imp 3090 121
imp 4401 4402
= 128 17
imp 4404 89
all 4405
imp 4406 89
imp 108 853
imp 4407 4408
all 4409
spec 125 5 1299
spec 4410 112 4411
spec 4403 278 4412
mp 4397 4413 1299
+ 2091 1
= 4415 307
imp 4416 89
all 4417
imp 4418 89
= 128 2091
imp 4420 89
all 4421
imp 4422 89
* 51 225
= 3086 4424
imp 4425 89
all 4426
imp 4427 89
+ 4424 1
= 4429 5
imp 4430 89
all 4431
imp 4432 89
imp 4433 3090
imp 4428 4434
= 3098 17
imp 4436 89
all 4437
imp 4438 89
imp 108 3102
imp 4439 4440
all 4441
spec 125 112 1299
spec 4442 2068 4443
spec 4435 278 4444
= 112 2068
imp 4059 3090
spec 110 112 1299
spec 4447 2068 4448
= 1 2091
spec 56 112 1299
refl 2068
law 4452
subst 4450 2068 112 4451 4453
mp 4446 4449 4454
mp 4423 4445 4455
= 128 127
imp 4457 89
all 4458
imp 4459 89
= 415 246
imp 4461 89
all 4462
imp 4463 89
= 415 223
imp 4465 89
all 4466
imp 4467 89
= 4429 231
imp 4469 89
all 4470
imp 4471 89
imp 3090 4472
imp 4468 4473
= 415 226
imp 4475 89
all 4476
imp 4477 89
+ 2106 1
= 4479 521
imp 4480 89
all 4481
imp 4482 89
imp 108 4483
imp 4478 4484
all 4485
= 4479 148
imp 4487 89
all 4488
imp 4489 89
imp 108 4490
imp 787 4491
all 4492
all 4493
spec 157 51 1299
spec 4494 168 4495
spec 4486 112 4496
spec 4474 112 4497
spec 419 17 1299
mp 4464 4498 4499
spec 92 112 1299
mp 4460 4500 4501
mp 4419 4456 4502
mp 4393 4414 4503
mp 4386 4389 4504
mp 312 1299 4505
* 1 4379
+ 4507 127
* 4508 279
+ 4509 5
= 4381 4510
spec 4351 4508 1299
s 764
* 4513 4347
+ 225 4514
* 1 4347
+ 4516 225
* 4517 308
+ 4518 17
= 4515 4519
* 3667 1
s 4521
* 3666 362
+ 4523 5
* 4522 4524
+ 362 4525
* 1 4524
+ 4527 362
* 4528 3667
+ 4529 5
= 4526 4530
all 4531
* 3702 1
s 4533
* 3701 17
+ 4535 5
* 4534 4536
+ 17 4537
* 1 4536
+ 4539 17
* 4540 3702
+ 4541 5
= 4538 4542
all 4543
all 4544
spec 762 278 1299
spec 4545 127 4546
spec 4532 5 4547
spec 4520 1 4548
mp 4511 4512 4549
intro 4550
mp 4353 4506 4551
intro 4552
mp 4356 1299 4553
* 807 1
= 4555 4361
imp 4556 89
all 4557
imp 4558 89
* 2797 1
= 4560 5
imp 4561 89
all 4562
imp 4563 89
+ 501 5
= 4565 2834
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
imp 2833 4570
imp 4571 89
imp 4564 4572
imp 2841 4573
+ 4523 112
* 4290 4575
= 169 2843
imp 4577 89
all 4578
imp 4579 89
+ 2848 17
= 939 4581
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
imp 4580 4586
imp 4587 89
* 2843 1
= 4589 5
imp 4590 89
all 4591
imp 4592 89
+ 939 5
= 4594 4581
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
imp 4580 4599
imp 4600 89
imp 4593 4601
imp 4588 4602
all 4603
= 169 3461
imp 4605 89
all 4606
imp 4607 89
+ 3466 17
= 1922 4609
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
imp 4608 4614
imp 4615 89
* 3461 1
= 4617 5
imp 4618 89
all 4619
imp 4620 89
+ 1922 5
= 4622 4609
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
imp 4608 4627
imp 4628 89
imp 4621 4629
imp 4616 4630
all 4631
all 4632
= 1974 314
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 312 4638
imp 4639 89
+ 1974 5
= 4641 314
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
imp 312 4646
imp 4647 89
imp 768 4648
imp 4640 4649
all 4650
all 4651
all 4652
spec 782 362 1299
spec 4653 225 4654
spec 4633 5 4655
spec 4604 1 4656
spec 4574 4576 4657
mp 820 4658 1299
= 4555 4358
imp 4660 89
all 4661
imp 4662 89
* 444 449
s 4664
* 4665 127
s 4666
= 4560 4667
imp 4668 89
all 4669
imp 4670 89
* 4667 5
= 4560 4672
imp 4673 89
all 4674
imp 4675 89
imp 4671 4676
= 4589 17
imp 4678 89
all 4679
imp 4680 89
= 4589 69
imp 4682 89
all 4683
imp 4684 89
imp 4681 4685
all 4686
spec 617 4287 1299
spec 4687 4290 4688
spec 4677 4575 4689
= 7 362
imp 4691 89
all 4692
imp 4693 89
* 6 449
s 4695
* 4696 1
= 4697 4667
imp 4698 89
all 4699
imp 4700 89
imp 4694 4701
spec 4702 5 1299
mp 805 4703 1299
mp 4663 4690 4704
mp 4559 4659 4705
intro 4706
intro 4707
gen 4708
gen 4709
mp 4373 4554 4710
intro 4711
mp 4376 4382 4712
intro 4713
mp 4343 1299 4714
intro 4715
gen 4716
mp 4298 4321 4717
intro 4718
dne 4719
intro 4720
intro 4721
intro 4722
gen 4723
gen 4724
gen 4725
gen 4726
mp 844 4281 4727
intro 4728
mp 312 1299 1299
intro 4730
intro 4731
mp 320 1299 4732
intro 4733
dne 4734
mp 312 1299 4735
mp 318 1299 1299
intro 4737
intro 4738
mp 320 1299 4739
intro 4740
dne 4741
+ 362 17
= 4743 4326
imp 4744 89
all 4745
imp 4746 89
= 4521 17
imp 4748 89
all 4749
+ 449 112
+ 3707 127
= 4751 4752
imp 4753 89
all 4754
imp 4755 89
* 8 3667
+ 4757 112
= 4743 4758
spec 4754 8 1299
* 18 3702
+ 4761 127
= 1416 4762
* 5 3667
+ 4764 112
= 1 449
refl 362
law 4767
subst 4766 362 4765 1299 4768
* 17 3702
+ 4770 127
+ 4771 1
= 4772 4762
= 1 112
* 3702 5
= 1 4775
refl 4521
law 4777
subst 4776 4521 17 1299 4778
refl 17
law 4780
subst 4774 17 4521 4779 4781
+ 4771 4775
= 4783 1
* 127 225
* 1 4785
* 1 225
* 5 4785
+ 1020 112
+ 4788 4789
+ 5 4790
+ 4787 4791
+ 4786 4792
+ 1 4793
= 1 4762
= 4762 1
+ 4788 1020
+ 5 4797
+ 4787 4798
+ 4786 4799
+ 1 4800
+ 4801 112
* 225 362
* 5 4803
* 17 4803
* 17 362
+ 4805 4806
+ 17 4807
+ 363 4808
+ 4804 4809
+ 5 4810
+ 4811 127
= 4812 1
+ 4800 112
+ 1 4814
+ 4810 127
+ 5 4816
= 4817 8
= 4816 1
+ 4799 112
+ 4786 4820
+ 4809 127
+ 4804 4822
+ 4804 1
= 4823 4824
= 4822 1
+ 4798 112
+ 4787 4827
+ 4808 127
+ 363 4829
+ 363 1
= 4830 4831
= 4829 1
+ 4797 112
+ 5 4834
+ 4807 127
+ 17 4836
= 4837 25
+ 4807 1
+ 4806 1
+ 4805 4840
= 4839 4841
* 362 449
* 112 4843
+ 4844 5
+ 4845 1
+ 4844 8
= 4846 4847
all 4848
spec 23 4788 1299
spec 4849 1020 4850
spec 4842 112 4851
refl 4835
law 4853
subst 4838 4834 4790 4852 4854
+ 4808 1
+ 17 4839
= 4856 4857
+ 112 8
= 159 4859
all 4860
spec 23 5 1299
spec 4861 4797 4862
spec 4858 112 4863
subst 4833 4835 4791 4855 4864
refl 4828
law 4866
subst 4832 4827 4791 4865 4867
+ 4809 1
+ 363 4856
= 4869 4870
* 17 449
+ 4872 5
+ 4873 1
+ 4872 8
= 4874 4875
all 4876
spec 23 4787 1299
spec 4877 4798 4878
spec 4871 112 4879
subst 4826 4828 4792 4868 4880
refl 4821
law 4882
subst 4825 4820 4792 4881 4883
+ 4810 1
+ 4804 4869
= 4885 4886
* 17 4843
+ 4888 5
+ 4889 1
+ 4888 8
= 4890 4891
all 4892
spec 23 4786 1299
spec 4893 4799 4894
spec 4887 112 4895
subst 4819 4821 4793 4884 4896
refl 4815
law 4898
subst 4818 4814 4793 4897 4899
+ 4811 1
+ 5 4885
= 4901 4902
spec 23 1 1299
spec 22 4800 4904
spec 4903 112 4905
subst 4813 4815 4794 4900 4906
+ 1 127
= 4762 4908
= 4761 1
+ 4785 225
+ 51 4911
* 13 4912
+ 5 17
+ 4803 362
+ 51 4915
* 4914 4916
= 4917 1
+ 4786 4787
+ 1 4919
+ 4920 4798
+ 4804 363
+ 5 4922
+ 4923 4808
= 4924 1
+ 4919 4798
+ 1 4926
+ 4922 4808
+ 5 4928
= 4929 8
+ 4922 1
+ 4804 4831
= 4931 4932
spec 4893 4787 4894
spec 4933 4798 4934
refl 4927
law 4936
subst 4930 4926 4800 4935 4937
+ 4923 1
+ 5 4931
= 4939 4940
spec 22 4919 4904
spec 4941 4798 4942
subst 4925 4927 4801 4938 4943
* 1 4912
* 5 4912
+ 4945 4946
* 5 4916
* 17 4916
+ 4948 4949
= 4950 1
+ 4920 4946
+ 4923 4949
= 4953 4939
= 4949 1
* 5 51
* 5 4911
+ 4956 4957
* 17 51
* 17 4915
+ 4959 4960
= 4961 1
+ 5 4957
+ 17 4960
= 4964 25
+ 4803 1
* 17 4966
+ 4805 70
= 4967 4968
* 112 8
+ 148 606
= 4970 4971
all 4972
spec 74 5 1299
spec 4973 4785 4974
spec 4969 225 4975
refl 4963
law 4977
subst 4965 4957 4797 4976 4978
+ 1 4960
= 4961 4980
spec 53 5 1299
refl 4958
law 4983
subst 4981 4956 5 4982 4984
subst 4962 4963 4798 4979 4985
* 17 415
+ 4959 70
= 4987 4988
spec 4973 51 4974
spec 4989 4911 4990
subst 4955 4958 4798 4986 4991
refl 4952
law 4993
subst 4954 4946 4798 4992 4994
+ 1 4949
= 4950 4996
= 4948 1
* 1 4911
+ 52 4999
* 5 4915
+ 4956 5001
= 5002 1
+ 1 4999
+ 5 5001
= 5005 8
* 5 4966
+ 4804 59
= 5007 5008
spec 74 1 1299
spec 73 4785 5010
spec 5009 225 5011
refl 5004
law 5013
subst 5006 4999 4919 5012 5014
+ 1 5001
= 5002 5016
spec 53 1 1299
refl 5000
law 5019
subst 5017 52 1 5018 5020
subst 5003 5004 4920 5015 5021
* 5 415
+ 4956 59
= 5023 5024
spec 73 51 5010
spec 5025 4911 5026
subst 4998 5000 4920 5022 5027
refl 4947
law 5029
subst 4997 4945 4920 5028 5030
subst 4951 4952 4921 4995 5031
* 4914 1
+ 59 70
= 5033 5034
spec 80 1 1299
spec 79 5 5036
spec 5035 4912 5037
subst 4918 4947 4921 5032 5038
subst 4918 4921 4801 4944 5039
* 13 3667
* 4914 3702
= 5042 5033
= 3702 1
+ 4911 51
+ 4915 51
= 5046 1
+ 51 225
+ 4785 5048
+ 4803 415
+ 51 4966
= 5050 5051
+ 4843 8
+ 4843 1
+ 5 5054
= 5053 5055
all 5056
spec 34 4785 1299
spec 5057 51 5058
spec 5052 225 5059
+ 225 51
+ 4785 5061
+ 362 51
+ 4803 5063
= 5064 4966
+ 1 362
= 3098 5066
spec 15 225 1299
spec 5067 51 5068
refl 5062
law 5070
subst 5065 5061 5048 5069 5071
+ 4915 1
+ 4803 3098
= 5073 5074
+ 4843 5
+ 5076 1
= 5077 5053
all 5078
spec 23 4785 1299
spec 5079 225 5080
spec 5075 51 5081
subst 5047 5062 5049 5072 5082
subst 5047 5049 4912 5060 5083
s 4911
= 1 5046
+ 4911 0
s 5087
+ 4915 0
s 5089
= 5090 193
add0 4911
law 5092
refl 5088
law 5094
subst 5091 5087 4911 5093 5095
addS 4911 0
law 5097
subst 5047 5088 5085 5096 5098
refl 5045
law 5100
subst 5086 5045 5085 5099 5101
= 3702 193
= 3701 1
+ 51 127
* 5105 225
* 5048 362
= 5107 1
+ 225 4785
spec 5067 4785 5068
+ 4424 4785
* 51 362
+ 5112 4803
+ 1 4803
= 5113 5114
spec 56 225 1299
refl 5111
law 5117
subst 5115 4424 225 5116 5118
* 5048 1
* 225 1
+ 55 5121
= 5120 5122
+ 51 5
* 5124 1
+ 55 59
= 5125 5126
all 5127
spec 80 51 1299
spec 5128 127 5129
spec 5123 225 5130
subst 5108 5111 5109 5119 5131
subst 5108 5109 4911 5110 5132
* 1 362
= 3701 5134
= 226 1
+ 1 225
= 3086 5137
spec 15 127 1299
spec 5138 51 5139
= 1 5061
= 5061 1
+ 127 0
s 5143
+ 225 0
s 5145
= 5146 193
add0 127
law 5148
refl 5144
law 5150
subst 5147 5143 127 5149 5151
addS 127 0
law 5153
subst 5142 5144 223 5152 5154
refl 1126
law 5156
subst 5141 1126 223 5155 5157
subst 5136 1126 5105 5140 5158
refl 3666
law 5160
subst 5135 223 5105 5159 5161
subst 5104 5106 4911 5133 5162
refl 3667
law 5164
subst 5103 3666 4911 5163 5165
subst 5044 5085 5045 5102 5166
subst 5044 5045 4912 5084 5167
refl 5041
law 5169
subst 5043 3667 4912 5168 5170
= 4761 3707
spec 4263 1 4264
refl 4757
law 5174
subst 5172 8 13 5173 5175
subst 4910 5041 4913 5171 5176
subst 4910 4913 4801 5040 5177
refl 4758
law 5179
subst 4909 4757 4801 5178 5180
subst 4796 4802 4794 4907 5181
subst 4795 4758 4794 5182 5180
+ 4791 4920
+ 4806 127
+ 4805 5185
+ 17 5186
+ 5187 4923
= 5188 1
+ 4787 4790
+ 4786 5190
+ 1 5191
+ 5 5192
+ 363 5186
+ 4804 5194
+ 5 5195
+ 17 5196
= 5197 1
+ 5 5191
+ 1 5199
+ 17 5195
+ 5 5201
= 5202 8
= 5201 1
+ 5 5190
+ 4786 5205
+ 17 5194
+ 4804 5207
= 5208 4824
+ 17 4831
+ 363 25
= 5210 5211
+ 5 113
= 4859 5213
all 5214
spec 34 5 1299
spec 5215 4787 5216
spec 5212 4790 5217
refl 5206
law 5219
subst 5209 5205 4792 5218 5220
+ 17 4824
+ 4804 25
= 5222 5223
spec 5215 4786 5216
spec 5224 5190 5225
subst 5204 5206 4793 5221 5226
refl 5200
law 5228
subst 5203 5199 4793 5227 5229
spec 5215 1 5216
spec 32 5191 5231
subst 5198 5200 4794 5230 5232
+ 4790 4920
+ 5 5234
+ 5186 4923
+ 17 5236
= 5237 25
= 5236 1
+ 4787 4789
+ 4786 5240
+ 1 5241
+ 4788 5242
+ 363 5185
+ 4804 5244
+ 5 5245
+ 4805 5246
= 5247 1
+ 4788 5241
+ 1 5249
+ 4805 5245
+ 5 5251
= 5252 8
= 5251 1
+ 4788 5240
+ 4786 5255
+ 4805 5244
+ 4804 5257
= 5258 4824
+ 4805 4831
+ 4805 1
+ 363 5261
= 5260 5262
+ 4844 1
+ 5 5264
= 4847 5265
all 5266
spec 34 4788 1299
spec 5267 4787 5268
spec 5263 4789 5269
refl 5256
law 5271
subst 5259 5255 5190 5270 5272
+ 4805 4824
+ 4804 5261
= 5274 5275
spec 5267 4786 5268
spec 5276 5240 5277
subst 5254 5256 5191 5273 5278
refl 5250
law 5280
subst 5253 5249 5191 5279 5281
+ 4805 8
+ 5 5261
= 5283 5284
spec 5267 1 5268
spec 5285 5241 5286
subst 5248 5250 5192 5282 5287
+ 4789 4920
+ 4788 5289
+ 5185 4923
+ 4805 5291
= 5292 5261
= 5291 1
+ 4787 112
+ 4786 5295
+ 1 5296
+ 1020 5297
+ 363 127
+ 4804 5299
+ 5 5300
+ 4806 5301
= 5302 1
+ 1020 5296
+ 1 5304
+ 4806 5300
+ 5 5306
= 5307 8
= 5306 1
+ 1020 5295
+ 4786 5310
+ 4806 5299
+ 4804 5312
= 5313 4824
+ 4806 4831
+ 363 4840
= 5315 5316
* 112 449
+ 5318 8
+ 5318 1
+ 5 5320
= 5319 5321
all 5322
spec 34 1020 1299
spec 5323 4787 5324
spec 5317 112 5325
refl 5311
law 5327
subst 5314 5310 5240 5326 5328
+ 4806 4824
+ 4804 4840
= 5330 5331
spec 5323 4786 5324
spec 5332 5295 5333
subst 5309 5311 5241 5329 5334
refl 5305
law 5336
subst 5308 5304 5241 5335 5337
+ 4806 8
+ 5 4840
= 5339 5340
spec 5323 1 5324
spec 5341 5296 5342
subst 5303 5305 5242 5338 5343
+ 112 4920
+ 1020 5345
+ 127 4923
+ 4806 5347
= 5348 4840
= 5347 1
+ 112 4919
+ 1 5351
+ 127 4922
+ 5 5353
= 5354 8
= 5353 1
+ 112 4787
+ 4786 5357
+ 127 363
+ 4804 5359
= 5360 4824
= 128 4908
spec 15 112 1299
spec 5362 4787 5363
refl 5358
law 5365
subst 5361 5357 5295 5364 5366
+ 127 4824
+ 4804 128
= 5368 5369
+ 225 8
+ 5 3086
= 5371 5372
all 5373
spec 34 112 1299
spec 5374 4786 5375
spec 5370 4787 5376
subst 5356 5358 5296 5367 5377
refl 5352
law 5379
subst 5355 5351 5296 5378 5380
+ 127 8
+ 5 128
= 5382 5383
spec 5374 1 5375
spec 5384 4919 5385
subst 5350 5352 5297 5381 5386
refl 5346
law 5388
subst 5349 5345 5297 5387 5389
+ 5185 1
+ 4806 128
= 5391 5392
+ 5318 5
+ 5394 1
= 5395 5319
all 5396
spec 23 1020 1299
spec 5397 112 5398
spec 5393 4920 5399
subst 5294 5346 5298 5390 5400
subst 5294 5298 5242 5344 5401
refl 5290
law 5403
subst 5293 5289 5242 5402 5404
+ 5186 1
+ 4805 5391
= 5406 5407
spec 4849 4789 4850
spec 5408 4920 5409
subst 5239 5290 5243 5405 5410
subst 5239 5243 5192 5288 5411
refl 5235
law 5413
subst 5238 5234 5192 5412 5414
+ 5187 1
+ 17 5406
= 5416 5417
spec 4861 4790 4862
spec 5418 4920 5419
subst 5189 5235 5193 5415 5420
subst 5189 5193 4794 5233 5421
+ 4791 4521
+ 5187 4775
= 5424 5416
= 4775 1
* 4912 1
* 4916 5
= 5428 1
* 4911 1
+ 55 5430
* 4915 5
+ 343 5432
= 5433 1
+ 1 5430
+ 5 5432
= 5436 8
= 5432 1
* 4785 1
+ 5439 5121
* 4803 5
* 362 5
+ 5441 5442
= 5443 1
+ 4786 5121
+ 4804 5442
= 5446 4824
* 362 1
= 5448 5134
spec 66 225 1299
spec 5449 1 5450
refl 5445
law 5452
subst 5447 5121 4787 5451 5453
+ 1 5442
= 5443 5455
= 5441 1
* 127 4787
* 225 363
= 5459 1
* 1 127
* 5461 225
* 1020 1
* 5 5121
= 5463 5464
spec 86 1 1299
spec 85 127 5466
spec 5465 225 5467
* 127 1
* 5469 225
* 225 5
* 5471 362
= 5472 5134
= 5121 4787
spec 66 127 1299
spec 5474 1 5475
refl 5470
law 5477
subst 5473 5469 5461 5476 5478
= 1 5472
* 5471 1
* 225 59
= 5481 5482
* 5442 1
* 362 59
= 5484 5485
all 5486
spec 86 127 1299
spec 5487 1 5488
spec 5483 225 5489
subst 5480 5470 5458 5490 5478
subst 5460 5470 5462 5479 5491
subst 5460 5462 4786 5468 5492
* 127 5121
* 225 5442
= 5495 5121
refl 5494
law 5497
subst 5496 5121 4787 5451 5498
* 4803 1
* 225 5448
= 5500 5501
spec 5487 225 5488
spec 5502 1 5503
subst 5457 5494 5458 5499 5504
subst 5457 5458 4786 5493 5505
refl 5440
law 5507
subst 5456 5439 4786 5506 5508
subst 5444 5445 4919 5454 5509
* 4915 1
+ 5500 5448
= 5511 5512
* 5076 1
* 4843 1
+ 5515 59
= 5514 5516
all 5517
spec 80 4785 1299
spec 5518 225 5519
spec 5513 1 5520
subst 5438 5440 4919 5510 5521
refl 5435
law 5523
subst 5437 5430 4919 5522 5524
+ 1 5432
= 5433 5526
refl 5431
law 5528
subst 5527 55 1 1500 5529
subst 5434 5435 4920 5525 5530
* 4916 1
+ 55 5511
= 5532 5533
spec 5128 4911 5129
spec 5534 1 5535
subst 5429 5431 4920 5531 5536
= 4775 64
subst 5538 3667 4912 5168 4778
subst 5426 5427 4920 5537 5539
refl 5423
law 5541
subst 5425 4521 4920 5540 5542
+ 1 4775
= 4783 5544
= 4771 1
= 4771 4908
= 4770 1
= 4770 70
refl 4764
law 5550
subst 5549 3667 4912 5168 5551
subst 5548 4946 4798 4992 5552
refl 4765
law 5554
subst 5547 4764 4798 5553 5555
subst 5546 4827 4791 4865 5556
+ 4765 4521
refl 5558
law 5559
subst 5545 4765 4791 5557 5560
subst 4784 5423 5184 5543 5561
subst 4784 5184 4794 5422 5562
subst 4784 4794 4758 5183 5563
subst 4773 4521 17 4782 5564
subst 4763 4765 362 4769 5565
mp 4759 4760 5566
intro 5567
mp 4756 1299 5568
intro 5569
gen 5570
mp 4750 1299 5571
intro 5572
dne 5573
mp 4747 1299 5574
intro 5575
gen 5576
mp 317 4742 5577
intro 5578
dne 5579
mp 773 4736 5580
intro 5581
intro 5582
intro 5583
gen 5584
gen 5585
gen 5586
gen 5587
gen 5588
mp 783 4729 5589
intro 5590
* 127 112
+ 5592 17
* 883 5593
+ 112 5594
= 5595 1
* 1 1607
* 17 112
* 1 5598
* 17 1094
* 1 5600
+ 17 5598
+ 5 5602
+ 5601 5603
+ 5599 5604
+ 5597 5605
+ 64 5606
* 5 5593
+ 5608 112
* 5609 223
+ 5610 17
= 1 5611
= 5611 1
+ 5601 5602
+ 5599 5614
+ 5597 5615
+ 64 5616
+ 5617 5
* 5 17
* 5 1895
* 5 1464
* 112 1135
* 5 5622
+ 112 1464
+ 5623 5624
+ 5621 5625
+ 5620 5626
+ 5619 5627
+ 5628 17
= 5629 1
+ 5616 5
+ 64 5631
+ 5627 17
+ 5619 5633
+ 5619 1
= 5634 5635
= 5633 1
+ 5615 5
+ 5597 5638
+ 5626 17
+ 5620 5640
+ 5620 1
= 5641 5642
= 5640 1
+ 5614 5
+ 5599 5645
+ 5625 17
+ 5621 5647
+ 5621 1
= 5648 5649
= 5647 1
+ 5602 5
+ 5601 5652
+ 5624 17
+ 5623 5654
+ 5623 1
= 5655 5656
= 5654 1
+ 5 5598
+ 17 5659
+ 112 25
+ 17 113
= 5661 5662
all 5384
spec 34 17 1299
spec 5664 5 5665
spec 5663 5598 5666
+ 5598 5
+ 17 5668
+ 1464 17
+ 112 5670
= 5671 113
+ 1464 1
+ 1 1464
= 5673 5674
spec 15 5598 1299
spec 5675 5 5676
refl 5669
law 5678
subst 5672 5668 5659 5677 5679
+ 5624 1
+ 112 5673
= 5681 5682
+ 3176 1
= 5684 5382
all 5685
spec 23 17 1299
spec 5686 5598 5687
spec 5683 5 5688
subst 5658 5669 5660 5680 5689
subst 5658 5660 5603 5667 5690
refl 5653
law 5692
subst 5657 5652 5603 5691 5693
+ 5625 1
+ 5623 5681
= 5695 5696
* 225 225
* 127 5698
* 17 5699
+ 5700 5
+ 5701 1
+ 5700 8
= 5702 5703
all 5704
spec 23 5601 1299
spec 5705 5602 5706
spec 5697 5 5707
subst 5651 5653 5604 5694 5708
refl 5646
law 5710
subst 5650 5645 5604 5709 5711
+ 5626 1
+ 5621 5695
= 5713 5714
* 17 4785
+ 5716 5
+ 5717 1
+ 5716 8
= 5718 5719
all 5720
spec 23 5599 1299
spec 5721 5614 5722
spec 5715 5 5723
subst 5644 5646 5605 5712 5724
refl 5639
law 5726
subst 5643 5638 5605 5725 5727
+ 5627 1
+ 5620 5713
= 5729 5730
* 17 989
+ 5732 5
+ 5733 1
+ 5732 8
= 5734 5735
all 5736
spec 23 5597 1299
spec 5737 5615 5738
spec 5731 5 5739
subst 5637 5639 5606 5728 5740
refl 5632
law 5742
subst 5636 5631 5606 5741 5743
+ 5628 1
+ 5619 5729
= 5745 5746
+ 5668 1
+ 5598 8
= 5748 5749
all 5750
spec 23 64 1299
spec 5751 5616 5752
spec 5747 5 5753
subst 5630 5632 5607 5744 5754
= 5611 42
= 5610 1
+ 5599 17
+ 64 5758
+ 51 112
* 5759 5760
+ 5621 112
+ 5619 5762
* 5763 5105
= 5764 1
+ 64 5597
+ 5766 5615
+ 5619 5620
+ 5768 1
+ 5619 5642
= 5769 5770
spec 5751 5597 5752
spec 5771 5615 5772
* 64 5760
* 5758 5760
+ 5774 5775
* 5619 5105
* 5762 5105
+ 5777 5778
= 5779 1
+ 5766 5775
+ 5768 5778
= 5782 5769
= 5778 1
+ 5599 5601
+ 5785 5602
+ 5621 5623
+ 5787 1
+ 5621 5656
= 5788 5789
spec 5721 5601 5722
spec 5790 5602 5791
* 5599 5760
* 17 5760
+ 5793 5794
* 5621 5105
* 112 5105
+ 5796 5797
= 5798 1
+ 5785 5794
+ 5787 5797
= 5801 5788
= 5797 1
+ 4959 5598
* 112 51
+ 5805 1464
= 5806 5674
spec 53 17 1299
refl 5804
law 5809
subst 5807 4959 17 5808 5810
* 112 415
+ 5805 606
= 5812 5813
* 127 8
* 127 5
+ 5816 5469
= 5815 5817
all 5818
spec 74 17 1299
spec 5819 51 5820
spec 5814 112 5821
subst 5803 5804 5602 5811 5822
refl 5800
law 5824
subst 5802 5794 5602 5823 5825
+ 1 5797
= 5798 5827
= 5796 1
* 5599 51
* 5599 112
+ 5830 5831
* 5621 51
* 5621 127
+ 5833 5834
= 5835 1
+ 5599 5831
+ 5621 5834
= 5838 5649
= 5834 1
* 5598 112
* 1 5841
* 1464 127
* 5 5843
= 5844 59
* 1464 1
* 112 5469
= 5846 5847
* 5816 1
* 127 59
= 5849 5850
all 5851
spec 86 17 1299
spec 5852 112 5853
spec 5848 112 5854
refl 5842
law 5856
subst 5845 5841 5600 5855 5857
* 5621 1
* 5 5846
= 5859 5860
spec 85 5598 5466
spec 5861 112 5862
subst 5840 5842 5601 5858 5863
refl 5837
law 5865
subst 5839 5831 5601 5864 5866
+ 1 5834
= 5835 5868
spec 53 5599 1299
refl 5832
law 5871
subst 5869 5830 5599 5870 5872
subst 5836 5837 5785 5867 5873
* 5621 415
+ 5833 5859
= 5875 5876
* 5716 8
* 5716 5
* 5716 1
+ 5879 5880
= 5878 5881
all 5882
spec 74 5599 1299
spec 5883 51 5884
spec 5877 112 5885
subst 5829 5832 5785 5874 5886
refl 5795
law 5888
subst 5828 5793 5785 5887 5889
subst 5799 5800 5786 5826 5890
* 5762 1
+ 5859 606
= 5892 5893
* 5717 1
+ 5880 59
= 5895 5896
all 5897
spec 80 5599 1299
spec 5898 17 5899
spec 5894 5760 5900
subst 5784 5795 5786 5891 5901
subst 5784 5786 5615 5792 5902
refl 5781
law 5904
subst 5783 5775 5615 5903 5905
+ 1 5778
= 5779 5907
= 5777 1
* 64 51
* 64 112
+ 5910 5911
* 5619 51
* 5619 127
+ 5913 5914
= 5915 1
+ 64 5911
+ 5619 5914
= 5918 5635
* 5619 1
* 5 70
= 5920 5921
spec 85 5 5466
spec 5922 112 5923
refl 5917
law 5925
subst 5919 5911 5597 5924 5926
+ 1 5914
= 5915 5928
spec 53 64 1299
refl 5912
law 5931
subst 5929 5910 64 5930 5932
subst 5916 5917 5766 5927 5933
* 5619 415
+ 5913 5920
= 5935 5936
* 5598 8
* 5598 5
* 5598 1
+ 5939 5940
= 5938 5941
all 5942
spec 74 64 1299
spec 5943 51 5944
spec 5937 112 5945
subst 5909 5912 5766 5934 5946
refl 5776
law 5948
subst 5908 5774 5766 5947 5949
subst 5780 5781 5767 5906 5950
* 5763 1
+ 5920 5892
= 5952 5953
* 5668 1
+ 5940 59
= 5955 5956
all 5957
spec 80 64 1299
spec 5958 5758 5959
spec 5954 5760 5960
subst 5765 5776 5767 5951 5961
subst 5765 5767 5617 5773 5962
* 5759 246
* 5763 223
= 5965 5952
= 223 1
spec 5362 51 5363
= 1 1126
= 1126 1
= 5144 193
add0 112
law 5972
refl 1427
law 5974
subst 5971 1426 112 5973 5975
addS 112 0
law 5977
subst 5970 1427 246 5976 5978
refl 1313
law 5980
subst 5969 1313 246 5979 5981
subst 5967 1313 5760 5968 5982
refl 5964
law 5984
subst 5966 246 5760 5983 5985
* 1 223
= 5610 5987
= 5609 1
+ 64 5599
+ 5990 17
+ 5619 5621
+ 5992 1
+ 5619 5649
= 5993 5994
spec 5751 5599 5752
spec 5995 17 5996
= 5609 1416
= 5608 1
* 1 5659
* 5 25
+ 5619 59
= 6001 6002
spec 73 5 5010
spec 6003 5598 6004
= 5608 59
= 5593 1
= 5593 42
= 5469 5461
spec 66 112 1299
spec 6009 17 6010
refl 752
law 6012
subst 6008 662 5598 6011 6013
subst 6007 5668 5659 5677 6014
refl 755
law 6016
subst 6006 752 5659 6015 6017
subst 5999 6000 5990 6005 6018
refl 756
law 6020
subst 5998 755 5990 6019 6021
subst 5989 5991 5759 5997 6022
refl 757
law 6024
subst 5988 756 5759 6023 6025
subst 5757 5964 5761 5986 6026
subst 5757 5761 5617 5963 6027
refl 758
law 6029
subst 5756 757 5617 6028 6030
subst 5613 5618 5607 5755 6031
subst 5612 758 5607 6032 6030
+ 5601 5659
+ 5599 6034
+ 5597 6035
+ 64 6036
+ 17 6037
+ 17 1464
+ 5623 6039
+ 5621 6040
+ 5620 6041
+ 5619 6042
+ 112 6043
= 6044 1
+ 17 6036
+ 64 6046
+ 112 6042
+ 5619 6048
= 6049 5635
= 6048 1
+ 17 6035
+ 5597 6052
+ 112 6041
+ 5620 6054
= 6055 5642
= 6054 1
+ 17 6034
+ 5599 6058
+ 112 6040
+ 5621 6060
= 6061 5649
= 6060 1
+ 5601 5660
+ 112 6039
+ 5623 6065
= 6066 5656
refl 6064
law 6068
subst 6067 5660 5603 5667 6069
+ 112 5656
+ 5623 113
= 6071 6072
spec 5664 5601 5665
spec 6073 5659 6074
subst 6063 6064 5604 6070 6075
refl 6059
law 6077
subst 6062 6058 5604 6076 6078
+ 112 5649
+ 5621 113
= 6080 6081
spec 5664 5599 5665
spec 6082 6034 6083
subst 6057 6059 5605 6079 6084
refl 6053
law 6086
subst 6056 6052 5605 6085 6087
+ 112 5642
+ 5620 113
= 6089 6090
spec 5664 5597 5665
spec 6091 6035 6092
subst 6051 6053 5606 6088 6093
refl 6047
law 6095
subst 6050 6046 5606 6094 6096
+ 112 5635
+ 5619 113
= 6098 6099
spec 5664 64 5665
spec 6100 6036 6101
subst 6045 6047 5607 6097 6102
= 5595 113
= 5594 1
+ 1 548
+ 51 6106
* 6107 5659
+ 5 1548
+ 51 6109
* 6110 6039
= 6111 1
+ 5597 5785
+ 64 6113
+ 5659 6114
+ 5620 5787
+ 5619 6116
+ 6039 6117
= 6118 1
+ 5601 5598
+ 5599 6120
+ 5597 6121
+ 64 6122
+ 5 6123
+ 5623 1464
+ 5621 6125
+ 5620 6126
+ 5619 6127
+ 17 6128
= 6129 1
+ 5 6122
+ 64 6131
+ 17 6127
+ 5619 6133
= 6134 5635
= 6133 1
+ 5 6121
+ 5597 6137
+ 17 6126
+ 5620 6139
= 6140 5642
= 6139 1
+ 5 6120
+ 5599 6143
+ 17 6125
+ 5621 6145
= 6146 5649
+ 17 5656
+ 5623 25
= 6148 6149
spec 5215 5601 5216
spec 6150 5598 6151
refl 6144
law 6153
subst 6147 6143 6034 6152 6154
+ 17 5649
+ 5621 25
= 6156 6157
spec 5215 5599 5216
spec 6158 6120 6159
subst 6142 6144 6035 6155 6160
refl 6138
law 6162
subst 6141 6137 6035 6161 6163
+ 17 5642
+ 5620 25
= 6165 6166
spec 5215 5597 5216
spec 6167 6121 6168
subst 6136 6138 6036 6164 6169
refl 6132
law 6171
subst 6135 6131 6036 6170 6172
+ 17 5635
+ 5619 25
= 6174 6175
spec 5215 64 5216
spec 6176 6122 6177
subst 6130 6132 6037 6173 6178
+ 5598 6114
+ 5 6180
+ 1464 6117
+ 17 6182
= 6183 25
= 6182 1
+ 5598 6113
+ 64 6186
+ 1464 6116
+ 5619 6188
= 6189 5635
= 6188 1
+ 5598 5785
+ 5597 6192
+ 1464 5787
+ 5620 6194
= 6195 5642
= 6194 1
+ 5598 5601
+ 5599 6198
+ 1464 5623
+ 5621 6200
= 6201 5649
spec 5675 5601 5676
refl 6199
law 6204
subst 6202 6198 6120 6203 6205
+ 1464 5649
+ 5621 5673
= 6207 6208
+ 4785 8
+ 4785 1
+ 5 6211
= 6210 6212
all 6213
spec 34 5598 1299
spec 6214 5599 6215
spec 6209 5601 6216
subst 6197 6199 6121 6206 6217
refl 6193
law 6219
subst 6196 6192 6121 6218 6220
+ 1464 5642
+ 5620 5673
= 6222 6223
spec 6214 5597 6215
spec 6224 5785 6225
subst 6191 6193 6122 6221 6226
refl 6187
law 6228
subst 6190 6186 6122 6227 6229
+ 1464 5635
+ 5619 5673
= 6231 6232
spec 6214 64 6215
spec 6233 6113 6234
subst 6185 6187 6123 6230 6235
refl 6181
law 6237
subst 6184 6180 6123 6236 6238
+ 6039 1
+ 17 5673
= 6240 6241
spec 4861 5598 4862
spec 6242 6114 6243
subst 6119 6181 6124 6239 6244
subst 6119 6124 6037 6179 6245
* 51 5659
* 6106 5659
+ 6247 6248
* 51 6039
* 6109 6039
+ 6250 6251
= 6252 1
+ 5659 6248
+ 6039 6251
= 6255 6240
= 6251 1
+ 5597 5601
+ 5990 6258
+ 5620 5623
+ 5992 6260
= 6261 1
+ 5599 6258
+ 64 6263
+ 5621 6260
+ 5619 6265
= 6266 5635
+ 5621 5642
+ 5620 5649
= 6268 6269
+ 5716 1
+ 5 6271
= 5719 6272
all 6273
spec 34 5599 1299
spec 6274 5597 6275
spec 6270 5601 6276
refl 6264
law 6278
subst 6267 6263 6113 6277 6279
spec 5995 6258 5996
subst 6262 6264 6114 6280 6281
* 548 5659
+ 6000 6283
* 5 6039
* 1548 6039
+ 6285 6286
= 6287 1
+ 5990 6283
+ 5992 6286
= 6290 5993
= 6286 1
* 548 5
* 548 5598
+ 6293 6294
* 1548 17
* 1548 1464
+ 6296 6297
= 6298 1
+ 5597 6294
+ 5620 6297
= 6301 5642
= 6297 1
* 112 5598
* 1 6304
* 127 1464
* 5 6306
= 6307 59
= 6306 1
* 662 112
* 5592 127
= 6311 5461
refl 6310
law 6313
subst 6312 662 5598 6011 6314
= 1 6311
* 5592 1
* 127 606
= 6317 6318
all 5483
spec 86 112 1299
spec 6320 17 6321
spec 6319 112 6322
subst 6316 6310 6304 6323 6314
subst 6309 6310 5841 6315 6324
subst 6309 5841 5600 5855 6325
refl 6305
law 6327
subst 6308 6304 5600 6326 6328
* 1548 1
* 5 5469
= 6330 6331
spec 85 112 5466
spec 6332 5598 6333
subst 6303 6305 5601 6329 6334
refl 6300
law 6336
subst 6302 6294 5601 6335 6337
+ 1 6297
= 6298 6339
= 6296 1
* 1 148
* 5 146
= 6343 59
spec 6009 5 6010
refl 6342
law 6346
subst 6344 148 1607 6345 6347
spec 6332 5 6333
subst 6341 6342 5597 6348 6349
refl 6295
law 6351
subst 6340 6293 5597 6350 6352
subst 6299 6300 6258 6338 6353
* 1548 25
+ 6296 6330
= 6355 6356
* 17 225
* 6358 8
* 6358 5
* 6358 1
+ 6360 6361
= 6359 6362
all 6363
spec 74 548 1299
spec 6364 5 6365
spec 6357 5598 6366
subst 6292 6295 6258 6354 6367
refl 6289
law 6369
subst 6291 6283 6258 6368 6370
+ 1 6286
= 6287 6372
refl 6284
law 6374
subst 6373 6000 5990 6005 6375
subst 6288 6289 6259 6371 6376
* 6109 1
+ 59 6330
= 6378 6379
spec 79 548 5036
spec 6380 5659 6381
subst 6257 6284 6259 6377 6382
subst 6257 6259 6114 6282 6383
refl 6254
law 6385
subst 6256 6248 6114 6384 6386
+ 1 6251
= 6252 6388
= 6250 1
* 51 5598
+ 343 6391
* 51 1464
+ 2106 6393
= 6394 1
+ 5 6391
+ 17 6393
= 6397 25
spec 56 5598 1299
refl 6396
law 6400
subst 6398 6391 5598 6399 6401
+ 1 6393
= 6394 6403
spec 56 5 1299
refl 6392
law 6406
subst 6404 343 5 6405 6407
subst 6395 6396 5659 6402 6408
* 51 25
+ 2106 55
= 6410 6411
* 51 8
+ 343 55
= 6413 6414
all 6415
spec 74 51 1299
spec 6416 5 6417
spec 6412 5598 6418
subst 6390 6392 5659 6409 6419
refl 6249
law 6421
subst 6389 6247 5659 6420 6422
subst 6253 6254 6115 6387 6423
* 6110 1
+ 55 6378
= 6425 6426
spec 5128 6106 5129
spec 6427 5659 6428
subst 6112 6249 6115 6424 6429
subst 6112 6115 6037 6246 6430
* 6107 752
* 6110 5593
= 6433 6425
refl 6432
law 6435
subst 6434 752 5659 6015 6436
* 1 5593
= 5594 6438
= 883 1
+ 6106 51
+ 6109 51
= 6442 1
+ 51 548
+ 1 6444
+ 5 415
+ 51 8
= 6446 6447
spec 34 1 1299
spec 33 51 6449
spec 6448 548 6450
+ 548 51
+ 1 6452
+ 1548 51
+ 5 6454
= 6455 8
+ 1548 1
+ 1 1548
= 6457 6458
spec 15 548 1299
spec 6459 51 6460
refl 6453
law 6462
subst 6456 6452 6444 6461 6463
+ 6109 1
+ 5 6457
= 6465 6466
spec 22 548 4904
spec 6467 51 6468
subst 6443 6453 6445 6464 6469
subst 6443 6445 6107 6451 6470
s 6106
= 1 6442
+ 6106 0
s 6474
+ 6109 0
s 6476
= 6477 193
add0 6106
law 6479
refl 6475
law 6481
subst 6478 6474 6106 6480 6482
addS 6106 0
law 6484
subst 6443 6475 6472 6483 6485
refl 6441
law 6487
subst 6473 6441 6472 6486 6488
= 883 193
= 231 1
* 5760 1
* 5105 5
= 6493 1
+ 55 606
+ 343 5816
= 6496 1
+ 1 606
+ 5 5816
= 6499 8
spec 6009 1 6010
refl 6498
law 6502
subst 6500 606 548 6501 6503
+ 1 5816
= 6496 6505
refl 6495
law 6507
subst 6506 55 1 1500 6508
subst 6497 6498 6106 6504 6509
* 5105 1
+ 55 5469
= 6511 6512
spec 5128 112 5129
spec 6513 1 6514
subst 6494 6495 6106 6510 6515
= 231 64
refl 251
law 6518
subst 6517 246 5760 5983 6519
subst 6491 6492 6106 6516 6520
refl 751
law 6522
subst 6490 251 6106 6521 6523
subst 6440 6472 6441 6489 6524
subst 6440 6441 6107 6471 6525
refl 753
law 6527
subst 6439 751 6107 6526 6528
subst 6105 6432 6108 6437 6529
subst 6105 6108 6037 6431 6530
refl 754
law 6532
subst 6104 753 6037 6531 6533
subst 5596 6038 5607 6103 6534
subst 5596 5607 758 6033 6535
gen 6536
gen 6537
gen 6538
gen 6539
mp 763 5591 6540
intro 6541
imp 732 4294
all 6543
imp 6544 89
all 6545
imp 6546 89
imp 204 6547
all 6548
spec 6548 1 1299
spec 92 1 1299
mp 92 6550 6551
intro 6552
imp 263 4294
all 6554
imp 6555 89
all 6556
imp 6557 89
imp 219 6558
imp 6548 6559
all 6560
= 7 0
imp 6562 89
all 6563
imp 6564 89
imp 6565 741
all 6566
imp 6567 89
all 6568
imp 6569 89
imp 97 6570
ind 6548
* 6 112
s 6573
* 6574 1
* 279 0
s 6576
= 6575 6577
imp 6578 89
all 6579
imp 6580 89
imp 6565 6581
all 6582
spec 6568 0 1299
spec 181 1 1299
imp 97 186
imp 361 6586
= 386 17
imp 6588 89
all 6589
imp 6590 89
imp 108 1723
imp 6591 6592
all 6593
spec 125 193 1299
spec 6594 0 6595
spec 6587 1 6596
mp 6565 6597 1299
spec 97 1 1299
mp 97 6598 6599
mp 180 6585 6600
intro 6601
dne 6602
intro 6603
gen 6604
mp 6583 6584 6605
intro 6606
intro 6607
mp 6571 6572 6608
spec 4226 5 4227
mp 102 6610 4229
mp 219 6611 1299
mp 204 1299 6612
= 7 223
imp 6614 89
all 6615
imp 6616 89
* 3702 17
s 6618
= 4304 6619
imp 6620 89
all 6621
imp 6622 89
imp 6617 6623
all 6624
imp 6625 89
all 6626
imp 6627 89
* 693 5
= 6629 4522
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
all 6634
= 113 112
imp 6636 89
all 6637
imp 6638 89
* 807 5
= 6640 4534
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
imp 4285 6647
imp 4460 6648
imp 3700 6649
imp 3693 6650
imp 3262 3750
imp 597 6652
all 6653
* 902 5
s 4560
= 6655 6656
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 219 6663
imp 3831 6664
imp 6654 6665
imp 3746 6666
all 6667
= 415 449
imp 6669 89
all 6670
imp 6671 89
= 59 501
imp 6673 89
all 6674
imp 6675 89
imp 677 6676
imp 597 6677
all 6678
* 934 5
* 2942 1
s 6681
= 6680 6682
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 219 6689
imp 688 6690
imp 6679 6691
imp 6672 6692
all 6693
all 6694
spec 709 112 1299
spec 6695 17 6696
spec 6668 17 6697
spec 6651 5 6698
mp 673 6699 1299
mp 684 6700 1299
spec 92 17 1299
mp 6639 6701 6702
mp 956 6703 1299
= 7 226
imp 6705 89
all 6706
imp 6707 89
* 4665 17
s 6709
= 4697 6710
imp 6711 89
all 6712
imp 6713 89
imp 6708 6714
all 6715
imp 6716 89
all 6717
imp 6718 89
= 7 444
imp 6720 89
all 6721
imp 6722 89
* 3975 1
* 4006 17
s 6725
= 6724 6726
imp 6727 89
all 6728
imp 6729 89
imp 6723 6730
all 6731
imp 6732 89
all 6733
imp 6734 89
* 127 6710
+ 6736 17
* 4665 6737
s 6738
= 4697 6739
imp 6740 89
all 6741
imp 6742 89
imp 6708 6743
all 6744
* 17 4522
+ 6746 1
spec 6733 6747 1299
* 934 1
= 6749 5
imp 6750 89
all 6751
imp 6752 89
s 4775
* 4358 6754
* 112 6754
+ 6756 5
* 3702 6757
s 6758
= 1 6739
* 4665 1
s 6761
* 127 6762
+ 6763 1
* 4665 6764
s 6765
* 4667 6762
= 6766 6767
* 4006 1
s 6769
* 5 6770
+ 6771 1
* 4006 6772
s 6773
* 4006 5
s 6775
* 6776 6770
= 6774 6777
all 6778
spec 720 3702 1299
spec 6779 112 6780
spec 6768 5 6781
refl 6759
law 6783
subst 6760 6759 6755 6782 6784
= 1 127
imp 6786 89
* 4667 6710
= 4697 6788
imp 6789 89
all 6790
imp 6791 89
* 4006 225
s 6793
= 6749 6794
imp 6795 89
all 6796
imp 6797 89
* 6794 5
= 6749 6799
imp 6800 89
all 6801
imp 6802 89
imp 6798 6803
= 4617 17
imp 6805 89
all 6806
imp 6807 89
= 4617 69
imp 6809 89
all 6810
imp 6811 89
imp 6808 6812
all 6813
* 193 362
s 6815
spec 617 6816 1299
spec 6814 4358 6817
spec 6804 6754 6818
= 7 225
imp 6820 89
all 6821
imp 6822 89
= 6724 6794
imp 6824 89
all 6825
imp 6826 89
imp 4694 6827
spec 6828 1 1299
spec 210 1 1299
spec 209 127 6830
spec 620 1 1299
spec 619 127 6832
mp 6708 6833 1299
mp 3094 6831 6834
mp 6787 6835 1299
mp 6823 6829 6836
mp 4701 6819 6837
mp 6792 1299 6838
intro 6839
* 4006 112
s 6841
* 6794 6842
= 6724 6843
imp 6844 89
all 6845
imp 6846 89
subst 1131 1 127 1299 1308
* 444 501
s 6849
* 6850 1
= 6851 5
imp 6852 89
all 6853
imp 6854 89
* 6754 4358
= 1 6788
* 4667 1
* 1 4667
= 6858 6859
spec 66 4358 1299
spec 6860 6754 6861
refl 6755
law 6863
subst 6857 6755 6856 6862 6864
* 2912 1
= 6866 6710
imp 6867 89
all 6868
imp 6869 89
= 6851 6842
imp 6871 89
all 6872
imp 6873 89
* 6842 5
= 6851 6875
imp 6876 89
all 6877
imp 6878 89
imp 6874 6879
* 1758 939
s 6881
* 6882 1
= 6883 17
imp 6884 89
all 6885
imp 6886 89
= 6883 69
imp 6888 89
all 6889
imp 6890 89
imp 6887 6891
all 6892
spec 617 2883 1299
spec 6893 6754 6894
spec 6880 4358 6895
* 2883 17
= 6897 6754
spec 6868 17 1299
mp 6898 6899 1299
intro 6900
mp 6870 6896 6901
subst 6855 6856 6755 6865 6902
subst 6847 127 1 6848 6903
mp 6792 1299 6904
intro 6905
mp 6787 6840 6906
intro 6907
dne 6908
subst 6753 6755 6759 6785 6909
intro 6910
gen 6911
mp 6745 6748 6912
intro 6913
mp 6735 1299 6914
intro 6915
gen 6916
mp 6632 1299 6917
intro 6918
dne 6919
mp 6719 1299 6920
intro 6921
gen 6922
mp 6635 6704 6923
intro 6924
dne 6925
mp 6628 1299 6926
intro 6927
gen 6928
mp 6546 6613 6929
intro 6930
dne 6931
intro 6932
intro 6933
gen 6934
mp 6561 6609 6935
mp 6549 6553 6936
intro 6937
intro 6938
gen 6939
gen 6940
mp 750 6542 6941
intro 6942
s 148
* 17 6944
+ 6945 5
* 112 6946
s 6947
= 6948 1
* 5 1310
* 1 6950
* 1 17
+ 6952 5619
+ 6951 6953
+ 51 6954
s 662
* 6956 6944
= 1 6957
= 6957 1
+ 51 5619
+ 51 6952
* 6960 6961
+ 51 5598
+ 51 1607
* 6963 6964
= 6965 1
+ 6951 5619
+ 6961 6967
* 5 5600
+ 6969 5598
+ 6964 6970
= 6971 1
+ 6952 6967
+ 51 6973
+ 1607 6970
+ 51 6975
= 6976 415
+ 6969 1
+ 1607 6978
+ 1607 1
+ 6969 6980
= 6979 6981
+ 1895 8
+ 1895 1
+ 5 6984
= 6983 6985
all 6986
spec 34 6952 1299
spec 6987 6951 6988
spec 6982 5619 6989
refl 6974
law 6991
subst 6977 6973 6954 6990 6992
+ 6964 1
+ 51 6980
= 6994 6995
+ 5124 1
= 6997 6447
all 6998
spec 23 51 1299
spec 6999 6952 7000
spec 6996 6967 7001
subst 6972 6974 6955 6993 7002
* 51 6961
* 5619 6961
+ 7004 7005
* 51 6964
* 5598 6964
+ 7007 7008
= 7009 1
+ 6961 7005
+ 6964 7008
= 7012 6994
= 7008 1
+ 5619 6951
+ 5598 1
+ 1 5598
= 7016 7017
spec 15 5619 1299
spec 7018 6951 7019
* 5619 6952
+ 5913 7021
* 5598 51
* 5598 1607
+ 7023 7024
= 7025 1
+ 5619 7021
+ 5598 7024
= 7028 7016
= 7024 1
* 1 1310
* 5 7031
* 5 1094
* 17 7033
= 7034 1
* 64 1310
spec 5922 1310 5923
* 59 1310
* 69 1094
* 1 1094
= 7039 7040
= 70 6952
spec 66 5 1299
spec 7042 1 7043
refl 7038
law 7045
subst 7041 59 64 7044 7046
= 1 7039
* 148 1
* 112 59
= 7049 7050
all 7051
spec 86 5 1299
spec 7052 1 7053
spec 84 1310 7054
subst 7048 7038 7032 7055 7046
subst 7035 7038 7036 7047 7056
subst 7035 7036 6951 7037 7057
* 17 6952
* 5 7059
* 112 1607
* 17 7061
= 7062 70
= 7061 1
* 6952 17
* 1607 1
* 5 606
= 7066 7067
spec 85 17 5466
spec 7068 17 7069
* 70 17
* 148 112
= 7072 548
= 606 548
spec 66 17 1299
spec 7074 1 7075
refl 7071
law 7077
subst 7073 70 6952 7076 7078
= 1 7072
spec 5852 1 5853
spec 7051 17 7081
subst 7080 7071 7059 7082 7078
subst 7064 7071 7065 7079 7083
subst 7064 7065 7031 7070 7084
refl 7060
law 7086
subst 7063 7059 7031 7085 7087
* 17 606
= 5940 7089
spec 7052 17 7053
spec 7090 6952 7091
subst 7030 7060 7032 7088 7092
subst 7030 7032 6951 7058 7093
refl 7027
law 7095
subst 7029 7021 6951 7094 7096
+ 1 7024
= 7025 7098
spec 53 5619 1299
refl 7022
law 7101
subst 7099 5913 5619 7100 7102
subst 7026 7027 7015 7097 7103
* 5598 415
+ 7023 5940
= 7105 7106
* 1464 8
* 1464 5
+ 7109 5846
= 7108 7110
all 7111
spec 74 5619 1299
spec 7112 51 7113
spec 7107 6952 7114
subst 7014 7022 7015 7104 7115
subst 7014 7015 6967 7020 7116
refl 7011
law 7118
subst 7013 7005 6967 7117 7119
+ 1 7008
= 7009 7121
= 7007 1
* 51 6952
+ 1577 7124
* 51 1607
+ 1577 7126
= 7127 1
+ 51 7124
+ 51 7126
= 7130 415
spec 56 6952 1299
refl 7129
law 7133
subst 7131 7124 6952 7132 7134
+ 1 7126
= 7127 7136
refl 7125
law 7138
subst 7137 1577 51 1660 7139
subst 7128 7129 6961 7135 7140
* 51 415
+ 1577 55
= 7142 7143
spec 6416 51 6417
spec 7144 6952 7145
subst 7123 7125 6961 7141 7146
refl 7006
law 7148
subst 7122 7004 6961 7147 7149
subst 7010 7011 6968 7120 7150
* 6963 1
+ 55 5940
= 7152 7153
spec 5128 5619 5129
spec 7154 6961 7155
subst 6966 7006 6968 7151 7156
subst 6966 6968 6955 7003 7157
* 6960 711
* 6963 6944
= 7160 7152
= 6944 1
+ 6952 51
+ 1 1607
= 6980 7164
spec 15 6952 1299
spec 7165 51 7166
s 6952
+ 1607 51
= 1 7169
= 7169 1
+ 6952 0
s 7172
+ 1607 0
s 7174
= 7175 193
add0 6952
law 7177
refl 7173
law 7179
subst 7176 7172 6952 7178 7180
addS 6952 0
law 7182
subst 7171 7173 7168 7181 7183
refl 7163
law 7185
subst 7170 7163 7168 7184 7186
= 6944 193
refl 711
law 7189
subst 7188 70 6952 7076 7190
subst 7162 7168 7163 7187 7191
subst 7162 7163 6961 7167 7192
refl 7159
law 7194
subst 7161 711 6961 7193 7195
* 1 6944
= 6957 7197
= 6956 1
+ 5619 51
spec 7018 51 7019
s 5619
+ 5598 51
= 1 7203
= 7203 1
+ 5619 0
s 7206
+ 5598 0
s 7208
= 7209 193
add0 5619
law 7211
refl 7207
law 7213
subst 7210 7206 5619 7212 7214
addS 5619 0
law 7216
subst 7205 7207 7202 7215 7217
refl 7200
law 7219
subst 7204 7200 7202 7218 7220
= 6956 193
spec 7074 5 7075
refl 716
law 7224
subst 7222 69 5619 7223 7225
subst 7199 7202 7200 7221 7226
subst 7199 7200 6960 7201 7227
refl 717
law 7229
subst 7198 716 6960 7228 7230
subst 6959 7159 6962 7196 7231
subst 6959 6962 6955 7158 7232
subst 6958 717 6955 7233 7230
+ 6954 51
+ 1607 5598
+ 6969 7236
+ 7237 51
= 7238 1
+ 51 6953
+ 6951 7240
+ 6969 415
+ 51 6978
= 7242 7243
* 17 5622
+ 7245 8
+ 7245 1
+ 5 7247
= 7246 7248
all 7249
spec 34 6951 1299
spec 7250 51 7251
spec 7244 6953 7252
+ 6953 51
+ 6951 7254
+ 7236 51
+ 6969 7256
= 7257 6978
= 7256 1
+ 6952 6960
+ 1607 415
= 7261 6995
spec 6987 51 6988
spec 7262 5619 7263
+ 6952 7200
+ 1607 7203
= 7266 6980
refl 7265
law 7268
subst 7267 7200 6960 7201 7269
+ 7236 1
+ 1607 7016
= 7271 7272
+ 1895 5
+ 7274 1
= 7275 6983
all 7276
spec 23 6952 1299
spec 7277 5619 7278
spec 7273 51 7279
subst 7259 7265 7260 7270 7280
subst 7259 7260 7240 7264 7281
refl 7255
law 7283
subst 7258 7254 7240 7282 7284
+ 7237 1
+ 6969 7271
= 7286 7287
+ 7245 5
+ 7289 1
= 7290 7246
all 7291
spec 23 6951 1299
spec 7292 6953 7293
spec 7288 51 7294
subst 7239 7255 7241 7285 7295
subst 7239 7241 6955 7253 7296
s 6954
= 1 7238
+ 6954 0
s 7300
+ 7237 0
s 7302
= 7303 193
add0 6954
law 7305
refl 7301
law 7307
subst 7304 7300 6954 7306 7308
addS 6954 0
law 7310
subst 7239 7301 7298 7309 7311
refl 7235
law 7313
subst 7299 7235 7298 7312 7314
= 6948 193
= 6947 1
* 1 5619
+ 7318 5
+ 1 7319
* 17 7320
* 5 5598
+ 7322 17
+ 5 7323
* 112 7324
= 7325 1
* 17 7319
+ 70 7327
* 112 7323
+ 148 7329
= 7330 1
+ 6952 7327
+ 1607 7329
= 7333 6980
= 7329 1
* 17 7318
+ 7336 69
* 112 7322
+ 7338 662
= 7339 1
+ 6951 69
+ 6969 662
= 7342 6978
refl 7341
law 7344
subst 7343 69 5619 7223 7345
+ 1 662
= 7339 7347
= 7338 1
* 17 5619
* 1 7350
* 5 6304
= 7352 59
= 6304 1
* 5619 17
spec 7090 17 7091
* 69 17
= 6310 548
refl 7357
law 7359
subst 7358 69 5619 7223 7360
= 1 6310
* 662 1
* 112 70
= 7363 7364
spec 5852 5 5853
spec 7365 17 7366
subst 7362 7357 7350 7367 7360
subst 7354 7357 7355 7361 7368
subst 7354 7355 6950 7356 7369
refl 7351
law 7371
subst 7353 7350 6950 7370 7372
* 6952 5619
spec 7068 5619 7069
* 70 5619
* 148 5598
= 7377 5599
refl 7376
law 7379
subst 7378 70 6952 7076 7380
= 1 7377
spec 7051 5619 7081
subst 7382 7376 7336 7383 7380
subst 7349 7376 7374 7381 7384
subst 7349 7374 7351 7375 7385
subst 7349 7351 6951 7373 7386
refl 7337
law 7388
subst 7348 7336 6951 7387 7389
subst 7340 7341 6967 7346 7390
+ 7322 1
* 112 7392
+ 7338 606
= 7393 7394
spec 5819 7318 5820
spec 7395 5 7396
subst 7335 7337 6967 7391 7397
refl 7332
law 7399
subst 7334 7327 6967 7398 7400
+ 1 7329
= 7330 7402
refl 7328
law 7404
subst 7403 70 6952 7076 7405
subst 7331 7332 6973 7401 7406
spec 5819 1 5820
spec 4972 7319 7408
subst 7326 7328 6973 7407 7409
subst 7326 6973 6954 6990 7410
= 6947 606
= 6946 1
+ 7319 1
+ 7323 5
= 7415 1
+ 7318 13
+ 7322 8
+ 5 7392
= 7418 7419
* 17 1464
+ 7421 8
+ 7421 1
+ 5 7423
= 7422 7424
all 7425
spec 34 7318 1299
spec 7426 1 7427
spec 7420 5 7428
+ 7318 8
+ 7322 18
= 7431 7392
refl 7430
law 7433
subst 7432 8 13 5173 7434
+ 7323 1
+ 7322 25
= 7436 7437
+ 7421 5
+ 7439 1
= 7440 7422
all 7441
spec 23 7318 1299
spec 7442 5 7443
spec 7438 1 7444
subst 7416 7430 7417 7435 7445
subst 7416 7417 7320 7429 7446
= 6946 13
= 6945 1
* 5 6961
* 17 6964
= 7451 1
+ 5 7318
spec 4263 7318 4264
* 5 6952
+ 4956 7455
* 17 1607
+ 4959 7457
= 7458 1
+ 5 7455
+ 17 7457
= 7461 25
= 7457 1
* 64 17
spec 5922 17 5923
* 59 17
* 69 112
= 7467 548
refl 7466
law 7469
subst 7468 59 64 7044 7470
= 1 7467
spec 84 17 7054
subst 7472 7466 7455 7473 7470
subst 7463 7466 7464 7471 7474
subst 7463 7464 7318 7465 7475
refl 7460
law 7477
subst 7462 7455 7318 7476 7478
+ 1 7457
= 7458 7480
refl 7456
law 7482
subst 7481 4956 5 4982 7483
subst 7459 7460 7453 7479 7484
spec 4989 6952 4990
subst 7452 7456 7453 7485 7486
subst 7452 7453 7319 7454 7487
= 6945 70
refl 712
law 7490
subst 7489 711 6961 7193 7491
subst 7449 7450 7319 7488 7492
refl 713
law 7494
subst 7448 712 7319 7493 7495
subst 7413 7414 7320 7447 7496
refl 714
law 7498
subst 7412 713 7320 7497 7499
subst 7317 7321 6954 7411 7500
refl 715
law 7502
subst 7316 714 6954 7501 7503
subst 6949 7298 7235 7315 7504
subst 6949 7235 6955 7297 7505
subst 6949 6955 717 7234 7506
gen 7507
gen 7508
gen 7509
mp 721 6943 7510
intro 7511
* 2213 5
* 2883 1
s 7514
= 7513 7515
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
= 58 225
imp 7523 89
all 7524
spec 3699 193 1299
spec 419 1 1299
mp 419 7526 7527
= 113 127
imp 7529 89
all 7530
imp 7531 89
imp 853 186
imp 3573 7533
spec 6594 17 6595
spec 7534 112 7535
+ 193 5
= 7537 17
spec 730 5 1299
+ 6 17
= 7540 1
+ 51 13
+ 168 5
= 1 7543
= 7543 1
+ 1414 5
= 7546 1
+ 51 18
= 7548 415
refl 6447
law 7550
subst 7549 8 13 5173 7551
+ 1414 1
+ 51 25
= 7553 7554
spec 6999 5 7000
spec 7555 1 7556
subst 7547 6447 7542 7552 7557
= 7543 13
= 168 1
+ 5 51
spec 4263 51 4264
= 1 1332
= 1332 1
+ 5 0
s 7565
= 1425 193
add0 5
law 7568
refl 7566
law 7570
subst 7567 7565 5 7569 7571
addS 5 0
law 7573
subst 7564 7566 6 7572 7574
refl 7561
law 7576
subst 7563 7561 6 7575 7577
subst 7560 7561 5124 7562 7578
refl 7
law 7580
subst 7559 6 5124 7579 7581
subst 7545 6997 7542 7558 7582
subst 7544 7 7542 7583 7581
+ 415 5
spec 6999 1 7000
spec 6998 5 7586
= 7540 42
= 6 1
spec 15 1 1299
spec 14 51 7590
= 1 7561
= 7561 1
s 1669
= 7566 193
add0 1
law 7596
refl 7594
law 7598
subst 7595 1669 1 7597 7599
addS 1 0
law 7601
subst 7593 7594 193 7600 7602
refl 1687
law 7604
subst 7592 1687 193 7603 7605
subst 7589 1687 415 7591 7606
refl 7537
law 7608
subst 7588 193 415 7607 7609
subst 7541 7585 7542 7587 7610
subst 7541 7542 7 7584 7611
subst 7541 7 17 1299 7612
mp 7538 7539 7613
intro 7614
mp 732 7536 7615
mp 7532 7616 1299
mp 4285 7528 7617
* 3853 5
s 6866
= 7619 7620
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
* 2213 1
* 2212 2212
* 2212 7629
s 7630
= 7628 7631
imp 7632 89
all 7633
= 415 2212
imp 7635 89
all 7636
imp 7637 89
spec 660 689 1299
= 415 231
imp 7640 89
all 7641
imp 7642 89
imp 597 7643
imp 4468 7644
spec 604 168 1299
spec 7645 225 7646
mp 4464 7647 4499
mp 3746 7648 1299
mp 7638 7639 7649
* 226 501
s 7651
* 7652 5
s 6851
= 7653 7654
imp 7655 89
all 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
* 223 17
* 223 3852
* 7662 7663
+ 7664 5
* 3853 7665
= 7666 7620
imp 7667 89
all 7668
imp 7669 89
* 246 5
* 246 2212
* 7671 7672
+ 7673 1
spec 7659 7674 1299
* 2213 7674
* 2883 7673
s 7677
= 7676 7678
spec 7668 7673 1299
= 7666 1
* 2213 7673
+ 7682 7628
* 3853 7664
+ 7684 7619
= 7685 1
+ 7682 7631
* 3852 3852
* 3852 7688
s 7689
+ 7684 7690
= 7691 1
* 806 7673
s 7693
+ 7682 7694
* 2796 7664
s 7696
+ 7684 7697
= 7698 1
+ 2213 806
* 7700 7673
s 7701
+ 3853 2796
* 7703 7664
s 7704
* 1 7664
s 7706
= 7705 7707
= 1 2912
= 2912 1
+ 246 168
* 7711 362
s 7712
+ 223 246
* 7714 449
s 7715
= 7716 1
+ 2212 806
s 7718
= 1 7703
+ 3853 1
+ 3852 1
s 7722
= 7721 7723
spec 11 2212 1299
spec 7724 806 7725
refl 7700
law 7727
subst 7720 7700 7719 7726 7728
= 7716 193
* 7714 1
+ 234 251
= 7731 7732
+ 226 5
* 7734 1
* 226 1
+ 7736 59
= 7735 7737
all 7738
spec 80 246 1299
spec 7739 168 7740
spec 7733 362 7741
refl 7713
law 7743
subst 7730 7712 7718 7742 7744
subst 7717 7719 7700 7729 7745
* 1 449
s 7747
= 2912 7748
+ 246 17
s 7750
= 1 7714
addS 246 17
law 7753
refl 7711
law 7755
subst 7752 7711 7751 7754 7756
= 226 193
+ 223 112
= 1 7759
refl 7750
law 7761
subst 7760 7750 127 1299 7762
refl 223
law 7764
subst 7758 127 7750 7763 7765
subst 5136 7751 7711 7757 7766
refl 2883
law 7768
subst 7749 223 7711 7767 7769
subst 7710 7713 7700 7746 7770
subst 7709 2883 7700 7771 7769
refl 7702
law 7773
subst 7708 7700 2883 7772 7774
+ 7682 7693
s 7776
+ 7684 7696
s 7778
= 7779 193
= 1 7704
* 7703 1
* 3853 1
* 2796 1
+ 7783 7784
= 7782 7785
+ 7652 5
* 7787 1
* 7652 1
+ 7789 59
= 7788 7790
all 7791
spec 80 2213 1299
spec 7792 806 7793
spec 7786 7673 7794
refl 7701
law 7796
subst 7781 7701 7776 7795 7797
refl 7777
law 7799
subst 7780 7776 7701 7798 7800
addS 7682 7693
law 7802
subst 7699 7777 7702 7801 7803
subst 7699 7702 7678 7775 7804
+ 7684 193
= 7691 7806
= 1 7696
= 7696 1
* 168 7671
* 362 7672
* 7810 7811
* 449 7663
* 1 7813
= 7814 7689
* 246 7662
= 1 7816
= 7816 1
* 168 5
* 246 7819
* 246 17
* 223 7821
= 7822 234
refl 7820
law 7824
subst 7823 7819 362 1299 7825
+ 7322 1607
+ 5619 7827
+ 5 7828
= 1 7822
= 7822 1
+ 5 5619
* 5760 7832
* 5105 5602
= 7834 1
+ 7832 7827
+ 5602 1
+ 17 7016
= 7837 7838
spec 4861 5619 4862
spec 7839 7827 7840
* 51 7832
* 112 7832
+ 7842 7843
* 51 5602
* 127 5602
+ 7845 7846
= 7847 1
+ 7832 7843
+ 5602 7846
= 7850 7837
= 7846 1
+ 1607 7322
+ 1 1895
= 6984 7854
spec 15 1607 1299
spec 7855 7322 7856
* 112 5619
+ 148 7858
* 127 5598
+ 146 7860
= 7861 1
+ 1607 7858
+ 1895 7860
= 7864 6984
= 7860 1
* 5 662
* 17 5592
= 7868 70
refl 7867
law 7870
subst 7869 662 5598 6011 7871
* 1607 17
* 1895 1
* 17 5469
= 7874 7875
spec 7052 112 7053
spec 7876 17 7877
* 148 17
* 146 112
= 7880 548
refl 7879
law 7882
subst 7881 148 1607 6345 7883
= 1 7880
* 146 1
* 127 70
= 7886 7887
spec 6320 5 6321
spec 7888 17 7889
subst 7885 7879 7858 7890 7883
subst 7866 7879 7873 7884 7891
subst 7866 7873 7867 7878 7892
subst 7866 7867 7322 7872 7893
refl 7863
law 7895
subst 7865 7858 7322 7894 7896
+ 1 7860
= 7861 7898
refl 7859
law 7900
subst 7899 148 1607 6345 7901
subst 7862 7863 7853 7897 7902
* 127 25
+ 146 5469
= 7904 7905
* 225 8
+ 5471 5121
= 7907 7908
all 7909
spec 74 112 1299
spec 7910 5 7911
spec 7906 5619 7912
subst 7852 7859 7853 7903 7913
subst 7852 7853 7827 7857 7914
refl 7849
law 7916
subst 7851 7843 7827 7915 7917
+ 1 7846
= 7847 7919
= 7845 1
* 51 5619
+ 343 7922
+ 2106 6391
= 7924 1
+ 5 7922
+ 17 6391
= 7927 25
spec 56 5619 1299
refl 7926
law 7930
subst 7928 7922 5619 7929 7931
+ 1 6391
= 7924 7933
refl 7923
law 7935
subst 7934 343 5 6405 7936
subst 7925 7926 7832 7932 7937
spec 6412 5619 6418
subst 7921 7923 7832 7938 7939
refl 7844
law 7941
subst 7920 7842 7832 7940 7942
subst 7848 7849 7836 7918 7943
spec 6513 7832 6514
subst 7835 7844 7836 7944 7945
subst 7835 7836 7829 7841 7946
* 5760 7819
* 5105 7821
= 7949 6511
= 7821 1
* 1414 5
* 5760 17
= 7953 1
+ 343 69
+ 2106 662
= 7956 1
+ 5 69
+ 17 662
= 7959 25
refl 7958
law 7961
subst 7960 69 5619 7223 7962
= 7956 7347
refl 7955
law 7965
subst 7964 343 5 6405 7966
subst 7957 7958 7832 7963 7967
= 6492 6495
spec 5128 17 5129
spec 7969 5 7970
subst 7954 7955 7832 7968 7971
= 7821 6952
refl 7819
law 7974
subst 7973 168 1414 1438 7975
subst 7951 7952 7832 7972 7976
refl 7948
law 7978
subst 7950 7819 7832 7977 7979
* 1 7821
= 7822 7981
subst 7982 246 5760 5983 7825
subst 7831 7948 7833 7980 7983
subst 7831 7833 7829 7947 7984
subst 7830 7820 7829 7985 7825
+ 5 1607
* 1414 7987
+ 17 1895
* 5760 7989
= 7990 1
+ 5619 7322
+ 7987 7992
+ 5598 7421
+ 7989 7994
= 7995 1
+ 1607 7992
+ 5 7997
+ 1895 7994
+ 17 7999
= 8000 25
= 7999 1
+ 5619 7853
+ 1895 7421
+ 5598 8004
= 8005 7016
refl 8003
law 8007
subst 8006 7853 7827 7857 8008
+ 1895 7016
+ 5598 6984
= 8010 8011
+ 989 8
+ 989 1
+ 5 8014
= 8013 8015
all 8016
spec 34 1607 1299
spec 8017 5619 8018
spec 8012 7322 8019
subst 8002 8003 7828 8009 8020
refl 7998
law 8022
subst 8001 7997 7828 8021 8023
+ 7989 1
+ 17 6984
= 8025 8026
spec 4861 1607 4862
spec 8027 7992 8028
subst 7996 7998 7829 8024 8029
* 51 7987
* 17 7987
+ 8031 8032
* 51 7989
* 112 7989
+ 8034 8035
= 8036 1
+ 7987 8032
+ 7989 8035
= 8039 8025
= 8035 1
+ 69 7457
* 112 1895
+ 662 8043
= 8044 1
+ 5619 7457
+ 5598 8043
= 8047 7016
= 8043 1
* 5619 112
spec 7090 112 7091
* 662 127
= 8052 5461
refl 7467
law 8054
subst 8053 69 5619 7223 8055
= 1 8052
spec 7365 112 7366
subst 8057 7467 7457 8058 8055
subst 8049 7467 8050 8056 8059
subst 8049 8050 7322 8051 8060
refl 8046
law 8062
subst 8048 7457 7322 8061 8063
+ 1 8043
= 8044 8065
refl 8042
law 8067
subst 8066 69 5619 7223 8068
subst 8045 8046 7992 8064 8069
* 112 25
+ 662 606
= 8071 8072
spec 5819 5 5820
spec 8073 1607 8074
subst 8041 8042 7992 8070 8075
refl 8038
law 8077
subst 8040 8032 7992 8076 8078
+ 1 8035
= 8036 8080
= 8034 1
+ 343 7126
* 51 1895
+ 2106 8084
= 8085 1
+ 5 7126
+ 17 8084
= 8088 25
spec 56 1607 1299
refl 8087
law 8091
subst 8089 7126 1607 8090 8092
+ 1 8084
= 8085 8094
refl 8083
law 8096
subst 8095 343 5 6405 8097
subst 8086 8087 7987 8093 8098
spec 6412 1607 6418
subst 8082 8083 7987 8099 8100
refl 8033
law 8102
subst 8081 8031 7987 8101 8103
subst 8037 8038 7993 8079 8104
spec 7969 7987 7970
subst 7991 8033 7993 8105 8106
subst 7991 7993 7829 8030 8107
* 1414 7671
* 5760 7662
= 8110 6492
= 7662 1
* 5760 5
* 5105 17
= 8114 1
+ 343 148
+ 2106 146
= 8117 1
+ 5 148
+ 17 146
= 8120 25
refl 8119
law 8122
subst 8121 148 1607 6345 8123
+ 1 146
= 8117 8125
refl 8116
law 8127
subst 8126 343 5 6405 8128
subst 8118 8119 7987 8124 8129
spec 6513 5 6514
subst 8115 8116 7987 8130 8131
= 7662 6952
refl 7671
law 8134
subst 8133 246 5760 5983 8135
subst 8112 8113 7987 8132 8136
refl 8109
law 8138
subst 8111 7671 7987 8137 8139
* 1 7662
= 7816 8141
refl 7810
law 8143
subst 8142 168 1414 1438 8144
subst 7818 8109 7988 8140 8145
subst 7818 7988 7829 8108 8146
subst 7818 7829 7820 7986 8147
subst 7818 7820 2212 7826 8148
subst 7817 7810 2212 8149 8144
* 3852 1
= 8151 7689
= 1 7813
= 7813 1
* 362 246
* 8155 2212
* 449 223
* 8157 3852
* 1 3852
= 8158 8159
* 449 1
= 8161 7747
spec 66 362 1299
spec 8162 246 8163
refl 8156
law 8165
subst 8160 8155 2212 8164 8166
= 1 8158
* 8157 1
* 449 234
= 8169 8170
* 501 5
* 8172 1
* 501 59
= 8173 8174
all 8175
spec 86 362 1299
spec 8176 246 8177
spec 8171 2212 8178
subst 8168 8156 7811 8179 8166
subst 8154 8156 7629 8167 8180
refl 7811
law 8182
subst 8153 7811 7629 8181 8183
refl 7630
law 8185
subst 8152 7629 7811 8184 8186
subst 7815 2212 7810 8150 8187
* 7662 1
* 2796 8189
* 7816 8161
= 8190 8191
* 2842 59
* 501 1
* 231 8194
= 8193 8195
all 8196
* 226 17
* 8198 59
* 521 70
= 8199 8200
all 8201
all 8202
spec 668 168 1299
spec 8203 362 8204
spec 8197 7671 8205
spec 8192 7672 8206
subst 7809 7812 7630 8188 8207
refl 7693
law 8209
subst 7808 7693 7630 8208 8210
refl 7687
law 8212
subst 7807 7630 7693 8211 8213
subst 7692 7695 7678 7805 8214
+ 7684 1
= 7685 8216
refl 7683
law 8218
subst 8217 7628 7631 1299 8219
subst 7686 7687 7678 8215 8220
+ 7664 1
* 3853 8222
+ 7684 7783
= 8223 8224
* 7652 8
+ 7653 7789
= 8226 8227
all 8228
spec 74 2213 1299
spec 8229 7673 8230
spec 8225 1 8231
subst 7681 7683 7678 8221 8232
mp 7679 7680 8233
intro 8234
mp 7670 7675 8235
intro 8236
mp 7661 1299 8237
intro 8238
gen 8239
mp 7634 7650 8240
intro 8241
dne 8242
mp 7627 1299 8243
intro 8244
gen 8245
mp 7525 7618 8246
intro 8247
dne 8248
mp 7522 1299 8249
intro 8250
gen 8251
mp 218 1299 8252
intro 8253
dne 8254
intro 8255
intro 8256
intro 8257
intro 8258
gen 8259
gen 8260
gen 8261
gen 8262
mp 710 7512 8263
intro 8264
* 5592 69
= 8266 1
* 112 83
* 112 69
* 127 8269
= 8270 1
* 112 5921
* 146 148
= 1 8273
spec 7888 70 7889
refl 664
law 8276
subst 8274 664 8272 8275 8277
= 8270 5469
= 8269 1
* 17 148
= 1 8281
= 8281 1
= 8281 70
refl 5921
law 8285
subst 8284 70 6952 7076 8286
subst 8283 7455 7318 7476 8287
subst 8282 5921 7318 8288 8286
* 17 64
= 7858 1
* 1 69
= 7867 59
refl 8292
law 8294
subst 8293 69 5619 7223 8295
* 6952 5
spec 7068 5 7069
* 70 5
= 7879 6952
refl 8299
law 8301
subst 8300 70 6952 7076 8302
= 1 7879
spec 7051 5 7081
subst 8304 8299 8290 8305 8302
subst 8291 8299 8297 8303 8306
subst 8291 8297 8292 8298 8307
subst 8291 8292 7318 8296 8308
= 8269 606
refl 83
law 8311
subst 8310 59 64 7044 8312
subst 8280 8290 7318 8309 8313
subst 8280 7318 5921 8289 8314
refl 8268
law 8316
subst 8279 83 5921 8315 8317
subst 8271 8272 664 8278 8318
spec 6319 59 6322
subst 8267 8268 664 8319 8320
gen 8321
gen 8322
gen 8323
gen 8324
mp 669 8265 8325
intro 8326
spec 651 1 1299
mp 597 8328 1299
* 168 1
* 17 1310
s 8331
= 8330 8332
imp 8333 89
all 8334
imp 8335 89
s 59
* 6 8337
= 8338 655
spec 8334 8337 1299
s 64
* 193 8341
* 1 1
* 1 8343
s 8344
= 8342 8345
subst 2483 5 193 1299 2485
* 6 5
s 8348
* 2467 8349
= 8350 1
+ 8343 8344
+ 8343 8352
+ 8343 8353
+ 1 8354
+ 1 8355
+ 1 8356
+ 51 8357
+ 51 8358
* 193 193
* 193 8360
s 8361
* 6 6
* 6 8363
s 8364
= 1 8365
= 8365 1
+ 8358 51
+ 653 654
+ 653 8369
+ 653 8370
+ 5 8371
+ 5 8372
+ 5 8373
+ 51 8374
+ 8375 51
= 8376 1
+ 8357 51
+ 51 8378
+ 8374 51
+ 51 8380
= 8381 415
= 8380 1
+ 51 8356
+ 1 8384
spec 6448 8356 6450
+ 8356 51
+ 1 8387
+ 8373 51
+ 5 8389
= 8390 8
= 8389 1
+ 51 8355
+ 1 8393
spec 6448 8355 6450
+ 8355 51
+ 1 8396
+ 8372 51
+ 5 8398
= 8399 8
= 8398 1
+ 51 8354
+ 1 8402
spec 6448 8354 6450
+ 8354 51
+ 1 8405
+ 8371 51
+ 5 8407
= 8408 8
= 8407 1
+ 51 8353
+ 8343 8411
+ 653 415
+ 653 1
+ 51 8414
= 8413 8415
+ 1310 8
+ 5 1377
= 8417 8418
all 8419
spec 34 8343 1299
spec 8420 51 8421
spec 8416 8353 8422
+ 8353 51
+ 8343 8424
+ 8370 51
+ 653 8426
= 8427 8414
= 8426 1
+ 51 8352
+ 8343 8430
spec 8416 8352 8422
+ 8352 51
+ 8343 8433
+ 8369 51
+ 653 8435
= 8436 8414
= 8435 1
+ 51 8344
+ 8343 8439
spec 8416 8344 8422
+ 8344 51
+ 8343 8442
+ 654 51
+ 653 8444
= 8445 8414
+ 654 1
+ 1 654
= 8447 8448
spec 15 8344 1299
spec 8449 51 8450
refl 8443
law 8452
subst 8446 8442 8439 8451 8453
+ 8369 1
+ 653 8447
= 8455 8456
+ 1310 5
+ 8458 1
= 8459 8417
all 8460
spec 23 8343 1299
spec 8461 8344 8462
spec 8457 51 8463
subst 8438 8443 8440 8454 8464
subst 8438 8440 8430 8441 8465
refl 8434
law 8467
subst 8437 8433 8430 8466 8468
+ 8370 1
+ 653 8455
= 8470 8471
spec 8461 8352 8462
spec 8472 51 8473
subst 8429 8434 8431 8469 8474
subst 8429 8431 8411 8432 8475
refl 8425
law 8477
subst 8428 8424 8411 8476 8478
+ 8371 1
+ 653 8470
= 8480 8481
spec 8461 8353 8462
spec 8482 51 8483
subst 8410 8425 8412 8479 8484
subst 8410 8412 8402 8423 8485
refl 8406
law 8487
subst 8409 8405 8402 8486 8488
+ 8372 1
+ 5 8480
= 8490 8491
spec 22 8354 4904
spec 8492 51 8493
subst 8401 8406 8403 8489 8494
subst 8401 8403 8393 8404 8495
refl 8397
law 8497
subst 8400 8396 8393 8496 8498
+ 8373 1
+ 5 8490
= 8500 8501
spec 22 8355 4904
spec 8502 51 8503
subst 8392 8397 8394 8499 8504
subst 8392 8394 8384 8395 8505
refl 8388
law 8507
subst 8391 8387 8384 8506 8508
+ 8374 1
+ 5 8500
= 8510 8511
spec 22 8356 4904
spec 8512 51 8513
subst 8383 8388 8385 8509 8514
subst 8383 8385 8358 8386 8515
refl 8379
law 8517
subst 8382 8378 8358 8516 8518
+ 8375 1
+ 51 8510
= 8520 8521
spec 6999 8357 7000
spec 8522 51 8523
subst 8377 8379 8359 8519 8524
s 8358
= 1 8376
+ 8358 0
s 8528
+ 8375 0
s 8530
= 8531 193
add0 8358
law 8533
refl 8529
law 8535
subst 8532 8528 8358 8534 8536
addS 8358 0
law 8538
subst 8377 8529 8526 8537 8539
refl 8368
law 8541
subst 8527 8368 8526 8540 8542
= 8365 193
= 8364 1
+ 1 8343
+ 1 8546
+ 51 8547
* 415 8548
+ 5 653
+ 5 8550
+ 51 8551
* 5124 8552
= 8553 1
+ 1 8353
+ 8548 8555
+ 5 8370
+ 8552 8557
= 8558 1
+ 8547 8555
+ 51 8560
+ 8551 8557
+ 51 8562
= 8563 415
= 8562 1
+ 8546 8555
+ 1 8566
+ 8550 8557
+ 5 8568
= 8569 8
= 8568 1
+ 8343 8555
+ 1 8572
+ 653 8557
+ 5 8574
= 8575 8
+ 653 8
+ 5 8414
= 8577 8578
spec 8420 1 8421
spec 8579 8353 8580
refl 8573
law 8582
subst 8576 8572 8355 8581 8583
+ 8550 1
= 8585 8578
spec 22 8343 4904
spec 8586 8555 8587
subst 8571 8573 8356 8584 8588
refl 8567
law 8590
subst 8570 8566 8356 8589 8591
+ 8551 1
+ 5 8585
= 8593 8594
spec 22 8546 4904
spec 8595 8555 8596
subst 8565 8567 8357 8592 8597
refl 8561
law 8599
subst 8564 8560 8357 8598 8600
+ 8552 1
+ 51 8593
= 8602 8603
spec 6999 8547 7000
spec 8604 8555 8605
subst 8559 8561 8358 8601 8606
* 51 8548
* 1 8548
+ 8608 8609
* 51 8552
* 5 8552
+ 8611 8612
= 8613 1
+ 8548 8609
+ 8552 8612
= 8616 8602
= 8612 1
* 1 8547
+ 52 8619
* 5 8551
+ 4956 8621
= 8622 1
+ 1 8619
+ 5 8621
= 8625 8
= 8621 1
* 1 8546
+ 8343 8628
* 5 8550
+ 653 8630
= 8631 8414
* 5 8
+ 653 59
= 8633 8634
spec 73 1 5010
spec 8635 8343 8636
refl 8629
law 8638
subst 8632 8628 8352 8637 8639
spec 8635 8546 8636
subst 8627 8629 8353 8640 8641
refl 8624
law 8643
subst 8626 8619 8353 8642 8644
+ 1 8621
= 8622 8646
refl 8620
law 8648
subst 8647 52 1 5018 8649
subst 8623 8624 8555 8645 8650
spec 5025 8547 5026
subst 8618 8620 8555 8651 8652
refl 8615
law 8654
subst 8617 8609 8555 8653 8655
+ 1 8612
= 8613 8657
= 8611 1
* 51 8547
+ 1577 8660
* 51 8551
+ 1577 8662
= 8663 1
+ 51 8660
+ 51 8662
= 8666 415
= 8662 1
* 51 8546
+ 55 8669
* 51 8550
+ 343 8671
= 8672 1
+ 1 8669
+ 5 8671
= 8675 8
= 8671 1
* 51 8343
+ 55 8678
* 51 653
+ 343 8680
= 8681 1
+ 1 8678
+ 5 8680
= 8684 8
spec 56 8343 1299
refl 8683
law 8687
subst 8685 8678 8343 8686 8688
+ 1 8680
= 8681 8690
refl 8679
law 8692
subst 8691 55 1 1500 8693
subst 8682 8683 8546 8689 8694
spec 6416 1 6417
spec 6415 8343 8696
subst 8677 8679 8546 8695 8697
refl 8674
law 8699
subst 8676 8669 8546 8698 8700
+ 1 8671
= 8672 8702
refl 8670
law 8704
subst 8703 55 1 1500 8705
subst 8673 8674 8547 8701 8706
spec 6415 8546 8696
subst 8668 8670 8547 8707 8708
refl 8665
law 8710
subst 8667 8660 8547 8709 8711
+ 1 8662
= 8663 8713
refl 8661
law 8715
subst 8714 1577 51 1660 8716
subst 8664 8665 8548 8712 8717
spec 7144 8547 7145
subst 8659 8661 8548 8718 8719
refl 8610
law 8721
subst 8658 8608 8548 8720 8722
subst 8614 8615 8556 8656 8723
spec 5128 1 5129
spec 5127 8548 8725
subst 8554 8610 8556 8724 8726
subst 8554 8556 8358 8607 8727
* 415 8360
* 5124 8363
= 8730 5125
= 8363 1
* 415 415
* 5124 5124
= 8734 1
+ 415 8546
spec 6998 8546 7586
* 1 415
+ 7142 8738
* 51 5124
* 5 5124
+ 8740 8741
= 8742 1
+ 415 8738
+ 5124 8741
= 8745 6997
= 8741 1
+ 52 8343
+ 4956 653
+ 1 653
= 8749 8750
refl 8748
law 8752
subst 8751 52 1 5018 8753
spec 5025 1 5026
subst 8747 8748 8546 8754 8755
refl 8744
law 8757
subst 8746 8738 8546 8756 8758
+ 1 8741
= 8742 8760
= 8740 1
+ 1577 343
= 8763 1
+ 51 55
+ 51 343
= 8766 415
refl 8765
law 8768
subst 8767 55 1 1500 8769
+ 1 343
= 8763 8771
refl 7143
law 8773
subst 8772 1577 51 1660 8774
subst 8764 8765 415 8770 8775
spec 7144 1 7145
subst 8762 7143 415 8776 8777
refl 8739
law 8779
subst 8761 7142 415 8778 8780
subst 8743 8744 8736 8759 8781
spec 5127 415 8725
subst 8735 8739 8736 8782 8783
subst 8735 8736 8548 8737 8784
* 415 193
* 5124 6
= 8787 5125
refl 8786
law 8789
subst 8788 193 415 7607 8790
* 1 6
= 8363 8792
refl 8360
law 8794
subst 8793 193 415 7607 8795
subst 8732 8786 8733 8791 8796
subst 8732 8733 8548 8785 8797
refl 8729
law 8799
subst 8731 8360 8548 8798 8800
* 1 8363
= 8364 8802
refl 8361
law 8804
subst 8803 193 415 7607 8805
subst 8545 8729 8549 8801 8806
subst 8545 8549 8358 8728 8807
refl 8362
law 8809
subst 8544 8361 8358 8808 8810
subst 8367 8526 8368 8543 8811
subst 8367 8368 8359 8525 8812
subst 8366 8362 8359 8813 8810
+ 51 415
+ 51 8546
* 8815 8816
+ 51 5124
+ 51 8550
* 8818 8819
= 8820 1
+ 1 8555
+ 51 8822
+ 8816 8823
+ 5 8557
+ 51 8825
+ 8819 8826
= 8827 1
+ 8546 8823
+ 51 8829
+ 8550 8826
+ 51 8831
= 8832 415
= 8831 1
+ 8343 8823
+ 1 8835
+ 653 8826
+ 5 8837
= 8838 8
= 8837 1
+ 8343 8822
+ 51 8841
+ 653 8825
+ 51 8843
= 8844 415
= 8843 1
spec 8579 8555 8580
subst 8846 8573 8356 8584 8847
refl 8842
law 8849
subst 8845 8841 8356 8848 8850
spec 8416 8822 8422
subst 8840 8842 8384 8851 8852
refl 8836
law 8854
subst 8839 8835 8384 8853 8855
spec 8586 8823 8587
subst 8834 8836 8385 8856 8857
subst 8834 8385 8358 8386 8858
refl 8830
law 8860
subst 8833 8829 8358 8859 8861
+ 8819 1
+ 51 8585
= 8863 8864
spec 6999 8546 7000
spec 8865 8823 8866
subst 8828 8830 8359 8862 8867
* 51 8816
* 415 8816
+ 8869 8870
* 51 8819
* 5124 8819
+ 8872 8873
= 8874 1
+ 8816 8870
+ 8819 8873
= 8877 8863
= 8873 1
+ 1 8352
+ 8816 8880
+ 5 8369
+ 8819 8882
= 8883 1
+ 8546 8880
+ 51 8885
+ 8550 8882
+ 51 8887
= 8888 415
= 8887 1
+ 8343 8880
+ 1 8891
+ 653 8882
+ 5 8893
= 8894 8
spec 8579 8352 8580
refl 8892
law 8897
subst 8895 8891 8555 8896 8898
spec 8586 8880 8587
subst 8890 8892 8822 8899 8900
refl 8886
law 8902
subst 8889 8885 8822 8901 8903
spec 8865 8880 8866
subst 8884 8886 8823 8904 8905
* 1 8816
+ 8869 8907
* 5 8819
+ 8872 8909
= 8910 1
+ 8816 8907
+ 8819 8909
= 8913 8863
= 8909 1
+ 52 8628
+ 4956 8630
= 8917 1
+ 1 8628
+ 5 8630
= 8920 8
refl 8919
law 8922
subst 8921 8628 8352 8637 8923
+ 1 8630
= 8917 8925
refl 8916
law 8927
subst 8926 52 1 5018 8928
subst 8918 8919 8880 8924 8929
spec 5025 8546 5026
subst 8915 8916 8880 8930 8931
refl 8912
law 8933
subst 8914 8907 8880 8932 8934
+ 1 8909
= 8910 8936
= 8872 1
+ 1577 8669
+ 1577 8671
= 8940 1
+ 51 8669
+ 51 8671
= 8943 415
refl 8942
law 8945
subst 8944 8669 8546 8698 8946
= 8940 8702
refl 8939
law 8949
subst 8948 1577 51 1660 8950
subst 8941 8942 8816 8947 8951
spec 7144 8546 7145
subst 8938 8939 8816 8952 8953
refl 8908
law 8955
subst 8937 8869 8816 8954 8956
subst 8911 8912 8881 8935 8957
spec 5127 8816 8725
subst 8879 8908 8881 8958 8959
subst 8879 8881 8823 8906 8960
refl 8876
law 8962
subst 8878 8870 8823 8961 8963
+ 1 8873
= 8874 8965
refl 8871
law 8967
subst 8966 8869 8816 8954 8968
subst 8875 8876 8824 8964 8969
* 8818 1
+ 55 5125
= 8971 8972
spec 5128 415 5129
spec 8973 8816 8974
subst 8821 8871 8824 8970 8975
subst 8821 8824 8359 8868 8976
* 193 1
s 8978
* 8815 8979
* 8818 8349
= 8981 8971
= 8349 1
+ 8546 51
+ 8550 51
= 8985 1
+ 51 8343
+ 1 8987
spec 6448 8343 6450
+ 8343 51
+ 1 8990
+ 653 51
+ 5 8992
= 8993 8
= 8414 8750
spec 15 8343 1299
spec 8995 51 8996
refl 8991
law 8998
subst 8994 8990 8987 8997 8999
spec 8586 51 8587
subst 8986 8991 8988 9000 9001
subst 8986 8988 8816 8989 9002
s 8546
= 1 8985
+ 8546 0
s 9006
+ 8550 0
s 9008
= 9009 193
add0 8546
law 9011
refl 9007
law 9013
subst 9010 9006 8546 9012 9014
addS 8546 0
law 9016
subst 8986 9007 9004 9015 9017
refl 8984
law 9019
subst 9005 8984 9004 9018 9020
= 8349 193
= 8348 1
* 415 1
* 5124 5
= 9025 1
+ 55 8343
+ 343 653
= 9028 8750
refl 9027
law 9030
subst 9029 55 1 1500 9031
spec 5127 1 8725
subst 9026 9027 8546 9032 9033
= 8348 64
refl 8978
law 9036
subst 9035 193 415 7607 9037
subst 9023 9024 8546 9034 9038
refl 8979
law 9040
subst 9022 8978 8546 9039 9041
subst 8983 9004 8984 9021 9042
subst 8983 8984 8816 9003 9043
refl 8980
law 9045
subst 8982 8979 8816 9044 9046
* 1 8349
= 8350 9048
s 193
= 2467 1
+ 415 51
+ 5124 51
= 9053 1
+ 51 1687
+ 51 7561
= 9056 415
refl 9055
law 9058
subst 9057 1687 415 7591 9059
spec 6998 51 7586
subst 9054 9055 8815 9060 9061
s 415
= 1 9053
+ 415 0
s 9065
+ 5124 0
s 9067
= 9068 193
add0 415
law 9070
refl 9066
law 9072
subst 9069 9065 415 9071 9073
addS 415 0
law 9075
subst 9054 9066 9063 9074 9076
refl 9052
law 9078
subst 9064 9052 9063 9077 9079
= 2467 193
refl 9050
law 9082
subst 9081 193 415 7607 9083
subst 9051 9063 9052 9080 9084
subst 9051 9052 8815 9062 9085
* 9050 8979
refl 9087
law 9088
subst 9049 9050 8815 9086 9089
subst 8351 8980 8817 9047 9090
subst 8351 8817 8359 8977 9091
subst 8351 8359 8362 8814 9092
subst 8346 193 5 8347 9093
mp 8339 8340 9094
intro 9095
mp 8336 1299 9096
intro 9097
gen 9098
mp 196 8329 9099
intro 9100
dne 9101
intro 9102
gen 9103
mp 661 8327 9104
intro 9105
spec 198 1 1299
= 0 1
imp 9108 89
imp 597 9109
spec 189 0 1299
spec 9110 1 9111
mp 597 9112 1299
subst 1131 1 0 1299 1308
mp 9108 9113 9114
intro 9115
mp 192 9107 9116
intro 9117
gen 9118
mp 652 9106 9119
intro 9120
= 8 246
imp 9122 89
all 9123
imp 9124 89
imp 9125 636
imp 597 9126
all 9127
imp 9128 640
imp 9129 89
imp 9130 89
imp 597 9131
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
imp 648 9136
all 9137
= 8 0
imp 9139 89
all 9140
imp 9141 89
imp 9142 636
imp 597 9143
all 9144
imp 9145 200
imp 9146 89
imp 9147 89
imp 597 9148
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
ind 648
= 59 168
imp 9155 89
all 9156
imp 9157 89
imp 9142 9158
imp 597 9159
all 9160
imp 102 89
imp 9161 9162
imp 9163 89
imp 9164 89
imp 419 9165
imp 9166 89
spec 9151 193 1299
mp 419 1299 7527
= 415 0
imp 9170 89
all 9171
imp 9172 89
spec 181 0 1299
imp 108 597
imp 593 9175
all 9176
spec 125 51 1299
spec 9177 1 9178
spec 9176 0 9179
mp 597 9180 1299
mp 9142 9181 1299
mp 9173 9174 9182
intro 9183
dne 9184
intro 9185
intro 9186
gen 9187
mp 9161 1299 9188
mp 102 9189 4229
intro 9190
mp 9164 9169 9191
intro 9192
mp 9167 9168 9193
intro 9194
mp 9153 9154 9195
= 8 223
imp 9197 89
all 9198
imp 9199 89
imp 9200 636
imp 597 9201
all 9202
imp 853 89
imp 9203 9204
imp 9205 89
imp 9206 89
imp 597 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
* 5 168
= 415 9213
imp 9214 89
all 9215
imp 9216 89
* 17 246
= 59 9218
imp 9219 89
all 9220
imp 9221 89
imp 9125 9222
imp 597 9223
all 9224
= 113 9213
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
imp 9225 9230
imp 9231 89
imp 9232 89
imp 9217 9233
imp 9234 89
spec 9210 8792 1299
= 415 168
imp 9237 89
all 9238
imp 9239 89
spec 604 1 1299
spec 603 6 9241
mp 597 9242 1299
spec 419 5 1299
mp 9240 9243 9244
mp 9217 1299 9245
= 1 168
imp 9247 89
= 70 112
imp 9249 89
all 9250
imp 9251 89
= 70 148
imp 9253 89
all 9254
imp 9255 89
imp 9252 9256
spec 617 1 1299
spec 616 5 9258
spec 9257 168 9259
imp 677 725
imp 597 9261
spec 9262 1 1299
mp 597 9263 1299
spec 619 17 6832
spec 209 168 6830
mp 9125 9266 1299
mp 9248 9267 1299
mp 263 9265 9268
mp 632 9264 9269
mp 636 9260 9270
mp 9222 1299 9271
intro 9272
= 64 9213
spec 9220 5 1299
= 6952 9218
subst 1131 1 168 1299 1308
* 1 246
= 251 9278
spec 66 168 1299
spec 9279 5 9280
subst 9276 168 1 9277 9281
mp 9274 9275 9282
intro 9283
mp 9222 1299 9284
intro 9285
mp 9248 9273 9286
intro 9287
dne 9288
intro 9289
intro 9290
gen 9291
mp 9225 1299 9292
= 8 9213
imp 9294 89
all 9295
imp 9296 89
spec 3371 1 3372
spec 4409 8792 9298
mp 121 9299 1299
spec 627 1 1299
spec 626 6 9301
mp 9240 9302 9244
mp 9297 9300 9303
mp 9229 9293 9304
intro 9305
mp 9232 9246 9306
intro 9307
mp 9235 9236 9308
intro 9309
intro 9310
mp 121 1299 1299
intro 9312
intro 9313
mp 641 1299 9314
intro 9315
dne 9316
mp 121 9311 9317
intro 9318
mp 639 1299 1299
intro 9320
intro 9321
mp 641 1299 9322
intro 9323
dne 9324
mp 639 9319 9325
intro 9326
mp 642 1299 1299
intro 9328
intro 9329
mp 644 1299 9330
intro 9331
dne 9332
mp 642 9327 9333
intro 9334
mp 644 1299 3551
intro 9336
dne 9337
mp 597 9335 9338
intro 9339
mp 645 9340 1299
mp 9212 1299 9341
intro 9342
gen 9343
mp 647 1299 9344
intro 9345
dne 9346
intro 9347
gen 9348
mp 9138 9196 9349
gen 9350
mp 650 9121 9351
intro 9352
+ 4959 1
= 9354 69
imp 9355 89
all 9356
imp 9357 89
= 25 4959
imp 9359 89
all 9360
imp 9361 89
= 113 5805
imp 9363 89
all 9364
imp 9365 89
+ 5805 1
= 9367 5
imp 9368 89
all 9369
imp 9370 89
imp 9371 121
imp 9366 9372
spec 4410 4956 4411
spec 9373 59 9374
= 5 4956
imp 2445 121
spec 110 5 1299
spec 9377 4956 9378
= 1 4959
refl 4956
law 9381
subst 9380 4956 5 4982 9382
mp 9376 9379 9383
mp 9362 9375 9384
= 9367 148
imp 9386 89
all 9387
imp 9388 89
imp 597 9389
imp 6639 9390
= 147 5816
imp 9392 89
all 9393
imp 9394 89
imp 108 9395
imp 4460 9396
all 9397
= 3086 112
imp 9399 89
all 9400
imp 9401 89
* 225 17
+ 9403 1
= 9404 148
imp 9405 89
all 9406
imp 9407 89
imp 108 9408
imp 9402 9409
all 9410
all 9411
spec 157 5 1299
spec 9412 5 9413
spec 9398 51 9414
spec 9391 1 9415
mp 3586 9416 3588
mp 597 9417 1299
mp 9358 9385 9418
intro 9419
gen 9420
gen 9421
mp 628 9353 9422
intro 9423
+ 1332 1
= 9425 7561
imp 9426 89
all 9427
imp 9428 89
= 5684 18
imp 9430 89
all 9431
imp 9432 89
imp 9433 4407
all 9434
spec 166 5 1299
spec 9435 1 9436
spec 164 51 9437
= 169 7561
imp 9439 89
all 9440
imp 9441 89
= 9425 168
imp 9443 89
all 9444
imp 9445 89
+ 1313 1
= 9447 246
imp 9448 89
all 9449
imp 9450 89
= 9447 5
imp 9452 89
all 9453
imp 9454 89
imp 1723 9455
imp 9451 9456
+ 1126 1
= 9458 17
imp 9459 89
all 9460
imp 9461 89
= 9458 5
imp 9463 89
all 9464
imp 9465 89
imp 108 9466
imp 9462 9467
all 9468
spec 125 7561 1299
spec 9469 6 9470
spec 9457 1687 9471
= 7561 6
imp 7564 9455
spec 110 7561 1299
spec 9474 6 9475
refl 6
law 9477
subst 9247 6 5124 7579 9478
subst 7564 5124 6 9479 7562
mp 9473 9476 9480
mp 9446 9472 9481
= 7 7561
imp 9483 89
all 9484
imp 9485 89
= 386 168
imp 9487 89
all 9488
imp 9489 89
imp 186 1723
imp 9490 9491
spec 1732 193 1733
spec 9492 1687 9493
mp 173 9494 1299
= 193 1687
imp 7589 186
spec 110 193 1299
spec 9497 1687 9498
subst 7592 1687 415 7591 7605
subst 7589 415 1687 9500 7607
mp 9496 9499 9501
mp 9486 9495 9502
mp 9442 9482 9503
mp 9429 9438 9504
intro 9505
gen 9506
gen 9507
mp 621 9424 9508
intro 9509
= 5469 662
imp 9511 89
all 9512
imp 9513 89
* 112 64
= 9515 69
spec 9512 64 1299
* 127 5619
= 9518 1
* 606 5
* 5816 17
= 9521 6952
refl 9520
law 9523
subst 9522 606 17 1299 9524
= 1 9521
spec 6320 1 6321
spec 5851 5 9527
subst 9526 9520 9515 9528 9524
subst 9519 9520 69 9525 9529
mp 9516 9517 9530
intro 9531
mp 9514 1299 9532
intro 9533
gen 9534
mp 609 1299 9535
intro 9536
dne 9537
intro 9538
gen 9539
gen 9540
gen 9541
mp 618 9510 9542
intro 9543
+ 1577 1
= 9545 69
imp 9546 89
all 9547
imp 9548 89
= 415 1577
imp 9550 89
all 9551
imp 9552 89
= 9545 5
imp 9554 89
all 9555
imp 9556 89
imp 9557 597
imp 9553 9558
spec 9177 1577 9178
spec 9559 59 9560
= 51 1577
= 51 1
imp 9563 597
spec 110 51 1299
spec 9564 1577 9565
= 1 1577
refl 1577
law 9568
subst 9567 1577 51 1660 9569
mp 9562 9566 9570
mp 9553 9561 9571
= 9545 148
imp 9573 89
all 9574
imp 9575 89
imp 597 9576
imp 787 9577
= 4479 5816
imp 9579 89
all 9580
imp 9581 89
imp 108 9582
imp 673 9583
all 9584
spec 4494 5 4495
spec 9585 51 9586
spec 9578 1 9587
mp 593 9588 1299
mp 597 9589 1299
mp 9549 9572 9590
intro 9591
intro 9592
gen 9593
gen 9594
mp 605 9544 9595
intro 9596
= 224 1771
imp 9598 89
all 9599
imp 9600 89
+ 1776 127
= 17 9602
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
imp 9601 9607
imp 9608 89
imp 9609 89
imp 1765 9610
imp 9611 89
imp 9612 89
imp 357 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
= 386 1771
imp 9622 89
all 9623
imp 9624 89
+ 1776 112
= 17 9626
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
imp 9625 9631
imp 9632 89
imp 9633 89
imp 1765 9634
imp 9635 89
imp 9636 89
imp 357 9637
imp 9638 89
imp 9639 89
all 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
imp 9645 104
imp 9621 9646
all 9647
all 9648
imp 587 9649
all 9650
imp 361 465
all 9652
all 9653
= 224 344
imp 9655 89
all 9656
imp 9657 89
+ 349 127
= 17 9659
imp 9660 89
all 9661
imp 9662 89
imp 9663 89
imp 9658 9664
imp 9665 89
imp 9666 89
imp 9654 9667
imp 9668 89
imp 9669 89
imp 357 9670
imp 9671 89
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
all 9676
imp 9677 89
imp 9654 399
imp 9679 89
imp 9680 89
imp 357 9681
imp 9682 89
imp 9683 89
all 9684
imp 9685 89
imp 9686 89
all 9687
imp 9688 89
imp 9689 104
imp 9678 9690
all 9691
all 9692
ind 587
imp 361 517
all 9695
all 9696
imp 9697 399
imp 9698 89
imp 9699 89
imp 357 9700
imp 9701 89
imp 9702 89
all 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
imp 9708 411
spec 413 17 1299
spec 9709 1 9710
mp 9689 9711 1299
subst 1131 1 51 9712 1308
spec 9709 5 9710
mp 9678 9714 1299
subst 2445 51 1 9713 9715
intro 9716
intro 9717
gen 9718
gen 9719
mp 9693 9694 9720
imp 2134 1269
all 9722
all 9723
= 386 3191
imp 9725 89
all 9726
imp 9727 89
+ 3196 112
= 17 9729
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
imp 9728 9734
imp 9735 89
imp 9736 89
imp 9724 9737
imp 9738 89
imp 9739 89
imp 357 9740
imp 9741 89
imp 9742 89
all 9743
imp 9744 89
imp 9745 89
all 9746
imp 9747 89
= 17 5461
imp 9749 89
imp 9748 9750
imp 9751 89
imp 9752 89
all 9753
= 386 1810
imp 9755 89
all 9756
imp 9757 89
+ 1815 112
= 17 9759
imp 9760 89
all 9761
imp 9762 89
imp 9763 89
imp 9758 9764
imp 9765 89
imp 9766 89
imp 1804 9767
imp 9768 89
imp 9769 89
imp 357 9770
imp 9771 89
imp 9772 89
all 9773
imp 9774 89
imp 9775 89
all 9776
imp 9777 89
imp 3403 1938
all 9779
all 9780
= 386 3386
imp 9782 89
all 9783
imp 9784 89
+ 3391 112
= 17 9786
imp 9787 89
all 9788
imp 9789 89
imp 9790 89
imp 9785 9791
imp 9792 89
imp 9793 89
imp 9781 9794
imp 9795 89
imp 9796 89
imp 357 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
= 5 4787
imp 9806 89
imp 9805 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
imp 9778 9812
imp 448 1938
all 9814
all 9815
imp 9816 485
imp 9817 89
imp 9818 89
imp 357 9819
imp 9820 89
imp 9821 89
all 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
imp 500 1990
all 9828
all 9829
imp 9830 536
imp 9831 89
imp 9832 89
imp 357 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
= 5 5134
imp 9842 89
imp 9841 9843
imp 9844 89
imp 9845 89
all 9846
imp 9847 89
imp 9827 9848
all 9849
spec 558 112 1299
spec 9850 17 9851
spec 9813 5 9852
mp 9621 9853 1299
= 17 4787
imp 9855 89
imp 9805 9856
imp 9857 89
imp 9858 89
all 9859
= 224 1810
imp 9861 89
all 9862
imp 9863 89
+ 1815 127
= 17 9865
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
imp 9864 9870
imp 9871 89
imp 9872 89
imp 1804 9873
imp 9874 89
imp 9875 89
imp 357 9876
imp 9877 89
imp 9878 89
all 9879
imp 9880 89
imp 9881 89
all 9882
imp 9883 89
imp 1876 89
imp 1941 9885
imp 9886 89
imp 9887 89
imp 357 9888
imp 9889 89
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
imp 2244 1990
all 9897
all 9898
* 1797 5
s 9900
= 386 9901
imp 9902 89
all 9903
imp 9904 89
* 1 9901
+ 9906 112
= 17 9907
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
imp 9905 9912
imp 9913 89
imp 9914 89
imp 9899 9915
imp 9916 89
imp 9917 89
imp 357 9918
imp 9919 89
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
all 9924
imp 9925 89
imp 9926 9843
imp 9927 89
imp 9928 89
all 9929
imp 9930 89
imp 9896 9931
imp 448 1990
all 9933
all 9934
imp 9935 485
imp 9936 89
imp 9937 89
imp 357 9938
imp 9939 89
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
* 5 2282
s 9947
+ 9948 1
= 9949 368
imp 9950 89
all 9951
imp 9952 89
+ 373 9947
= 127 9954
imp 9955 89
all 9956
imp 9957 89
imp 9958 89
imp 9953 9959
imp 9960 89
imp 292 9961
imp 500 9962
all 9963
all 9964
imp 9965 536
imp 9966 89
imp 9967 89
imp 357 9968
imp 9969 89
imp 9970 89
all 9971
imp 9972 89
imp 9973 89
all 9974
imp 9975 89
= 5 7747
imp 9977 89
imp 9976 9978
imp 9979 89
imp 9980 89
all 9981
imp 9982 89
imp 9946 9983
all 9984
spec 558 127 1299
spec 9985 112 9986
spec 9932 5 9987
mp 9884 9988 1299
= 112 17
= 4806 1
mp 9855 1299 1299
intro 9992
intro 9993
mp 9857 1299 9994
intro 9995
dne 9996
subst 4774 17 4787 9997 4781
= 4806 5134
= 224 3386
imp 10000 89
all 10001
imp 10002 89
+ 3391 127
= 17 10004
imp 10005 89
all 10006
imp 10007 89
imp 10008 89
imp 10003 10009
imp 10010 89
imp 10011 89
imp 9781 10012
imp 10013 89
imp 10014 89
imp 357 10015
imp 10016 89
imp 10017 89
all 10018
imp 10019 89
imp 10020 89
all 10021
imp 10022 89
= 3189 9901
imp 10024 89
all 10025
imp 10026 89
+ 9906 225
= 17 10028
imp 10029 89
all 10030
imp 10031 89
imp 10032 89
imp 10027 10033
imp 10034 89
imp 10035 89
imp 9899 10036
imp 10037 89
imp 10038 89
imp 357 10039
imp 10040 89
imp 10041 89
all 10042
imp 10043 89
imp 10044 89
all 10045
imp 10046 89
imp 9926 2445
imp 10047 10048
= 169 1974
imp 10050 89
all 10051
imp 10052 89
imp 10053 9962
all 10054
all 10055
* 1877 5
s 10057
= 224 10058
imp 10059 89
all 10060
imp 10061 89
* 1 10058
+ 10063 127
= 17 10064
imp 10065 89
all 10066
imp 10067 89
imp 10068 89
imp 10062 10069
imp 10070 89
imp 10071 89
imp 10056 10072
imp 10073 89
imp 10074 89
imp 357 10075
imp 10076 89
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
all 10081
imp 10082 89
= 386 10058
imp 10084 89
all 10085
imp 10086 89
+ 10063 112
= 17 10088
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
imp 10087 10093
imp 10094 89
imp 10095 89
imp 10056 10096
imp 10097 89
imp 10098 89
imp 357 10099
imp 10100 89
imp 10101 89
all 10102
imp 10103 89
imp 10104 89
all 10105
imp 10106 89
imp 10107 104
imp 10083 10108
all 10109
spec 10110 5 1299
spec 10049 1 10111
= 112 1020
imp 10113 89
imp 10023 10114
mp 10023 1299 1299
intro 10116
intro 10117
mp 10115 1299 10118
intro 10119
dne 10120
mp 10023 10112 10121
mp 9805 1299 1299
intro 10123
intro 10124
mp 9857 1299 10125
intro 10126
dne 10127
mp 9805 10122 10128
refl 1020
law 10130
subst 9999 5 1 10129 10131
subst 9991 4787 17 9998 10132
mp 10113 1299 1299
intro 10134
intro 10135
mp 10115 1299 10136
intro 10137
dne 10138
subst 4059 1020 17 10133 10139
mp 9990 1299 10140
intro 10141
gen 10142
mp 9860 9989 10143
intro 10144
dne 10145
mp 37 1299 10146
intro 10147
gen 10148
mp 9754 9854 10149
intro 10150
dne 10151
intro 10152
intro 10153
gen 10154
gen 10155
intro 10156
gen 10157
mp 9651 9721 10158
gen 10159
mp 589 9597 10160
intro 10161
imp 9754 89
= 112 4787
imp 10164 89
imp 9805 10165
imp 10166 89
imp 10167 89
all 10168
imp 10169 89
s 8198
= 7 10171
imp 10172 89
all 10173
imp 10174 89
* 1 10171
+ 10176 5
= 112 10177
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
imp 10175 10182
imp 10183 89
imp 10184 89
all 10185
imp 2038 89
all 10187
imp 10188 89
all 10189
spec 442 5 1299
spec 10190 1 10191
spec 440 112 10192
= 127 5134
imp 10194 89
imp 9926 10195
imp 10196 89
imp 10197 89
all 10198
imp 10199 89
spec 10198 1 1299
= 127 350
imp 10202 89
all 10203
imp 10204 89
imp 10205 89
imp 348 10206
imp 10207 89
= 362 285
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
imp 283 10213
imp 10214 89
= 362 1261
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
imp 1260 10220
imp 10221 89
imp 10215 10222
imp 2134 10223
all 10224
all 10225
= 169 3191
imp 10227 89
all 10228
imp 10229 89
+ 3196 17
= 127 10231
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
imp 10230 10236
imp 10237 89
imp 10238 89
imp 10226 10239
imp 10240 89
imp 10241 89
imp 10208 10242
imp 10243 89
imp 10244 89
all 10245
imp 10246 89
spec 9803 17 1299
= 342 2107
imp 10249 89
all 10250
imp 10251 89
+ 2112 51
= 112 10253
imp 10254 89
all 10255
imp 10256 89
imp 10257 89
imp 10252 10258
imp 10259 89
* 366 127
s 10261
= 504 10262
imp 10263 89
all 10264
imp 10265 89
* 1 10262
+ 10267 502
= 225 10268
imp 10269 89
all 10270
imp 10271 89
imp 10272 89
imp 10266 10273
imp 10274 89
imp 963 10275
imp 500 10276
all 10277
all 10278
imp 10279 10185
imp 10280 89
imp 10281 89
imp 10260 10282
imp 10283 89
spec 10245 5 1299
mp 10260 1299 1299
= 386 1797
imp 10287 89
all 10288
imp 10289 89
* 2155 225
s 10291
= 1256 10292
imp 10293 89
all 10294
imp 10295 89
* 1 10292
+ 10297 1254
= 362 10298
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
imp 10296 10303
imp 10304 89
imp 2881 10305
imp 10290 10306
* 366 362
s 10308
= 1925 10309
imp 10310 89
all 10311
imp 10312 89
* 1 10309
+ 10314 1923
= 449 10315
imp 10316 89
all 10317
imp 10318 89
imp 10319 89
imp 10313 10320
imp 10321 89
imp 820 10322
imp 1881 10323
all 10324
spec 10325 5 1299
spec 10307 1 10326
= 3113 1758
imp 10328 89
all 10329
imp 10330 89
imp 3133 1723
imp 3430 10332
spec 1732 362 1733
spec 10333 444 10334
mp 500 10335 1299
spec 102 362 1299
mp 10331 10336 10337
mp 1762 10327 10338
mp 963 10339 1299
intro 10340
intro 10341
gen 10342
gen 10343
mp 10279 1299 10344
mp 10184 10345 1299
intro 10346
mp 10281 10286 10347
intro 10348
mp 10284 10285 10349
intro 10350
mp 10247 10248 10351
intro 10352
mp 9805 1299 10353
* 1769 17
s 10355
= 365 10356
imp 10357 89
all 10358
imp 10359 89
* 1 10356
+ 10361 363
= 112 10362
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
imp 10360 10367
imp 10368 89
= 224 10356
imp 10370 89
all 10371
imp 10372 89
+ 10361 127
= 112 10374
imp 10375 89
all 10376
imp 10377 89
imp 10378 89
imp 10373 10379
imp 10380 89
* 1808 112
s 10382
= 3189 10383
imp 10384 89
all 10385
imp 10386 89
* 1 10383
+ 10388 225
= 127 10389
imp 10390 89
all 10391
imp 10392 89
imp 10393 89
imp 10387 10394
imp 10395 89
= 7 10383
imp 10397 89
all 10398
imp 10399 89
+ 10388 5
= 127 10401
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
imp 10400 10406
imp 10407 89
imp 10408 4059
imp 10396 10409
* 1861 127
s 10411
= 169 10412
imp 10413 89
all 10414
imp 10415 89
* 1 10412
+ 10417 17
= 225 10418
imp 10419 89
all 10420
imp 10421 89
imp 10422 89
imp 10416 10423
imp 10424 89
= 7 10412
imp 10426 89
all 10427
imp 10428 89
+ 10417 5
= 225 10430
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
imp 10429 10435
imp 10436 89
imp 10437 104
imp 10425 10438
all 10439
imp 2881 104
imp 2869 10441
all 10442
all 10443
= 449 314
imp 10445 89
all 10446
imp 10447 89
imp 10448 89
imp 312 10449
imp 10450 89
= 449 326
imp 10452 89
all 10453
imp 10454 89
imp 10455 89
imp 325 10456
imp 10457 89
imp 10458 104
imp 10451 10459
all 10460
all 10461
all 10462
spec 339 17 1299
spec 10463 5 10464
spec 10444 223 10465
spec 10440 112 10466
spec 10410 4787 10467
mp 10381 10468 1299
= 3189 226
imp 10470 89
all 10471
imp 10472 89
= 3384 444
imp 10474 89
all 10475
imp 10476 89
* 444 112
s 10478
= 7 10479
imp 10480 89
all 10481
imp 10482 89
* 1 10479
+ 10484 5
= 127 10485
imp 10486 89
all 10487
imp 10488 89
imp 10489 89
imp 10483 10490
imp 10491 89
= 452 10383
imp 10493 89
all 10494
imp 10495 89
+ 10388 450
= 127 10497
imp 10498 89
all 10499
imp 10500 89
imp 10501 89
imp 10496 10502
imp 10503 89
imp 10492 10504
imp 10477 10505
imp 1762 10276
all 10507
spec 10508 127 1299
spec 10506 1 10509
spec 92 223 1299
mp 10473 10510 10511
mp 10184 10512 1299
mp 10369 10469 10513
mp 10164 10354 10514
intro 10515
mp 10167 10201 10516
intro 10517
mp 10200 1299 10518
intro 10519
gen 10520
mp 10186 10193 10521
intro 10522
dne 10523
intro 10524
mp 484 1299 1299
intro 10526
intro 10527
mp 486 1299 10528
intro 10529
dne 10530
mp 484 10525 10531
intro 10532
mp 468 1299 1299
intro 10534
intro 10535
mp 486 1299 10536
intro 10537
dne 10538
mp 468 10533 10539
intro 10540
mp 487 1299 1299
intro 10542
intro 10543
mp 489 1299 10544
intro 10545
dne 10546
mp 487 10541 10547
intro 10548
mp 489 1299 2771
intro 10550
dne 10551
mp 357 10549 10552
intro 10553
mp 490 10554 1299
mp 10170 1299 10555
intro 10556
gen 10557
mp 492 1299 10558
intro 10559
dne 10560
mp 10163 1299 10561
intro 10562
gen 10563
mp 495 1299 10564
intro 10565
dne 10566
intro 10567
gen 10568
gen 10569
gen 10570
mp 559 10162 10571
intro 10572
imp 301 89
all 10574
+ 764 5
= 10576 17
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
imp 325 10581
imp 10582 89
imp 10583 89
all 10584
imp 10585 89
* 193 5
spec 431 10587 1299
spec 10586 17 10588
imp 333 89
all 10590
imp 10591 89
spec 10590 1 1299
= 10576 225
imp 10594 89
all 10595
imp 10596 89
imp 10597 89
imp 325 10598
imp 10599 89
imp 10600 333
* 690 1
+ 10602 5
= 10603 362
imp 10604 89
all 10605
imp 10606 89
imp 10607 89
imp 1839 10608
imp 10609 89
imp 10610 1848
all 10611
= 294 449
imp 10613 89
all 10614
imp 10615 89
imp 10616 89
imp 283 10617
imp 10618 89
= 449 285
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
imp 283 10624
imp 10625 89
imp 10619 10626
all 10627
all 10628
spec 436 112 1299
spec 10629 17 10630
spec 10612 5 10631
spec 10601 1 10632
mp 301 10633 1299
mp 292 10593 10634
intro 10635
mp 10592 1299 10636
intro 10637
gen 10638
mp 10575 10589 10639
intro 10640
dne 10641
gen 10642
gen 10643
gen 10644
mp 443 10573 10645
intro 10646
mp 283 1299 1299
intro 10648
intro 10649
mp 300 1299 10650
intro 10651
dne 10652
mp 283 1299 10653
mp 298 1299 1299
intro 10655
intro 10656
mp 300 1299 10657
intro 10658
dne 10659
spec 316 1 1299
= 225 1
+ 4344 17
= 10663 42
= 764 313
spec 66 279 1299
spec 10665 1 10666
refl 294
law 10668
subst 10664 293 284 10667 10669
= 1 10663
subst 10671 294 127 1299 10669
subst 10662 294 285 10670 10672
mp 286 10661 10673
intro 10674
mp 318 1299 10675
intro 10676
gen 10677
mp 297 10660 10678
intro 10679
dne 10680
mp 289 10654 10681
intro 10682
intro 10683
gen 10684
gen 10685
gen 10686
gen 10687
mp 437 10647 10688
intro 10689
= 264 168
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
imp 263 10695
imp 10696 89
imp 10697 89
all 10698
imp 10699 89
imp 430 10700
all 10701
= 7 168
imp 10703 89
all 10704
imp 10705 89
+ 8330 5
= 10707 0
imp 10708 89
all 10709
imp 10710 89
imp 10711 89
imp 10706 10712
imp 10713 89
imp 10714 89
all 10715
imp 10716 89
ind 430
+ 58 0
= 10719 0
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
imp 419 10724
imp 10725 89
spec 10715 0 1299
* 193 0
+ 10728 0
= 10729 0
spec 10721 0 1299
* 6 0
+ 10732 0
= 10733 1
mul0 193
law 10735
add0 10728
law 10737
subst 10734 10728 0 10736 10738
mp 10730 10731 10739
intro 10740
mp 10723 9169 10741
intro 10742
mp 10726 10727 10743
intro 10744
mp 10717 10718 10745
+ 234 5
= 10747 246
imp 10748 89
all 10749
imp 10750 89
imp 10751 89
imp 6617 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
mp 424 1299 1299
intro 10758
intro 10759
mp 426 1299 10760
intro 10761
dne 10762
+ 7736 5
= 10764 223
imp 10765 89
all 10766
imp 10767 89
imp 10768 89
imp 6708 10769
imp 10770 89
imp 10771 89
all 10772
imp 10773 89
= 6 246
imp 10775 89
= 2150 223
imp 10777 89
all 10778
imp 10779 89
+ 234 168
= 10781 246
imp 10782 89
all 10783
imp 10784 89
imp 10785 89
imp 10780 10786
imp 10787 89
spec 10772 6 1299
imp 7560 89
= 2156 5
imp 10791 89
all 10792
imp 10793 89
imp 10790 10794
imp 1723 10795
spec 210 6 1299
spec 10796 246 10797
mp 3594 10798 1299
mp 10776 10799 1299
mp 10780 1299 10800
+ 251 6
= 10802 168
spec 10783 1 1299
+ 231 168
= 10805 1
s 264
+ 231 17
s 10808
= 10809 193
refl 10807
law 10811
subst 10810 264 17 1299 10812
addS 251 5
law 10814
subst 10806 10807 168 10813 10815
mp 10803 10804 10816
intro 10817
mp 10785 10801 10818
intro 10819
mp 10788 10789 10820
intro 10821
mp 10774 1299 10822
intro 10823
+ 234 0
= 10825 246
imp 10826 89
all 10827
imp 10828 89
imp 10829 89
imp 4468 10830
imp 10831 89
spec 10772 0 1299
spec 419 112 1299
mp 4468 1299 10834
* 246 193
+ 10836 0
= 10837 168
spec 10827 193 1299
* 223 6
+ 10840 0
= 10841 1
+ 251 246
+ 231 223
= 10844 1
+ 64 1
+ 64 168
= 10846 10847
= 1 223
subst 9247 6 246 1299 9478
refl 246
law 10851
subst 10849 246 6 10850 10852
+ 58 6
refl 10854
law 10855
subst 10848 6 246 10853 10856
subst 10845 10802 168 10816 10857
mulS 246 1
law 10859
add0 10836
law 10861
subst 10842 10836 10843 10860 10862
subst 10842 10843 168 10858 10863
mp 10838 10839 10864
intro 10865
mp 10829 10835 10866
intro 10867
mp 10832 10833 10868
intro 10869
mp 10774 1299 10870
intro 10871
mp 10776 10824 10872
intro 10873
dne 10874
mp 10774 1299 10875
intro 10876
gen 10877
mp 423 10763 10878
intro 10879
dne 10880
intro 10881
mp 263 1299 1299
intro 10883
intro 10884
mp 426 1299 10885
intro 10886
dne 10887
mp 263 10882 10888
mp 10757 1299 10889
intro 10890
gen 10891
mp 429 1299 10892
intro 10893
dne 10894
intro 10895
gen 10896
mp 10702 10746 10897
gen 10898
mp 432 10690 10899
intro 10900
imp 97 419
spec 175 0 1299
spec 10902 1 10903
mp 97 10904 6599
gen 10905
mp 420 10901 10906
intro 10907
= 5 51
= 17 51
= 224 2107
imp 10911 89
all 10912
imp 10913 89
+ 2112 127
= 112 10915
imp 10916 89
all 10917
imp 10918 89
imp 10919 89
imp 10914 10920
imp 10921 89
= 112 1
imp 2120 10923
imp 10922 10924
= 169 2069
imp 10926 89
all 10927
imp 10928 89
+ 2074 17
= 127 10930
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
imp 10929 10935
imp 10936 89
= 7 2069
imp 10938 89
all 10939
imp 10940 89
+ 2074 5
= 127 10942
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
imp 10941 10947
imp 10948 89
imp 10949 104
imp 10937 10950
all 10951
= 362 314
imp 10953 89
all 10954
imp 10955 89
imp 10956 89
imp 312 10957
imp 10958 89
= 362 326
imp 10960 89
all 10961
imp 10962 89
imp 10963 89
imp 325 10964
imp 10965 89
imp 10966 104
imp 10959 10967
all 10968
all 10969
all 10970
spec 339 5 1299
spec 10971 1 10972
spec 337 0 10973
spec 10952 17 10974
spec 10925 51 10975
mp 398 10976 1299
mp 357 10977 1299
intro 10978
mp 398 1299 1299
intro 10980
intro 10981
mp 400 1299 10982
intro 10983
dne 10984
mp 398 10979 10985
intro 10986
mp 385 1299 1299
intro 10988
intro 10989
mp 400 1299 10990
intro 10991
dne 10992
mp 385 10987 10993
intro 10994
mp 401 1299 1299
intro 10996
intro 10997
mp 403 1299 10998
intro 10999
dne 11000
mp 401 10995 11001
intro 11002
mp 403 1299 2771
intro 11004
dne 11005
mp 357 11003 11006
intro 11007
mp 404 11008 1299
mp 10910 1299 11009
intro 11010
gen 11011
mp 406 1299 11012
intro 11013
dne 11014
mp 10909 1299 11015
intro 11016
gen 11017
mp 409 1299 11018
intro 11019
dne 11020
intro 11021
gen 11022
gen 11023
mp 414 10908 11024
intro 11025
+ 764 17
= 11027 225
imp 11028 89
all 11029
imp 11030 89
imp 11031 89
imp 312 11032
imp 11033 89
+ 4521 112
= 11035 362
imp 11036 89
all 11037
imp 11038 89
imp 11039 89
imp 4325 11040
imp 11041 89
= 7 3667
imp 11043 89
all 11044
imp 11045 89
+ 4521 5
= 11047 362
imp 11048 89
all 11049
imp 11050 89
imp 11051 89
imp 11046 11052
imp 11053 89
imp 11054 2445
imp 11042 11055
+ 4533 17
= 11057 449
imp 11058 89
all 11059
imp 11060 89
imp 11061 89
imp 3706 11062
imp 11063 89
= 7 3702
imp 11065 89
all 11066
imp 11067 89
+ 4533 5
= 11069 449
imp 11070 89
all 11071
imp 11072 89
imp 11073 89
imp 11068 11074
imp 11075 89
imp 11076 104
imp 11064 11077
all 11078
= 252 501
imp 11080 89
all 11081
imp 11082 89
imp 11083 89
imp 250 11084
imp 11085 89
= 264 501
imp 11087 89
all 11088
imp 11089 89
imp 11090 89
imp 263 11091
imp 11092 89
imp 11093 104
imp 11086 11094
all 11095
all 11096
spec 276 127 1299
spec 11097 278 11098
spec 11079 5 11099
spec 11056 1 11100
+ 3672 5
= 362 11102
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
imp 11046 11107
imp 11108 89
imp 11109 11054
+ 4555 5
= 11111 449
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
imp 811 11116
imp 11117 89
imp 820 11118
all 11119
= 501 285
imp 11121 89
all 11122
imp 11123 89
imp 11124 89
imp 283 11125
imp 11126 89
= 294 501
imp 11128 89
all 11129
imp 11130 89
imp 11131 89
imp 283 11132
imp 11133 89
imp 11127 11134
all 11135
all 11136
spec 305 127 1299
spec 11137 112 11138
spec 11120 17 11139
spec 11110 5 11140
mp 321 11141 1299
mp 11034 11101 11142
spec 11110 1 11140
mp 333 11144 1299
mp 10600 11143 11145
intro 11146
intro 11147
gen 11148
gen 11149
gen 11150
gen 11151
gen 11152
mp 340 11026 11153
intro 11154
mp 291 1299 10650
intro 11156
dne 11157
mp 283 1299 11158
spec 11029 1 1299
= 10663 1
subst 11161 285 127 4262 10670
mp 295 11160 11162
intro 11163
mp 11031 1299 11164
intro 11165
gen 11166
mp 288 4252 11167
intro 11168
dne 11169
mp 298 11159 11170
intro 11171
intro 11172
gen 11173
gen 11174
gen 11175
gen 11176
mp 306 11155 11177
intro 11178
imp 236 89
all 11180
= 232 10808
= 4908 1416
= 127 112
imp 11183 11184
= 5137 13
= 225 5
imp 11186 11187
all 11188
spec 46 112 1299
spec 11189 17 11190
spec 11185 231 11191
+ 8198 127
= 11193 1
= 362 1
+ 7736 112
+ 8198 112
= 11196 11197
imp 632 2445
imp 121 11199
spec 214 5 1299
spec 11200 1 11201
= 386 226
imp 11203 89
all 11204
imp 11205 89
= 224 444
imp 11207 89
all 11208
imp 11209 89
+ 521 112
= 11211 362
+ 7736 127
= 11213 362
imp 11214 204
imp 11212 11215
imp 11210 11216
= 3189 1758
imp 11218 89
all 11219
imp 11220 89
+ 3190 127
= 11222 449
* 444 1
+ 11224 225
= 11225 449
imp 11226 204
imp 11223 11227
imp 11221 11228
all 11229
= 3384 1797
imp 11231 89
all 11232
imp 11233 89
+ 3385 225
= 11235 501
* 1758 1
+ 11237 17
= 11238 501
imp 11239 204
imp 11236 11240
imp 11234 11241
all 11242
all 11243
= 224 1877
imp 11245 89
all 11246
imp 11247 89
+ 9900 112
= 11249 939
* 1797 1
+ 11251 17
= 11252 939
imp 11253 204
imp 11250 11254
imp 11248 11255
all 11256
all 11257
all 11258
= 232 1922
= 235 1922
imp 11261 204
imp 11260 11262
imp 230 11263
all 11264
all 11265
all 11266
all 11267
spec 244 225 1299
spec 11268 127 11269
spec 11259 17 11270
spec 11244 112 11271
spec 11230 1 11272
spec 11217 5 11273
mp 11206 11274 1299
mp 236 11275 1299
mp 233 11276 1299
mp 108 11202 11277
= 3189 444
imp 11279 89
all 11280
imp 11281 89
= 11193 362
= 11196 362
imp 11284 632
imp 11283 11285
imp 11282 11286
= 3384 1758
imp 11288 89
all 11289
imp 11290 89
+ 3190 225
= 11292 449
+ 11224 127
= 11294 449
imp 11295 204
imp 11293 11296
imp 11291 11297
all 11298
= 2518 1797
imp 11300 89
all 11301
imp 11302 89
+ 3385 362
= 11304 501
imp 11305 11240
imp 11303 11306
all 11307
all 11308
spec 11259 112 11270
spec 11309 17 11310
spec 11299 5 11311
spec 11287 1 11312
mp 230 11313 1299
mp 233 11314 1299
mp 236 11315 1299
mp 204 11278 11316
subst 2483 5 1 11317 2485
subst 1131 1 5 11318 1308
refl 10808
law 11320
subst 11198 5 1 11319 11321
= 1 11211
refl 235
law 11324
subst 11323 235 225 1299 11325
subst 11195 235 10808 11322 11326
subst 11194 225 10808 11327 1299
mp 11182 11192 11328
mp 9990 1299 11329
intro 11330
gen 11331
mp 11181 1299 11332
intro 11333
dne 11334
mp 37 1299 11335
intro 11336
gen 11337
mp 255 1299 11338
intro 11339
dne 11340
intro 11341
mp 268 1299 1299
intro 11343
intro 11344
mp 270 1299 11345
intro 11346
dne 11347
mp 268 11342 11348
intro 11349
mp 270 1299 10885
intro 11351
dne 11352
mp 263 11350 11353
intro 11354
mp 271 11355 1299
intro 11356
mp 256 1299 1299
intro 11358
intro 11359
mp 258 1299 11360
intro 11361
dne 11362
mp 256 11357 11363
intro 11364
mp 250 1299 1299
intro 11366
intro 11367
mp 258 1299 11368
intro 11369
dne 11370
mp 250 11365 11371
intro 11372
mp 259 11373 1299
intro 11374
intro 11375
gen 11376
gen 11377
gen 11378
gen 11379
mp 277 11179 11380
intro 11381
s 11193
+ 11383 1
= 11384 11193
imp 11385 89
all 11386
imp 11387 89
spec 181 232 1299
+ 11211 1
= 11390 11193
imp 11391 89
all 11392
imp 11393 89
= 11384 11211
imp 11395 89
all 11396
imp 11397 89
+ 10478 225
s 11399
+ 11400 1
* 444 17
+ 11402 127
= 11401 11403
imp 11404 89
all 11405
imp 11406 89
+ 11403 1
= 11408 5
imp 11409 89
all 11410
imp 11411 89
= 11401 5
imp 11413 89
all 11414
imp 11415 89
imp 11412 11416
imp 11407 11417
* 1758 127
+ 11419 362
s 11420
+ 11421 1
= 11422 17
imp 11423 89
all 11424
imp 11425 89
= 11422 5
imp 11427 89
all 11428
imp 11429 89
imp 108 11430
imp 11426 11431
all 11432
s 232
spec 125 11434 1299
spec 11433 235 11435
spec 11418 232 11436
+ 8198 226
+ 11438 1
= 11439 11211
imp 11440 89
all 11441
imp 11442 89
= 11384 11438
imp 11444 89
all 11445
imp 11446 89
+ 10478 444
= 11401 11448
imp 11449 89
all 11450
imp 11451 89
+ 11448 1
= 11453 5
imp 11454 89
all 11455
imp 11456 89
imp 11457 11416
imp 11452 11458
spec 11433 10844 11435
spec 11459 235 11460
+ 8198 223
+ 11462 1
= 11463 11438
imp 11464 89
all 11465
imp 11466 89
= 11384 11462
imp 11468 89
all 11469
imp 11470 89
+ 10478 226
= 11401 11472
imp 11473 89
all 11474
imp 11475 89
+ 11472 1
= 11477 5
imp 11478 89
all 11479
imp 11480 89
imp 11481 11416
imp 11476 11482
+ 231 246
spec 11433 11484 11435
spec 11483 10844 11485
= 11434 11484
= 11383 1
imp 11488 11416
spec 110 11434 1299
spec 11489 11484 11490
= 1 11462
addS 231 112
law 11493
refl 11484
law 11495
subst 11492 11484 11434 11494 11496
mp 11487 11491 11497
mp 11471 11486 11498
+ 8198 1
= 11500 8198
imp 11501 89
all 11502
imp 11503 89
+ 10478 1
= 11505 10478
imp 11506 89
all 11507
imp 11508 89
= 3189 5
imp 11510 89
all 11511
imp 11512 89
+ 10478 5
= 11477 11514
imp 11515 89
all 11516
imp 11517 89
imp 11513 11518
imp 11509 11519
+ 11419 1
= 11521 11419
imp 11522 89
all 11523
imp 11524 89
+ 11419 17
+ 11526 1
+ 11419 5
= 11527 11528
imp 11529 89
all 11530
imp 11531 89
imp 108 11532
imp 11525 11533
all 11534
+ 2632 1
= 11536 112
imp 11537 89
all 11538
imp 11539 89
+ 2632 17
+ 11541 1
= 11542 135
imp 11543 89
all 11544
imp 11545 89
imp 108 11546
imp 11540 11547
all 11548
all 11549
spec 144 231 1299
spec 11550 231 11551
spec 11535 246 11552
spec 11520 223 11553
spec 92 231 1299
mp 11504 11554 11555
mp 230 11556 1299
mp 11467 11499 11557
mp 11447 11461 11558
+ 521 1
= 11560 11211
imp 11561 89
all 11562
imp 11563 89
= 11439 521
imp 11565 89
all 11566
imp 11567 89
= 11453 11402
imp 11569 89
all 11570
imp 11571 89
+ 11402 1
= 11573 5
imp 11574 89
all 11575
imp 11576 89
imp 11577 11457
imp 11572 11578
+ 11419 1758
+ 11580 1
= 11581 17
imp 11582 89
all 11583
imp 11584 89
= 11581 5
imp 11586 89
all 11587
imp 11588 89
imp 108 11589
imp 11585 11590
all 11591
spec 125 10844 1299
spec 11592 234 11593
spec 11579 235 11594
* 226 168
+ 11596 1
= 11597 521
imp 11598 89
all 11599
imp 11600 89
= 11439 11596
imp 11602 89
all 11603
imp 11604 89
* 444 246
= 11453 11606
imp 11607 89
all 11608
imp 11609 89
+ 11606 1
= 11611 5
imp 11612 89
all 11613
imp 11614 89
imp 11615 11457
imp 11610 11616
spec 11592 10840 11593
spec 11617 234 11618
= 10844 10840
= 11438 1
imp 11621 11457
spec 110 10844 1299
spec 11622 10840 11623
= 1 11596
mulS 223 5
law 11626
refl 10840
law 11628
subst 11625 10840 10844 11627 11629
mp 11620 11624 11630
mp 11605 11619 11631
= 11611 3190
imp 11633 89
all 11634
imp 11635 89
imp 1723 11636
imp 10477 11637
= 2518 1758
imp 11639 89
all 11640
imp 11641 89
* 1758 17
+ 11643 1
= 11644 3385
imp 11645 89
all 11646
imp 11647 89
imp 108 11648
imp 11642 11649
all 11650
= 2531 112
imp 11652 89
all 11653
imp 11654 89
* 1797 17
+ 11656 1
= 11657 148
imp 11658 89
all 11659
imp 11660 89
imp 108 11661
imp 11655 11662
all 11663
all 11664
spec 157 223 1299
spec 11665 223 11666
spec 11651 6 11667
spec 11638 1 11668
mp 10473 11669 10511
mp 186 11670 1299
mp 11601 11632 11671
mp 11568 11595 11672
= 235 235
spec 11562 17 1299
mp 11674 11675 11325
intro 11676
mp 11564 11673 11677
mp 11443 11559 11678
mp 11398 11437 11679
= 235 232
= 11211 1
imp 11682 11412
spec 110 235 1299
spec 11683 232 11684
= 1 11193
refl 232
law 11687
subst 11686 232 225 1299 11688
subst 11682 225 232 11689 1299
mp 11681 11685 11690
mp 11394 11680 11691
mp 11388 11389 11692
intro 11693
imp 204 89
spec 221 1 1299
spec 220 5 11696
mp 11695 11697 1299
mp 186 11694 11698
intro 11699
dne 11700
intro 11701
intro 11702
intro 11703
gen 11704
gen 11705
gen 11706
gen 11707
gen 11708
gen 11709
mp 245 11382 11710
intro 11711
imp 1131 89
spec 209 5 6830
imp 640 632
spec 206 5 1299
spec 11715 1 11716
mp 200 11717 1299
mp 204 11714 11718
spec 9377 1 9378
subst 1131 1 5 1299 1308
mp 104 11720 11721
mp 108 1299 11722
intro 11723
mp 11713 11719 11724
intro 11725
gen 11726
gen 11727
mp 222 11712 11728
intro 11729
spec 1732 1 1733
spec 6593 5 11731
spec 2448 1 2449
mp 108 11733 1299
mp 187 11734 1299
mp 186 11732 11735
mp 204 11736 1299
mp 1710 1711 11737
intro 11738
dne 11739
intro 11740
intro 11741
gen 11742
gen 11743
mp 215 11730 11744
intro 11745
mp 192 9107 1299
= 224 112
imp 11748 89
all 11749
imp 11750 89
spec 11749 1 1299
+ 223 5
= 11753 1
= 1 133
refl 135
law 11756
subst 11755 135 17 1299 11757
subst 4774 17 135 11758 4781
= 11753 128
+ 51 1416
+ 112 193
+ 127 6
= 1 11763
= 11763 1
+ 112 415
+ 127 5124
= 11767 1
+ 51 113
+ 51 3176
= 11770 415
spec 5362 1 5363
refl 11769
law 11773
subst 11771 113 1416 11772 11774
+ 127 415
+ 51 128
= 11776 11777
spec 5374 51 5375
spec 11778 1 11779
subst 11768 11769 11761 11775 11780
= 11763 128
refl 11762
law 11783
subst 11782 193 415 7607 11784
subst 11765 11766 11761 11781 11785
subst 11764 11762 11761 11786 11784
+ 5760 1
+ 5105 5
= 11789 1
+ 5105 1
= 11791 11777
spec 6999 112 7000
spec 11792 1 11793
subst 11790 11769 11761 11775 11794
= 11753 13
refl 386
law 11797
subst 11796 246 5760 5983 11798
subst 11754 11788 11761 11795 11799
subst 11754 11761 11762 11787 11800
subst 11760 193 5 8347 11801
subst 11754 135 17 11759 11802
mp 6588 11752 11803
intro 11804
mp 11751 1299 11805
intro 11806
gen 11807
mp 196 11747 11808
intro 11809
dne 11810
mp 6591 1299 11811
intro 11812
= 112 113
= 1 1426
refl 1424
law 11816
subst 11815 1424 17 1430 11817
subst 11814 0 1 9114 11818
subst 10923 25 5 1299 11819
mp 37 1299 11820
intro 11821
dne 11822
mp 6591 1299 11823
intro 11824
mp 192 11813 11825
intro 11826
dne 11827
mp 6591 1299 11828
intro 11829
gen 11830
mp 107 1299 11831
intro 11832
dne 11833
intro 11834
intro 11835
gen 11836
gen 11837
mp 211 11746 11838
intro 11839
imp 186 89
= 8 168
imp 11842 89
all 11843
imp 11844 89
imp 11841 11845
all 11846
imp 206 11847
all 11848
imp 97 89
imp 11850 9142
all 11851
ind 206
mp 97 1299 6599
intro 11854
dne 11855
intro 11856
gen 11857
mp 11852 11853 11858
= 25 246
imp 11860 89
all 11861
imp 11862 89
spec 175 1 1299
spec 174 17 11864
imp 9204 677
spec 11866 1 1299
= 224 6
imp 11868 89
all 11869
imp 11870 89
imp 853 11871
spec 175 17 1299
spec 11872 1 11873
mp 121 11874 1299
subst 1372 193 5 8347 11875
mp 6591 1299 11876
intro 11877
mp 640 11867 11878
mp 632 11865 11879
subst 9200 193 5 8347 11880
mp 11863 1299 11881
intro 11882
gen 11883
mp 196 11747 11884
intro 11885
dne 11886
mp 11845 1299 11887
intro 11888
spec 97 6 1299
subst 9125 0 1 9114 11890
mp 11845 1299 11891
intro 11892
mp 192 11889 11893
intro 11894
dne 11895
intro 11896
gen 11897
intro 11898
gen 11899
mp 11849 11859 11900
mp 207 11840 11901
intro 11902
= 193 0
imp 11904 89
= 6 193
imp 11906 89
all 11907
imp 11908 89
imp 11905 11909
imp 198 11910
all 11911
= 0 0
imp 11913 89
= 0 193
imp 11915 89
all 11916
imp 11917 89
imp 11914 11918
ind 198
refl 0
law 11921
mp 11913 1299 11922
intro 11923
dne 11924
intro 11925
mp 11919 11920 11926
= 193 193
spec 11907 1 1299
refl 193
law 11930
mp 11928 11929 11931
intro 11932
intro 11933
intro 11934
gen 11935
mp 11912 11927 11936
mp 199 11903 11937
intro 11938
mp 186 11732 1299
spec 110 1 1299
spec 109 5 11941
subst 2483 5 1 1299 2485
mp 1131 11942 11943
mp 204 11940 11944
mp 1710 1711 11945
intro 11946
intro 11947
gen 11948
gen 11949
mp 190 11939 11950
intro 11951
nz 1
law 11953
+ 5 193
= 11955 7565
+ 1 6
= 11957 1669
= 6 0
imp 11958 11959
+ 1 168
= 11961 13
= 168 5
imp 11962 11963
all 11964
spec 46 193 1299
spec 11965 0 11966
spec 11960 5 11967
+ 17 6
= 11969 1
= 1 1424
refl 7565
law 11972
subst 11971 7565 5 7569 11973
subst 7545 5 7565 11974 1299
+ 17 5124
= 11976 1
+ 17 415
= 11978 7554
spec 5215 51 5216
spec 11979 1 11980
subst 11977 6447 7542 7552 11981
= 11969 25
refl 11955
law 11984
subst 11983 193 415 7607 11985
subst 11970 6446 7542 11982 11986
subst 11970 7542 7 7584 11987
subst 11970 7 7565 11975 11988
mp 11956 11968 11989
mp 11904 11954 11990
mp 89 1299 11991
intro 11992
gen 11993
mp 179 1299 11994
intro 11995
dne 11996
intro 11997
gen 11998
mp 182 11952 11999
intro 12000
spec 9488 1 1299
+ 246 5
= 12003 193
= 1 135
refl 25
law 12006
subst 12005 25 5 1299 12007
subst 2483 5 25 12008 2485
= 12003 1
+ 51 42
s 25
s 135
= 1 12013
= 12013 1
+ 42 51
+ 5 112
+ 12017 51
= 12018 1
+ 1 1414
spec 6448 17 6450
+ 1 1332
+ 5 1313
= 12023 8
refl 12022
law 12025
subst 12024 1332 1414 1419 12026
+ 12017 1
= 12028 5213
spec 22 17 4904
spec 12029 51 12030
subst 12019 12022 12020 12027 12031
subst 12019 12020 12011 12021 12032
s 42
= 1 12018
+ 42 0
s 12036
+ 12017 0
s 12038
= 12039 193
add0 42
law 12041
refl 12037
law 12043
subst 12040 12036 42 12042 12044
addS 42 0
law 12046
subst 12019 12037 12034 12045 12047
refl 12016
law 12049
subst 12035 12016 12034 12048 12050
= 12013 193
spec 1417 1 1418
refl 12012
law 12054
subst 12052 25 42 12053 12055
subst 12015 12034 12016 12051 12056
subst 12015 12016 12011 12033 12057
subst 12014 12012 12011 12058 12055
+ 5760 5
= 12060 1
+ 51 135
= 12062 415
refl 7554
law 12064
subst 12063 25 42 12053 12065
= 11788 11769
spec 6999 17 7000
spec 12067 1 12068
subst 12061 7554 12011 12066 12069
= 12003 13
refl 169
law 12072
subst 12071 168 1414 1438 12073
subst 12010 7553 12011 12070 12074
subst 12010 12011 12012 12059 12075
subst 12004 25 5 12009 12076
mp 170 12002 12077
intro 12078
mp 9490 1299 12079
intro 12080
gen 12081
mp 107 1299 12082
intro 12083
dne 12084
intro 12085
gen 12086
gen 12087
mp 176 12001 12088
intro 12089
spec 130 1 1299
+ 113 5
= 12092 18
= 5684 113
= 3176 112
imp 12094 12095
= 3037 8
= 3036 5
imp 12097 12098
all 12099
spec 40 113 1299
spec 12100 17 12101
spec 12096 5 12102
+ 3176 17
= 12104 1
+ 1 12017
+ 133 5
= 1 12107
= 12107 1
+ 17 127
+ 12110 5
= 12111 1
+ 5 1416
spec 32 112 5231
+ 17 3176
= 12115 25
refl 5213
law 12117
subst 12116 113 1416 11772 12118
+ 12110 1
+ 17 128
= 12120 12121
spec 4861 112 4862
spec 12122 1 12123
subst 12112 5213 12113 12119 12124
subst 12112 12113 12106 12114 12125
= 12107 13
spec 5362 5 5363
refl 159
law 12129
subst 12127 135 12017 12128 12130
subst 12109 12028 12106 12126 12131
subst 12108 159 12106 12132 12130
+ 1416 5
+ 5 127
+ 12135 17
= 12136 1
+ 1 135
+ 5 133
= 12139 8
refl 12138
law 12141
subst 12140 135 12017 12128 12142
+ 12135 1
= 12144 5383
spec 22 112 4904
spec 12145 5 12146
subst 12137 12138 12106 12143 12147
= 12104 42
refl 12092
law 12150
subst 12149 113 1416 11772 12151
subst 12105 12134 12106 12148 12152
subst 12105 12106 159 12133 12153
subst 12105 159 18 1299 12154
mp 12093 12103 12155
mp 114 12091 12156
intro 12157
mp 132 1299 12158
intro 12159
gen 12160
mp 162 1299 12161
intro 12162
dne 12163
intro 12164
gen 12165
gen 12166
gen 12167
mp 167 12090 12168
intro 12169
* 225 112
+ 12171 1
= 12172 146
imp 12173 89
all 12174
imp 12175 89
* 362 127
+ 12177 1
= 12178 12171
imp 12179 89
all 12180
imp 12181 89
+ 1607 5469
+ 12171 12183
= 12184 146
spec 12180 12183 1299
+ 1895 64
+ 12177 12187
= 12188 548
= 1 4743
refl 769
law 12191
subst 12190 769 127 1299 12192
subst 4259 127 769 12193 4261
* 4743 5
+ 1895 12195
+ 12177 12196
* 4743 1
= 12197 12198
= 1 3176
refl 113
law 12201
subst 12200 113 17 1299 12202
subst 4774 17 113 12203 4781
= 12197 1
+ 1607 989
+ 4787 12206
+ 64 12207
* 769 113
* 4743 3176
= 1 12210
= 12210 1
+ 5 225
* 12213 1416
+ 17 362
* 12215 12135
= 12216 1
+ 64 1607
+ 4787 989
+ 12218 12219
+ 5619 1895
+ 363 1766
+ 12221 12222
= 12223 1
+ 1607 12219
+ 64 12225
+ 1895 12222
+ 5619 12227
= 12228 5635
+ 1895 4831
+ 363 6984
= 12230 12231
spec 8017 4787 8018
spec 12232 989 12233
refl 12226
law 12235
subst 12229 12225 12207 12234 12236
+ 12221 1
+ 5619 6984
= 12238 12239
spec 5751 1607 5752
spec 12240 12219 12241
subst 12224 12226 12208 12237 12242
* 5 1416
* 225 1416
+ 12244 12245
* 17 12135
* 362 12135
+ 12247 12248
= 12249 1
+ 12218 12245
+ 12221 12248
= 12252 12238
= 12248 1
+ 5121 12171
+ 5442 12177
= 12256 1
+ 4787 12171
+ 363 12177
= 12259 4831
spec 5449 112 5450
refl 12258
law 12262
subst 12260 12171 989 12261 12263
+ 1 12177
= 12256 12265
refl 12255
law 12267
subst 12266 5121 4787 5451 12268
subst 12257 12258 12219 12264 12269
* 362 8
+ 5442 5448
= 12271 12272
* 449 8
* 449 5
+ 12275 8161
= 12274 12276
all 12277
spec 74 225 1299
spec 12278 1 12279
spec 12273 112 12280
subst 12254 12255 12219 12270 12281
refl 12251
law 12283
subst 12253 12245 12219 12282 12284
+ 1 12248
= 12249 12286
= 12247 1
+ 59 1607
+ 69 1895
= 12290 7854
refl 12289
law 12292
subst 12291 59 64 7044 12293
spec 4973 1 4974
spec 72 112 12295
subst 12288 12289 12218 12294 12296
refl 12246
law 12298
subst 12287 12244 12218 12297 12299
subst 12250 12251 12220 12285 12300
* 12215 1
+ 70 5448
= 12302 12303
* 135 1
+ 606 59
= 12305 12306
all 12307
spec 80 5 1299
spec 12308 225 12309
spec 12304 1416 12310
subst 12217 12246 12220 12301 12311
subst 12217 12220 12208 12243 12312
* 12213 113
* 12215 3176
= 12315 12302
refl 12314
law 12317
subst 12316 113 1416 11772 12318
* 1 3176
= 12210 12320
spec 5067 5 5068
refl 12209
law 12323
subst 12321 769 12213 12322 12324
subst 12212 12314 12214 12319 12325
subst 12212 12214 12208 12313 12326
subst 12211 12209 12208 12327 12324
+ 4787 1607
+ 64 12329
+ 989 12330
+ 363 1895
+ 5619 12332
+ 1766 12333
= 12334 1
+ 989 12329
+ 64 12336
+ 1766 12332
+ 5619 12338
= 12339 5635
= 12338 1
+ 989 1607
+ 4787 12342
+ 1766 1895
+ 363 12344
= 12345 4831
+ 1766 1
+ 1 1766
= 12347 12348
spec 15 989 1299
spec 12349 1607 12350
refl 12343
law 12352
subst 12346 12342 12206 12351 12353
+ 1766 4831
+ 363 12347
= 12355 12356
+ 1805 8
+ 1805 1
+ 5 12359
= 12358 12360
all 12361
spec 34 989 1299
spec 12362 4787 12363
spec 12357 1607 12364
subst 12341 12343 12207 12354 12365
refl 12337
law 12367
subst 12340 12336 12207 12366 12368
+ 1766 5635
+ 5619 12347
= 12370 12371
spec 12362 64 12363
spec 12372 12329 12373
subst 12335 12337 12208 12369 12374
* 769 1
+ 1607 12376
+ 989 12377
+ 1766 12196
= 12379 12347
= 12196 1
+ 64 4787
+ 1607 12382
+ 5619 363
+ 1895 12384
= 12385 1
+ 1607 4787
+ 64 12387
+ 1895 363
+ 5619 12389
= 12390 5635
spec 7855 4787 7856
refl 12388
law 12393
subst 12391 12387 12329 12392 12394
+ 1895 5635
= 12396 12239
spec 8017 64 8018
spec 12397 4787 12398
subst 12386 12388 12330 12395 12399
= 12196 6984
= 12195 1
* 12213 1
* 12215 5
= 12404 1
+ 59 5121
+ 69 5442
= 12407 1
+ 64 5121
+ 5619 5442
= 12410 5635
refl 12409
law 12412
subst 12411 5121 4787 5451 12413
= 12407 5455
refl 12406
law 12416
subst 12415 59 64 7044 12417
subst 12408 12409 12382 12414 12418
spec 12304 1 12310
subst 12405 12406 12382 12419 12420
= 12195 64
refl 12376
law 12423
subst 12422 769 12213 12322 12424
subst 12402 12403 12382 12421 12425
refl 12377
law 12427
subst 12401 12376 12382 12426 12428
subst 12381 12383 12330 12400 12429
refl 12378
law 12431
subst 12380 12377 12330 12430 12432
+ 1 12196
= 12197 12434
+ 12171 12377
refl 12436
law 12437
subst 12435 12171 989 12261 12438
subst 12205 12378 12331 12433 12439
subst 12205 12331 12208 12375 12440
subst 12205 12208 12209 12328 12441
subst 12199 113 17 12204 12442
subst 12189 769 127 12194 12443
mp 12185 12186 12444
intro 12445
mp 12182 1299 12446
intro 12447
gen 12448
mp 116 1299 12449
intro 12450
dne 12451
mp 12176 1299 12452
intro 12453
gen 12454
mp 131 1299 12455
intro 12456
dne 12457
intro 12458
intro 12459
gen 12460
gen 12461
gen 12462
gen 12463
mp 158 12170 12464
intro 12465
+ 225 112
+ 12467 1
= 12468 133
imp 12469 89
all 12470
imp 12471 89
+ 362 127
+ 12473 1
= 12474 12467
imp 12475 89
all 12476
imp 12477 89
+ 12467 8
= 12479 133
spec 12476 8 1299
+ 12473 18
= 12482 1416
+ 4743 1
= 12482 12484
= 12482 1
+ 112 225
+ 5 12487
+ 1 12488
+ 769 113
+ 4743 3176
= 1 12491
= 12491 1
+ 12213 1416
+ 12215 12135
= 12495 1
+ 1 12487
+ 5 12497
spec 32 12487 5231
+ 225 1416
+ 5 12500
+ 362 12135
+ 17 12502
= 12503 25
= 12502 1
+ 1 12467
+ 5 12473
= 12507 8
spec 5067 112 5068
refl 12506
law 12510
subst 12508 12467 12487 12509 12511
+ 362 8
+ 5 3098
= 12513 12514
+ 449 8
+ 5 3113
= 12516 12517
all 12518
spec 34 225 1299
spec 12519 1 12520
spec 12515 112 12521
subst 12505 12506 12497 12512 12522
refl 12501
law 12524
subst 12504 12500 12497 12523 12525
+ 12215 1
+ 17 3098
= 12527 12528
spec 4861 225 4862
spec 12529 1416 12530
subst 12496 12501 12498 12526 12531
subst 12496 12498 12489 12499 12532
+ 12213 113
+ 12215 3176
= 12535 12527
refl 12534
law 12537
subst 12536 113 1416 11772 12538
+ 1 3176
= 12491 12540
refl 12490
law 12542
subst 12541 769 12213 12322 12543
subst 12493 12534 12494 12539 12544
subst 12493 12494 12489 12533 12545
subst 12492 12490 12489 12546 12543
+ 12487 13
+ 127 362
+ 12549 4914
= 12550 1
+ 1 12213
+ 112 12552
+ 5 12215
+ 127 12554
= 12555 1
+ 112 12213
+ 1 12557
+ 127 12215
+ 5 12559
= 12560 8
+ 127 25
= 12562 12121
spec 5374 5 5375
spec 12563 225 12564
refl 12558
law 12566
subst 12561 12557 12488 12565 12567
spec 5384 12213 5385
subst 12556 12558 12489 12568 12569
+ 225 13
+ 112 12571
+ 362 4914
+ 127 12573
= 12574 128
= 12573 1
+ 1 769
+ 5 4743
= 12578 8
refl 12577
law 12580
subst 12579 769 12213 12322 12581
spec 12515 5 12521
subst 12576 12577 12552 12582 12583
refl 12572
law 12585
subst 12575 12571 12552 12584 12586
+ 12549 1
+ 127 3098
= 12588 12589
+ 769 1
= 12591 5371
all 12592
spec 23 112 1299
spec 12593 225 12594
spec 12590 13 12595
subst 12551 12572 12553 12587 12596
subst 12551 12553 12489 12570 12597
+ 12487 8
+ 12549 18
= 12600 12588
refl 12599
law 12602
subst 12601 8 13 5173 12603
+ 1 18
= 12482 12605
refl 12479
law 12607
subst 12606 12467 12487 12509 12608
subst 12486 12599 12548 12604 12609
subst 12486 12548 12489 12598 12610
subst 12486 12489 12490 12547 12611
subst 12485 113 17 12204 12612
subst 12483 769 127 12194 12613
mp 12480 12481 12614
intro 12615
mp 12478 1299 12616
intro 12617
gen 12618
mp 116 1299 12619
intro 12620
dne 12621
mp 12472 1299 12622
intro 12623
gen 12624
mp 131 1299 12625
intro 12626
dne 12627
intro 12628
intro 12629
gen 12630
gen 12631
gen 12632
gen 12633
mp 145 12466 12634
intro 12635
= 5382 17
spec 9400 8 1299
+ 225 18
= 12639 1
= 12639 13
= 1 3036
subst 12642 3176 112 1299 3183
refl 112
law 12644
subst 6786 112 3176 12643 12645
+ 1 12135
+ 3036 5
= 1 12648
= 12648 1
+ 3375 5
= 12651 1
+ 5 4908
spec 32 127 5231
+ 17 769
= 12655 25
spec 5138 1 5139
refl 5383
law 12658
subst 12656 128 4908 12657 12659
+ 3375 1
+ 17 3086
= 12661 12662
spec 4861 127 4862
spec 12663 1 12664
subst 12652 5383 12653 12660 12665
subst 12652 12653 12647 12654 12666
= 12648 13
spec 5138 5 5139
refl 5684
law 12670
subst 12668 3176 12135 12669 12671
subst 12650 12144 12647 12667 12672
subst 12649 5684 12647 12673 12671
+ 127 13
+ 225 4914
= 12676 1
+ 5 3036
= 12678 8
refl 12540
law 12680
subst 12679 3176 12135 12669 12681
all 12515
spec 34 127 1299
spec 12683 1 12684
spec 5373 5 12685
subst 12677 12540 12647 12682 12686
= 12639 3086
refl 5382
law 12689
subst 12688 8 13 5173 12690
subst 12640 12675 12647 12687 12691
subst 12640 12647 5684 12674 12692
subst 12641 3176 112 12646 12693
subst 12640 113 17 12204 12694
mp 12637 12638 12695
intro 12696
mp 9402 1299 12697
intro 12698
gen 12699
mp 116 1299 12700
intro 12701
dne 12702
mp 4407 1299 12703
intro 12704
gen 12705
mp 116 1299 12706
intro 12707
dne 12708
intro 12709
intro 12710
gen 12711
gen 12712
gen 12713
mp 126 12636 12714
intro 12715
= 7565 1
spec 106 0 1299
= 1424 1
subst 12719 5 1 1299 7569
mp 12717 12718 12720
intro 12721
intro 12722
gen 12723
gen 12724
mp 111 12716 12725
intro 12726
= 1687 193
spec 100 51 1299
= 1 6
subst 12730 193 415 7607 11931
subst 7593 415 193 12731 7591
mp 12728 12729 12732
intro 12733
gen 12734
mp 103 12727 12735
intro 12736
spec 95 1 1299
spec 3 1 1299
mp 3 12738 12739
intro 12740
gen 12741
mp 98 12737 12742
intro 12743
= 1669 1
spec 90 0 1299
mp 12745 12746 7597
intro 12747
gen 12748
mp 93 12744 12749
intro 12750
* 69 193
* 5 193
* 17 12753
= 12752 12754
imp 84 12755
all 12756
* 59 0
* 1 0
* 5 12759
= 12758 12760
ind 84
* 69 0
= 12763 1
* 5 0
* 17 0
= 12766 70
= 1 12765
mul0 1
law 12769
refl 12759
law 12771
subst 12768 12759 0 12770 12772
refl 12765
law 12774
subst 12767 0 12759 12773 12775
= 1 12766
mul0 5
law 12778
subst 12777 12765 0 12779 12775
subst 9108 12765 12760 12776 12780
mul0 59
law 12782
subst 12764 0 12760 12781 12783
mp 12761 12762 12784
* 662 6
= 12786 1
+ 82 69
* 662 5
+ 12789 662
= 12790 1
+ 83 69
+ 8269 662
= 12793 1
+ 59 5
* 17 12795
+ 69 17
* 112 12797
= 12798 606
* 17 6
= 1 12800
mulS 5 1
law 12802
refl 12753
law 12804
subst 12801 12753 12795 12803 12805
refl 12796
law 12807
subst 12799 12795 12753 12806 12808
= 1 12798
+ 69 1
* 112 12811
+ 8269 606
= 12812 12813
spec 5819 59 5820
spec 12814 5 12815
subst 12810 12796 12792 12816 12808
subst 12794 12796 12754 12809 12817
= 12790 7347
refl 12788
law 12820
subst 12819 82 83 1299 12821
subst 12791 12792 12754 12818 12822
mulS 69 1
law 12824
subst 12787 12788 12754 12823 12825
intro 12826
gen 12827
mp 12757 12785 12828
gen 12829
gen 12830
mp 87 12751 12831
intro 12832
+ 112 17
* 12834 5
= 12835 1
* 1 18
* 5 12834
= 12838 1
+ 6952 64
+ 1607 5619
= 12841 1
+ 70 64
+ 148 5619
+ 148 1
= 12844 12845
spec 66 1 1299
spec 65 5 12847
refl 12843
law 12849
subst 12846 64 59 12848 12850
+ 1 5619
= 12841 12852
spec 65 17 12847
refl 12840
law 12855
subst 12853 6952 70 12854 12856
subst 12842 12843 77 12851 12857
* 5 113
+ 1607 59
= 12859 12860
spec 73 17 5010
spec 12861 5 12862
subst 12839 12840 77 12858 12863
* 12834 1
* 1 12834
= 12865 12866
spec 66 18 1299
spec 12867 1 12868
subst 12836 12837 77 12864 12869
gen 12870
gen 12871
gen 12872
mp 81 12833 12873
intro 12874
* 17 11955
* 17 193
+ 69 12877
= 12876 12878
imp 72 12879
all 12880
* 5 1669
+ 59 12765
= 12882 12883
ind 72
* 17 7565
= 12886 1
= 69 1
+ 59 0
+ 69 0
= 12890 12811
refl 12889
law 12892
subst 12891 0 12765 12780 12893
= 1 12890
add0 59
law 12896
subst 12895 12889 59 12897 12893
subst 12888 12889 12883 12894 12898
= 12886 70
refl 12882
law 12901
subst 12900 1669 1 7597 12902
subst 12887 59 12883 12899 12903
mp 12884 12885 12904
* 112 11969
= 12906 1
* 17 9
s 18
* 112 12909
= 12910 1
+ 68 17
* 112 18
+ 12913 112
= 12914 1
+ 71 17
+ 662 148
+ 12917 112
= 12918 1
+ 70 17
+ 69 12920
+ 148 112
+ 662 12922
+ 662 1
= 12923 12924
* 112 6
= 1 12926
mulS 17 1
law 12928
refl 12877
law 12930
subst 12927 12877 12920 12929 12931
refl 12921
law 12933
subst 12925 12920 12877 12932 12934
+ 12917 1
+ 662 12845
= 12936 12937
+ 5592 5
+ 12939 1
+ 5592 8
= 12940 12941
all 12942
spec 23 69 1299
spec 12943 70 12944
spec 12938 17 12945
subst 12919 12921 12878 12935 12946
= 12914 1416
refl 12912
law 12949
subst 12948 68 71 1299 12950
subst 12915 12916 12878 12947 12951
mulS 17 8
law 12953
subst 12911 12912 12878 12952 12954
= 12906 606
addS 5 1
law 12957
refl 12876
law 12959
subst 12956 11955 9 12958 12960
subst 12907 12908 12878 12955 12961
intro 12962
gen 12963
mp 12881 12905 12964
gen 12965
gen 12966
mp 75 12875 12967
intro 12968
= 12753 10587
imp 65 12970
all 12971
= 12759 48
ind 65
= 12765 1
* 0 5
= 1 12976
spec 49 1 1299
refl 48
law 12979
subst 12977 48 0 12978 12980
subst 12975 0 48 12981 12770
mp 12973 12974 12982
= 12800 1
= 12797 1
+ 64 5
* 6 17
= 1 12987
spec 62 1 1299
spec 61 5 12989
refl 10587
law 12991
subst 12988 10587 12986 12990 12992
= 12797 42
refl 12795
law 12995
subst 12994 59 64 1299 12996
subst 12985 12986 10587 12993 12997
subst 12984 12795 10587 12998 12803
intro 12999
gen 13000
mp 12972 12983 13001
gen 13002
mp 67 12969 13003
intro 13004
* 6 193
+ 12753 193
= 13006 13007
imp 61 13008
all 13009
+ 12759 0
= 10728 13011
ind 61
= 10732 1
+ 12765 0
= 1 13015
add0 12759
law 13017
refl 13011
law 13019
subst 13016 13011 12759 13018 13020
subst 9108 12759 13011 13021 12773
subst 13014 0 13011 13022 10736
mp 13012 13013 13023
* 168 6
= 13025 1
+ 7819 168
= 13027 1
+ 60 6
+ 69 5
+ 13030 168
= 13031 1
+ 60 5
s 13033
+ 13030 17
s 13035
= 13036 1
+ 12795 1
s 13038
+ 12797 5
s 13040
= 13041 1
+ 12795 193
+ 12797 6
= 13044 11957
refl 13043
law 13046
subst 13045 12795 12753 12806 13047
= 1 13044
addS 12795 1
law 13050
subst 13049 13043 13039 13051 13047
subst 13042 13043 13007 13048 13052
= 13036 193
+ 13030 1
+ 12811 5
= 13055 13056
+ 752 1
+ 12924 5
= 13058 13059
all 13060
spec 29 59 1299
spec 13061 1 13062
spec 13057 5 13063
refl 13034
law 13065
subst 13054 13033 13038 13064 13066
subst 13037 13039 13007 13053 13067
addS 60 5
law 13069
subst 13032 13034 13007 13068 13070
= 13027 11961
subst 13072 58 60 1299 10856
subst 13028 13029 13007 13071 13073
mulS 6 1
law 13075
subst 13026 10854 13007 13074 13076
intro 13077
gen 13078
mp 13010 13024 13079
gen 13080
mp 63 13005 13081
intro 13082
* 51 193
= 13084 193
imp 56 13085
all 13086
* 51 0
= 13088 0
ind 56
mul0 51
law 13091
mp 13089 13090 13092
* 51 6
= 13094 1
+ 55 51
+ 343 51
= 13097 1
+ 55 0
s 13099
+ 343 0
s 13101
= 13102 1
s 55
= 344 193
refl 13104
law 13106
subst 13105 55 1 1299 13107
= 13102 193
add0 55
law 13110
refl 13100
law 13112
subst 13109 13099 55 13111 13113
subst 13103 13104 193 13108 13114
addS 55 0
law 13116
subst 13098 13100 193 13115 13117
mulS 51 1
law 13119
subst 13095 13096 193 13118 13120
intro 13121
gen 13122
mp 13087 13093 13123
mp 57 13083 13124
intro 13125
= 4956 1
+ 12759 1
+ 12765 5
= 13129 1
= 13129 13
refl 13128
law 13132
subst 13131 12759 0 12770 13133
subst 13130 2 1 12739 13134
mulS 1 0
law 13136
subst 13127 13128 1 13135 13137
gen 13138
mp 54 13126 13139
intro 13140
* 0 193
= 13142 0
imp 49 13143
all 13144
* 0 0
= 13146 0
ind 49
mul0 0
law 13149
mp 13147 13148 13150
* 0 6
= 13152 1
+ 48 0
+ 12976 0
= 13155 1
add0 48
law 13157
subst 13156 48 0 1299 13158
mulS 0 1
law 13160
subst 13153 13154 0 13159 13161
intro 13162
gen 13163
mp 13145 13151 13164
mp 50 13141 13165
intro 13166
= 113 25
imp 13168 9990
= 128 8
= 127 5
imp 13170 13171
all 13172
spec 40 17 1299
spec 13173 5 13174
spec 13169 1 13175
= 135 1
= 12017 1
spec 14 5 7590
subst 13178 13 8 13179 1299
subst 13177 42 8 13180 12053
mp 36 13176 13181
intro 13182
gen 13183
gen 13184
gen 13185
mp 47 13167 13186
intro 13187
+ 17 193
= 13189 11955
imp 13190 37
imp 38 13191
all 13192
= 7565 1669
imp 13194 104
ind 38
subst 12719 1669 1 7597 1299
subst 2445 7565 1 13197 11974
intro 13198
mp 13195 13196 13199
= 12012 9
inj 25 8
law 13202
+ 112 6
= 13204 1
subst 13205 11955 9 12958 1299
= 1 13204
addS 17 1
law 13208
refl 13189
law 13210
subst 13207 13189 12012 13209 13211
subst 12015 13189 9 13206 13212
mp 13201 13203 13213
mp 36 1299 13214
intro 13215
intro 13216
gen 13217
mp 13193 13200 13218
gen 13219
gen 13220
mp 41 13188 13221
intro 13222
+ 112 18
= 13224 1
+ 12834 5
= 13226 1
+ 4914 1
+ 17 112
+ 13229 1
= 13230 5662
spec 4861 17 4862
spec 13231 1 13232
= 13226 13
spec 1417 5 1418
refl 19
law 13236
subst 13234 18 4914 13235 13237
subst 13227 13228 31 13233 13238
= 1 13226
+ 12834 1
= 13241 5661
spec 5686 5 5687
spec 13242 1 13243
subst 13240 19 20 13244 13237
subst 13225 19 31 13239 13245
gen 13246
gen 13247
gen 13248
mp 35 13223 13249
intro 13250
+ 17 13
+ 135 17
= 1 13253
spec 5686 1 5687
spec 4860 5 13255
refl 26
law 13257
subst 13254 26 13252 13256 13258
= 13224 113
refl 20
law 13261
subst 13260 8 13 5173 13262
subst 13225 13252 26 13259 13263
subst 13227 20 26 13264 13244
gen 13265
gen 13266
gen 13267
mp 30 13251 13268
intro 13269
+ 18 193
+ 17 11955
= 13271 13272
imp 21 13273
all 13274
+ 8 0
+ 5 1669
= 13276 13277
ind 21
+ 18 0
= 13280 1
= 18 25
= 1 7565
refl 1669
law 13284
subst 13283 1669 1 7597 13285
refl 8
law 13287
subst 13282 1 1669 13286 13288
add0 8
law 13290
subst 13281 8 13277 13289 13291
mp 13278 13279 13292
+ 12834 6
= 13294 1
s 19
s 13226
= 13297 1
s 20
s 13224
= 13300 1
+ 17 9
+ 112 12909
= 13303 113
= 1 11969
subst 13305 11955 9 12958 11985
refl 13302
law 13307
subst 13304 9 11955 13306 13308
= 1 13303
addS 17 8
law 13311
subst 13310 13302 13299 13312 13308
subst 13301 13302 13272 13309 13313
= 13297 193
refl 13296
law 13316
subst 13315 19 20 1299 13317
subst 13298 13299 13272 13314 13318
addS 18 1
law 13320
subst 13295 13296 13272 13319 13321
intro 13322
gen 13323
mp 13275 13293 13324
gen 13325
gen 13326
mp 24 13270 13327
intro 13328
= 11955 7537
imp 14 13330
all 13331
= 1669 2
ind 14
+ 0 5
= 1 13335
refl 2
law 13337
subst 13336 2 1 12739 13338
subst 12717 1 2 13339 7597
mp 13333 13334 13340
= 12909 1
s 13
= 1 7540
spec 11 1 1299
spec 10 5 13345
subst 13344 7537 13343 13346 7609
= 12909 193
refl 9
law 13349
subst 13348 8 13 1299 13350
subst 13342 13343 7537 13347 13351
subst 11970 9 7537 13352 12958
intro 13353
gen 13354
mp 13332 13341 13355
gen 13356
mp 16 13329 13357
intro 13358
+ 6 193
s 11955
= 13360 13361
imp 10 13362
all 13363
+ 193 0
= 13365 7594
ind 10
+ 6 0
= 13368 1
subst 11906 1 1669 13286 11931
add0 193
law 13371
subst 13369 193 7594 13370 13372
mp 13366 13367 13373
+ 168 6
= 13375 1
s 7
s 7543
= 13378 1
s 9
s 12909
= 13381 193
refl 13380
law 13383
subst 13382 9 11955 13306 13384
= 13378 193
refl 13377
law 13387
subst 13386 7 9 1299 13388
subst 13379 13380 13361 13385 13389
addS 6 1
law 13391
subst 13376 13377 13361 13390 13392
intro 13393
gen 13394
mp 13364 13374 13395
gen 13396
mp 12 13359 13397
intro 13398
+ 0 193
= 13400 193
imp 3 13401
all 13402
+ 0 0
= 13404 0
ind 3
add0 0
law 13407
mp 13405 13406 13408
+ 0 6
= 13410 1
s 2
s 13335
= 13413 193
refl 13412
law 13415
subst 13414 2 1 1299 13416
addS 0 1
law 13418
subst 13411 13412 193 13417 13419
intro 13420
gen 13421
mp 13403 13409 13422
mp 4 13399 13423"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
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
    (link Peanis.Theory.pa target part7.rest 3 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((n1 * n1) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (n0 + (Nat.succ 0))) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((n1 * n1) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n1) * (Nat.succ n1))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ (Nat.succ 0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))) + n2)))))))) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = (n0 + (Nat.succ 0))))))))) :=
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
