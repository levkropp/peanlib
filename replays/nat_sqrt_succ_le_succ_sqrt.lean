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
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
s 5
+ 11 2
s 0
* 13 13
= 12 14
imp 15 7
all 16
imp 17 7
imp 18 7
imp 10 19
imp 20 7
v n1
* 22 22
+ 23 2
= 24 4
imp 25 7
all 26
imp 27 7
+ 5 2
s 22
* 30 30
= 29 31
imp 32 7
all 33
imp 34 7
imp 35 7
imp 28 36
imp 37 7
+ 0 2
= 39 30
imp 40 7
all 41
imp 42 7
imp 38 43
imp 21 44
all 45
all 46
all 47"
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
= 5 1
= 25 5
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 1
= 102 17
imp 103 83
all 104
imp 105 83
= 102 5
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
v n4
+ 116 1
= 117 101
imp 118 83
all 119
imp 120 83
* 116 17
+ 122 1
* 101 5
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
s 17
+ 135 1
= 136 6
imp 137 83
all 138
imp 139 83
imp 97 140
all 141
all 142
= 7 5
imp 144 83
all 145
imp 146 83
imp 147 83
all 148
= 1 0
imp 150 83
s 1
= 5 152
imp 153 83
all 154
imp 155 83
imp 151 156
all 157
imp 97 83
= 8 17
imp 160 83
all 161
imp 162 83
imp 159 163
all 164
all 165
imp 93 83
= 136 5
imp 168 83
all 169
imp 170 83
imp 167 171
imp 97 172
all 173
all 174
= 7 17
imp 176 83
all 177
imp 178 83
imp 159 179
all 180
all 181
imp 171 83
imp 183 163
all 184
all 185
* 17 17
+ 187 1
= 188 101
imp 189 83
all 190
imp 191 83
* 5 5
+ 193 1
= 194 101
imp 195 83
all 196
imp 197 83
s 101
+ 199 1
* 6 6
= 200 201
imp 202 83
all 203
imp 204 83
imp 205 83
imp 198 206
imp 207 83
imp 208 97
imp 192 209
all 210
all 211
all 212
s 193
+ 214 1
= 215 201
imp 216 83
all 217
imp 218 83
all 219
= 194 193
imp 221 83
all 222
imp 223 83
imp 219 83
imp 224 225
imp 226 83
all 227
+ 201 1
= 229 201
imp 230 83
all 231
imp 232 83
s 201
+ 234 1
s 6
* 236 236
= 235 237
imp 238 83
all 239
imp 240 83
imp 241 83
imp 233 242
imp 243 83
= 188 201
imp 245 83
all 246
imp 247 83
* 101 101
+ 249 1
* 135 135
= 250 251
imp 252 83
all 253
imp 254 83
= 194 251
imp 256 83
all 257
imp 258 83
s 251
+ 260 1
= 261 201
imp 262 83
all 263
imp 264 83
imp 265 83
imp 259 266
imp 267 83
imp 268 110
imp 255 269
* 199 199
= 188 271
imp 272 83
all 273
imp 274 83
= 194 271
imp 276 83
all 277
imp 278 83
s 271
+ 280 1
= 281 201
imp 282 83
all 283
imp 284 83
imp 285 83
imp 279 286
imp 287 83
imp 288 97
imp 275 289
all 290
* 152 152
hyp
spec 212 292 293
spec 291 5 294
spec 270 152 295
= 188 199
imp 297 83
all 298
imp 299 83
s 116
= 250 301
imp 302 83
all 303
imp 304 83
+ 301 1
= 306 5
imp 307 83
all 308
imp 309 83
= 250 5
imp 311 83
all 312
imp 313 83
imp 310 314
imp 305 315
* 116 116
+ 317 1
= 318 17
imp 319 83
all 320
imp 321 83
= 318 5
imp 323 83
all 324
imp 325 83
imp 97 326
imp 322 327
all 328
spec 114 193 293
spec 329 135 330
spec 316 292 331
s 199
+ 333 1
= 334 251
imp 335 83
all 336
imp 337 83
imp 338 83
imp 300 339
mp 300 293 293
intro 341
intro 342
mp 340 293 343
intro 344
dne 345
mp 300 332 346
mp 205 293 293
intro 348
intro 349
mp 207 293 350
intro 351
dne 352
mp 205 347 353
mp 248 296 354
spec 227 152 293
mp 244 355 356
intro 357
intro 358
gen 359
gen 360
gen 361
intro 362
* 1 1
spec 86 364 293
mp 224 293 365
spec 219 1 293
mp 219 366 367
intro 368
gen 369
mp 228 363 370
intro 371
s 364
+ 1 1
+ 373 374
= 375 292
spec 217 374 293
+ 5 5
+ 214 378
= 379 1
+ 1 364
+ 1 381
+ 51 382
= 1 201
= 201 1
+ 51 1
* 386 386
+ 51 5
* 388 388
= 389 1
+ 386 381
+ 388 1
+ 51 8
= 392 393
all 394
spec 23 51 293
spec 395 1 396
spec 394 381 397
* 51 386
* 1 386
+ 399 400
* 51 388
* 5 388
+ 402 403
= 404 1
+ 386 400
+ 388 403
= 407 392
= 403 1
+ 52 364
* 5 51
+ 411 193
+ 1 193
= 412 413
spec 53 1 293
refl 410
law 416
subst 414 52 1 415 417
* 5 386
+ 411 59
= 419 420
spec 74 1 293
spec 73 51 422
spec 421 1 423
subst 409 410 381 418 424
refl 406
law 426
subst 408 400 381 425 427
+ 1 403
= 404 429
= 402 1
* 51 51
+ 432 55
* 51 5
+ 432 434
= 435 1
+ 51 55
+ 51 434
= 438 386
spec 56 1 293
refl 437
law 441
subst 439 55 1 440 442
+ 1 434
= 435 444
spec 56 51 293
refl 433
law 447
subst 445 432 51 446 448
subst 436 437 386 443 449
= 399 433
* 51 8
+ 434 55
= 452 453
all 454
spec 74 51 293
spec 455 51 456
spec 451 1 457
subst 431 433 386 450 458
refl 401
law 460
subst 430 399 386 459 461
subst 405 406 391 428 462
* 388 1
+ 55 59
= 464 465
all 466
spec 80 51 293
spec 467 1 468
spec 466 386 469
subst 390 401 391 463 470
subst 390 391 383 398 471
* 386 152
* 388 6
= 474 464
= 6 1
+ 1 51
spec 15 1 293
spec 14 51 478
+ 5 51
= 1 480
= 480 1
+ 1 0
s 483
+ 5 0
s 485
= 486 152
add0 1
law 488
refl 484
law 490
subst 487 483 1 489 491
addS 1 0
law 493
subst 482 484 152 492 494
refl 477
law 496
subst 481 477 152 495 497
subst 476 477 386 479 498
refl 473
law 500
subst 475 152 386 499 501
* 1 6
= 201 503
refl 292
law 505
subst 504 152 386 499 506
subst 385 473 387 502 507
subst 385 387 383 472 508
subst 384 292 383 509 506
+ 51 364
+ 511 374
+ 51 193
+ 513 378
= 514 1
+ 364 374
+ 51 516
+ 193 378
+ 51 518
= 519 386
= 518 1
+ 364 1
+ 1 522
+ 193 5
+ 5 524
= 525 8
= 194 413
spec 15 364 293
spec 527 1 528
refl 523
law 530
subst 526 522 381 529 531
+ 193 8
+ 5 194
= 533 534
+ 187 8
+ 5 188
= 536 537
all 538
spec 34 364 293
spec 539 1 540
spec 535 1 541
subst 521 523 382 532 542
refl 517
law 544
subst 520 516 382 543 545
+ 513 1
+ 51 194
= 547 548
spec 395 364 396
spec 549 374 550
subst 515 517 383 546 551
+ 1 378
= 379 553
= 214 1
+ 364 51
spec 527 51 528
+ 193 51
= 1 558
= 558 1
+ 364 0
s 561
+ 193 0
s 563
= 564 152
add0 364
law 566
refl 562
law 568
subst 565 561 364 567 569
addS 364 0
law 571
subst 560 562 373 570 572
refl 556
law 574
subst 559 556 373 573 575
subst 555 556 511 557 576
refl 375
law 578
subst 554 373 511 577 579
subst 380 512 383 552 580
subst 380 383 292 510 581
mp 376 377 582
intro 583
gen 584
mp 220 372 585
intro 586
imp 179 83
spec 185 1 293
spec 184 5 589
= 200 101
imp 591 83
all 592
imp 593 83
spec 148 17 293
= 229 101
imp 596 83
all 597
imp 598 83
= 306 251
imp 600 83
all 601
imp 602 83
+ 251 1
= 604 5
imp 605 83
all 606
imp 607 83
imp 608 310
imp 603 609
v n5
s 611
+ 612 1
= 613 17
imp 614 83
all 615
imp 616 83
= 613 5
imp 618 83
all 619
imp 620 83
imp 97 621
imp 617 622
all 623
spec 114 135 293
spec 624 292 625
spec 610 17 626
mp 205 627 353
= 229 187
imp 629 83
all 630
imp 631 83
= 604 249
imp 633 83
all 634
imp 635 83
imp 314 608
imp 636 637
+ 271 1
= 639 17
imp 640 83
all 641
imp 642 83
= 639 5
imp 644 83
all 645
imp 646 83
imp 97 647
imp 643 648
all 649
spec 114 292 293
spec 650 193 651
spec 638 17 652
= 136 101
imp 654 83
all 655
imp 656 83
= 604 124
imp 658 83
all 659
imp 660 83
imp 171 661
imp 657 662
= 200 116
imp 664 83
all 665
imp 666 83
* 199 17
+ 668 1
* 116 5
= 669 670
imp 671 83
all 672
imp 673 83
imp 97 674
imp 667 675
all 676
= 306 101
imp 678 83
all 679
imp 680 83
* 301 17
+ 682 1
= 683 124
imp 684 83
all 685
imp 686 83
imp 97 687
imp 681 688
all 689
all 690
spec 133 152 293
spec 691 5 692
spec 677 152 693
spec 663 5 694
mp 179 695 293
mp 179 696 293
mp 632 653 697
mp 192 698 293
mp 599 628 699
mp 594 595 700
intro 701
mp 588 590 702
intro 703
intro 704
gen 705
gen 706
gen 707
mp 213 587 708
intro 709
imp 163 83
spec 181 1 293
spec 180 5 712
mp 711 713 293
mp 171 293 714
intro 715
dne 716
intro 717
gen 718
gen 719
mp 186 710 720
intro 721
= 1 5
imp 723 83
spec 174 1 293
spec 173 5 725
imp 110 83
= 8 101
imp 728 83
all 729
imp 730 83
imp 727 731
spec 165 5 293
spec 732 1 733
mp 159 734 293
mp 163 726 735
= 17 1
imp 737 110
spec 99 5 293
spec 738 1 739
refl 1
law 741
subst 723 1 5 293 742
mp 93 740 743
mp 97 293 744
intro 745
mp 724 736 746
intro 747
gen 748
gen 749
mp 182 722 750
intro 751
= 200 17
imp 753 83
all 754
imp 755 83
spec 157 1 293
mp 151 757 293
spec 679 1 293
+ 301 5
= 760 1
+ 101 5
= 1 101
+ 116 17
= 1 764
refl 762
law 766
subst 765 762 17 293 767
refl 17
law 769
subst 763 17 762 768 770
= 760 117
= 1 17
refl 5
law 774
subst 773 5 152 293 775
+ 1 101
+ 51 777
+ 101 152
+ 116 6
= 1 780
= 780 1
+ 101 386
+ 116 388
= 784 1
+ 51 102
+ 116 5
+ 51 787
= 788 386
+ 1 116
= 117 790
spec 15 101 293
spec 791 1 792
refl 786
law 794
subst 789 102 777 793 795
+ 116 386
+ 51 117
= 797 798
+ 611 8
+ 611 1
+ 5 801
= 800 802
all 803
spec 34 101 293
spec 804 51 805
spec 799 1 806
subst 785 786 778 796 807
= 780 117
refl 779
law 810
subst 809 152 386 499 811
subst 782 783 778 808 812
subst 781 779 778 813 811
+ 51 101
+ 815 1
+ 51 116
+ 817 5
= 818 1
+ 817 1
= 820 798
spec 395 101 396
spec 821 1 822
subst 819 786 778 796 823
= 760 13
= 301 1
+ 101 51
spec 791 51 792
+ 116 51
= 1 829
= 829 1
+ 101 0
s 832
+ 116 0
s 834
= 835 152
add0 101
law 837
refl 833
law 839
subst 836 832 101 838 840
addS 101 0
law 842
subst 831 833 199 841 843
refl 827
law 845
subst 830 827 199 844 846
subst 826 827 815 828 847
refl 200
law 849
subst 825 199 815 848 850
subst 761 816 778 824 851
subst 761 778 779 814 852
subst 772 152 5 776 853
subst 761 762 17 771 854
mp 753 759 855
intro 856
mp 681 293 857
intro 858
gen 859
mp 155 758 860
intro 861
dne 862
mp 756 293 863
intro 864
= 101 1
= 101 102
subst 723 1 0 293 742
= 1 832
+ 17 0
add0 17
law 871
refl 870
law 873
subst 869 870 17 872 874
subst 867 0 1 868 875
subst 866 25 5 293 876
mp 37 293 877
intro 878
dne 879
mp 756 293 880
intro 881
mp 151 865 882
intro 883
dne 884
mp 756 293 885
intro 886
gen 887
mp 96 293 888
intro 889
dne 890
intro 891
intro 892
gen 893
gen 894
mp 175 752 895
intro 896
= 8 135
imp 898 83
all 899
imp 900 83
imp 183 901
all 902
imp 165 903
all 904
imp 91 83
= 8 0
imp 907 83
all 908
imp 909 83
imp 906 910
all 911
ind 165
spec 91 1 293
mp 91 293 914
intro 915
dne 916
intro 917
gen 918
mp 912 913 919
= 25 199
imp 921 83
all 922
imp 923 83
= 8 301
imp 925 83
all 926
imp 927 83
spec 142 1 293
spec 141 17 929
= 117 5
imp 931 83
all 932
imp 933 83
imp 934 83
= 8 116
imp 936 83
all 937
imp 938 83
imp 935 939
spec 940 1 293
= 306 6
imp 942 83
all 943
imp 944 83
imp 934 945
spec 142 17 293
spec 946 1 947
mp 110 948 293
subst 310 152 5 776 949
mp 756 293 950
intro 951
mp 727 941 952
mp 731 930 953
subst 928 152 5 776 954
mp 924 293 955
intro 956
gen 957
mp 155 758 958
intro 959
dne 960
mp 901 293 961
intro 962
= 8 199
imp 964 83
all 965
imp 966 83
spec 91 6 293
subst 967 0 1 868 968
mp 901 293 969
intro 970
mp 151 963 971
intro 972
dne 973
intro 974
gen 975
intro 976
gen 977
mp 905 920 978
mp 166 897 979
intro 980
= 152 0
imp 982 83
= 6 152
imp 984 83
all 985
imp 986 83
imp 983 987
imp 157 988
all 989
= 0 0
imp 991 83
= 0 152
imp 993 83
all 994
imp 995 83
imp 992 996
ind 157
refl 0
law 999
mp 991 293 1000
intro 1001
dne 1002
intro 1003
mp 997 998 1004
= 152 152
spec 985 1 293
refl 152
law 1008
mp 1006 1007 1009
intro 1010
intro 1011
intro 1012
gen 1013
mp 990 1005 1014
mp 158 981 1015
intro 1016
nz 1
law 1018
+ 5 152
= 1020 485
+ 1 6
= 1022 483
= 6 0
imp 1023 1024
+ 1 135
= 1026 13
= 135 5
imp 1027 1028
all 1029
spec 46 152 293
spec 1030 0 1031
spec 1025 5 1032
+ 17 6
= 1034 1
+ 135 5
= 1036 1
= 1 870
add0 5
law 1039
refl 485
law 1041
subst 1038 485 5 1040 1042
subst 1037 5 485 1043 293
+ 51 13
= 1 1036
+ 51 17
+ 1047 5
= 1048 1
+ 51 18
= 1050 386
= 25 42
spec 15 5 293
spec 1052 1 1053
refl 393
law 1055
subst 1051 8 13 1054 1056
+ 1047 1
+ 51 25
= 1058 1059
spec 395 5 396
spec 1060 1 1061
subst 1049 393 1045 1057 1062
= 1036 13
= 135 1
spec 1052 51 1053
+ 17 51
= 1 1067
= 1067 1
s 870
= 1070 152
refl 486
law 1072
subst 1071 485 5 1040 1073
addS 5 0
law 1075
subst 1069 486 6 1074 1076
refl 480
law 1078
subst 1068 480 6 1077 1079
subst 1065 480 388 1066 1080
refl 7
law 1082
subst 1064 6 388 1081 1083
subst 1037 392 1045 1063 1084
subst 1046 7 1045 1085 1083
+ 5 386
+ 17 388
= 1088 1
+ 17 386
= 1090 1059
+ 101 8
+ 5 102
= 1092 1093
all 1094
spec 34 5 293
spec 1095 51 1096
spec 1091 1 1097
subst 1089 393 1045 1057 1098
= 1034 25
refl 1020
law 1101
subst 1100 152 386 499 1102
subst 1035 1087 1045 1099 1103
subst 1035 1045 7 1086 1104
subst 1035 7 485 1044 1105
mp 1021 1033 1106
mp 982 1019 1107
mp 83 293 1108
intro 1109
gen 1110
mp 146 293 1111
intro 1112
dne 1113
intro 1114
gen 1115
mp 149 1017 1116
intro 1117
= 200 135
imp 1119 83
all 1120
imp 1121 83
spec 1120 1 293
+ 199 5
= 1124 152
= 1 762
refl 25
law 1127
subst 1126 25 5 293 1128
subst 773 5 25 1129 775
= 1124 1
+ 51 42
s 25
s 762
= 1 1134
= 1134 1
+ 42 51
+ 5 101
+ 1138 51
= 1139 1
+ 1 1047
= 1087 393
spec 34 1 293
spec 33 51 1143
spec 1142 17 1144
+ 1 1067
+ 5 827
= 1147 8
= 102 777
spec 15 17 293
spec 1149 51 1150
refl 1146
law 1152
subst 1148 1067 1047 1151 1153
+ 1138 1
= 1155 1093
spec 23 1 293
spec 22 17 1157
spec 1156 51 1158
subst 1140 1146 1141 1154 1159
subst 1140 1141 1132 1145 1160
s 42
= 1 1139
+ 42 0
s 1164
+ 1138 0
s 1166
= 1167 152
add0 42
law 1169
refl 1165
law 1171
subst 1168 1164 42 1170 1172
addS 42 0
law 1174
subst 1140 1165 1162 1173 1175
refl 1137
law 1177
subst 1163 1137 1162 1176 1178
= 1134 152
spec 1149 1 1150
refl 1133
law 1182
subst 1180 25 42 1181 1183
subst 1136 1162 1137 1179 1184
subst 1136 1137 1132 1161 1185
subst 1135 1133 1132 1186 1183
+ 815 5
= 1188 1
+ 51 762
= 1190 386
refl 1059
law 1192
subst 1191 25 42 1181 1193
= 816 786
spec 395 17 396
spec 1195 1 1196
subst 1189 1059 1132 1194 1197
= 1124 13
= 199 1
= 1 827
= 827 1
= 833 152
refl 1070
law 1204
subst 1203 870 17 872 1205
addS 17 0
law 1207
subst 1202 1070 135 1206 1208
refl 1067
law 1210
subst 1201 1067 135 1209 1211
subst 1200 1067 1047 1151 1212
refl 136
law 1214
subst 1199 135 1047 1213 1215
subst 1131 1058 1132 1198 1216
subst 1131 1132 1133 1187 1217
subst 1125 25 5 1130 1218
mp 137 1123 1219
intro 1220
mp 1122 293 1221
intro 1222
gen 1223
mp 96 293 1224
intro 1225
dne 1226
intro 1227
gen 1228
gen 1229
mp 143 1118 1230
intro 1231
* 611 101
+ 1233 1
= 1234 122
imp 1235 83
all 1236
imp 1237 83
v n6
* 1239 116
+ 1240 1
= 1241 1233
imp 1242 83
all 1243
imp 1244 83
* 5 101
* 116 1
+ 1246 1247
+ 1233 1248
= 1249 122
spec 1243 1248 293
* 17 116
+ 1252 64
+ 1240 1253
* 1 101
= 1254 1255
+ 611 5
= 1 611
+ 1239 17
= 1 1259
refl 1257
law 1261
subst 1260 1257 116 293 1262
refl 116
law 1264
subst 1258 116 1257 1263 1265
* 1259 5
+ 1252 1267
+ 1240 1268
* 1259 1
= 1269 1270
= 1 787
refl 102
law 1273
subst 1272 102 17 293 1274
subst 763 17 102 1275 770
= 1269 1
* 1 611
* 101 611
+ 1246 1279
+ 1278 1280
+ 64 1281
* 1257 102
* 1259 787
= 1 1284
= 1284 1
+ 5 611
* 1287 777
+ 17 1239
+ 5 116
* 1289 1290
= 1291 1
+ 64 1246
+ 1278 1279
+ 1293 1294
* 5 17
+ 1296 1252
* 5 1239
* 116 1239
+ 1298 1299
+ 1297 1300
= 1301 1
+ 1246 1294
+ 64 1303
+ 1252 1300
+ 1296 1305
+ 1296 1
= 1306 1307
+ 1298 1
+ 1252 1309
+ 1252 1
+ 1298 1311
= 1310 1312
+ 1279 8
+ 1279 1
+ 5 1315
= 1314 1316
all 1317
spec 34 1246 293
spec 1318 1278 1319
spec 1313 1279 1320
refl 1304
law 1322
subst 1308 1303 1281 1321 1323
+ 1297 1
+ 1296 1311
= 1325 1326
* 17 101
+ 1328 5
+ 1329 1
+ 1328 8
= 1330 1331
all 1332
spec 23 64 293
spec 1333 1246 1334
spec 1327 1294 1335
subst 1302 1304 1282 1324 1336
* 5 777
* 611 777
+ 1338 1339
* 17 1290
* 1239 1290
+ 1341 1342
= 1343 1
+ 1293 1339
+ 1297 1342
= 1346 1325
= 1342 1
* 611 1
+ 1349 1233
* 1239 5
+ 1351 1240
= 1352 1
+ 1278 1233
+ 1298 1240
= 1355 1309
* 1239 1
* 1 1239
= 1357 1358
spec 66 611 293
spec 1359 101 1360
refl 1354
law 1362
subst 1356 1233 1279 1361 1363
+ 1 1240
= 1352 1365
spec 1359 1 1360
refl 1350
law 1368
subst 1366 1349 1278 1367 1369
subst 1353 1354 1294 1364 1370
* 1239 8
+ 1351 1357
= 1372 1373
v n7
* 1375 8
* 1375 5
* 1375 1
+ 1377 1378
= 1376 1379
all 1380
spec 74 611 293
spec 1381 1 1382
spec 1374 101 1383
subst 1348 1350 1294 1371 1384
refl 1345
law 1386
subst 1347 1339 1294 1385 1387
+ 1 1342
= 1343 1389
= 1341 1
+ 59 1246
+ 69 1252
+ 1 1252
= 1393 1394
* 1 17
= 70 1396
spec 66 5 293
spec 1397 1 1398
refl 1392
law 1400
subst 1395 59 64 1399 1401
* 101 8
* 101 1
+ 124 1404
= 1403 1405
all 1406
spec 74 5 293
spec 1407 1 1408
spec 72 101 1409
subst 1391 1392 1293 1402 1410
refl 1340
law 1412
subst 1390 1338 1293 1411 1413
subst 1344 1345 1295 1388 1414
* 1289 1
+ 70 1357
= 1416 1417
* 762 1
+ 1404 59
= 1419 1420
all 1421
spec 80 5 293
spec 1422 611 1423
spec 1418 777 1424
subst 1292 1340 1295 1415 1425
subst 1292 1295 1282 1337 1426
* 1287 102
* 1289 787
= 1429 1416
refl 1428
law 1431
subst 1430 102 777 793 1432
* 1 787
= 1284 1434
+ 1239 1
+ 1 1239
= 1436 1437
spec 15 611 293
spec 1438 5 1439
refl 1283
law 1441
subst 1435 1257 1287 1440 1442
subst 1286 1428 1288 1433 1443
subst 1286 1288 1282 1427 1444
subst 1285 1283 1282 1445 1442
+ 1278 1246
+ 64 1447
+ 1279 1448
+ 1298 1252
+ 1296 1450
+ 1299 1451
= 1452 1
+ 1279 1447
+ 64 1454
+ 1299 1450
+ 1296 1456
= 1457 1307
= 1456 1
+ 1279 1246
+ 1278 1460
+ 1299 1252
+ 1298 1462
= 1463 1309
+ 1299 1
+ 1 1299
= 1465 1466
spec 15 1279 293
spec 1467 1246 1468
refl 1461
law 1470
subst 1464 1460 1280 1469 1471
+ 1299 1309
+ 1298 1465
= 1473 1474
* 611 1375
+ 1476 8
+ 1476 1
+ 5 1478
= 1477 1479
all 1480
spec 34 1279 293
spec 1481 1278 1482
spec 1475 1246 1483
subst 1459 1461 1281 1472 1484
refl 1455
law 1486
subst 1458 1454 1281 1485 1487
+ 1299 1307
+ 1296 1465
= 1489 1490
spec 1481 64 1482
spec 1491 1447 1492
subst 1453 1455 1282 1488 1493
* 1257 1
+ 1246 1495
+ 1279 1496
+ 1299 1268
= 1498 1465
= 1268 1
+ 64 1278
+ 1246 1501
+ 1296 1298
+ 1252 1503
= 1504 1
+ 1246 1278
+ 64 1506
+ 1252 1298
+ 1296 1508
= 1509 1307
= 1311 1394
spec 15 1246 293
spec 1511 1278 1512
refl 1507
law 1514
subst 1510 1506 1447 1513 1515
+ 1252 1307
= 1517 1326
spec 1318 64 1319
spec 1518 1278 1519
subst 1505 1507 1448 1516 1520
= 1268 1311
= 1267 1
* 1287 1
* 1289 5
= 1525 1
+ 59 1349
+ 69 1351
= 1528 1
+ 64 1349
+ 1296 1351
= 1531 1307
refl 1530
law 1533
subst 1532 1349 1278 1367 1534
+ 1 1351
= 1528 1536
refl 1527
law 1538
subst 1537 59 64 1399 1539
subst 1529 1530 1501 1535 1540
spec 1418 1 1424
subst 1526 1527 1501 1541 1542
= 1267 64
refl 1495
law 1545
subst 1544 1257 1287 1440 1546
subst 1523 1524 1501 1543 1547
refl 1496
law 1549
subst 1522 1495 1501 1548 1550
subst 1500 1502 1448 1521 1551
refl 1497
law 1553
subst 1499 1496 1448 1552 1554
+ 1 1268
= 1269 1556
+ 1233 1496
refl 1558
law 1559
subst 1557 1233 1279 1361 1560
subst 1277 1497 1449 1555 1561
subst 1277 1449 1282 1494 1562
subst 1277 1282 1283 1446 1563
subst 1271 102 17 1276 1564
subst 1256 1257 116 1266 1565
mp 1250 1251 1566
intro 1567
mp 1245 293 1568
intro 1569
gen 1570
mp 105 293 1571
intro 1572
dne 1573
mp 1238 293 1574
intro 1575
gen 1576
mp 120 293 1577
intro 1578
dne 1579
intro 1580
intro 1581
gen 1582
gen 1583
gen 1584
gen 1585
mp 134 1232 1586
intro 1587
= 117 17
imp 1589 83
all 1590
imp 1591 83
= 801 101
imp 1593 83
all 1594
imp 1595 83
+ 116 8
= 1597 17
spec 1594 8 293
+ 611 18
= 1600 1
= 1600 13
= 1 116
+ 611 17
= 1 1604
refl 787
law 1606
subst 1605 787 101 293 1607
refl 101
law 1609
subst 1603 101 787 1608 1610
+ 1 1290
+ 787 1
+ 1604 5
= 1 1614
= 1614 1
+ 1290 1
+ 17 611
+ 1618 5
= 1619 1
+ 5 790
spec 1095 1 1096
spec 32 116 1622
+ 5 117
+ 17 1257
= 1625 25
+ 1 611
= 801 1627
spec 15 116 293
spec 1628 1 1629
refl 1624
law 1631
subst 1626 117 790 1630 1632
+ 1618 1
+ 17 801
= 1634 1635
+ 762 1
= 1637 1092
all 1638
spec 23 5 293
spec 1639 116 1640
spec 1636 1 1641
subst 1620 1624 1621 1633 1642
subst 1620 1621 1612 1623 1643
= 1614 13
spec 1628 5 1629
refl 1613
law 1647
subst 1645 787 1290 1646 1648
subst 1616 1617 1612 1644 1649
subst 1615 1613 1612 1650 1648
+ 116 13
+ 5 17
+ 611 1653
= 1654 1
+ 1 787
+ 5 1604
= 1657 8
refl 1656
law 1659
subst 1658 787 1290 1646 1660
+ 1239 8
+ 5 1436
= 1662 1663
all 1664
spec 34 116 293
spec 1665 1 1666
spec 803 5 1667
subst 1655 1656 1612 1661 1668
= 1600 801
refl 1597
law 1671
subst 1670 8 13 1054 1672
subst 1601 1652 1612 1669 1673
subst 1601 1612 1613 1651 1674
subst 1602 787 101 1611 1675
subst 1601 102 17 1276 1676
mp 1598 1599 1677
intro 1678
mp 1596 293 1679
intro 1680
gen 1681
mp 105 293 1682
intro 1683
dne 1684
mp 1592 293 1685
intro 1686
gen 1687
mp 105 293 1688
intro 1689
dne 1690
intro 1691
intro 1692
gen 1693
gen 1694
gen 1695
mp 115 1588 1696
intro 1697
= 485 1
spec 95 0 293
= 870 1
subst 1701 5 1 293 1040
mp 1699 1700 1702
intro 1703
intro 1704
gen 1705
gen 1706
mp 100 1698 1707
intro 1708
spec 89 1 293
spec 3 1 293
mp 3 1710 1711
intro 1712
gen 1713
mp 92 1709 1714
intro 1715
= 483 1
spec 84 0 293
mp 1717 1718 489
intro 1719
gen 1720
mp 87 1716 1721
intro 1722
+ 101 17
* 1724 5
= 1725 1
* 1 18
* 5 1724
= 1728 1
+ 1396 64
+ 1246 1296
= 1731 1
+ 70 64
+ 124 1296
+ 124 1
= 1734 1735
spec 66 1 293
spec 65 5 1737
refl 1733
law 1739
subst 1736 64 59 1738 1740
+ 1 1296
= 1731 1742
spec 65 17 1737
refl 1730
law 1745
subst 1743 1396 70 1744 1746
subst 1732 1733 77 1741 1747
* 5 102
+ 1246 59
= 1749 1750
spec 73 17 422
spec 1751 5 1752
subst 1729 1730 77 1748 1753
* 1724 1
* 1 1724
= 1755 1756
spec 66 18 293
spec 1757 1 1758
subst 1726 1727 77 1754 1759
gen 1760
gen 1761
gen 1762
mp 81 1723 1763
intro 1764
* 17 1020
* 17 152
+ 69 1767
= 1766 1768
imp 72 1769
all 1770
* 5 483
* 5 0
+ 59 1773
= 1772 1774
ind 72
* 17 485
= 1777 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 1781 1782
* 17 0
= 1 1784
mul0 5
law 1786
refl 1773
law 1788
subst 1785 1773 0 1787 1789
refl 1780
law 1791
subst 1783 0 1773 1790 1792
= 1 1781
add0 59
law 1795
subst 1794 1780 59 1796 1792
subst 1779 1780 1774 1793 1797
= 1777 70
refl 1772
law 1800
subst 1799 483 1 489 1801
subst 1778 59 1774 1798 1802
mp 1775 1776 1803
* 101 1034
= 1805 1
* 17 9
s 18
* 101 1808
= 1809 1
+ 68 17
* 101 18
+ 1812 101
= 1813 1
+ 71 17
* 101 17
+ 1816 124
+ 1817 101
= 1818 1
+ 70 17
+ 69 1820
+ 124 101
+ 1816 1822
+ 1816 1
= 1823 1824
* 101 6
= 1 1826
mulS 17 1
law 1828
refl 1767
law 1830
subst 1827 1767 1820 1829 1831
refl 1821
law 1833
subst 1825 1820 1767 1832 1834
+ 1817 1
+ 1816 1735
= 1836 1837
* 116 101
+ 1839 5
+ 1840 1
+ 1839 8
= 1841 1842
all 1843
spec 23 69 293
spec 1844 70 1845
spec 1838 17 1846
subst 1819 1821 1768 1835 1847
= 1813 777
refl 1811
law 1850
subst 1849 68 71 293 1851
subst 1814 1815 1768 1848 1852
mulS 17 8
law 1854
subst 1810 1811 1768 1853 1855
= 1805 1404
addS 5 1
law 1858
refl 1766
law 1860
subst 1857 1020 9 1859 1861
subst 1806 1807 1768 1856 1862
intro 1863
gen 1864
mp 1771 1804 1865
gen 1866
gen 1867
mp 75 1765 1868
intro 1869
* 5 152
* 152 5
= 1871 1872
imp 65 1873
all 1874
* 1 0
= 1876 48
ind 65
= 1773 1
* 0 5
= 1 1880
spec 49 1 293
refl 48
law 1883
subst 1881 48 0 1882 1884
mul0 1
law 1886
subst 1879 0 48 1885 1887
mp 1877 1878 1888
* 17 6
= 1890 1
+ 59 5
+ 69 17
= 1893 1
+ 64 5
* 6 17
= 1 1896
spec 62 1 293
spec 61 5 1898
refl 1872
law 1900
subst 1897 1872 1895 1899 1901
= 1893 42
refl 1892
law 1904
subst 1903 59 64 293 1905
subst 1894 1895 1872 1902 1906
mulS 5 1
law 1908
subst 1891 1892 1872 1907 1909
intro 1910
gen 1911
mp 1875 1889 1912
gen 1913
mp 67 1870 1914
intro 1915
* 6 152
+ 1871 152
= 1917 1918
imp 61 1919
all 1920
* 152 0
+ 1876 0
= 1922 1923
ind 61
* 6 0
= 1926 1
= 0 1
+ 1773 0
= 1 1929
add0 1876
law 1931
refl 1923
law 1933
subst 1930 1923 1876 1932 1934
= 1 1773
refl 1876
law 1937
subst 1936 1876 0 1887 1938
subst 1928 1876 1923 1935 1939
mul0 152
law 1941
subst 1927 0 1923 1940 1942
mp 1924 1925 1943
* 135 6
= 1945 1
+ 58 6
* 135 5
+ 1948 135
= 1949 1
+ 60 6
+ 69 5
+ 1952 135
= 1953 1
+ 60 5
s 1955
+ 1952 17
s 1957
= 1958 1
+ 1892 1
s 1960
+ 1893 5
s 1962
= 1963 1
+ 1892 152
+ 1893 6
= 1966 1022
= 1 1890
refl 1871
law 1969
subst 1968 1871 1892 1909 1970
refl 1965
law 1972
subst 1967 1892 1871 1971 1973
= 1 1966
addS 1892 1
law 1976
subst 1975 1965 1961 1977 1973
subst 1964 1965 1918 1974 1978
= 1958 152
+ 1952 1
+ 1782 5
= 1981 1982
+ 1816 5
+ 1984 1
+ 1824 5
= 1985 1986
all 1987
spec 29 59 293
spec 1988 1 1989
spec 1983 5 1990
refl 1956
law 1992
subst 1980 1955 1960 1991 1993
subst 1959 1961 1918 1979 1994
addS 60 5
law 1996
subst 1954 1956 1918 1995 1997
= 1949 1026
refl 1947
law 2000
subst 1999 58 60 293 2001
subst 1950 1951 1918 1998 2002
mulS 6 1
law 2004
subst 1946 1947 1918 2003 2005
intro 2006
gen 2007
mp 1921 1944 2008
gen 2009
mp 63 1916 2010
intro 2011
* 51 152
= 2013 152
imp 56 2014
all 2015
* 51 0
= 2017 0
ind 56
mul0 51
law 2020
mp 2018 2019 2021
* 51 6
= 2023 1
+ 55 51
+ 434 51
= 2026 1
+ 55 0
s 2028
+ 434 0
s 2030
= 2031 1
s 55
s 434
= 2034 152
refl 2033
law 2036
subst 2035 55 1 293 2037
= 2031 152
add0 55
law 2040
refl 2029
law 2042
subst 2039 2028 55 2041 2043
subst 2032 2033 152 2038 2044
addS 55 0
law 2046
subst 2027 2029 152 2045 2047
mulS 51 1
law 2049
subst 2024 2025 152 2048 2050
intro 2051
gen 2052
mp 2016 2022 2053
mp 57 2012 2054
intro 2055
= 411 1
+ 1876 1
+ 1773 5
= 2059 1
= 2059 13
refl 2058
law 2062
subst 2061 1876 0 1887 2063
subst 2060 2 1 1711 2064
mulS 1 0
law 2066
subst 2057 2058 1 2065 2067
gen 2068
mp 54 2056 2069
intro 2070
* 0 152
= 2072 0
imp 49 2073
all 2074
* 0 0
= 2076 0
ind 49
mul0 0
law 2079
mp 2077 2078 2080
* 0 6
= 2082 1
+ 48 0
+ 1880 0
= 2085 1
add0 48
law 2087
subst 2086 48 0 293 2088
mulS 0 1
law 2090
subst 2083 2084 0 2089 2091
intro 2092
gen 2093
mp 2075 2081 2094
mp 50 2071 2095
intro 2096
= 102 25
= 101 17
imp 2098 2099
= 117 8
= 116 5
imp 2101 2102
all 2103
spec 40 17 293
spec 2104 5 2105
spec 2100 1 2106
= 762 1
= 1138 1
spec 14 5 478
subst 2109 13 8 2110 293
subst 2108 42 8 2111 1181
mp 36 2107 2112
intro 2113
gen 2114
gen 2115
gen 2116
mp 47 2097 2117
intro 2118
+ 17 152
= 2120 1020
imp 2121 37
imp 38 2122
all 2123
= 485 483
imp 2125 93
ind 38
subst 1701 483 1 489 293
subst 737 485 1 2128 1043
intro 2129
mp 2126 2127 2130
= 1133 9
inj 25 8
law 2133
+ 101 6
= 2135 1
subst 2136 1020 9 1859 293
= 1 2135
addS 17 1
law 2139
refl 2120
law 2141
subst 2138 2120 1133 2140 2142
subst 1136 2120 9 2137 2143
mp 2132 2134 2144
mp 36 293 2145
intro 2146
intro 2147
gen 2148
mp 2124 2131 2149
gen 2150
gen 2151
mp 41 2119 2152
intro 2153
+ 101 18
= 2155 1
+ 1724 5
= 2157 1
+ 1653 1
+ 17 101
+ 2160 1
+ 17 102
= 2161 2162
spec 1639 17 1640
spec 2163 1 2164
= 2157 13
spec 1149 5 1150
refl 19
law 2168
subst 2166 18 1653 2167 2169
subst 2158 2159 31 2165 2170
= 1 2157
+ 1724 1
+ 101 25
= 2173 2174
= 1613 1597
all 2176
spec 23 17 293
spec 2177 5 2178
spec 2175 1 2179
subst 2172 19 20 2180 2169
subst 2156 19 31 2171 2181
gen 2182
gen 2183
gen 2184
mp 35 2154 2185
intro 2186
+ 17 13
+ 762 17
= 1 2189
spec 2177 1 2178
spec 1638 5 2191
refl 26
law 2193
subst 2190 26 2188 2192 2194
= 2155 102
refl 20
law 2197
subst 2196 8 13 1054 2198
subst 2156 2188 26 2195 2199
subst 2158 20 26 2200 2180
gen 2201
gen 2202
gen 2203
mp 30 2187 2204
intro 2205
+ 18 152
+ 17 1020
= 2207 2208
imp 21 2209
all 2210
+ 8 0
+ 5 483
= 2212 2213
ind 21
+ 18 0
= 2216 1
= 18 25
= 1 485
refl 483
law 2220
subst 2219 483 1 489 2221
refl 8
law 2223
subst 2218 1 483 2222 2224
add0 8
law 2226
subst 2217 8 2213 2225 2227
mp 2214 2215 2228
+ 1724 6
= 2230 1
s 19
s 2157
= 2233 1
s 20
s 2155
= 2236 1
+ 17 9
+ 101 1808
= 2239 102
= 1 1034
subst 2241 1020 9 1859 1102
refl 2238
law 2243
subst 2240 9 1020 2242 2244
= 1 2239
addS 17 8
law 2247
subst 2246 2238 2235 2248 2244
subst 2237 2238 2208 2245 2249
= 2233 152
refl 2232
law 2252
subst 2251 19 20 293 2253
subst 2234 2235 2208 2250 2254
addS 18 1
law 2256
subst 2231 2232 2208 2255 2257
intro 2258
gen 2259
mp 2211 2229 2260
gen 2261
gen 2262
mp 24 2206 2263
intro 2264
+ 152 5
= 1020 2266
imp 14 2267
all 2268
= 483 2
ind 14
+ 0 5
= 1 2272
refl 2
law 2274
subst 2273 2 1 1711 2275
subst 1699 1 2 2276 489
mp 2270 2271 2277
= 1808 1
s 13
+ 6 17
= 1 2281
spec 11 1 293
spec 10 5 2283
refl 2266
law 2285
subst 2282 2266 2280 2284 2286
= 1808 152
refl 9
law 2289
subst 2288 8 13 293 2290
subst 2279 2280 2266 2287 2291
subst 1035 9 2266 2292 1859
intro 2293
gen 2294
mp 2269 2278 2295
gen 2296
mp 16 2265 2297
intro 2298
+ 6 152
s 1020
= 2300 2301
imp 10 2302
all 2303
+ 152 0
= 2305 484
ind 10
+ 6 0
= 2308 1
subst 984 1 483 2222 1009
add0 152
law 2311
subst 2309 152 484 2310 2312
mp 2306 2307 2313
+ 135 6
= 2315 1
s 7
s 1036
= 2318 1
s 9
s 1808
= 2321 152
refl 2320
law 2323
subst 2322 9 1020 2242 2324
= 2318 152
refl 2317
law 2327
subst 2326 7 9 293 2328
subst 2319 2320 2301 2325 2329
addS 6 1
law 2331
subst 2316 2317 2301 2330 2332
intro 2333
gen 2334
mp 2304 2314 2335
gen 2336
mp 12 2299 2337
intro 2338
+ 0 152
= 2340 152
imp 3 2341
all 2342
+ 0 0
= 2344 0
ind 3
add0 0
law 2347
mp 2345 2346 2348
+ 0 6
= 2350 1
s 2
s 2272
= 2353 152
refl 2352
law 2355
subst 2354 2 1 293 2356
addS 0 1
law 2358
subst 2351 2352 152 2357 2359
intro 2360
gen 2361
mp 2343 2349 2362
mp 4 2339 2363"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 7 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((n1 * n1) + n3) = (Nat.succ n0)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ n0)) + n3) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, ((((n2 * n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = (Nat.succ n2)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((n1 * n1) + n3) = (Nat.succ n0))) ∧ (∃ n3 : Nat, (((Nat.succ (Nat.succ n0)) + n3) = ((Nat.succ n1) * (Nat.succ n1))))) → (((∃ n3 : Nat, (((n2 * n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = ((Nat.succ n2) * (Nat.succ n2))))) → (∃ n3 : Nat, ((n1 + n3) = (Nat.succ n2)))))))) :=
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
