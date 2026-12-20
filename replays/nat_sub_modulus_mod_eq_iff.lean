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
  peanis_table% "v n3
v n0
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n4
+ 9 1
= 10 0
imp 11 5
all 12
imp 13 5
imp 14 4
= 2 9
imp 16 5
all 17
imp 18 5
z
= 1 20
imp 19 21
imp 22 5
imp 15 23
imp 24 5
v n5
v n1
* 26 27
+ 3 28
* 26 1
+ 0 30
= 29 31
imp 32 5
all 33
imp 34 5
imp 35 5
all 36
imp 37 5
imp 25 38
all 39
* 9 27
+ 0 41
* 9 1
+ 3 43
= 42 44
imp 45 5
all 46
imp 47 5
imp 48 5
all 49
imp 50 5
imp 40 51
imp 51 40
imp 53 5
imp 52 54
imp 55 5
imp 8 56
all 57
all 58
all 59"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
= 2 5
bot
imp 73 74
all 75
imp 76 74
all 77
v n3
+ 79 1
= 80 17
imp 81 74
all 82
imp 83 74
= 25 5
imp 85 74
all 86
imp 87 74
= 80 5
imp 89 74
all 90
imp 91 74
imp 88 92
imp 84 93
all 94
all 95
all 96
s 17
+ 98 1
= 99 6
imp 100 74
all 101
imp 102 74
imp 88 103
all 104
all 105
= 7 5
imp 107 74
all 108
imp 109 74
imp 110 74
all 111
= 1 0
imp 113 74
s 1
= 5 115
imp 116 74
all 117
imp 118 74
imp 114 119
all 120
imp 88 74
= 8 17
imp 123 74
all 124
imp 125 74
imp 122 126
all 127
all 128
= 5 1
imp 130 74
= 99 5
imp 132 74
all 133
imp 134 74
imp 131 135
imp 88 136
all 137
all 138
imp 126 130
imp 88 140
all 141
all 142
= 25 79
imp 144 74
all 145
imp 146 74
imp 147 123
imp 84 113
imp 149 74
imp 148 150
imp 151 74
imp 152 74
all 153
imp 154 74
all 155
all 156
v n4
v n5
* 159 5
+ 158 160
* 159 1
+ 79 162
= 161 163
imp 164 74
all 165
imp 166 74
imp 167 74
all 168
imp 169 74
+ 79 160
+ 17 162
= 171 172
imp 173 74
all 174
imp 175 74
imp 176 74
all 177
imp 178 74
= 161 172
imp 180 74
all 181
imp 182 74
imp 183 74
all 184
imp 185 74
imp 179 186
imp 170 187
all 188
all 189
all 190
all 191
* 158 5
+ 79 193
* 158 1
+ 17 195
= 194 196
imp 197 74
all 198
imp 199 74
imp 200 74
all 201
imp 202 74
+ 17 193
+ 79 195
= 204 205
imp 206 74
all 207
imp 208 74
imp 209 74
all 210
imp 211 74
imp 203 212
all 213
all 214
all 215
+ 158 1
= 217 79
imp 218 74
all 219
imp 220 74
imp 221 81
= 80 158
imp 223 74
all 224
imp 225 74
imp 226 113
imp 227 74
imp 222 228
imp 229 74
+ 17 160
= 231 163
imp 232 74
all 233
imp 234 74
imp 235 74
all 236
imp 237 74
imp 230 238
all 239
imp 203 240
imp 240 203
hyp
imp 230 74
all 244
= 25 158
imp 246 74
all 247
imp 248 74
= 8 79
imp 249 250
= 217 17
imp 252 74
all 253
imp 254 74
imp 255 113
imp 256 74
imp 251 257
imp 258 74
imp 259 74
all 260
imp 261 74
spec 156 5 243
spec 262 17 263
v n6
* 265 5
+ 159 266
* 265 1
+ 79 268
= 267 269
imp 270 74
all 271
imp 272 74
imp 273 74
all 274
imp 275 74
+ 79 266
+ 17 268
= 277 278
imp 279 74
all 280
imp 281 74
imp 282 74
all 283
imp 284 74
= 267 278
imp 286 74
all 287
imp 288 74
imp 289 74
all 290
imp 291 74
imp 285 292
imp 276 293
v n7
* 295 5
+ 265 296
* 295 1
+ 79 298
= 297 299
imp 300 74
all 301
imp 302 74
imp 303 74
all 304
imp 305 74
+ 79 296
+ 17 298
= 307 308
imp 309 74
all 310
imp 311 74
imp 312 74
all 313
imp 314 74
= 297 308
imp 316 74
all 317
imp 318 74
imp 319 74
all 320
imp 321 74
imp 315 322
imp 306 323
all 324
v n8
* 326 5
+ 158 327
* 326 1
+ 79 329
= 328 330
imp 331 74
all 332
imp 333 74
imp 334 74
all 335
imp 336 74
+ 79 327
+ 17 329
= 338 339
imp 340 74
all 341
imp 342 74
imp 343 74
all 344
imp 345 74
= 328 339
imp 347 74
all 348
imp 349 74
imp 350 74
all 351
imp 352 74
imp 346 353
imp 337 354
all 355
all 356
spec 191 79 243
spec 357 17 358
spec 325 1 359
spec 294 5 360
+ 158 162
= 231 362
imp 363 74
all 364
imp 365 74
imp 366 74
all 367
imp 368 74
+ 17 266
= 370 269
imp 371 74
all 372
imp 373 74
imp 374 74
all 375
imp 376 74
imp 285 377
+ 17 296
= 379 299
imp 380 74
all 381
imp 382 74
imp 383 74
all 384
imp 385 74
imp 315 386
all 387
spec 215 79 243
spec 388 1 389
spec 378 17 390
* 158 51
+ 5 392
= 393 205
imp 394 74
all 395
imp 396 74
spec 367 51 243
* 79 51
+ 1 399
* 79 0
+ 17 401
= 400 402
spec 395 0 243
= 393 1
+ 158 5
= 406 1
* 158 0
+ 79 408
= 1 409
= 409 1
+ 17 0
add0 17
law 413
= 409 80
mul0 79
law 416
refl 402
law 418
subst 415 401 0 417 419
subst 411 412 17 414 420
subst 410 402 17 421 419
mp 222 243 243
intro 423
intro 424
mp 229 243 425
intro 426
dne 427
mp 221 428 243
subst 407 17 402 422 429
+ 1 79
= 1 406
+ 1 158
= 217 433
spec 15 79 243
spec 434 1 435
refl 80
law 437
subst 432 80 431 436 438
= 393 8
spec 53 79 243
refl 400
law 442
subst 440 399 79 441 443
subst 405 431 80 439 444
subst 405 80 402 430 445
mp 403 404 446
intro 447
mp 397 398 448
intro 449
mp 369 391 450
mp 186 361 451
+ 159 1
= 453 158
imp 454 74
all 455
imp 456 74
imp 457 218
= 217 159
imp 459 74
all 460
imp 461 74
imp 462 113
imp 463 74
imp 458 464
imp 465 74
+ 158 268
= 370 467
imp 468 74
all 469
imp 470 74
imp 471 74
all 472
imp 473 74
imp 466 474
spec 475 1 243
mp 230 476 243
mp 238 452 477
mp 170 243 478
intro 479
gen 480
mp 245 264 481
intro 482
dne 483
intro 484
mp 242 243 485
+ 159 268
= 277 487
imp 488 74
all 489
imp 490 74
imp 491 74
all 492
imp 493 74
imp 292 285
imp 494 495
+ 158 296
= 497 299
imp 498 74
all 499
imp 500 74
imp 501 74
all 502
imp 503 74
= 497 308
imp 505 74
all 506
imp 507 74
imp 508 74
all 509
imp 510 74
imp 315 511
imp 504 512
all 513
spec 357 1 358
spec 514 17 515
spec 496 5 516
mp 369 517 450
mp 170 518 243
intro 519
gen 520
intro 521
mp 241 486 522
intro 523
intro 524
gen 525
gen 526
gen 527
intro 528
= 171 362
imp 530 74
all 531
imp 532 74
imp 533 74
all 534
imp 535 74
+ 158 266
= 537 487
imp 538 74
all 539
imp 540 74
imp 541 74
all 542
imp 543 74
spec 542 1 243
= 196 194
spec 531 5 243
* 159 17
+ 158 548
= 1 549
refl 194
law 551
subst 550 194 196 243 552
mp 546 547 553
intro 554
mp 533 545 555
intro 556
mp 544 243 557
intro 558
gen 559
mp 199 243 560
intro 561
dne 562
mp 536 243 563
intro 564
gen 565
mp 202 243 566
intro 567
dne 568
intro 569
gen 570
gen 571
gen 572
mp 216 529 573
intro 574
+ 158 298
= 297 576
imp 577 74
all 578
imp 579 74
imp 580 74
all 581
imp 582 74
+ 159 296
= 584 576
imp 585 74
all 586
imp 587 74
imp 588 74
all 589
+ 295 327
+ 159 329
= 591 592
imp 593 74
all 594
imp 595 74
imp 596 74
all 597
imp 598 74
v n9
* 600 5
+ 326 601
* 600 1
+ 265 603
= 602 604
imp 605 74
all 606
imp 607 74
imp 608 74
all 609
imp 610 74
+ 158 17
* 326 612
+ 295 613
= 614 592
imp 615 74
all 616
imp 617 74
+ 79 5
spec 609 619 243
* 295 619
+ 265 621
* 295 25
+ 158 623
= 622 624
spec 616 25 243
= 614 1
* 295 79
+ 265 628
+ 629 296
* 326 158
+ 295 631
* 326 17
+ 632 633
= 634 1
* 295 17
+ 159 636
+ 637 296
* 326 79
+ 265 639
+ 640 633
= 641 1
+ 584 636
+ 265 633
+ 644 639
= 645 1
+ 576 636
+ 159 327
+ 648 639
= 649 1
* 1 295
* 17 295
+ 652 158
+ 651 653
* 326 619
+ 159 655
= 1 656
= 656 1
+ 651 652
+ 158 659
* 5 326
* 79 326
+ 661 662
+ 159 663
= 664 1
+ 158 652
+ 651 666
+ 159 662
+ 661 668
+ 661 1
= 669 670
+ 1 159
= 453 672
spec 15 158 243
spec 673 652 674
refl 667
law 676
subst 671 666 653 675 677
+ 159 670
+ 661 453
= 679 680
+ 265 8
+ 265 1
+ 5 683
= 682 684
all 685
spec 34 158 243
spec 686 651 687
spec 681 652 688
subst 665 667 654 678 689
= 656 453
= 655 1
* 295 42
+ 5 79
* 326 694
= 695 1
+ 298 636
+ 327 639
= 698 1
+ 651 636
+ 661 639
= 701 670
* 1 326
= 329 703
spec 63 295 243
spec 704 17 705
refl 700
law 707
subst 702 636 652 706 708
+ 1 639
= 698 710
spec 704 1 705
refl 697
law 713
subst 711 298 651 712 714
subst 699 700 659 709 715
* 326 8
+ 327 329
= 717 718
* 600 8
+ 601 603
= 720 721
all 722
spec 71 295 243
spec 723 1 724
spec 719 17 725
subst 696 697 659 716 726
= 655 329
= 80 431
spec 15 17 243
spec 729 1 730
refl 623
law 732
subst 728 25 42 731 733
subst 692 693 659 727 734
refl 624
law 736
subst 691 623 659 735 737
subst 658 660 654 690 738
subst 657 624 654 739 737
+ 651 158
+ 741 652
+ 661 159
+ 743 662
= 744 1
+ 743 1
= 746 680
* 17 600
+ 748 5
+ 749 1
+ 748 8
= 750 751
all 752
spec 23 651 243
spec 753 158 754
spec 747 652 755
subst 745 667 654 678 756
+ 741 636
+ 743 639
= 759 746
refl 758
law 761
subst 760 636 652 706 762
= 649 710
= 648 1
+ 158 651
spec 673 651 674
= 648 453
refl 576
law 769
subst 768 298 651 712 770
subst 765 766 741 767 771
refl 647
law 773
subst 764 576 741 772 774
subst 650 758 742 763 775
subst 650 742 654 757 776
subst 650 654 624 740 777
= 645 710
refl 643
law 780
subst 779 584 576 243 781
subst 646 647 624 778 782
* 5 295
+ 652 159
+ 784 785
= 1 645
+ 784 159
+ 788 652
* 17 326
+ 790 265
+ 791 662
= 792 1
+ 159 652
+ 784 794
+ 265 662
+ 790 796
+ 790 1
= 797 798
+ 1 265
= 683 800
spec 15 159 243
spec 801 652 802
refl 795
law 804
subst 799 794 785 803 805
+ 791 1
+ 790 683
= 807 808
* 79 600
+ 810 5
+ 811 1
+ 810 8
= 812 813
all 814
spec 23 784 243
spec 815 159 816
spec 809 652 817
subst 793 795 786 806 818
+ 788 636
+ 791 639
= 821 807
refl 820
law 823
subst 822 636 652 706 824
= 644 1
+ 159 784
spec 801 784 802
= 644 683
spec 704 5 705
refl 584
law 831
subst 829 296 784 830 832
subst 826 827 788 828 833
subst 779 584 788 834 781
subst 646 820 789 825 835
subst 646 789 786 819 836
subst 787 643 786 837 781
+ 785 784
+ 662 265
+ 840 790
= 841 1
+ 652 788
+ 662 798
+ 662 1
+ 790 845
= 844 846
* 158 600
+ 848 8
+ 848 1
+ 5 850
= 849 851
all 852
spec 34 652 243
spec 853 784 854
spec 847 159 855
+ 652 827
+ 265 790
+ 662 858
= 859 845
refl 857
law 861
subst 860 827 788 828 862
+ 840 1
+ 662 683
= 864 865
+ 848 5
+ 867 1
= 868 849
all 869
spec 23 652 243
spec 870 159 871
spec 866 784 872
subst 842 857 843 863 873
subst 842 843 786 856 874
+ 785 296
+ 840 633
= 877 864
refl 876
law 879
subst 878 296 784 830 880
+ 1 633
= 641 882
= 640 1
= 640 683
refl 637
law 886
subst 885 636 652 706 887
subst 884 794 785 803 888
refl 638
law 890
subst 883 637 785 889 891
subst 642 876 839 881 892
subst 642 839 786 875 893
subst 642 786 643 838 894
subst 642 643 624 783 895
= 634 882
refl 630
law 898
subst 897 629 637 243 899
subst 635 638 624 896 900
* 79 295
+ 902 265
+ 784 903
= 1 634
+ 903 784
* 158 326
+ 907 295
+ 908 790
= 909 1
+ 784 265
+ 902 911
+ 907 798
+ 907 1
+ 790 914
= 913 915
* 159 600
+ 917 8
+ 917 1
+ 5 919
= 918 920
all 921
spec 34 902 243
spec 922 784 923
spec 916 265 924
+ 265 784
+ 902 926
+ 295 790
+ 907 928
= 929 914
+ 295 1
+ 1 295
= 931 932
spec 15 265 243
spec 933 784 934
refl 927
law 936
subst 930 926 911 935 937
+ 908 1
+ 907 931
= 939 940
+ 917 5
+ 942 1
= 943 918
all 944
spec 23 902 243
spec 945 265 946
spec 941 784 947
subst 910 927 912 938 948
subst 910 912 904 925 949
+ 903 296
+ 908 633
= 952 939
refl 951
law 954
subst 953 296 784 830 955
= 632 1
+ 265 902
spec 933 902 934
= 632 931
spec 704 79 705
refl 629
law 962
subst 960 628 902 961 963
subst 957 958 903 959 964
subst 897 629 903 965 899
subst 635 951 906 956 966
subst 635 906 904 950 967
subst 905 630 904 968 899
+ 784 902
+ 265 970
+ 790 907
+ 295 972
= 973 1
+ 784 958
+ 295 907
+ 790 976
= 977 798
refl 975
law 979
subst 978 958 903 959 980
+ 295 798
+ 790 931
= 982 983
+ 326 8
+ 326 1
+ 5 986
= 985 987
all 988
spec 34 265 243
spec 989 784 990
spec 984 902 991
subst 974 975 904 981 992
= 614 931
= 613 1
* 295 694
+ 17 158
* 326 997
= 998 1
+ 296 628
+ 633 631
= 1001 1
+ 784 628
+ 790 631
= 1004 798
refl 1003
law 1006
subst 1005 628 902 961 1007
+ 1 631
= 1001 1009
refl 1000
law 1011
subst 1010 296 784 830 1012
subst 1002 1003 970 1008 1013
* 326 25
+ 633 329
= 1015 1016
spec 723 5 724
spec 1017 79 1018
subst 999 1000 970 1014 1019
= 613 329
spec 434 5 435
refl 621
law 1023
subst 1021 619 694 1022 1024
subst 995 996 970 1020 1025
refl 622
law 1027
subst 994 621 970 1026 1028
subst 627 971 904 993 1029
subst 627 904 630 969 1030
subst 627 630 624 901 1031
mp 625 626 1032
intro 1033
mp 618 620 1034
intro 1035
mp 611 243 1036
intro 1037
gen 1038
mp 587 243 1039
intro 1040
dne 1041
mp 599 243 1042
intro 1043
gen 1044
mp 590 243 1045
intro 1046
dne 1047
mp 583 243 1048
intro 1049
gen 1050
mp 166 243 1051
intro 1052
dne 1053
mp 276 243 1054
intro 1055
gen 1056
mp 169 243 1057
intro 1058
dne 1059
intro 1060
intro 1061
gen 1062
gen 1063
gen 1064
gen 1065
mp 192 575 1066
intro 1067
imp 92 74
imp 250 74
all 1070
imp 1071 74
imp 1069 1072
spec 128 5 243
spec 1073 1 1074
mp 122 1075 243
imp 226 144
imp 221 113
imp 1078 74
imp 1077 1079
imp 1080 74
imp 1081 74
all 1082
imp 1083 74
spec 1082 1 243
intro 243
mp 148 243 1086
mp 84 243 243
intro 1088
dne 1089
intro 1090
mp 149 1087 1091
intro 1092
mp 152 1085 1093
intro 1094
mp 1084 243 1095
intro 1096
gen 1097
mp 125 1076 1098
intro 1099
dne 1100
mp 155 243 1101
intro 1102
+ 1 0
= 1104 5
imp 126 1105
= 0 0
imp 88 1107
imp 1108 74
imp 1106 1109
imp 1110 74
spec 153 0 243
+ 5 0
= 1113 1
spec 142 1 243
spec 141 5 1115
mp 126 1116 243
mp 88 1117 243
add0 1
law 1119
subst 1114 1 5 1118 1120
intro 1121
mp 1106 243 1122
refl 0
law 1124
intro 1125
mp 1108 1123 1126
intro 1127
mp 1111 1112 1128
intro 1129
mp 155 243 1130
intro 1131
mp 122 1103 1132
intro 1133
dne 1134
gen 1135
gen 1136
mp 157 1068 1137
intro 1138
= 99 17
imp 1140 74
all 1141
imp 1142 74
spec 111 5 243
s 79
+ 1145 1
= 1146 17
imp 1147 74
all 1148
imp 1149 74
= 1146 5
imp 1151 74
all 1152
imp 1153 74
imp 88 1154
imp 1150 1155
s 158
+ 1157 1
= 1158 17
imp 1159 74
all 1160
imp 1161 74
= 1158 5
imp 1163 74
all 1164
imp 1165 74
imp 88 1166
imp 1162 1167
all 1168
spec 96 6 243
spec 1169 1 1170
spec 1156 5 1171
= 17 1
imp 1173 74
imp 1174 1154
imp 92 1175
spec 138 5 243
spec 1176 1 1177
mp 88 1178 243
mp 131 1179 243
mp 135 1172 1180
mp 126 1181 243
mp 1143 1144 1182
intro 1183
dne 1184
intro 1185
intro 1186
gen 1187
gen 1188
mp 143 1139 1189
intro 1190
spec 120 1 243
mp 114 1192 243
= 1158 79
imp 1194 74
all 1195
imp 1196 74
spec 1195 1 243
+ 1157 5
= 1199 1
= 1 79
= 1 612
refl 619
law 1203
subst 1202 619 17 243 1204
refl 17
law 1206
subst 1201 17 619 1205 1207
= 1199 217
= 1 17
refl 5
law 1211
subst 1210 5 115 243 1212
+ 51 431
+ 79 115
+ 158 6
= 1 1216
= 1216 1
+ 51 1
+ 79 1219
+ 51 5
+ 158 1221
= 1222 1
+ 51 80
+ 51 406
= 1225 1219
refl 1224
law 1227
subst 1226 80 431 436 1228
+ 158 1219
+ 51 217
= 1230 1231
+ 159 8
+ 5 453
= 1233 1234
all 1235
spec 34 79 243
spec 1236 51 1237
spec 1232 1 1238
subst 1223 1224 1214 1229 1239
= 1216 217
= 6 1
+ 1 51
spec 15 1 243
spec 14 51 1244
+ 5 51
= 1 1246
= 1246 1
s 1104
s 1113
= 1250 115
refl 1249
law 1252
subst 1251 1104 1 1120 1253
addS 1 0
law 1255
subst 1248 1249 115 1254 1256
refl 1243
law 1258
subst 1247 1243 115 1257 1259
subst 1242 1243 1219 1245 1260
refl 1215
law 1262
subst 1241 115 1219 1261 1263
subst 1218 1220 1214 1240 1264
subst 1217 1215 1214 1265 1263
+ 51 79
+ 1267 1
+ 51 158
+ 1269 5
= 1270 1
+ 1269 1
= 1272 1231
+ 1221 1
+ 51 8
= 1274 1275
all 1276
spec 23 51 243
spec 1277 79 1278
spec 1273 1 1279
subst 1271 1224 1214 1229 1280
= 1199 13
= 1157 1
+ 79 51
spec 434 51 435
+ 158 51
= 1 1286
= 1286 1
+ 79 0
s 1289
+ 158 0
s 1291
= 1292 115
add0 79
law 1294
refl 1290
law 1296
subst 1293 1289 79 1295 1297
addS 79 0
law 1299
subst 1288 1290 1145 1298 1300
refl 1284
law 1302
subst 1287 1284 1145 1301 1303
subst 1283 1284 1267 1285 1304
refl 1146
law 1306
subst 1282 1145 1267 1305 1307
subst 1200 1268 1214 1281 1308
subst 1200 1214 1215 1266 1309
subst 1209 115 5 1213 1310
subst 1200 619 17 1208 1311
mp 1147 1198 1312
intro 1313
mp 1197 243 1314
intro 1315
gen 1316
mp 118 1193 1317
intro 1318
dne 1319
mp 1150 243 1320
intro 1321
= 79 1
= 79 80
= 1 5
refl 1
law 1326
subst 1325 1 0 243 1327
= 1 1289
refl 412
law 1330
subst 1329 412 17 414 1331
subst 1324 0 1 1328 1332
subst 1323 25 5 243 1333
mp 37 243 1334
intro 1335
dne 1336
mp 1150 243 1337
intro 1338
mp 114 1322 1339
intro 1340
dne 1341
mp 1150 243 1342
intro 1343
gen 1344
mp 87 243 1345
intro 1346
dne 1347
intro 1348
intro 1349
gen 1350
gen 1351
mp 139 1191 1352
intro 1353
imp 135 74
= 8 98
imp 1356 74
all 1357
imp 1358 74
imp 1355 1359
all 1360
imp 128 1361
all 1362
imp 77 74
= 8 0
imp 1365 74
all 1366
imp 1367 74
imp 1364 1368
all 1369
ind 128
spec 77 1 243
mp 77 243 1372
intro 1373
dne 1374
intro 1375
gen 1376
mp 1370 1371 1377
= 25 1145
imp 1379 74
all 1380
imp 1381 74
= 8 1157
imp 1383 74
all 1384
imp 1385 74
spec 105 1 243
spec 104 17 1387
= 217 5
imp 1389 74
all 1390
imp 1391 74
imp 1392 74
= 8 158
imp 1394 74
all 1395
imp 1396 74
imp 1393 1397
spec 1398 1 243
= 1158 6
imp 1400 74
all 1401
imp 1402 74
imp 1392 1403
spec 105 17 243
spec 1404 1 1405
mp 92 1406 243
subst 1166 115 5 1213 1407
mp 1150 243 1408
intro 1409
mp 1069 1399 1410
mp 1072 1388 1411
subst 1386 115 5 1213 1412
mp 1382 243 1413
intro 1414
gen 1415
mp 118 1193 1416
intro 1417
dne 1418
mp 1359 243 1419
intro 1420
= 8 1145
imp 1422 74
all 1423
imp 1424 74
spec 77 6 243
subst 1425 0 1 1328 1426
mp 1359 243 1427
intro 1428
mp 114 1421 1429
intro 1430
dne 1431
intro 1432
gen 1433
intro 1434
gen 1435
mp 1363 1378 1436
mp 129 1354 1437
intro 1438
= 115 0
imp 1440 74
= 6 115
imp 1442 74
all 1443
imp 1444 74
imp 1441 1445
imp 120 1446
all 1447
imp 1107 74
= 0 115
imp 1450 74
all 1451
imp 1452 74
imp 1449 1453
ind 120
mp 1107 243 1125
intro 1456
dne 1457
intro 1458
mp 1454 1455 1459
= 115 115
spec 1443 1 243
refl 115
law 1463
mp 1461 1462 1464
intro 1465
intro 1466
intro 1467
gen 1468
mp 1448 1460 1469
mp 121 1439 1470
intro 1471
nz 1
law 1473
+ 5 115
= 1475 1113
+ 1 6
= 1477 1104
= 6 0
imp 1478 1479
+ 1 98
= 1481 13
= 98 5
imp 1482 1483
all 1484
spec 46 115 243
spec 1485 0 1486
spec 1480 5 1487
+ 17 6
= 1489 1
+ 98 5
= 1491 1
= 1 412
add0 5
law 1494
refl 1113
law 1496
subst 1493 1113 5 1495 1497
subst 1492 5 1113 1498 243
+ 51 13
= 1 1491
+ 51 17
+ 1502 5
= 1503 1
+ 51 18
= 1505 1219
= 25 42
spec 15 5 243
spec 1507 1 1508
refl 1275
law 1510
subst 1506 8 13 1509 1511
+ 1502 1
+ 51 25
= 1513 1514
spec 1277 5 1278
spec 1515 1 1516
subst 1504 1275 1500 1512 1517
= 1491 13
= 98 1
spec 1507 51 1508
+ 17 51
= 1 1522
= 1522 1
s 412
= 1525 115
refl 1250
law 1527
subst 1526 1113 5 1495 1528
addS 5 0
law 1530
subst 1524 1250 6 1529 1531
refl 1246
law 1533
subst 1523 1246 6 1532 1534
subst 1520 1246 1221 1521 1535
refl 7
law 1537
subst 1519 6 1221 1536 1538
subst 1492 1274 1500 1518 1539
subst 1501 7 1500 1540 1538
+ 5 1219
+ 17 1221
= 1543 1
+ 17 1219
= 1545 1514
+ 79 8
+ 5 80
= 1547 1548
all 1549
spec 34 5 243
spec 1550 51 1551
spec 1546 1 1552
subst 1544 1275 1500 1512 1553
= 1489 25
refl 1475
law 1556
subst 1555 115 1219 1261 1557
subst 1490 1542 1500 1554 1558
subst 1490 1500 7 1541 1559
subst 1490 7 1113 1499 1560
mp 1476 1488 1561
mp 1440 1474 1562
mp 74 243 1563
intro 1564
gen 1565
mp 109 243 1566
intro 1567
dne 1568
intro 1569
gen 1570
mp 112 1472 1571
intro 1572
= 1146 98
imp 1574 74
all 1575
imp 1576 74
spec 1575 1 243
+ 1145 5
= 1579 115
= 1 619
refl 25
law 1582
subst 1581 25 5 243 1583
subst 1210 5 25 1584 1212
= 1579 1
+ 51 42
s 25
s 619
= 1 1589
= 1589 1
+ 42 51
+ 694 51
= 1593 1
+ 1 1502
= 1542 1275
spec 34 1 243
spec 33 51 1597
spec 1596 17 1598
+ 1 1522
+ 5 1284
= 1601 8
spec 729 51 730
refl 1600
law 1604
subst 1602 1522 1502 1603 1605
+ 694 1
= 1607 1548
spec 23 1 243
spec 22 17 1609
spec 1608 51 1610
subst 1594 1600 1595 1606 1611
subst 1594 1595 1587 1599 1612
s 42
= 1 1593
+ 42 0
s 1616
+ 694 0
s 1618
= 1619 115
add0 42
law 1621
refl 1617
law 1623
subst 1620 1616 42 1622 1624
addS 42 0
law 1626
subst 1594 1617 1614 1625 1627
refl 1592
law 1629
subst 1615 1592 1614 1628 1630
= 1589 115
refl 1588
law 1633
subst 1632 25 42 731 1634
subst 1591 1614 1592 1631 1635
subst 1591 1592 1587 1613 1636
subst 1590 1588 1587 1637 1634
+ 1267 5
= 1639 1
+ 51 619
= 1641 1219
refl 1514
law 1643
subst 1642 25 42 731 1644
= 1268 1224
spec 1277 17 1278
spec 1646 1 1647
subst 1640 1514 1587 1645 1648
= 1579 13
= 1145 1
= 1 1284
= 1284 1
= 1290 115
refl 1525
law 1655
subst 1654 412 17 414 1656
addS 17 0
law 1658
subst 1653 1525 98 1657 1659
refl 1522
law 1661
subst 1652 1522 98 1660 1662
subst 1651 1522 1502 1603 1663
refl 99
law 1665
subst 1650 98 1502 1664 1666
subst 1586 1513 1587 1649 1667
subst 1586 1587 1588 1638 1668
subst 1580 25 5 1585 1669
mp 100 1578 1670
intro 1671
mp 1577 243 1672
intro 1673
gen 1674
mp 87 243 1675
intro 1676
dne 1677
intro 1678
gen 1679
gen 1680
mp 106 1573 1681
intro 1682
= 453 79
imp 1684 74
all 1685
imp 1686 74
+ 158 8
= 1688 17
spec 1685 8 243
+ 159 18
= 1691 1
subst 432 80 17 243 438
subst 1201 17 80 1693 1207
= 1691 13
= 1 158
+ 159 17
= 1 1697
refl 406
law 1699
subst 1698 406 79 243 1700
refl 79
law 1702
subst 1696 79 406 1701 1703
+ 5 158
+ 1 1705
+ 406 1
+ 1697 5
= 1 1708
= 1708 1
+ 1705 1
+ 17 159
+ 1712 5
= 1713 1
+ 5 433
spec 1550 1 1551
spec 32 158 1716
+ 5 217
+ 159 5
+ 17 1719
= 1720 25
spec 673 1 674
refl 1718
law 1723
subst 1721 217 433 1722 1724
+ 1712 1
+ 17 453
= 1726 1727
+ 619 1
= 1729 1547
all 1730
spec 23 5 243
spec 1731 158 1732
spec 1728 1 1733
subst 1714 1718 1715 1725 1734
subst 1714 1715 1706 1717 1735
= 1708 13
spec 673 5 674
refl 1707
law 1739
subst 1737 406 1705 1738 1740
subst 1710 1711 1706 1736 1741
subst 1709 1707 1706 1742 1740
+ 158 13
+ 5 17
+ 159 1745
= 1746 1
+ 1 406
+ 5 1697
= 1749 8
refl 1748
law 1751
subst 1750 406 1705 1738 1752
spec 686 1 687
spec 1235 5 1754
subst 1747 1748 1706 1753 1755
= 1691 453
refl 1688
law 1758
subst 1757 8 13 1509 1759
subst 1692 1744 1706 1756 1760
subst 1692 1706 1707 1743 1761
subst 1695 406 79 1704 1762
subst 1692 80 17 1694 1763
mp 1689 1690 1764
intro 1765
mp 1687 243 1766
intro 1767
gen 1768
mp 83 243 1769
intro 1770
dne 1771
mp 255 243 1772
intro 1773
gen 1774
mp 83 243 1775
intro 1776
dne 1777
intro 1778
intro 1779
gen 1780
gen 1781
gen 1782
mp 97 1683 1783
intro 1784
spec 75 1 243
spec 3 1 243
mp 3 1786 1787
intro 1788
gen 1789
mp 78 1785 1790
intro 1791
* 17 1475
* 17 115
+ 66 1794
= 1793 1795
imp 69 1796
all 1797
* 5 1104
* 5 0
+ 56 1800
= 1799 1801
ind 69
* 17 1113
= 1804 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 1808 1809
* 17 0
= 1 1811
mul0 5
law 1813
refl 1800
law 1815
subst 1812 1800 0 1814 1816
refl 1807
law 1818
subst 1810 0 1800 1817 1819
= 1 1808
add0 56
law 1822
subst 1821 1807 56 1823 1819
subst 1806 1807 1801 1820 1824
= 1804 67
refl 1799
law 1827
subst 1826 1104 1 1120 1828
subst 1805 56 1801 1825 1829
mp 1802 1803 1830
* 79 1489
= 1832 1
* 17 9
s 18
* 79 1835
= 1836 1
+ 65 17
* 79 18
+ 1839 79
= 1840 1
+ 68 17
* 79 17
* 79 5
+ 1843 1844
+ 1845 79
= 1846 1
+ 67 17
+ 66 1848
+ 1844 79
+ 1843 1850
+ 1843 1
= 1851 1852
* 79 6
= 1 1854
mulS 17 1
law 1856
refl 1794
law 1858
subst 1855 1794 1848 1857 1859
refl 1849
law 1861
subst 1853 1848 1794 1860 1862
+ 1845 1
+ 1844 1
+ 1843 1865
= 1864 1866
* 158 79
+ 1868 5
+ 1869 1
+ 1868 8
= 1870 1871
all 1872
spec 23 66 243
spec 1873 67 1874
spec 1867 17 1875
subst 1847 1849 1795 1863 1876
= 1840 431
refl 1838
law 1879
subst 1878 65 68 243 1880
subst 1841 1842 1795 1877 1881
mulS 17 8
law 1883
subst 1837 1838 1795 1882 1884
* 79 1
= 1832 1886
addS 5 1
law 1888
refl 1793
law 1890
subst 1887 1475 9 1889 1891
subst 1833 1834 1795 1885 1892
intro 1893
gen 1894
mp 1798 1831 1895
gen 1896
gen 1897
mp 72 1792 1898
intro 1899
* 5 115
* 115 5
= 1901 1902
imp 62 1903
all 1904
* 1 0
= 1906 48
ind 62
= 1800 1
* 0 5
= 1 1910
spec 49 1 243
refl 48
law 1913
subst 1911 48 0 1912 1914
mul0 1
law 1916
subst 1909 0 48 1915 1917
mp 1907 1908 1918
* 17 6
= 1920 1
+ 56 5
+ 66 17
= 1923 1
+ 61 5
* 6 17
= 1 1926
spec 59 1 243
spec 58 5 1928
refl 1902
law 1930
subst 1927 1902 1925 1929 1931
= 1923 42
refl 1922
law 1934
subst 1933 56 61 243 1935
subst 1924 1925 1902 1932 1936
mulS 5 1
law 1938
subst 1921 1922 1902 1937 1939
intro 1940
gen 1941
mp 1905 1919 1942
gen 1943
mp 64 1900 1944
intro 1945
* 6 115
+ 1901 115
= 1947 1948
imp 58 1949
all 1950
* 115 0
+ 1906 0
= 1952 1953
ind 58
* 6 0
= 1956 1
= 0 1
+ 1800 0
= 1 1959
add0 1906
law 1961
refl 1953
law 1963
subst 1960 1953 1906 1962 1964
= 1 1800
refl 1906
law 1967
subst 1966 1906 0 1917 1968
subst 1958 1906 1953 1965 1969
mul0 115
law 1971
subst 1957 0 1953 1970 1972
mp 1954 1955 1973
* 98 6
= 1975 1
+ 55 6
* 98 5
+ 1978 98
= 1979 1
+ 57 6
+ 66 5
+ 1982 98
= 1983 1
+ 57 5
s 1985
+ 1982 17
s 1987
= 1988 1
+ 1922 1
s 1990
+ 1923 5
s 1992
= 1993 1
+ 1922 115
+ 1923 6
= 1996 1477
= 1 1920
refl 1901
law 1999
subst 1998 1901 1922 1939 2000
refl 1995
law 2002
subst 1997 1922 1901 2001 2003
= 1 1996
addS 1922 1
law 2006
subst 2005 1995 1991 2007 2003
subst 1994 1995 1948 2004 2008
= 1988 115
+ 1982 1
+ 1809 5
= 2011 2012
+ 1843 5
+ 2014 1
+ 1852 5
= 2015 2016
all 2017
spec 29 56 243
spec 2018 1 2019
spec 2013 5 2020
refl 1986
law 2022
subst 2010 1985 1990 2021 2023
subst 1989 1991 1948 2009 2024
addS 57 5
law 2026
subst 1984 1986 1948 2025 2027
= 1979 1481
refl 1977
law 2030
subst 2029 55 57 243 2031
subst 1980 1981 1948 2028 2032
mulS 6 1
law 2034
subst 1976 1977 1948 2033 2035
intro 2036
gen 2037
mp 1951 1974 2038
gen 2039
mp 60 1946 2040
intro 2041
* 5 51
= 2043 1
+ 1906 1
+ 1800 5
= 2046 1
= 2046 13
refl 2045
law 2049
subst 2048 1906 0 1917 2050
subst 2047 2 1 1787 2051
mulS 1 0
law 2053
subst 2044 2045 1 2052 2054
gen 2055
mp 54 2042 2056
intro 2057
* 0 115
= 2059 0
imp 49 2060
all 2061
* 0 0
= 2063 0
ind 49
mul0 0
law 2066
mp 2064 2065 2067
* 0 6
= 2069 1
+ 48 0
+ 1910 0
= 2072 1
add0 48
law 2074
subst 2073 48 0 243 2075
mulS 0 1
law 2077
subst 2070 2071 0 2076 2078
intro 2079
gen 2080
mp 2062 2068 2081
mp 50 2058 2082
intro 2083
= 80 25
= 79 17
imp 2085 2086
= 217 8
= 158 5
imp 2088 2089
all 2090
spec 40 17 243
spec 2091 5 2092
spec 2087 1 2093
= 619 1
= 694 1
spec 14 5 1244
subst 2096 13 8 2097 243
subst 2095 42 8 2098 731
mp 36 2094 2099
intro 2100
gen 2101
gen 2102
gen 2103
mp 47 2084 2104
intro 2105
+ 17 115
= 2107 1475
imp 2108 37
imp 38 2109
all 2110
= 1113 1104
imp 2112 130
ind 38
= 412 1
subst 2115 1104 1 1120 243
subst 1173 1113 1 2116 1498
intro 2117
mp 2113 2114 2118
= 1588 9
inj 25 8
law 2121
+ 79 6
= 2123 1
subst 2124 1475 9 1889 243
= 1 2123
addS 17 1
law 2127
refl 2107
law 2129
subst 2126 2107 1588 2128 2130
subst 1591 2107 9 2125 2131
mp 2120 2122 2132
mp 36 243 2133
intro 2134
intro 2135
gen 2136
mp 2111 2119 2137
gen 2138
gen 2139
mp 41 2106 2140
intro 2141
+ 79 18
= 2143 1
+ 79 17
+ 2145 5
= 2146 1
+ 1745 1
+ 17 79
+ 2149 1
+ 17 80
= 2150 2151
spec 1731 17 1732
spec 2152 1 2153
= 2146 13
spec 729 5 730
refl 19
law 2157
subst 2155 18 1745 2156 2158
subst 2147 2148 31 2154 2159
= 1 2146
+ 2145 1
+ 79 25
= 2162 2163
= 1707 1688
all 2165
spec 23 17 243
spec 2166 5 2167
spec 2164 1 2168
subst 2161 19 20 2169 2158
subst 2144 19 31 2160 2170
gen 2171
gen 2172
gen 2173
mp 35 2142 2174
intro 2175
+ 17 13
+ 619 17
= 1 2178
spec 2166 1 2167
spec 1730 5 2180
refl 26
law 2182
subst 2179 26 2177 2181 2183
= 2143 80
refl 20
law 2186
subst 2185 8 13 1509 2187
subst 2144 2177 26 2184 2188
subst 2147 20 26 2189 2169
gen 2190
gen 2191
gen 2192
mp 30 2176 2193
intro 2194
+ 18 115
+ 17 1475
= 2196 2197
imp 21 2198
all 2199
+ 8 0
+ 5 1104
= 2201 2202
ind 21
+ 18 0
= 2205 1
= 18 25
= 1 1113
refl 1104
law 2209
subst 2208 1104 1 1120 2210
refl 8
law 2212
subst 2207 1 1104 2211 2213
add0 8
law 2215
subst 2206 8 2202 2214 2216
mp 2203 2204 2217
+ 2145 6
= 2219 1
s 19
s 2146
= 2222 1
s 20
s 2143
= 2225 1
+ 17 9
+ 79 1835
= 2228 80
= 1 1489
subst 2230 1475 9 1889 1557
refl 2227
law 2232
subst 2229 9 1475 2231 2233
= 1 2228
addS 17 8
law 2236
subst 2235 2227 2224 2237 2233
subst 2226 2227 2197 2234 2238
= 2222 115
refl 2221
law 2241
subst 2240 19 20 243 2242
subst 2223 2224 2197 2239 2243
addS 18 1
law 2245
subst 2220 2221 2197 2244 2246
intro 2247
gen 2248
mp 2200 2218 2249
gen 2250
gen 2251
mp 24 2195 2252
intro 2253
+ 115 5
= 1475 2255
imp 14 2256
all 2257
= 1104 2
ind 14
+ 0 5
= 1 2261
refl 2
law 2263
subst 2262 2 1 1787 2264
subst 1114 1 2 2265 1120
mp 2259 2260 2266
= 1835 1
s 13
+ 6 17
= 1 2270
spec 11 1 243
spec 10 5 2272
refl 2255
law 2274
subst 2271 2255 2269 2273 2275
= 1835 115
refl 9
law 2278
subst 2277 8 13 243 2279
subst 2268 2269 2255 2276 2280
subst 1490 9 2255 2281 1889
intro 2282
gen 2283
mp 2258 2267 2284
gen 2285
mp 16 2254 2286
intro 2287
+ 6 115
s 1475
= 2289 2290
imp 10 2291
all 2292
+ 115 0
= 2294 1249
ind 10
+ 6 0
= 2297 1
subst 1442 1 1104 2211 1464
add0 115
law 2300
subst 2298 115 1249 2299 2301
mp 2295 2296 2302
+ 98 6
= 2304 1
s 7
s 1491
= 2307 1
s 9
s 1835
= 2310 115
refl 2309
law 2312
subst 2311 9 1475 2231 2313
= 2307 115
refl 2306
law 2316
subst 2315 7 9 243 2317
subst 2308 2309 2290 2314 2318
addS 6 1
law 2320
subst 2305 2306 2290 2319 2321
intro 2322
gen 2323
mp 2293 2303 2324
gen 2325
mp 12 2288 2326
intro 2327
+ 0 115
= 2329 115
imp 3 2330
all 2331
+ 0 0
= 2333 0
ind 3
add0 0
law 2336
mp 2334 2335 2337
+ 0 6
= 2339 1
s 2
s 2261
= 2342 115
refl 2341
law 2344
subst 2343 2 1 243 2345
addS 0 1
law 2347
subst 2340 2341 115 2346 2348
intro 2349
gen 2350
mp 2332 2338 2351
mp 4 2328 2352"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 3
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 3 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → ((((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → ((n0 + n3) = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (n3 = 0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False))) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False)) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False) → (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → ((n0 + n3) = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (n3 = 0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n0 * n4)) = (n2 + (n0 * n5))) → False)) → False) → False)) → False)))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 + n3) = n1)) → (((∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = n1)) → ((n0 + n3) = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (n3 = 0))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n0 * n4)) = (n2 + (n0 * n5))))))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4)))))) ∧ ((∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4))))) → (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = n1)) → ((n0 + n3) = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (n3 = 0))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n0 * n4)) = (n2 + (n0 * n5))))))))))))) :=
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
